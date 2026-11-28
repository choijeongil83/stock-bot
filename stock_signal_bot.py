#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
통합 신호봇 U1.1 — 업비트 코인(15분봉) + 한투 국내·미국 주식(일봉) 통합 스윙 매수 신호 → 텔레그램 발송

구성
  - 🪙 코인(COIN) : 업비트 원화 15분봉 (목표 +5~10%, 손절 -2.5~5%, 최대 24시간, 14일 사전 학습)
  - 🇰🇷 국내(KR)   : 한투 일봉 15:45 분석 (목표 +6~10%, 손절 -3~5%, 최대 7거래일, 2년 사전 학습 + 튜닝)
  - 🇺🇸 미국(US)   : 한투 일봉 뉴욕 16:35 분석 (목표 +6~10%, 손절 -3~5%, 최대 7거래일, 2년 사전 학습 + 튜닝)

U1.1 안정화 패치 내역
  1. DB_DIR 환경변수 지원: 재부팅·재배포 시 코인/국내/미국 모든 학습 DB가 영구 디스크에 안전하게 보존됨
  2. 사전 학습(warmup) 종료 시 미청산 가상 대기열(obs/shadow) 완벽 초기화로 실전 통계 오염 차단
  3. 미국 주식 일봉 API 조회 시 기준일(BYMD) 명시적 전달 및 장 마감 확정 대기(16:35)로 누락 방지
  4. 일일 자정/장 마감 시 희귀 패턴(표본 2 미만, 30일 이상 미관측) 자동 정리로 장기 무중단 메모리 최적화

실행
  실전 : python unified_signal_bot.py

환경 변수
  TELEGRAM_TOKEN                텔레그램 봇 토큰 (1개만 사용)
  TELEGRAM_CHAT_ID              알림 받을 채팅방 ID
  ENABLED_BOTS=COIN,KR,US       켤 봇 선택 (기본: 전체, 한투 키 없으면 KR,US 자동 비활성화)
  DB_DIR=.                      DB 파일 저장 폴더 (클라우드 영구 디스크 마운트 경로 권장)
  KIS_APP_KEY, KIS_APP_SECRET   한국투자증권 Open API 키 (KR, US 사용 시 필수)
  KIS_MOCK=1                    모의투자 서버
  COIN_UNIVERSE=50              코인 감시 종목 수
  COIN_EXCLUDE_WARNING=1        코인 유의 종목 제외
  KR_WATCHLIST / US_WATCHLIST   주식 감시 종목 덮어쓰기
  COST_KR=0.25, COST_US=0.30    주식 왕복 비용(%)
"""

import os
import sys
import json
import math
import time
import random
import bisect
import sqlite3
import logging
import threading
import itertools
from datetime import datetime, timedelta, time as dtime
from zoneinfo import ZoneInfo
from http.server import BaseHTTPRequestHandler, HTTPServer

import requests

VERSION = "U1.1"
KST = ZoneInfo("Asia/Seoul")
log = logging.getLogger("unifiedbot")

# ─────────────────────────────────────────────────────────────
# 공통 설정 및 유틸
# ─────────────────────────────────────────────────────────────
DN = {"L": "매수", "S": "하락"}
STRATS = ("모멘텀", "평균회귀", "돌파", "패턴")
SIDS = tuple("%s·%s" % (s, DN[d]) for s in STRATS for d in ("L", "S"))


def opp(d):
    return "S" if d == "L" else "L"


class BetaStats:
    def __init__(self, data=None):
        self.d = data or {}      # key -> [win, loss, ret_sum, n]

    def add(self, key, win, ret):
        r = self.d.setdefault(key, [0.0, 0.0, 0.0, 0.0])
        r[0 if win else 1] += 1
        r[2] += ret
        r[3] += 1

    def n(self, key):
        r = self.d.get(key)
        return r[3] if r else 0.0

    def mean(self, key, prior=0.5, k=2.0):
        r = self.d.get(key)
        if not r:
            return prior
        return (r[0] + prior * k) / (r[0] + r[1] + k)

    def avg_ret(self, key):
        r = self.d.get(key)
        return r[2] / r[3] if r and r[3] else 0.0

    def sample(self, key):
        r = self.d.get(key) or [0, 0, 0, 0]
        return random.betavariate(r[0] + 1, r[1] + 1)

    def decay(self, f):
        for r in self.d.values():
            for i in range(4):
                r[i] *= f

    def prune(self, min_n=1.2):
        """감쇠 후 표본 가중치가 극히 낮은 희귀 조합을 정리해 DB/메모리 비대화 방지"""
        dead = [k for k, r in self.d.items() if not k.startswith("_") and r[3] < min_n]
        for k in dead:
            del self.d[k]
        return len(dead)


# ═════════════════════════════════════════════════════════════
# PART 1. 코인 신호봇 엔진 (업비트 15분봉)
# ═════════════════════════════════════════════════════════════
COIN_BAR = 15
COIN_CFG = {
    "UNIVERSE_SIZE": int(os.getenv("COIN_UNIVERSE", 50)),
    "UNIVERSE_REFRESH_MIN": 60,
    "HORIZON_MIN": 1440,
    "STOP_MIN_PCT": 2.5,
    "STOP_MAX_PCT": 5.0,
    "STOP_ATR_MULT": 2.5,
    "RR": 2.0,
    "COST": 0.15,
    "EDGE": 0.03,
    "MIN_SAMPLES": 20,
    "PAT_STRAT_MIN_N": 40,
    "PAT_SHRINK": 20.0,
    "STRAT_MIN_N": 20,
    "STRAT_KILL_N": 40,
    "FLIP_MARGIN": 0.3,
    "BLOCK_MIN_N": 15,
    "BLOCK_MARGIN": 0.05,
    "OBS_EVERY_MIN": 60,
    "MAX_TAGS_IN_PATTERN": 3,
    "MAX_SIGNALS_DAY": 40,
    "SYMBOL_COOLDOWN_MIN": 120,
    "SEND_WEAK": 1,
    "SEND_SHORT": 0,
    "DAILY_DECAY": 0.98,
    "ENTRY_SLIP_PCT": 1.5,
    "ENTRY_VALID_MIN": 120,
    "WARMUP_DAYS": 14,
    "WARMUP_POOL": 80,
}
for _k, _v in list(COIN_CFG.items()):
    _env = os.getenv("COIN_SET_" + _k) or os.getenv("SET_" + _k)
    if _env is not None:
        COIN_CFG[_k] = type(_v)(_env)

COIN_PROXY = "KRW-BTC"
EXCLUDE_COIN = ("KRW-USDT", "KRW-USDC", "KRW-USD1")


def _tk(t):
    return t.strftime("%Y%m%d%H%M")


def _pk(key):
    return datetime.strptime(key, "%Y%m%d%H%M").replace(tzinfo=KST)


def add_min(key, m):
    return _tk(_pk(key) + timedelta(minutes=m))


def floor_bar(dt):
    return dt.replace(minute=dt.minute - dt.minute % COIN_BAR, second=0, microsecond=0)


def coin_price_step(p, digits=4):
    if p <= 0:
        return 1
    return 10 ** (math.floor(math.log10(p)) - digits + 1)


def coin_round_price(p, mode="near"):
    step = coin_price_step(p)
    if mode == "down":
        v = math.floor(p / step) * step
    elif mode == "up":
        v = math.ceil(p / step) * step
    else:
        v = round(p / step) * step
    return round(v, 8)


def coin_fmt(p):
    if p >= 100:
        return format(int(round(p)), ",") + "원"
    return ("%.4f" % p).rstrip("0").rstrip(".") + "원"


def coin_bucket(key):
    h = int(key[8:10])
    if 9 <= h < 17:
        return "아시아장"
    if 17 <= h < 22:
        return "유럽장"
    if h >= 22 or h < 6:
        return "미국장"
    return "새벽"


def coin_breakeven(s, t):
    return (s + COIN_CFG["COST"]) / (t + s)


def coin_dur(mins):
    h, m = divmod(int(mins), 60)
    return ("%d시간 %d분" % (h, m)) if h else ("%d분" % m)


def fill_gaps(out, keep=200):
    if not out:
        return out
    filled = [out[0]]
    for b in out[1:]:
        prev = filled[-1]
        t = add_min(prev["t"], COIN_BAR)
        n = 0
        while t < b["t"] and n < 500:
            pc = prev["c"]
            filled.append({"t": t, "o": pc, "h": pc, "l": pc, "c": pc, "v": 0.0})
            t = add_min(t, COIN_BAR)
            n += 1
        filled.append(b)
    return filled[-keep:] if keep else filled


def parse_candles(rows, now):
    last_full = _tk(floor_bar(now) - timedelta(minutes=COIN_BAR))
    seen = {}
    for r in rows:
        try:
            k = r["candle_date_time_kst"].replace("-", "").replace("T", "").replace(":", "")[:12]
            if k > last_full:
                continue
            seen[k] = {"t": k, "o": float(r["opening_price"]), "h": float(r["high_price"]),
                       "l": float(r["low_price"]), "c": float(r["trade_price"]),
                       "v": float(r["candle_acc_trade_volume"])}
        except (KeyError, ValueError, TypeError):
            continue
    out = [seen[k] for k in sorted(seen)]
    if out and out[-1]["t"] < last_full:
        c = out[-1]["c"]
        out.append({"t": last_full, "o": c, "h": c, "l": c, "c": c, "v": 0.0})
    return out


class UpbitData:
    BASE = "https://api.upbit.com/v1"

    def __init__(self):
        self.names = {}
        self._last = 0.0
        self.excl_warn = os.getenv("COIN_EXCLUDE_WARNING", "1") == "1"

    def _get(self, path, params):
        for attempt in range(3):
            wait = 0.12 - (time.time() - self._last)
            if wait > 0:
                time.sleep(wait)
            self._last = time.time()
            try:
                r = requests.get(self.BASE + path, params=params, timeout=10)
                if r.status_code == 429:
                    time.sleep(1)
                    continue
                if r.status_code != 200:
                    log.warning("업비트 응답 %s %s: %s", r.status_code, path, r.text[:200])
                    time.sleep(1 + attempt)
                    continue
                return r.json()
            except Exception as e:
                log.warning("업비트 오류 %s: %s", path, e)
                time.sleep(1 + attempt)
        return None

    def now(self):
        return datetime.now(KST)

    @staticmethod
    def _warned(m):
        if m.get("market_warning") == "CAUTION":
            return True
        ev = m.get("market_event") or {}
        if ev.get("warning"):
            return True
        caution = ev.get("caution") or {}
        return any(bool(v) for v in caution.values()) if isinstance(caution, dict) else False

    def universe(self, size):
        mk = self._get("/market/all", {"isDetails": "true"}) or []
        krw = []
        for m in mk:
            code = m.get("market", "")
            self.names[code] = m.get("korean_name", code)
            if not code.startswith("KRW-") or code in EXCLUDE_COIN:
                continue
            if self.excl_warn and self._warned(m):
                continue
            krw.append(code)
        tick = []
        for i in range(0, len(krw), 100):
            part = self._get("/ticker", {"markets": ",".join(krw[i:i + 100])})
            if isinstance(part, list):
                tick.extend(part)
        tick.sort(key=lambda x: x.get("acc_trade_price_24h", 0), reverse=True)
        return [t["market"] for t in tick[:size]]

    def bars(self, code):
        rows = self._get("/candles/minutes/%d" % COIN_BAR, {"market": code, "count": 200})
        if not isinstance(rows, list) or not rows:
            return None
        return fill_gaps(parse_candles(rows, self.now()))

    def history(self, code, days):
        need = days * 1440 // COIN_BAR + 120
        rows, to = [], None
        while len(rows) < need:
            params = {"market": code, "count": 200}
            if to:
                params["to"] = to
            part = self._get("/candles/minutes/%d" % COIN_BAR, params)
            if not isinstance(part, list) or not part:
                break
            rows.extend(part)
            to = part[-1].get("candle_date_time_utc")
            if len(part) < 200 or not to:
                break
        return fill_gaps(parse_candles(rows, self.now()), keep=None)

    def name(self, code):
        return "%s(%s)" % (self.names.get(code, code), code.replace("KRW-", ""))


class CoinHistData:
    def __init__(self, hist, pool, names=None):
        self.hist = {c: b for c, b in hist.items() if b}
        self.keys = {c: [b["t"] for b in bars] for c, bars in self.hist.items()}
        self.pool = [c for c in pool if c in self.hist]
        self.names = names or {}
        pk = self.keys[COIN_PROXY]
        self.clock = _pk(pk[min(100, len(pk) - 1)]) + timedelta(minutes=COIN_BAR)
        self.end = _pk(pk[-1]) + timedelta(minutes=COIN_BAR)

    def now(self):
        return self.clock

    def _view(self, code, n=200):
        ks = self.keys.get(code)
        if not ks:
            return []
        i = bisect.bisect_right(ks, _tk(self.clock - timedelta(minutes=COIN_BAR)))
        return self.hist[code][max(0, i - n):i]

    def bars(self, code):
        return self._view(code)

    def universe(self, size):
        scored = []
        for c in self.pool:
            v = self._view(c, 96)
            if len(v) >= 96:
                scored.append((sum(b["c"] * b["v"] for b in v), c))
        scored.sort(reverse=True)
        return [c for _, c in scored[:size]]

    def sleep(self):
        self.clock += timedelta(minutes=COIN_BAR)

    def finished(self):
        return self.clock > self.end

    def name(self, code):
        return "%s(%s)" % (self.names.get(code, code), code.replace("KRW-", ""))


def coin_compute_features(bars, mbars):
    if len(bars) < 100:
        return None
    c = [b["c"] for b in bars]
    v = [b["v"] for b in bars]
    last = c[-1]

    def ret(k):
        return (last / c[-1 - k] - 1) * 100 if len(c) > k and c[-1 - k] else 0.0

    diffs = [c[i] - c[i - 1] for i in range(len(c) - 14, len(c))]
    gain = sum(d for d in diffs if d > 0) / 14
    loss = -sum(d for d in diffs if d < 0) / 14
    rsi = 50.0 if (gain == 0 and loss == 0) else (100.0 if loss == 0 else 100 - 100 / (1 + gain / loss))

    day = bars[-96:]
    num = sum((b["h"] + b["l"] + b["c"]) / 3 * b["v"] for b in day)
    den = sum(b["v"] for b in day)
    vwap = num / den if den else last
    vdev = (last / vwap - 1) * 100

    w = c[-20:]
    m20 = sum(w) / 20
    sd = math.sqrt(sum((x - m20) ** 2 for x in w) / 20) or 1e-12
    z20 = (last - m20) / sd

    base = sum(v[-36:-4]) / 32
    volr = (sum(v[-4:]) / 4) / base if base else 1.0

    trs = []
    for i in range(len(bars) - 14, len(bars)):
        b, pc = bars[i], bars[i - 1]["c"]
        trs.append(max(b["h"] - b["l"], abs(b["h"] - pc), abs(b["l"] - pc)) / pc * 100)
    atr = sum(trs) / len(trs)

    dh = max(b["h"] for b in day)
    dl = min(b["l"] for b in day)
    pos24 = (last - dl) / (dh - dl) if dh > dl else 0.5

    streak = 0
    for i in range(len(c) - 1, 0, -1):
        d = c[i] - c[i - 1]
        if d > 0 and streak >= 0:
            streak += 1
        elif d < 0 and streak <= 0:
            streak -= 1
        else:
            break

    mret = 0.0
    if mbars and len(mbars) > 16:
        mret = (mbars[-1]["c"] / mbars[-17]["c"] - 1) * 100

    return {"t": bars[-1]["t"], "c": last, "ret4h": ret(16), "ret24h": ret(96), "rsi": rsi,
            "vwap": vwap, "vdev": vdev, "z20": z20, "volr": volr, "atr": atr, "pos24": pos24,
            "streak": streak, "mret": mret, "bucket": coin_bucket(bars[-1]["t"])}


COIN_TAG_DESC = {
    "RSI과매도": "RSI가 25 아래로 과하게 팔린 상태", "RSI약세": "RSI 35 아래, 매도세 우위",
    "RSI과열": "RSI가 75 위로 과하게 오른 상태", "RSI강세": "RSI 65 위, 매수세 우위",
    "VWAP하단이탈": "24시간 평균 거래가격보다 4% 넘게 아래", "VWAP상단이탈": "24시간 평균 거래가격보다 4% 넘게 위",
    "VWAP근접": "24시간 평균 거래가격 근처", "Z급락": "최근 5시간 평균에서 크게 아래로 벗어남",
    "Z급등": "최근 5시간 평균에서 크게 위로 벗어남", "거래량폭발": "최근 1시간 거래량이 평소의 3배 이상",
    "거래량증가": "최근 1시간 거래량이 평소의 1.8배 이상", "거래량감소": "거래량이 평소의 절반 아래로 식음",
    "4시간급등": "4시간 동안 4% 넘게 상승", "4시간급락": "4시간 동안 4% 넘게 하락",
    "하루강세": "24시간 동안 8% 넘게 상승", "하루급등": "24시간 동안 20% 넘게 급등 — 과열 주의",
    "하루약세": "24시간 동안 8% 넘게 하락", "고가권": "24시간 범위의 최고가 부근",
    "저가권": "24시간 범위의 최저가 부근", "시장상승": "비트코인이 4시간 동안 1% 넘게 상승",
    "시장하락": "비트코인이 4시간 동안 1% 넘게 하락", "시장보합": "비트코인 흐름은 잠잠",
    "연속양봉": "15분봉 4개 이상 연속 상승", "연속음봉": "15분봉 4개 이상 연속 하락",
}


def coin_make_tags(f):
    t = []
    r = f["rsi"]
    if r < 25: t.append("RSI과매도")
    elif r < 35: t.append("RSI약세")
    elif r > 75: t.append("RSI과열")
    elif r > 65: t.append("RSI강세")
    if f["vdev"] < -4: t.append("VWAP하단이탈")
    elif f["vdev"] > 4: t.append("VWAP상단이탈")
    elif abs(f["vdev"]) < 0.7: t.append("VWAP근접")
    if f["z20"] < -2.5: t.append("Z급락")
    elif f["z20"] > 2.5: t.append("Z급등")
    if f["volr"] >= 3: t.append("거래량폭발")
    elif f["volr"] >= 1.8: t.append("거래량증가")
    elif f["volr"] < 0.5: t.append("거래량감소")
    if f["ret4h"] > 4: t.append("4시간급등")
    elif f["ret4h"] < -4: t.append("4시간급락")
    if f["ret24h"] > 20: t.append("하루급등")
    elif f["ret24h"] > 8: t.append("하루강세")
    elif f["ret24h"] < -8: t.append("하루약세")
    if f["pos24"] > 0.95: t.append("고가권")
    elif f["pos24"] < 0.05: t.append("저가권")
    if f["mret"] > 1: t.append("시장상승")
    elif f["mret"] < -1: t.append("시장하락")
    else: t.append("시장보합")
    if f["streak"] >= 4: t.append("연속양봉")
    elif f["streak"] <= -4: t.append("연속음봉")
    t.append(f["bucket"])
    return sorted(t)


def coin_patterns_of(tags):
    out = []
    for k in range(1, COIN_CFG["MAX_TAGS_IN_PATTERN"] + 1):
        for combo in itertools.combinations(tags, k):
            out.append("+".join(combo))
    return out


def coin_rule_candidates(f):
    out = []
    if f["volr"] >= 1.8 and f["ret4h"] >= 3 and f["vdev"] > 0 and f["mret"] > -1:
        out.append(("모멘텀", "L"))
    if f["volr"] >= 1.8 and f["ret4h"] <= -3 and f["vdev"] < 0 and f["mret"] < 1:
        out.append(("모멘텀", "S"))
    if (f["z20"] <= -2.2 or f["vdev"] <= -5) and f["rsi"] <= 32:
        out.append(("평균회귀", "L"))
    if (f["z20"] >= 2.2 or f["vdev"] >= 5) and f["rsi"] >= 70:
        out.append(("평균회귀", "S"))
    if f["pos24"] >= 0.95 and f["volr"] >= 1.5 and f["ret24h"] >= 5:
        out.append(("돌파", "L"))
    if f["pos24"] <= 0.05 and f["volr"] >= 1.5 and f["ret24h"] <= -5:
        out.append(("돌파", "S"))
    return out


class CoinBot:
    def __init__(self, data, db_path, send_fn):
        self.key = "COIN"
        self.label = "코인"
        self.flag = "🪙"
        self.data = data
        self.send_raw = send_fn
        self.learn_only = False
        self.quiet = False
        self.lock = threading.RLock()
        self.db = sqlite3.connect(db_path, check_same_thread=False)
        self.db.execute("CREATE TABLE IF NOT EXISTS kv (k TEXT PRIMARY KEY, v TEXT)")
        self.db.execute("""CREATE TABLE IF NOT EXISTS signals (
            id INTEGER PRIMARY KEY AUTOINCREMENT, day TEXT, t TEXT, code TEXT, name TEXT,
            dir TEXT, strat TEXT, mode TEXT, entry REAL, stop REAL, target REAL, prob REAL,
            pattern TEXT, result TEXT, ret REAL, how TEXT, cause TEXT, grade TEXT)""")
        try:
            self.db.execute("ALTER TABLE signals ADD COLUMN grade TEXT")
        except sqlite3.OperationalError:
            pass
        self.db.commit()
        self.pat = BetaStats(self._load("pat"))
        self.strat = BetaStats(self._load("strat"))
        self.cell = BetaStats(self._load("cell"))
        self.calib = BetaStats(self._load("calib"))
        self.state = self._load("state") or {}
        rt = self._load("runtime") or {}
        self.pending = rt.get("pending", [])
        self.day = rt.get("day") or self.state.get("_day")
        self.sent_today = rt.get("sent_today", 0)
        self.last_sent = {k: datetime.fromisoformat(v) for k, v in rt.get("last_sent", {}).items()}
        self.paused = rt.get("paused", False)
        self.universe, self.uni_time = [], None
        self.last_obs, self.last_shadow = {}, {}
        self.mbars = []
        self.last_save = time.time()

    def tg(self, text):
        if not self.quiet:
            self.send_raw("🪙 코인 | " + text)

    def _load(self, k):
        row = self.db.execute("SELECT v FROM kv WHERE k=?", (k,)).fetchone()
        return json.loads(row[0]) if row else None

    def save(self):
        with self.lock:
            rt = {"pending": self.pending, "day": self.day, "sent_today": self.sent_today,
                  "last_sent": {k: v.isoformat() for k, v in self.last_sent.items()}, "paused": self.paused}
            for k, obj in (("pat", self.pat.d), ("strat", self.strat.d), ("cell", self.cell.d),
                           ("calib", self.calib.d), ("state", self.state), ("runtime", rt)):
                self.db.execute("REPLACE INTO kv VALUES (?,?)", (k, json.dumps(obj, ensure_ascii=False)))
            self.db.commit()
            self.last_save = time.time()

    @staticmethod
    def levels(f):
        s = min(COIN_CFG["STOP_MAX_PCT"], max(COIN_CFG["STOP_MIN_PCT"], COIN_CFG["STOP_ATR_MULT"] * f["atr"]))
        return s, s * COIN_CFG["RR"]

    def calibrate(self, p, sid):
        b = "%s|b%02d" % (sid, min(19, int(p * 20)))
        if self.calib.n(b) < 5:
            return p
        r = self.calib.d[b]
        return (r[0] + p * 15.0) / (r[0] + r[1] + 15.0)

    def strat_mode(self, sid):
        n = self.strat.n(sid + "|정")
        rn, rf = self.strat.avg_ret(sid + "|정"), self.strat.avg_ret(sid + "|역")
        mode = "역" if (not sid.startswith("패턴") and n >= COIN_CFG["STRAT_MIN_N"]
                       and rf > rn + COIN_CFG["FLIP_MARGIN"] and rf > 0) else "정"
        best = rf if mode == "역" else rn
        killed = n >= COIN_CFG["STRAT_KILL_N"] and best < 0
        return mode, (not killed), n

    def update_states(self):
        for sid in SIDS:
            mode, active, n = self.strat_mode(sid)
            new = "폐기" if not active else ("역신호" if mode == "역" else "정상")
            old = self.state.get(sid)
            if old != new:
                self.state[sid] = new
                if old is not None and n >= COIN_CFG["STRAT_MIN_N"] and not self.learn_only:
                    self.tg("⚙️ 전략 상태 변경: %s  %s → %s (정방향 평균 %+.2f%% · 역방향 %+.2f%% · 표본 %d)"
                            % (sid, old, new, self.strat.avg_ret(sid + "|정"), self.strat.avg_ret(sid + "|역"), n))

    def cell_blocked(self, sid, mode, bkt, be):
        key = "%s|%s|%s" % (sid, mode, bkt)
        return self.cell.n(key) >= COIN_CFG["BLOCK_MIN_N"] and self.cell.mean(key) < be - COIN_CFG["BLOCK_MARGIN"]

    def pat_rate(self, key, d):
        base = self.pat.mean("_전체|" + d)
        r = self.pat.d.get(key)
        if not r:
            return base
        k = COIN_CFG["PAT_SHRINK"]
        return (r[0] + base * k) / (r[0] + r[1] + k)

    def pattern_evidence(self, tags, d, min_n=None):
        min_n = min_n or COIN_CFG["MIN_SAMPLES"]
        best, best_s = None, -1
        by_k = {}
        for p in coin_patterns_of(tags):
            key = p + "|" + d
            n = self.pat.n(key)
            if n < min_n:
                continue
            k = p.count("+") + 1
            w, sp = by_k.get(k, (0.0, 0.0))
            by_k[k] = (w + n, sp + self.pat_rate(key, d) * n)
            s = self.pat.sample(key)
            if s > best_s:
                best, best_s = p, s
        if not by_k:
            return None, None
        w, sp = by_k[max(by_k)]
        return sp / w, best

    def new_day(self, day):
        prev = self.day
        if prev:
            if not self.learn_only:
                self.tg("📮 일일 리포트 (%s)\n%s\n\n%s" % (prev, self.cmd_today(), self.cmd_stats()))
            gap = max(1, (datetime.strptime(day, "%Y-%m-%d") - datetime.strptime(prev, "%Y-%m-%d")).days)
            for st in (self.pat, self.strat, self.cell, self.calib):
                st.decay(COIN_CFG["DAILY_DECAY"] ** gap)
            self.pat.prune(min_n=1.2)
        self.day = day
        self.state["_day"] = day
        self.sent_today = 0
        if not self.learn_only:
            self.save()

    def process_pending(self, bars_by, now_key):
        keep = []
        C = COIN_CFG["COST"]
        for rec in self.pending:
            bars = bars_by.get(rec["code"])
            expired = now_key > add_min(rec["end"], 360)
            if not bars:
                if not expired:
                    keep.append(rec)
                else:
                    self.drop(rec)
                continue
            chk = rec.get("chk", rec["t0"])
            if bars[0]["t"] > add_min(chk, COIN_BAR):
                self.drop(rec)
                continue
            new = []
            for b in reversed(bars):
                if b["t"] <= chk:
                    break
                new.append(b)
            new.reverse()
            last_key = add_min(rec["end"], -COIN_BAR)
            E, S, T = rec["E"], rec["S"], rec["T"]
            for b in new:
                if b["t"] > last_key:
                    break
                for d in rec["dirs"]:
                    if rec["res"].get(d) is not None:
                        continue
                    if d == "L":
                        if b["l"] <= E * (1 - S / 100):
                            rec["res"][d] = [False, -(S + C), "손절", b["t"]]
                        elif b["h"] >= E * (1 + T / 100):
                            rec["res"][d] = [True, T - C, "목표", b["t"]]
                    else:
                        if b["h"] >= E * (1 + S / 100):
                            rec["res"][d] = [False, -(S + C), "손절", b["t"]]
                        elif b["l"] <= E * (1 - T / 100):
                            rec["res"][d] = [True, T - C, "목표", b["t"]]
                rec["chk"] = b["t"]
                if b["t"] == last_key:
                    for d in rec["dirs"]:
                        if rec["res"].get(d) is None:
                            r = (b["c"] / E - 1) * 100 * (1 if d == "L" else -1) - C
                            rec["res"][d] = [r > 0, r, "시간청산", b["t"]]
            if rec["kind"] == "sent" and rec["res"].get(rec["dir"]) is not None and not rec.get("closed"):
                self.close_sent(rec, bars)
            if all(rec["res"].get(d) is not None for d in rec["dirs"]):
                self.learn(rec)
            elif expired:
                self.drop(rec)
            else:
                keep.append(rec)
        self.pending = keep

    def drop(self, rec):
        if rec["kind"] == "sent" and not rec.get("closed"):
            self.db.execute("UPDATE signals SET result=?, how=? WHERE id=?", ("무효", "데이터 누락", rec["id"]))
            self.db.commit()

    def learn(self, rec):
        res = rec["res"]
        if rec["kind"] == "obs":
            for d in ("L", "S"):
                w, r = res[d][0], res[d][1]
                self.pat.add("_전체|" + d, w, r)
                for p in coin_patterns_of(rec["tags"]):
                    self.pat.add(p + "|" + d, w, r)
        elif rec["kind"] == "shadow":
            sid, d0, b = rec["sid"], rec["d0"], rec["bucket"]
            a, o = res[d0], res[opp(d0)]
            self.strat.add(sid + "|정", a[0], a[1])
            self.strat.add(sid + "|역", o[0], o[1])
            self.cell.add("%s|정|%s" % (sid, b), a[0], a[1])
            self.cell.add("%s|역|%s" % (sid, b), o[0], o[1])
            e = res[rec["deff"]]
            self.calib.add("%s|b%02d" % (sid, min(19, int(rec["praw"] * 20))), e[0], e[1])

    def close_sent(self, rec, bars):
        rec["closed"] = True
        w, r, how, hit = rec["res"][rec["dir"]]
        cause = "" if w else self.loss_cause(rec, bars)
        self.db.execute("UPDATE signals SET result=?, ret=?, how=?, cause=? WHERE id=?",
                        ("적중" if w else "실패", round(r, 2), how, cause, rec["id"]))
        self.db.commit()
        mins = (_pk(hit) - _pk(rec["t0"])).total_seconds() / 60
        txt = "%s 결과: %s %s신호 → %s %+.2f%% (%s, %s 만에)" % (
            "✅" if w else "❌", rec["name"], DN[rec["dir"]], "적중" if w else "실패", r, how, coin_dur(mins))
        if cause:
            txt += "\n원인 추정: " + cause
        self.tg(txt)

    def loss_cause(self, rec, bars):
        causes = []
        sign = 1 if rec["dir"] == "L" else -1
        end = rec["end"]
        mb = [b for b in self.mbars if rec["t0"] < b["t"] < end]
        if mb and rec.get("m0"):
            mmove = (mb[-1]["c"] / rec["m0"] - 1) * 100
            if mmove * sign < -1.5:
                causes.append("비트코인이 반대로 움직임(%+.1f%%)" % mmove)
        after = [b for b in bars if rec["t0"] < b["t"] < end]
        if after:
            if rec.get("v0") and sum(b["v"] for b in after) / len(after) < rec["v0"] * 0.5:
                causes.append("거래량이 식으면서 힘이 빠짐")
            tgt = rec["E"] * (1 + sign * rec["T"] / 100)
            if any((b["h"] >= tgt) if sign > 0 else (b["l"] <= tgt) for b in after):
                causes.append("손절 후 목표가 도달(휩쏘) — 손절폭이 좁았을 가능성")
        if rec["res"][rec["dir"]][2] == "시간청산":
            causes.append("24시간 안에 방향이 안 나옴")
        return " · ".join(causes) or "추세 반전"

    def explain(self, tags, d):
        base = self.pat.mean("_전체|" + d)
        pro, con = [], []
        for t in tags:
            key = t + "|" + d
            if t not in COIN_TAG_DESC or self.pat.n(key) < COIN_CFG["MIN_SAMPLES"]:
                continue
            lift = (self.pat.mean(key) - base) * 100
            if lift >= 4:
                pro.append((lift, "%s (평소보다 적중 %+.0f%%p)" % (COIN_TAG_DESC[t], lift)))
            elif lift <= -4:
                con.append((lift, "%s (평소보다 적중 %+.0f%%p)" % (COIN_TAG_DESC[t], lift)))
        pro.sort(reverse=True)
        con.sort()
        return [x for _, x in pro[:3]], [x for _, x in con[:2]]

    def signal_message(self, c):
        f, d = c["f"], c["dir"]
        E = coin_round_price(f["c"])
        if d == "L":
            stop, tgt = coin_round_price(E * (1 - c["S"] / 100), "down"), coin_round_price(E * (1 + c["T"] / 100), "up")
            head = "📈 [매수 신호]" if c["grade"] == "강" else "📈 [매수 신호 · 약]"
            cap = coin_round_price(E * (1 + COIN_CFG["ENTRY_SLIP_PCT"] / 100), "down")
            entry_rule = "%s 이하일 때만" % coin_fmt(cap)
        else:
            stop, tgt = coin_round_price(E * (1 + c["S"] / 100), "up"), coin_round_price(E * (1 - c["T"] / 100), "down")
            head = "📉 [하락 신호] (보유 시 매도 · 신규 매수 금지)"
            entry_rule = "보유 중이면 지금 정리"
        valid_until = (_pk(f["t"]) + timedelta(minutes=COIN_BAR + COIN_CFG["ENTRY_VALID_MIN"])).strftime("%H:%M")
        pro, con = self.explain(c["tags"], d)
        sg, tg = ("-", "+") if d == "L" else ("+", "-")
        strat_txt = "정방향" if c["mode"] == "정" else "역신호 — '%s' 조건이 계속 반대로 가서 뒤집음" % c["sid"]
        lines = [
            "%s %s" % (head, c["name"]),
            "진입 %s | 손절 %s(%s%.1f%%) | 목표 %s(%s%.1f%%)" % (coin_fmt(E), coin_fmt(stop), sg, c["S"], coin_fmt(tgt), tg, c["T"]),
            "⏱ 진입 조건: %s · %s까지만 · 최대 보유 %d시간" % (entry_rule, valid_until, COIN_CFG["HORIZON_MIN"] // 60),
            "예상 적중률 %.0f%% (손익분기 %.0f%%)%s" % (c["p"] * 100, c["be"] * 100,
                                                  "" if c["grade"] == "강" else " — 여유가 적은 약한 신호, 비중 작게"),
            "전략: %s · %s" % (c["strat"], strat_txt),
        ]
        if c["strat"] == "평균회귀" and c["mode"] == "정":
            lines.append("🔄 평균회귀: 평균에서 아래로 과하게 벗어나 되돌림 예상 (VWAP %+.1f%%, Z %+.1f)"
                         % (f["vdev"], f["z20"]))
        lines += ["✅ 유리: " + p for p in pro]
        lines += ["⚠️ 불리: " + x for x in con]
        if c.get("pattern"):
            key = c["pattern"] + "|" + d
            lines.append("🔎 근거 패턴: %s (표본 %d, 보정 적중 %.0f%%)" % (c["pattern"], self.pat.n(key), self.pat_rate(key, d) * 100))
        if d == "L":
            lines.append("💡 매수 후 업비트에 목표가 지정가 매도를 걸어 두세요.")
        lines.append("※ 정보 제공용 신호예요. 매매 판단과 책임은 본인에게 있어요.")
        return "\n".join(lines), E, stop, tgt

    def scan(self):
        now = self.data.now()
        day = now.strftime("%Y-%m-%d")
        with self.lock:
            if self.day != day:
                self.new_day(day)
            if not self.uni_time or (now - self.uni_time).total_seconds() >= COIN_CFG["UNIVERSE_REFRESH_MIN"] * 60:
                u = self.data.universe(COIN_CFG["UNIVERSE_SIZE"])
                if u:
                    self.universe, self.uni_time = u, now
            codes = set(self.universe) | {r["code"] for r in self.pending} | {COIN_PROXY}
            bars_by = {c: self.data.bars(c) for c in codes}
            self.mbars = bars_by.get(COIN_PROXY) or self.mbars
            now_key = _tk(now)
            self.process_pending(bars_by, now_key)
            stale = _tk(floor_bar(now) - timedelta(minutes=COIN_BAR * 3))
            for code in self.universe:
                bars = bars_by.get(code)
                if not bars or bars[-1]["t"] < stale:
                    continue
                self.scan_symbol(code, bars, now)
            self.update_states()
            if not self.learn_only and time.time() - self.last_save > 300:
                self.save()
            return "코인 스캔 완료 (%d종목)" % len(self.universe)

    @staticmethod
    def _mins_since(store, key, now):
        last = store.get(key)
        return 1e9 if last is None else (now - last).total_seconds() / 60

    def scan_symbol(self, code, bars, now):
        f = coin_compute_features(bars, self.mbars)
        if not f:
            return
        tags = coin_make_tags(f)
        S, T = self.levels(f)
        be = coin_breakeven(S, T)
        base = {"code": code, "t0": f["t"], "end": add_min(f["t"], COIN_CFG["HORIZON_MIN"]), "chk": f["t"],
                "E": f["c"], "S": S, "T": T, "res": {},
                "m0": self.mbars[-1]["c"] if self.mbars else None,
                "v0": sum(b["v"] for b in bars[-4:]) / 4}
        every = COIN_CFG["OBS_EVERY_MIN"]

        if self._mins_since(self.last_obs, code, now) >= every:
            self.last_obs[code] = now
            self.pending.append(dict(base, kind="obs", tags=tags, dirs=["L", "S"]))

        cands = list(coin_rule_candidates(f))
        for d in (("L", "S") if COIN_CFG["SEND_SHORT"] else ("L",)):
            _, bp = self.pattern_evidence(tags, d, COIN_CFG["PAT_STRAT_MIN_N"])
            if bp and self.pat_rate(bp + "|" + d, d) >= be + COIN_CFG["EDGE"]:
                cands.append(("패턴", d))

        best = None
        for s, d0 in cands:
            sid = "%s·%s" % (s, DN[d0])
            mode, active, n = self.strat_mode(sid)
            deff = opp(d0) if mode == "역" else d0
            mkey = sid + ("|역" if mode == "역" else "|정")
            p_pat, bp = self.pattern_evidence(tags, deff, COIN_CFG["PAT_STRAT_MIN_N"] if s == "패턴" else None)
            p_strat = self.strat.mean(mkey)
            if s == "패턴" and bp:
                p_raw = self.pat_rate(bp + "|" + deff, deff)
            elif p_pat is not None:
                p_raw = 0.5 * p_strat + 0.5 * p_pat
            else:
                p_raw = p_strat
            sk = code + "|" + sid
            if self._mins_since(self.last_shadow, sk, now) >= every:
                self.last_shadow[sk] = now
                self.pending.append(dict(base, kind="shadow", sid=sid, d0=d0, deff=deff,
                                         praw=p_raw, bucket=f["bucket"], dirs=["L", "S"]))
            p = self.calibrate(p_raw, sid)
            if not (active and n >= COIN_CFG["STRAT_MIN_N"]):
                continue
            if deff == "S" and not COIN_CFG["SEND_SHORT"]:
                continue
            if self.cell_blocked(sid, mode, f["bucket"], be) or p < be:
                continue
            grade = "강" if p >= be + COIN_CFG["EDGE"] else "약"
            if grade == "약" and not COIN_CFG["SEND_WEAK"]:
                continue
            if s == "평균회귀" and p_pat is not None and p_pat < be:
                continue
            score = self.strat.sample(mkey) + (p - be) + (0.1 if grade == "강" else 0)
            if not best or score > best["score"]:
                best = {"score": score, "strat": s, "sid": sid, "mode": mode, "dir": deff, "p": p, "be": be,
                        "pattern": bp, "S": S, "T": T, "f": f, "tags": tags, "code": code, "grade": grade,
                        "name": self.data.name(code)}

        if self.learn_only or not best or self.paused or self.sent_today >= COIN_CFG["MAX_SIGNALS_DAY"]:
            return
        if self._mins_since(self.last_sent, code, now) < COIN_CFG["SYMBOL_COOLDOWN_MIN"]:
            return
        self.send_signal(best, base, now)

    def send_signal(self, c, base, now):
        text, E, stop, tgt = self.signal_message(c)
        cur = self.db.execute(
            "INSERT INTO signals (day,t,code,name,dir,strat,mode,entry,stop,target,prob,pattern,grade) "
            "VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?)",
            (self.day, c["f"]["t"], c["code"], c["name"], c["dir"], c["sid"], c["mode"],
             E, stop, tgt, round(c["p"], 3), c.get("pattern") or "", c["grade"]))
        self.db.commit()
        self.pending.append(dict(base, kind="sent", id=cur.lastrowid, dir=c["dir"], dirs=[c["dir"]], name=c["name"]))
        self.last_sent[c["code"]] = now
        self.sent_today += 1
        self.tg(text)
        self.save()

    def warmup(self, force=False):
        days = COIN_CFG["WARMUP_DAYS"]
        if days <= 0 or (self.state.get("_warm") and not force):
            return
        live = self.data
        log.info("[COIN] 사전 학습: 과거 %d일 15분봉 내려받는 중…", days)
        pool = live.universe(COIN_CFG["WARMUP_POOL"])
        hist = {c: live.history(c, days) for c in pool + [COIN_PROXY]}
        if not hist.get(COIN_PROXY):
            log.warning("[COIN] 사전 학습 데이터를 못 받아서 건너뜀")
            return
        replay = CoinHistData(hist, pool, names=live.names)
        with self.lock:
            sent_keep = [r for r in self.pending if r["kind"] == "sent"]
            if force:
                for st in (self.pat, self.strat, self.cell, self.calib):
                    st.d.clear()
                for sid in SIDS:
                    self.state.pop(sid, None)
            self.pending = []
            self.last_obs.clear()
            self.last_shadow.clear()
            self.data, self.learn_only, self.quiet = replay, True, True
            try:
                while not replay.finished():
                    self.scan()
                    replay.sleep()
            finally:
                self.data, self.learn_only, self.quiet = live, False, False
                self.uni_time = None
                # 모의고사 중 미청산된 가상 obs/shadow 찌꺼기 제거 (실전 통계 오염 방지)
                self.pending = sent_keep
                self.last_obs.clear()
                self.last_shadow.clear()
                self.day = datetime.now(KST).strftime("%Y-%m-%d")
                self.state["_day"] = self.day
                self.sent_today = 0
            self.state["_warm"] = datetime.now(KST).strftime("%Y-%m-%d")
            self.save()
        self.tg("📚 과거 %d일 15분봉으로 사전 학습을 마쳤어요.\n\n%s" % (days, self.cmd_strategy()))

    def cmd_stats(self):
        rows = self.db.execute("SELECT result, ret, strat, dir, cause, day, grade FROM signals "
                               "WHERE result IN ('적중','실패')").fetchall()
        if not rows:
            return "아직 채점된 신호가 없어요."

        def summ(rs):
            n = len(rs)
            w = sum(1 for r in rs if r[0] == "적중")
            tot = sum(r[1] for r in rs)
            return "%d건 · 적중 %.0f%% · 평균 %+.2f%% · 누적 %+.1f%%" % (n, w / n * 100, tot / n, tot)

        out = ["📊 발송 신호 성적 (비용 %.2f%% 반영)" % COIN_CFG["COST"], "전체: " + summ(rows)]
        today = [r for r in rows if r[5] == self.day]
        if today:
            out.append("오늘: " + summ(today))
        for g in ("강", "약"):
            rs = [r for r in rows if (r[6] or "강") == g]
            if rs:
                out.append("· %s한 신호: %s" % (g, summ(rs)))
        for sid in SIDS:
            rs = [r for r in rows if r[2] == sid]
            if rs:
                out.append("· %s: %s" % (sid, summ(rs)))
        causes = {}
        for r in rows:
            for c in (r[4] or "").split(" · "):
                if c:
                    k = c.split("(")[0].strip()
                    causes[k] = causes.get(k, 0) + 1
        if causes:
            out.append("실패 원인 TOP: " + ", ".join("%s %d" % kv for kv in sorted(causes.items(), key=lambda x: -x[1])[:3]))
        return "\n".join(out)

    def cmd_today(self):
        rows = self.db.execute("SELECT t, name, dir, strat, result, ret FROM signals WHERE day=? ORDER BY id",
                               (self.day,)).fetchall()
        if not rows:
            return "오늘 발송된 신호가 없어요."
        out = ["🗓 오늘 신호 %d건" % len(rows)]
        for t, name, d, s, res, r in rows:
            st = ("%s %+.2f%%" % (res, r)) if res in ("적중", "실패") else (res or "진행 중")
            out.append("%s:%s %s %s(%s) %s" % (t[8:10], t[10:12], name, DN[d], s, st))
        return "\n".join(out)

    def cmd_strategy(self):
        out = ["🧠 전략 상태 (그림자 신호 · 평균 수익은 비용 반영)"]
        for sid in SIDS:
            n = self.strat.n(sid + "|정")
            if n < 1:
                continue
            out.append("· %s [%s] 표본 %d | 정 %.0f%% (%+.2f%%) | 역 %.0f%% (%+.2f%%)" % (
                sid, self.state.get(sid, "정상"), n, self.strat.mean(sid + "|정") * 100, self.strat.avg_ret(sid + "|정"),
                self.strat.mean(sid + "|역") * 100, self.strat.avg_ret(sid + "|역")))
        out.append("※ 매수로 이어지는 칸: '·매수 [정상]' 또는 '·하락 [역신호]'")
        return "\n".join(out)

    def cmd_flip(self):
        out = ["🔁 역신호 현황 (평균 수익 기준)"]
        for sid in SIDS:
            if sid.startswith("패턴"):
                continue
            mode, _, n = self.strat_mode(sid)
            gap = self.strat.avg_ret(sid + "|역") - self.strat.avg_ret(sid + "|정")
            out.append("· %s: %s (역-정 %+.2f%%p, 표본 %d)" % (sid, "역신호" if mode == "역" else "정방향", gap, n))
        return "\n".join(out)

    def cmd_patterns(self):
        mn = COIN_CFG["MIN_SAMPLES"]
        items = sorted(((self.pat_rate(k, k.rsplit("|", 1)[1]), r[3], k, self.pat.avg_ret(k))
                        for k, r in self.pat.d.items() if r[3] >= mn and not k.startswith("_") and k.endswith("|L")),
                       reverse=True)
        if not items:
            return "아직 표본 %d개를 넘은 패턴이 없어요." % mn
        out = ["🔎 매수 상위 패턴 (보정 적중률)"]
        for m, n, key, ar in items[:8]:
            out.append("· %s | 적중 %.0f%% · 평균 %+.2f%% · 표본 %d" % (key.rsplit("|", 1)[0], m * 100, ar, n))
        return "\n".join(out)

    def cmd_blocked(self):
        be = coin_breakeven(COIN_CFG["STOP_MIN_PCT"], COIN_CFG["STOP_MIN_PCT"] * COIN_CFG["RR"])
        out = []
        for key, r in self.cell.d.items():
            sid, mo, b = key.split("|")
            if self.cell_blocked(sid, mo, b, be):
                out.append("· %s / %s / %s — 적중 %.0f%% (표본 %d)" % (sid, "정방향" if mo == "정" else "역방향", b,
                                                                  self.cell.mean(key) * 100, r[3]))
        head = "🚫 차단된 칸 (손익분기 %.0f%% 기준)" % (be * 100)
        return (head + "\n" + "\n".join(out)) if out else "차단된 칸이 없어요."

    def run_loop(self):
        try:
            self.warmup()
        except Exception as e:
            log.exception("[COIN] 사전 학습 오류(건너뜀): %s", e)
            self.learn_only, self.quiet = False, False
        while True:
            try:
                self.scan()
            except Exception as e:
                log.exception("[COIN] 스캔 오류: %s", e)
            now = datetime.now(KST)
            nxt = floor_bar(now) + timedelta(minutes=COIN_BAR, seconds=10)
            time.sleep(max(5, (nxt - now).total_seconds()))


# ═════════════════════════════════════════════════════════════
# PART 2. 주식 스윙 신호봇 엔진 (한국투자증권 국내·미국 일봉)
# ═════════════════════════════════════════════════════════════
STK_CFG = {
    "HOLD_DAYS": 7,
    "STOP_MIN_PCT": 3.0,
    "STOP_MAX_PCT": 5.0,
    "STOP_ATR_MULT": 1.0,
    "RR": 2.0,
    "ENTRY_SLIP_PCT": 2.0,
    "EDGE": 0.03,
    "SEND_WEAK": 1,
    "MIN_SAMPLES": 30,
    "PAT_STRAT_MIN_N": 60,
    "PAT_SHRINK": 30.0,
    "STRAT_MIN_N": 30,
    "STRAT_KILL_N": 60,
    "FLIP_MARGIN": 0.5,
    "BLOCK_MIN_N": 20,
    "BLOCK_MARGIN": 0.05,
    "MAX_TAGS_IN_PATTERN": 3,
    "MAX_SIGNALS_DAY": 10,
    "SYMBOL_COOLDOWN_DAYS": 7,
    "SEND_SHORT": 0,
    "DAILY_DECAY": 0.99,
    "HISTORY_DAYS": 730,
    "TUNE_VAL_DAYS": 120,
    "TUNE_MIN_TRAIN": 60,
    "TUNE_MIN_VAL": 25,
    "RETUNE_DAYS": 30,
    "KR_RANK_N": 30,
    "UNIVERSE_SIZE": 60,
}
for _k, _v in list(STK_CFG.items()):
    _env = os.getenv("STK_SET_" + _k)
    if _env is not None:
        STK_CFG[_k] = type(_v)(_env)

DEFAULT_KR = {
    "005930": "삼성전자", "000660": "SK하이닉스", "373220": "LG에너지솔루션", "207940": "삼성바이오로직스",
    "005380": "현대차", "000270": "기아", "068270": "셀트리온", "005490": "POSCO홀딩스", "035420": "NAVER",
    "035720": "카카오", "051910": "LG화학", "006400": "삼성SDI", "012330": "현대모비스", "105560": "KB금융",
    "055550": "신한지주", "086790": "하나금융지주", "316140": "우리금융지주", "028260": "삼성물산",
    "066570": "LG전자", "003550": "LG", "034020": "두산에너빌리티", "012450": "한화에어로스페이스",
    "329180": "HD현대중공업", "042660": "한화오션", "009540": "HD한국조선해양", "010140": "삼성중공업",
    "267260": "HD현대일렉트릭", "010120": "LS ELECTRIC", "064350": "현대로템", "086520": "에코프로",
    "247540": "에코프로비엠", "003670": "포스코퓨처엠", "196170": "알테오젠", "042700": "한미반도체",
    "011200": "HMM", "015760": "한국전력", "017670": "SK텔레콤", "096770": "SK이노베이션", "034730": "SK",
    "032830": "삼성생명", "000810": "삼성화재", "259960": "크래프톤", "352820": "하이브", "323410": "카카오뱅크",
    "018260": "삼성에스디에스",
}
DEFAULT_US = ("NAS:AAPL,NAS:MSFT,NAS:NVDA,NAS:TSLA,NAS:AMZN,NAS:META,NAS:GOOGL,NAS:AMD,NAS:AVGO,"
              "NAS:NFLX,NAS:PLTR,NAS:COIN,NAS:MSTR,NAS:SMCI,NAS:MU,NAS:INTC,NAS:ARM,NAS:SOFI,"
              "NAS:HOOD,NAS:MARA,NAS:RKLB,NYS:JPM,NYS:BA,NYS:UBER,NYS:IONQ")
EXCLUDE_KR = ("KODEX", "TIGER", "KBSTAR", "ARIRANG", "HANARO", "SOL ", "ACE ", "RISE ", "PLUS ",
              "ETN", "레버리지", "인버스", "선물", "스팩", "SPAC")


def kr_tick(p):
    for lim, t in ((2000, 1), (5000, 5), (20000, 10), (50000, 50), (200000, 100), (500000, 500)):
        if p < lim:
            return t
    return 1000


class Market:
    def __init__(self, key, label, flag, tz, proxy, cost, run_at, note):
        self.key, self.label, self.flag = key, label, flag
        self.tz = ZoneInfo(tz)
        self.proxy = proxy
        self.cost = float(os.getenv("COST_" + key, cost))
        self.run_at = dtime(*map(int, run_at.split(":")))
        self.note = note

    def step(self, p):
        if self.key == "KR":
            return kr_tick(p)
        return 0.01 if p >= 1 else 0.0001

    def round_price(self, p, mode="near"):
        st = self.step(p)
        f = {"down": math.floor, "up": math.ceil}.get(mode, round)
        return round(f(p / st) * st, 6)

    def fmt(self, p):
        if self.key == "KR":
            return format(int(round(p)), ",") + "원"
        return "$" + format(p, ",.2f" if p >= 1 else ",.4f")


STK_MARKETS = {
    "KR": Market("KR", "국내", "🇰🇷", "Asia/Seoul", "069500", 0.25, "15:45", "시장 지표=KODEX 200"),
    "US": Market("US", "미국", "🇺🇸", "America/New_York", "NAS:QQQ", 0.30, "16:35", "시장 지표=QQQ(나스닥100), 정규장"),
}


def day_diff(a, b):
    return (datetime.strptime(b, "%Y%m%d") - datetime.strptime(a, "%Y%m%d")).days


class KISClient:
    REAL = "https://openapi.koreainvestment.com:9443"
    MOCK = "https://openapivts.koreainvestment.com:29443"

    def __init__(self, key, secret, token_dir="."):
        self.key = key
        self.secret = secret
        self.token_dir = token_dir
        self.mock = os.getenv("KIS_MOCK", "0") == "1"
        self.base = self.MOCK if self.mock else self.REAL
        self.min_gap = 0.55 if self.mock else 0.07
        self._last = 0.0
        self.token = None
        self.token_exp = None
        self.lock = threading.Lock()

    def _auth(self):
        if self.token and self.token_exp and datetime.now() < self.token_exp:
            return
        fname = ".kis_token_mock.json" if self.mock else ".kis_token.json"
        path = os.path.join(self.token_dir, fname)
        try:
            with open(path) as f:
                j = json.load(f)
            exp = datetime.strptime(j["exp"], "%Y-%m-%d %H:%M:%S")
            if datetime.now() < exp - timedelta(minutes=10):
                self.token, self.token_exp = j["token"], exp - timedelta(minutes=10)
                return
        except Exception:
            pass
        r = requests.post(self.base + "/oauth2/tokenP", json={
            "grant_type": "client_credentials", "appkey": self.key, "appsecret": self.secret}, timeout=10)
        j = r.json()
        if "access_token" not in j:
            raise RuntimeError("토큰 발급 실패(1분에 1번만 발급 가능): %s" % j)
        exp = datetime.strptime(j["access_token_token_expired"], "%Y-%m-%d %H:%M:%S")
        self.token, self.token_exp = j["access_token"], exp - timedelta(minutes=10)
        try:
            with open(path, "w") as f:
                json.dump({"token": self.token, "exp": j["access_token_token_expired"]}, f)
        except OSError:
            pass

    def get(self, path, tr_id, params):
        with self.lock:
            for attempt in range(4):
                self._auth()
                wait = self.min_gap - (time.time() - self._last)
                if wait > 0:
                    time.sleep(wait)
                self._last = time.time()
                try:
                    r = requests.get(self.base + path, params=params, timeout=10, headers={
                        "content-type": "application/json; charset=utf-8",
                        "authorization": "Bearer " + self.token,
                        "appkey": self.key, "appsecret": self.secret,
                        "tr_id": tr_id, "custtype": "P"})
                    j = r.json()
                except Exception as e:
                    log.warning("KIS 오류 %s: %s", path, e)
                    time.sleep(1 + attempt)
                    continue
                if j.get("rt_cd") == "0":
                    return j
                if j.get("msg_cd") == "EGW00201":
                    time.sleep(1)
                    continue
                if j.get("msg_cd") in ("EGW00123", "EGW00121"):
                    self.token = None
                    continue
                log.warning("KIS 응답 실패 %s: %s %s", path, j.get("msg_cd"), j.get("msg1"))
                return None
        return None


def _f(x):
    return float(str(x).replace(",", "")) if x not in (None, "") else 0.0


class KRData:
    def __init__(self, kis):
        self.m = STK_MARKETS["KR"]
        self.kis = kis
        env = os.getenv("KR_WATCHLIST")
        self.watch = [s.strip() for s in env.split(",") if s.strip()] if env else list(DEFAULT_KR)
        self.names = dict(DEFAULT_KR)
        self.warned = False

    def now(self):
        return datetime.now(self.m.tz)

    def today(self):
        return self.now().strftime("%Y%m%d")

    def pool(self):
        return list(self.watch)

    def universe(self):
        out = list(self.watch)
        j = self.kis.get("/uapi/domestic-stock/v1/quotations/volume-rank", "FHPST01710000", {
            "FID_COND_MRKT_DIV_CODE": "J", "FID_COND_SCR_DIV_CODE": "20171",
            "FID_INPUT_ISCD": "0000", "FID_DIV_CLS_CODE": "1", "FID_BLNG_CLS_CODE": "3",
            "FID_TRGT_CLS_CODE": "111111111", "FID_TRGT_EXLS_CLS_CODE": "0000000000",
            "FID_INPUT_PRICE_1": "", "FID_INPUT_PRICE_2": "", "FID_VOL_CNT": "", "FID_INPUT_DATE_1": ""})
        n = 0
        for row in (j or {}).get("output", []):
            code, name = row.get("mksc_shrn_iscd", ""), row.get("hts_kor_isnm", "").strip()
            if not code or any(w in name for w in EXCLUDE_KR) or _f(row.get("stck_prpr")) < 1000:
                continue
            self.names[code] = name
            if code not in out:
                out.append(code)
            n += 1
            if n >= STK_CFG["KR_RANK_N"]:
                break
        return out

    def _page(self, code, start, end):
        j = self.kis.get("/uapi/domestic-stock/v1/quotations/inquire-daily-itemchartprice", "FHKST03010100", {
            "FID_COND_MRKT_DIV_CODE": "J", "FID_INPUT_ISCD": code, "FID_INPUT_DATE_1": start,
            "FID_INPUT_DATE_2": end, "FID_PERIOD_DIV_CODE": "D", "FID_ORG_ADJ_PRC": "0"})
        if j is None:
            return None
        out = []
        rows = j.get("output2") or []
        for r in rows:
            try:
                b = {"t": r["stck_bsop_date"], "o": _f(r["stck_oprc"]), "h": _f(r["stck_hgpr"]),
                     "l": _f(r["stck_lwpr"]), "c": _f(r["stck_clpr"]), "v": _f(r.get("acml_vol"))}
            except KeyError:
                continue
            if b["t"] and b["o"] > 0 and b["c"] > 0:
                out.append(b)
        if rows and not out and not self.warned:
            self.warned = True
            log.warning("국내 일봉 응답을 못 읽었어요(%s). 응답 예시: %s", code, rows[0])
        return out

    def daily(self, code):
        end = self.today()
        start = (self.now() - timedelta(days=160)).strftime("%Y%m%d")
        rows = self._page(code, start, end)
        return sorted(rows, key=lambda b: b["t"]) if rows else None

    def history(self, code, days):
        stop = (self.now() - timedelta(days=days)).strftime("%Y%m%d")
        end, seen = self.today(), {}
        for _ in range(12):
            start = max(stop, (datetime.strptime(end, "%Y%m%d") - timedelta(days=140)).strftime("%Y%m%d"))
            rows = self._page(code, start, end)
            if not rows:
                break
            for b in rows:
                seen[b["t"]] = b
            oldest = min(b["t"] for b in rows)
            if oldest <= stop:
                break
            end = (datetime.strptime(oldest, "%Y%m%d") - timedelta(days=1)).strftime("%Y%m%d")
        return [seen[k] for k in sorted(seen)]

    def name(self, code):
        return "%s(%s)" % (self.names.get(code, code), code)


class USData:
    def __init__(self, kis):
        self.m = STK_MARKETS["US"]
        self.kis = kis
        self.watch = [s.strip() for s in os.getenv("US_WATCHLIST", DEFAULT_US).split(",") if s.strip()]
        self.warned = False

    def now(self):
        return datetime.now(self.m.tz)

    def today(self):
        return self.now().strftime("%Y%m%d")

    def pool(self):
        return list(self.watch)

    def universe(self):
        return list(self.watch)

    def _page(self, code, bymd):
        exch, sym = code.split(":")
        # BYMD가 빈 값이면 서버/모의투자 환경에 따라 당일 봉이 누락될 수 있으므로 오늘 날짜를 명시적으로 전달
        query_bymd = bymd if bymd else self.today()
        j = self.kis.get("/uapi/overseas-price/v1/quotations/dailyprice", "HHDFS76240000", {
            "AUTH": "", "EXCD": exch, "SYMB": sym, "GUBN": "0", "BYMD": query_bymd, "MODP": "1"})
        if j is None:
            return None
        out = []
        rows = j.get("output2") or []
        for r in rows:
            try:
                b = {"t": r["xymd"], "o": _f(r["open"]), "h": _f(r["high"]), "l": _f(r["low"]),
                     "c": _f(r["clos"]), "v": _f(r.get("tvol"))}
            except KeyError:
                continue
            if b["t"] and b["o"] > 0 and b["c"] > 0:
                out.append(b)
        if rows and not out and not self.warned:
            self.warned = True
            log.warning("미국 일봉 응답을 못 읽었어요(%s). 응답 예시: %s", code, rows[0])
        return out

    def daily(self, code):
        rows = self._page(code, self.today())
        return sorted(rows, key=lambda b: b["t"]) if rows else None

    def history(self, code, days):
        stop = (self.now() - timedelta(days=days)).strftime("%Y%m%d")
        bymd, seen = self.today(), {}
        for _ in range(12):
            rows = self._page(code, bymd)
            if not rows:
                break
            for b in rows:
                seen[b["t"]] = b
            oldest = min(b["t"] for b in rows)
            if oldest <= stop:
                break
            bymd = (datetime.strptime(oldest, "%Y%m%d") - timedelta(days=1)).strftime("%Y%m%d")
        return [seen[k] for k in sorted(seen)]

    def name(self, code):
        return code.split(":")[1]


class HistDaily:
    def __init__(self, mkt, hist, pool, names=None, start=70, end=None):
        self.m = mkt
        self.hist = {c: b for c, b in hist.items() if b}
        self.keys = {c: [b["t"] for b in bars] for c, bars in self.hist.items()}
        self.pool_ = [c for c in pool if c in self.hist]
        self.names = names or {}
        self.dates = self.keys[mkt.proxy]
        self.i = min(start, len(self.dates) - 1)
        self.end = len(self.dates) if end is None else end

    def today(self):
        return self.dates[self.i]

    def now(self):
        d = datetime.strptime(self.today(), "%Y%m%d")
        return datetime.combine(d, self.m.run_at).replace(tzinfo=self.m.tz)

    def daily(self, code, n=150):
        ks = self.keys.get(code)
        if not ks:
            return None
        j = bisect.bisect_right(ks, self.today())
        return self.hist[code][max(0, j - n):j]

    def pool(self):
        return list(self.pool_)

    def universe(self):
        sc = []
        for c in self.pool_:
            v = self.daily(c, 20)
            if v and len(v) >= 20 and v[-1]["t"] == self.today():
                sc.append((sum(b["c"] * b["v"] for b in v), c))
        sc.sort(reverse=True)
        return [c for _, c in sc[:STK_CFG["UNIVERSE_SIZE"]]]

    def advance(self):
        self.i += 1

    def finished(self):
        return self.i >= self.end

    def name(self, code):
        if self.m.key == "US":
            return code.split(":")[-1]
        return "%s(%s)" % (self.names.get(code, code), code)


def stk_compute_features(bars, mbars):
    if len(bars) < 70:
        return None
    c = [b["c"] for b in bars]
    v = [b["v"] for b in bars]
    last = c[-1]
    diffs = [c[i] - c[i - 1] for i in range(len(c) - 14, len(c))]
    gain = sum(x for x in diffs if x > 0) / 14
    loss = -sum(x for x in diffs if x < 0) / 14
    rsi = 50.0 if (gain == 0 and loss == 0) else (100.0 if loss == 0 else 100 - 100 / (1 + gain / loss))
    w = c[-20:]
    ma20 = sum(w) / 20
    sd = math.sqrt(sum((x - ma20) ** 2 for x in w) / 20) or 1e-12
    base = sum(v[-21:-1]) / 20
    trs = []
    for i in range(len(bars) - 14, len(bars)):
        b, pc = bars[i], bars[i - 1]["c"]
        trs.append(max(b["h"] - b["l"], abs(b["h"] - pc), abs(b["l"] - pc)) / pc * 100)
    w60 = bars[-60:]
    hi, lo = max(b["h"] for b in w60), min(b["l"] for b in w60)
    streak = 0
    for i in range(len(c) - 1, 0, -1):
        d = c[i] - c[i - 1]
        if d > 0 and streak >= 0:
            streak += 1
        elif d < 0 and streak <= 0:
            streak -= 1
        else:
            break
    mret, mup = 0.0, True
    if mbars and len(mbars) >= 21:
        mc = [b["c"] for b in mbars]
        mret = (mc[-1] / mc[-6] - 1) * 100
        mup = mc[-1] >= sum(mc[-20:]) / 20
    return {"t": bars[-1]["t"], "c": last, "rsi": rsi, "z20": (last - ma20) / sd, "dev20": (last / ma20 - 1) * 100,
            "volr": v[-1] / base if base else 1.0, "ret5": (last / c[-6] - 1) * 100, "ret20": (last / c[-21] - 1) * 100,
            "atr": sum(trs) / 14, "pos60": (last - lo) / (hi - lo) if hi > lo else 0.5, "streak": streak,
            "gap": (bars[-1]["o"] / bars[-2]["c"] - 1) * 100, "mret": mret,
            "bucket": "상승장" if mup else "하락장", "turn": last > bars[-1]["o"]}


STK_TAG_DESC = {
    "RSI과매도": "RSI 25 아래 — 과하게 팔림", "RSI약세": "RSI 35 아래", "RSI과열": "RSI 75 위 — 과하게 오름",
    "RSI강세": "RSI 65 위", "20일선하단이탈": "20일 평균보다 8% 넘게 아래", "20일선상단이탈": "20일 평균보다 8% 넘게 위",
    "20일선근접": "20일 평균 근처", "Z급락": "20일 기준 크게 아래로 벗어남", "Z급등": "20일 기준 크게 위로 벗어남",
    "거래량폭발": "거래량이 20일 평균의 3배 이상", "거래량증가": "거래량이 20일 평균의 1.8배 이상",
    "거래량감소": "거래량이 평소의 절반 아래", "주간급등": "1주일 8% 넘게 상승", "주간급락": "1주일 8% 넘게 하락",
    "월간급등": "한 달 30% 넘게 상승", "월간강세": "한 달 12% 넘게 상승", "월간약세": "한 달 12% 넘게 하락",
    "60일고가권": "60일 최고가 부근", "60일저가권": "60일 최저가 부근", "시장상승": "지수가 1주일 2% 넘게 상승",
    "시장하락": "지수가 1주일 2% 넘게 하락", "시장보합": "지수 흐름은 잠잠", "연속양봉": "3일 넘게 연속 상승",
    "연속음봉": "3일 넘게 연속 하락", "갭상승": "3% 넘게 갭 상승 출발", "갭하락": "3% 넘게 갭 하락 출발",
    "양봉마감": "시가보다 높게 마감",
}


def stk_make_tags(f):
    t = []
    r = f["rsi"]
    if r < 25: t.append("RSI과매도")
    elif r < 35: t.append("RSI약세")
    elif r > 75: t.append("RSI과열")
    elif r > 65: t.append("RSI강세")
    if f["dev20"] < -8: t.append("20일선하단이탈")
    elif f["dev20"] > 8: t.append("20일선상단이탈")
    elif abs(f["dev20"]) < 1: t.append("20일선근접")
    if f["z20"] < -2.5: t.append("Z급락")
    elif f["z20"] > 2.5: t.append("Z급등")
    if f["volr"] >= 3: t.append("거래량폭발")
    elif f["volr"] >= 1.8: t.append("거래량증가")
    elif f["volr"] < 0.5: t.append("거래량감소")
    if f["ret5"] > 8: t.append("주간급등")
    elif f["ret5"] < -8: t.append("주간급락")
    if f["ret20"] > 30: t.append("월간급등")
    elif f["ret20"] > 12: t.append("월간강세")
    elif f["ret20"] < -12: t.append("월간약세")
    if f["pos60"] > 0.97: t.append("60일고가권")
    elif f["pos60"] < 0.03: t.append("60일저가권")
    if f["mret"] > 2: t.append("시장상승")
    elif f["mret"] < -2: t.append("시장하락")
    else: t.append("시장보합")
    if f["streak"] >= 3: t.append("연속양봉")
    elif f["streak"] <= -3: t.append("연속음봉")
    if f["gap"] > 3: t.append("갭상승")
    elif f["gap"] < -3: t.append("갭하락")
    if f["turn"]: t.append("양봉마감")
    t.append(f["bucket"])
    return sorted(t)


def stk_patterns_of(tags):
    out = []
    for k in range(1, STK_CFG["MAX_TAGS_IN_PATTERN"] + 1):
        for combo in itertools.combinations(tags, k):
            out.append("+".join(combo))
    return out


MR_DEFAULT = {"rsi": 30, "z": -2.0, "dev": -10.0, "mkt": -99.0, "volr": 0.0, "turn": 0}
MR_GRID = {"rsi": [30, 25, 20], "z": [-2.0, -2.5], "dev": [-10.0, -15.0, -20.0],
           "mkt": [-99.0, -3.0, 0.0], "volr": [0.0, 1.5], "turn": [0, 1]}


def mr_ok(f, p):
    return ((f["z20"] <= p["z"] or f["dev20"] <= p["dev"]) and f["rsi"] <= p["rsi"]
            and f["mret"] > p["mkt"] and f["volr"] >= p["volr"] and (not p["turn"] or f["turn"]))


def mr_desc(p):
    parts = ["RSI ≤ %g" % p["rsi"], "(Z ≤ %g 또는 20일선 대비 ≤ %g%%)" % (p["z"], p["dev"])]
    if p["mkt"] > -50:
        parts.append("지수 1주 > %+g%%" % p["mkt"])
    if p["volr"] > 0:
        parts.append("거래량 ≥ %g배" % p["volr"])
    if p["turn"]:
        parts.append("양봉 마감")
    return " · ".join(parts)


def stk_rule_candidates(f, mr):
    out = []
    if f["volr"] >= 2 and f["ret5"] >= 8 and f["dev20"] > 0 and f["mret"] > -2:
        out.append(("모멘텀", "L"))
    if f["volr"] >= 2 and f["ret5"] <= -8 and f["dev20"] < 0 and f["mret"] < 2:
        out.append(("모멘텀", "S"))
    if mr_ok(f, mr):
        out.append(("평균회귀", "L"))
    if (f["z20"] >= 2.2 or f["dev20"] >= 15) and f["rsi"] >= 75:
        out.append(("평균회귀", "S"))
    if f["pos60"] >= 0.98 and f["volr"] >= 1.8 and f["ret20"] >= 10:
        out.append(("돌파", "L"))
    if f["pos60"] <= 0.02 and f["volr"] >= 1.8 and f["ret20"] <= -10:
        out.append(("돌파", "S"))
    return out


def stk_levels(f):
    s = min(STK_CFG["STOP_MAX_PCT"], max(STK_CFG["STOP_MIN_PCT"], STK_CFG["STOP_ATR_MULT"] * f["atr"]))
    return s, s * STK_CFG["RR"]


def step_trade(d, E, S, T, b, first, cost):
    sp = E * (1 - S / 100) if d == "L" else E * (1 + S / 100)
    tp = E * (1 + T / 100) if d == "L" else E * (1 - T / 100)
    sign = 1 if d == "L" else -1
    if not first:
        if (b["o"] - sp) * sign <= 0:
            r = (b["o"] / E - 1) * 100 * sign - cost
            return r > 0, r, "갭 손절"
        if (b["o"] - tp) * sign >= 0:
            r = (b["o"] / E - 1) * 100 * sign - cost
            return r > 0, r, "갭 목표"
    if (b["l"] - sp) * sign <= 0 if d == "L" else (b["h"] - sp) * sign <= 0:
        return False, -(S + cost), "손절"
    if (b["h"] - tp) * sign >= 0 if d == "L" else (b["l"] - tp) * sign >= 0:
        return True, T - cost, "목표"
    return None


def simulate_trade(d, c0, S, T, after, hold, slip, cost):
    if not after:
        return None
    o = after[0]["o"]
    if (d == "L" and o > c0 * (1 + slip / 100)) or (d == "S" and o < c0 * (1 - slip / 100)):
        return None
    for i, b in enumerate(after[:hold]):
        r = step_trade(d, o, S, T, b, i == 0, cost)
        if r:
            return r[1]
        if i == hold - 1:
            return (b["c"] / o - 1) * 100 * (1 if d == "L" else -1) - cost
    return None


class StockBot:
    def __init__(self, mkt, data, db_path, send_fn):
        self.key = mkt.key
        self.label = mkt.label
        self.flag = mkt.flag
        self.m = mkt
        self.data = data
        self.live = data
        self.send_raw = send_fn
        self.learn_only = False
        self.quiet = False
        self.lock = threading.RLock()
        self.db = sqlite3.connect(db_path, check_same_thread=False)
        self.db.execute("CREATE TABLE IF NOT EXISTS kv (k TEXT PRIMARY KEY, v TEXT)")
        self.db.execute("""CREATE TABLE IF NOT EXISTS signals (
            id INTEGER PRIMARY KEY AUTOINCREMENT, day TEXT, code TEXT, name TEXT, dir TEXT, strat TEXT,
            mode TEXT, grade TEXT, close REAL, cap REAL, stop_pct REAL, target_pct REAL, prob REAL,
            pattern TEXT, entry REAL, result TEXT, ret REAL, how TEXT, days INTEGER, cause TEXT)""")
        self.db.commit()
        self.pat = BetaStats(self._load("pat"))
        self.strat = BetaStats(self._load("strat"))
        self.cell = BetaStats(self._load("cell"))
        self.calib = BetaStats(self._load("calib"))
        self.state = self._load("state") or {}
        rt = self._load("runtime") or {}
        self.pending = rt.get("pending", [])
        self.day = rt.get("day")
        self.last_sent = rt.get("last_sent", {})
        self.paused = rt.get("paused", False)
        self.mr = dict(MR_DEFAULT)
        self.mr.update(self.state.get("mr") or {})
        self.mbars = []
        self.busy = False

    def tg(self, text):
        if not self.quiet:
            self.send_raw("%s %s | " % (self.m.flag, self.m.label, text))

    def _load(self, k):
        row = self.db.execute("SELECT v FROM kv WHERE k=?", (k,)).fetchone()
        return json.loads(row[0]) if row else None

    def save(self):
        with self.lock:
            rt = {"pending": self.pending, "day": self.day, "last_sent": self.last_sent, "paused": self.paused}
            for k, obj in (("pat", self.pat.d), ("strat", self.strat.d), ("cell", self.cell.d),
                           ("calib", self.calib.d), ("state", self.state), ("runtime", rt)):
                self.db.execute("REPLACE INTO kv VALUES (?,?)", (k, json.dumps(obj, ensure_ascii=False)))
            self.db.commit()

    def be(self, s, t):
        return (s + self.m.cost) / (t + s)

    def calibrate(self, p, sid):
        b = "%s|b%02d" % (sid, min(19, int(p * 20)))
        if self.calib.n(b) < 5:
            return p
        r = self.calib.d[b]
        return (r[0] + p * 15.0) / (r[0] + r[1] + 15.0)

    def strat_mode(self, sid):
        n = self.strat.n(sid + "|정")
        rn, rf = self.strat.avg_ret(sid + "|정"), self.strat.avg_ret(sid + "|역")
        mode = "역" if (not sid.startswith("패턴") and n >= STK_CFG["STRAT_MIN_N"]
                       and rf > rn + STK_CFG["FLIP_MARGIN"] and rf > 0) else "정"
        best = rf if mode == "역" else rn
        return mode, not (n >= STK_CFG["STRAT_KILL_N"] and best < 0), n

    def update_states(self):
        for sid in SIDS:
            mode, active, n = self.strat_mode(sid)
            new = "폐기" if not active else ("역신호" if mode == "역" else "정상")
            old = self.state.get(sid)
            if old != new:
                self.state[sid] = new
                if old is not None and n >= STK_CFG["STRAT_MIN_N"] and not self.learn_only:
                    self.tg("⚙️ 전략 상태 변경: %s  %s → %s (정 평균 %+.2f%% · 역 %+.2f%% · 표본 %d)"
                            % (sid, old, new, self.strat.avg_ret(sid + "|정"), self.strat.avg_ret(sid + "|역"), n))

    def cell_blocked(self, sid, mode, bkt, be):
        key = "%s|%s|%s" % (sid, mode, bkt)
        return self.cell.n(key) >= STK_CFG["BLOCK_MIN_N"] and self.cell.mean(key) < be - STK_CFG["BLOCK_MARGIN"]

    def pat_rate(self, key, d):
        base = self.pat.mean("_전체|" + d)
        r = self.pat.d.get(key)
        if not r:
            return base
        k = STK_CFG["PAT_SHRINK"]
        return (r[0] + base * k) / (r[0] + r[1] + k)

    def pattern_evidence(self, tags, d, min_n=None):
        min_n = min_n or STK_CFG["MIN_SAMPLES"]
        best, best_s, by_k = None, -1, {}
        for p in stk_patterns_of(tags):
            key = p + "|" + d
            n = self.pat.n(key)
            if n < min_n:
                continue
            k = p.count("+") + 1
            w, sp = by_k.get(k, (0.0, 0.0))
            by_k[k] = (w + n, sp + self.pat_rate(key, d) * n)
            s = self.pat.sample(key)
            if s > best_s:
                best, best_s = p, s
        if not by_k:
            return None, None
        w, sp = by_k[max(by_k)]
        return sp / w, best

    def process_pending(self, bars_by, today):
        keep, C, H = [], self.m.cost, STK_CFG["HOLD_DAYS"]
        slip = STK_CFG["ENTRY_SLIP_PCT"]
        for rec in self.pending:
            bars = bars_by.get(rec["code"])
            if not bars:
                if day_diff(rec["t0"], today) > H * 2 + 14:
                    self.drop(rec)
                else:
                    keep.append(rec)
                continue
            if bars[0]["t"] > rec["chk"] and rec["chk"] != rec["t0"]:
                self.drop(rec)
                continue
            new = [b for b in bars if b["t"] > rec["chk"]]
            for b in new:
                first = rec.get("E") is None
                if first:
                    rec["E"] = b["o"]
                    for d in rec["dirs"]:
                        ok = b["o"] <= rec["c0"] * (1 + slip / 100) if d == "L" else b["o"] >= rec["c0"] * (1 - slip / 100)
                        if not ok:
                            rec["res"][d] = [None, 0.0, "미체결", b["t"], 0]
                rec["held"] = rec.get("held", 0) + 1
                for d in rec["dirs"]:
                    if rec["res"].get(d) is not None:
                        continue
                    r = step_trade(d, rec["E"], rec["S"], rec["T"], b, first, C)
                    if r:
                        rec["res"][d] = [r[0], r[1], r[2], b["t"], rec["held"]]
                    elif rec["held"] >= H:
                        rr = (b["c"] / rec["E"] - 1) * 100 * (1 if d == "L" else -1) - C
                        rec["res"][d] = [rr > 0, rr, "기간 만료", b["t"], rec["held"]]
                rec["chk"] = b["t"]
                if all(rec["res"].get(d) is not None for d in rec["dirs"]):
                    break
            if rec["kind"] == "sent" and rec["res"].get(rec["dir"]) is not None and not rec.get("closed"):
                self.close_sent(rec, bars)
            if all(rec["res"].get(d) is not None for d in rec["dirs"]):
                self.learn(rec)
            else:
                keep.append(rec)
        self.pending = keep

    def drop(self, rec):
        if rec["kind"] == "sent" and not rec.get("closed"):
            self.db.execute("UPDATE signals SET result='무효', how='데이터 누락' WHERE id=?", (rec["id"],))
            self.db.commit()

    def learn(self, rec):
        res = rec["res"]
        if rec["kind"] == "obs":
            for d in ("L", "S"):
                if res[d][0] is None:
                    continue
                self.pat.add("_전체|" + d, res[d][0], res[d][1])
                for p in stk_patterns_of(rec["tags"]):
                    self.pat.add(p + "|" + d, res[d][0], res[d][1])
        elif rec["kind"] == "shadow":
            sid, d0, b = rec["sid"], rec["d0"], rec["bucket"]
            a, o = res[d0], res[opp(d0)]
            if a[0] is not None:
                self.strat.add(sid + "|정", a[0], a[1])
                self.cell.add("%s|정|%s" % (sid, b), a[0], a[1])
            if o[0] is not None:
                self.strat.add(sid + "|역", o[0], o[1])
                self.cell.add("%s|역|%s" % (sid, b), o[0], o[1])
            e = res[rec["deff"]]
            if e[0] is not None:
                self.calib.add("%s|b%02d" % (sid, min(19, int(rec["praw"] * 20))), e[0], e[1])

    def close_sent(self, rec, bars):
        rec["closed"] = True
        w, r, how, t, held = rec["res"][rec["dir"]]
        if w is None:
            self.db.execute("UPDATE signals SET result='미체결', how=? WHERE id=?", (how, rec["id"]))
            self.db.commit()
            self.tg("⏭ 미체결: %s — 시가 %s가 매수 상한 %s보다 높게 시작해서 패스했어요."
                    % (rec["name"], self.m.fmt(rec["E"]), self.m.fmt(rec["c0"] * (1 + STK_CFG["ENTRY_SLIP_PCT"] / 100))))
            return
        cause = "" if w else self.loss_cause(rec, bars)
        self.db.execute("UPDATE signals SET entry=?, result=?, ret=?, how=?, days=?, cause=? WHERE id=?",
                        (rec["E"], "적중" if w else "실패", round(r, 2), how, held, cause, rec["id"]))
        self.db.commit()
        txt = "%s 결과: %s 매수 %s → %s %+.2f%% (%s, %d거래일)" % (
            "✅" if w else "❌", rec["name"], self.m.fmt(rec["E"]), "적중" if w else "실패", r, how, held)
        if cause:
            txt += "\n원인 추정: " + cause
        self.tg(txt)

    def loss_cause(self, rec, bars):
        causes = []
        sign = 1 if rec["dir"] == "L" else -1
        mb = [b for b in self.mbars if b["t"] > rec["t0"]]
        if mb and rec.get("m0"):
            mm = (mb[-1]["c"] / rec["m0"] - 1) * 100
            if mm * sign < -2:
                causes.append("지수가 같이 빠짐(%+.1f%%)" % mm)
        after = [b for b in bars if b["t"] > rec["t0"]]
        if any("갭" in (rec["res"][rec["dir"]][2] or "") for _ in [0]):
            causes.append("갭으로 손절가 아래 출발")
        if after and rec.get("E"):
            tgt = rec["E"] * (1 + sign * rec["T"] / 100)
            if any((b["h"] >= tgt) if sign > 0 else (b["l"] <= tgt) for b in after):
                causes.append("손절 후 목표가 도달(휩쏘)")
        if rec["res"][rec["dir"]][2] == "기간 만료":
            causes.append("%d거래일 안에 방향이 안 나옴" % STK_CFG["HOLD_DAYS"])
        return " · ".join(causes) or "추세 반전"

    def explain(self, tags, d):
        base = self.pat.mean("_전체|" + d)
        pro, con = [], []
        for t in tags:
            key = t + "|" + d
            if t not in STK_TAG_DESC or self.pat.n(key) < STK_CFG["MIN_SAMPLES"]:
                continue
            lift = (self.pat.mean(key) - base) * 100
            if lift >= 4:
                pro.append((lift, "%s (평소보다 적중 %+.0f%%p)" % (STK_TAG_DESC[t], lift)))
            elif lift <= -4:
                con.append((lift, "%s (평소보다 적중 %+.0f%%p)" % (STK_TAG_DESC[t], lift)))
        pro.sort(reverse=True)
        con.sort()
        return [x for _, x in pro[:3]], [x for _, x in con[:2]]

    def signal_message(self, c):
        f, M = c["f"], self.m
        cap = M.round_price(f["c"] * (1 + STK_CFG["ENTRY_SLIP_PCT"] / 100), "down")
        stop = M.round_price(f["c"] * (1 - c["S"] / 100), "down")
        tgt = M.round_price(f["c"] * (1 + c["T"] / 100), "up")
        when = "내일 장 시작" if M.key == "KR" else "오늘 밤 미국장 시작"
        pro, con = self.explain(c["tags"], "L")
        lines = [
            "📈 [매수 신호%s] %s" % ("" if c["grade"] == "강" else " · 약", c["name"]),
            "종가 %s → %s 지정가 %s 이하로 매수 (더 높게 시작하면 패스)" % (M.fmt(f["c"]), when, M.fmt(cap)),
            "손절 −%.1f%% (≈%s) | 목표 +%.1f%% (≈%s) | 최대 %d거래일" % (c["S"], M.fmt(stop), c["T"], M.fmt(tgt), STK_CFG["HOLD_DAYS"]),
            "  ※ 손절·목표가는 실제 매수가 기준으로 다시 계산하세요",
            "예상 적중률 %.0f%% (손익분기 %.0f%%)%s" % (c["p"] * 100, c["be"] * 100,
                                                "" if c["grade"] == "강" else " — 여유가 적은 약한 신호, 비중 작게"),
            "전략: %s · %s" % (c["strat"], "정방향" if c["mode"] == "정" else "역신호 — '%s' 조건이 계속 반대로 가서 뒤집음" % c["sid"]),
        ]
        if c["strat"] == "평균회귀" and c["mode"] == "정":
            lines.append("🔄 과매도 반등: 20일선 대비 %+.1f%%, RSI %.0f" % (f["dev20"], f["rsi"]))
        lines += ["✅ 유리: " + p for p in pro]
        lines += ["⚠️ 불리: " + x for x in con]
        if c.get("pattern"):
            key = c["pattern"] + "|L"
            lines.append("🔎 근거 패턴: %s (표본 %d, 보정 적중 %.0f%%)" % (c["pattern"], self.pat.n(key), self.pat_rate(key, "L") * 100))
        lines.append("💡 체결되면 목표가 지정가 매도 + 손절 감시(스탑) 주문을 걸어 두세요.")
        lines.append("ℹ️ " + M.note)
        lines.append("※ 정보 제공용 신호예요. 매매 판단과 책임은 본인에게 있어요.")
        return "\n".join(lines), cap

    def run_day(self, report=True):
        with self.lock:
            today = self.data.today()
            mb = self.data.daily(self.m.proxy)
            if not mb or mb[-1]["t"] != today:
                return "휴장이거나 오늘 일봉이 아직 없어요."
            if self.day != today:
                if self.day:
                    for st in (self.pat, self.strat, self.cell, self.calib):
                        st.decay(STK_CFG["DAILY_DECAY"])
                    self.pat.prune(min_n=1.2)
                self.day = today
            self.mbars = mb
            uni = self.data.universe()
            codes = set(uni) | {r["code"] for r in self.pending}
            bars_by = {c: self.data.daily(c) for c in codes}
            self.process_pending(bars_by, today)
            cands = []
            for code in uni:
                bars = bars_by.get(code)
                if bars and bars[-1]["t"] == today:
                    c = self.scan_symbol(code, bars, today)
                    if c:
                        cands.append(c)
            self.update_states()
            sent = 0
            if not self.learn_only and not self.paused:
                cands.sort(key=lambda x: -x["score"])
                for c in cands:
                    if sent >= STK_CFG["MAX_SIGNALS_DAY"]:
                        break
                    ls = self.last_sent.get(c["code"])
                    if ls and day_diff(ls, today) < STK_CFG["SYMBOL_COOLDOWN_DAYS"]:
                        continue
                    self.send_signal(c, today)
                    sent += 1
            if not self.learn_only:
                self.save()
            msg = "오늘 분석 끝: %d종목 · 신호 %d건" % (len(uni), sent)
            if not self.learn_only and report and sent == 0:
                buy_ok = [s for s in SIDS if self.state.get(s) in ("정상",) and s.endswith("매수")] + \
                         [s for s in SIDS if self.state.get(s) == "역신호" and s.endswith("하락")]
                self.tg("📭 %s\n매수로 이어지는 전략: %s" % (msg, ", ".join(buy_ok) or "없음 (지금 장에선 통과 전략 없음)"))
            return msg

    def scan_symbol(self, code, bars, today):
        f = stk_compute_features(bars, self.mbars)
        if not f:
            return None
        tags = stk_make_tags(f)
        S, T = stk_levels(f)
        be = self.be(S, T)
        base = {"code": code, "t0": today, "chk": today, "c0": f["c"], "S": S, "T": T, "res": {},
                "m0": self.mbars[-1]["c"] if self.mbars else None}
        self.pending.append(dict(base, kind="obs", tags=tags, dirs=["L", "S"]))
        cands = list(stk_rule_candidates(f, self.mr))
        for d in (("L", "S") if STK_CFG["SEND_SHORT"] else ("L",)):
            _, bp = self.pattern_evidence(tags, d, STK_CFG["PAT_STRAT_MIN_N"])
            if bp and self.pat_rate(bp + "|" + d, d) >= be + STK_CFG["EDGE"]:
                cands.append(("패턴", d))
        best = None
        for s, d0 in cands:
            sid = "%s·%s" % (s, DN[d0])
            mode, active, n = self.strat_mode(sid)
            deff = opp(d0) if mode == "역" else d0
            mkey = sid + ("|역" if mode == "역" else "|정")
            p_pat, bp = self.pattern_evidence(tags, deff, STK_CFG["PAT_STRAT_MIN_N"] if s == "패턴" else None)
            p_strat = self.strat.mean(mkey)
            if s == "패턴" and bp:
                p_raw = self.pat_rate(bp + "|" + deff, deff)
            elif p_pat is not None:
                p_raw = 0.5 * p_strat + 0.5 * p_pat
            else:
                p_raw = p_strat
            self.pending.append(dict(base, kind="shadow", sid=sid, d0=d0, deff=deff, praw=p_raw,
                                     bucket=f["bucket"], dirs=["L", "S"]))
            p = self.calibrate(p_raw, sid)
            if not (active and n >= STK_CFG["STRAT_MIN_N"]) or (deff == "S" and not STK_CFG["SEND_SHORT"]):
                continue
            if self.cell_blocked(sid, mode, f["bucket"], be) or p < be:
                continue
            grade = "강" if p >= be + STK_CFG["EDGE"] else "약"
            if grade == "약" and not STK_CFG["SEND_WEAK"]:
                continue
            if s == "평균회귀" and p_pat is not None and p_pat < be:
                continue
            score = self.strat.sample(mkey) + (p - be) + (0.1 if grade == "강" else 0)
            if not best or score > best["score"]:
                best = {"score": score, "strat": s, "sid": sid, "mode": mode, "dir": deff, "p": p, "be": be,
                        "pattern": bp, "S": S, "T": T, "f": f, "tags": tags, "code": code, "grade": grade,
                        "name": self.data.name(code), "base": base}
        return best

    def send_signal(self, c, today):
        text, cap = self.signal_message(c)
        cur = self.db.execute(
            "INSERT INTO signals (day,code,name,dir,strat,mode,grade,close,cap,stop_pct,target_pct,prob,pattern) "
            "VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?)",
            (today, c["code"], c["name"], c["dir"], c["sid"], c["mode"], c["grade"], c["f"]["c"], cap,
             round(c["S"], 2), round(c["T"], 2), round(c["p"], 3), c.get("pattern") or ""))
        self.db.commit()
        self.pending.append(dict(c["base"], kind="sent", id=cur.lastrowid, dir=c["dir"], dirs=[c["dir"]], name=c["name"]))
        self.last_sent[c["code"]] = today
        self.tg(text)

    def download(self):
        pool = self.live.pool()
        log.info("[%s] 과거 일봉 내려받는 중 (%d종목)…", self.m.key, len(pool))
        hist = {c: self.live.history(c, STK_CFG["HISTORY_DAYS"]) for c in pool + [self.m.proxy]}
        return hist, pool

    def reset_learning(self):
        with self.lock:
            for st in (self.pat, self.strat, self.cell, self.calib):
                st.d.clear()
            self.pending = [r for r in self.pending if r["kind"] == "sent"]
            for sid in SIDS:
                self.state.pop(sid, None)
            self.day = None

    def warmup(self, hist, pool, end=None):
        if not hist.get(self.m.proxy):
            return
        replay = HistDaily(self.m, hist, pool, names=getattr(self.live, "names", {}), end=end)
        with self.lock:
            q0 = self.quiet
            sent_keep = [r for r in self.pending if r["kind"] == "sent"]
            self.pending = []
            self.data, self.learn_only, self.quiet = replay, True, True
            try:
                while not replay.finished():
                    self.run_day(report=False)
                    replay.advance()
            finally:
                self.data, self.learn_only, self.quiet = self.live, False, q0
                # 모의고사 중 미청산된 가상 obs/shadow 찌꺼기 제거 (실전 통계 오염 방지)
                self.pending = sent_keep
                self.day = None
            self.save()
        span = len(replay.dates[70:replay.end])
        self.tg("📚 과거 %d거래일 일봉으로 사전 학습을 마쳤어요.\n\n%s" % (span, self.cmd_strategy()))

    def _tune_rows(self, hist, pool):
        H, slip, C = STK_CFG["HOLD_DAYS"], STK_CFG["ENTRY_SLIP_PCT"], self.m.cost
        px = hist[self.m.proxy]
        pk = [b["t"] for b in px]
        rows = []
        for code in pool:
            bars = hist.get(code) or []
            for i in range(70, len(bars) - H - 1):
                j = bisect.bisect_right(pk, bars[i]["t"])
                f = stk_compute_features(bars[max(0, i - 149):i + 1], px[max(0, j - 30):j])
                if not f or f["rsi"] > MR_GRID["rsi"][0] or (f["z20"] > MR_GRID["z"][0] and f["dev20"] > MR_GRID["dev"][0]):
                    continue
                S, T = stk_levels(f)
                r = simulate_trade("L", f["c"], S, T, bars[i + 1:i + 1 + H], H, slip, C)
                if r is not None:
                    rows.append((code, bars[i]["t"], f, r))
        return rows

    @staticmethod
    def _tune_eval(rows, p, split):
        tr, va = [], []
        for code, t, f, r in rows:
            if mr_ok(f, p):
                (tr if t < split else va).append(r)

        def st(x):
            return (len(x), sum(x) / len(x) if x else 0.0, sum(1 for v in x if v > 0) / len(x) if x else 0.0)
        return st(tr), st(va)

    def tune(self, hist, pool):
        px = hist.get(self.m.proxy) or []
        if len(px) < STK_CFG["TUNE_VAL_DAYS"] + 120:
            self.tg("조정할 과거 데이터가 부족해서 기본 과매도 조건을 써요.")
            return
        split = px[-(STK_CFG["TUNE_VAL_DAYS"] + STK_CFG["HOLD_DAYS"] + 1)]["t"]
        rows = self._tune_rows(hist, [c for c in pool if hist.get(c)])
        res = []
        for vals in itertools.product(*MR_GRID.values()):
            p = dict(zip(MR_GRID.keys(), vals))
            (nt, rt, wt), (nv, rv, wv) = self._tune_eval(rows, p, split)
            res.append((rt, nt, wt, nv, rv, wv, p))
        base = self._tune_eval(rows, MR_DEFAULT, split)
        ranked = sorted([x for x in res if x[1] >= STK_CFG["TUNE_MIN_TRAIN"]], key=lambda x: -x[0])
        chosen = next((x for x in ranked[:3] if x[3] >= STK_CFG["TUNE_MIN_VAL"] and x[4] > 0), None)
        lines = ["🔧 과매도 반등 조건 조정 (검증 = 최근 약 %d거래일, 처음 보는 기간)" % STK_CFG["TUNE_VAL_DAYS"],
                 "기본 조건: 학습 %d건 %+.2f%% | 검증 %d건 %+.2f%%" % (base[0][0], base[0][1], base[1][0], base[1][1]),
                 "학습 성적 상위:"]
        for rt, nt, wt, nv, rv, wv, p in ranked[:3]:
            lines.append("· %s\n   학습 %d건 적중 %.0f%% 평균 %+.2f%% | 검증 %d건 적중 %.0f%% 평균 %+.2f%%"
                         % (mr_desc(p), nt, wt * 100, rt, nv, wv * 100, rv))
        self.mr = dict(chosen[6]) if chosen else dict(MR_DEFAULT)
        lines.append(("✅ 채택: " + mr_desc(self.mr)) if chosen else
                     "⏸ 검증 기간에서도 플러스인 조건이 없어 기본 조건을 유지해요.")
        self.state["mr"] = dict(self.mr)
        self.state["_tuned"] = datetime.now(KST).strftime("%Y-%m-%d")
        self.save()
        self.tg("\n".join(lines))

    def retune(self):
        if self.busy:
            return
        self.busy = True
        try:
            hist, pool = self.download()
            if not hist.get(self.m.proxy):
                self.tg("과거 일봉을 못 받아서 조정을 건너뛰었어요. (API 키·권한 확인)")
                return
            self.tune(hist, pool)
            self.reset_learning()
            self.warmup(hist, pool)
        finally:
            self.busy = False

    def maybe_run(self):
        now = self.live.now()
        today = now.strftime("%Y%m%d")
        if self.busy:
            return
        last = self.state.get("_tuned")
        if not last or (STK_CFG["RETUNE_DAYS"] and day_diff(last.replace("-", ""), now.astimezone(KST).strftime("%Y%m%d")) >= STK_CFG["RETUNE_DAYS"]):
            self.retune()
            return
        if now.weekday() < 5 and now.time() >= self.m.run_at and self.state.get("_last_run") != today:
            msg = self.run_day()
            self.state["_last_run"] = today
            self.save()
            log.info("[%s] %s", self.m.key, msg)

    def cmd_stats(self):
        rows = self.db.execute("SELECT result, ret, strat, grade, cause, day FROM signals WHERE result IN ('적중','실패')").fetchall()
        miss = self.db.execute("SELECT COUNT(*) FROM signals WHERE result='미체결'").fetchone()[0]
        if not rows:
            return "아직 채점된 신호가 없어요." + (" (미체결 %d건)" % miss if miss else "")

        def summ(rs):
            n = len(rs)
            w = sum(1 for r in rs if r[0] == "적중")
            tot = sum(r[1] for r in rs)
            return "%d건 · 적중 %.0f%% · 평균 %+.2f%% · 누적 %+.1f%%" % (n, w / n * 100, tot / n, tot)

        out = ["📊 발송 신호 성적 (비용 %.2f%% 반영, 미체결 %d건 제외)" % (self.m.cost, miss), "전체: " + summ(rows)]
        for g in ("강", "약"):
            rs = [r for r in rows if r[3] == g]
            if rs:
                out.append("· %s한 신호: %s" % (g, summ(rs)))
        for sid in SIDS:
            rs = [r for r in rows if r[2] == sid]
            if rs:
                out.append("· %s: %s" % (sid, summ(rs)))
        causes = {}
        for r in rows:
            for c in (r[4] or "").split(" · "):
                if c:
                    k = c.split("(")[0].strip()
                    causes[k] = causes.get(k, 0) + 1
        if causes:
            out.append("실패 원인 TOP: " + ", ".join("%s %d" % kv for kv in sorted(causes.items(), key=lambda x: -x[1])[:3]))
        return "\n".join(out)

    def cmd_today(self):
        rows = self.db.execute("SELECT day, name, strat, grade, result, ret FROM signals ORDER BY id DESC LIMIT 15").fetchall()
        if not rows:
            return "아직 발송된 신호가 없어요."
        out = ["🗓 최근 신호"]
        for day, name, s, g, res, r in rows:
            st = ("%s %+.2f%%" % (res, r)) if res in ("적중", "실패") else (res or "진행 중")
            out.append("%s/%s %s %s%s %s" % (day[4:6], day[6:], name, s, "" if g == "강" else "(약)", st))
        return "\n".join(out)

    def cmd_strategy(self):
        out = ["🧠 전략 상태 (그림자 신호 · 평균 수익은 비용 반영)"]
        for sid in SIDS:
            n = self.strat.n(sid + "|정")
            if n < 1:
                continue
            out.append("· %s [%s] 표본 %d | 정 %.0f%% (%+.2f%%) | 역 %.0f%% (%+.2f%%)" % (
                sid, self.state.get(sid, "정상"), n, self.strat.mean(sid + "|정") * 100, self.strat.avg_ret(sid + "|정"),
                self.strat.mean(sid + "|역") * 100, self.strat.avg_ret(sid + "|역")))
        out.append("과매도 반등 조건: " + mr_desc(self.mr))
        out.append("※ 매수로 이어지는 칸: '·매수 [정상]' 또는 '·하락 [역신호]'")
        return "\n".join(out)

    def cmd_flip(self):
        out = ["🔁 역신호 현황 (평균 수익 기준)"]
        for sid in SIDS:
            if sid.startswith("패턴"):
                continue
            mode, _, n = self.strat_mode(sid)
            gap = self.strat.avg_ret(sid + "|역") - self.strat.avg_ret(sid + "|정")
            out.append("· %s: %s (역-정 %+.2f%%p, 표본 %d)" % (sid, "역신호" if mode == "역" else "정방향", gap, n))
        return "\n".join(out)

    def cmd_patterns(self):
        mn = STK_CFG["MIN_SAMPLES"]
        items = sorted(((self.pat_rate(k, "L"), r[3], k, self.pat.avg_ret(k)) for k, r in self.pat.d.items()
                        if r[3] >= mn and not k.startswith("_") and k.endswith("|L")), reverse=True)
        if not items:
            return "아직 표본 %d개를 넘은 패턴이 없어요." % mn
        out = ["🔎 매수 상위 패턴 (보정 적중률)"]
        for m, n, key, ar in items[:8]:
            out.append("· %s | 적중 %.0f%% · 평균 %+.2f%% · 표본 %d" % (key[:-2], m * 100, ar, n))
        return "\n".join(out)

    def cmd_blocked(self):
        be = self.be(STK_CFG["STOP_MIN_PCT"], STK_CFG["STOP_MIN_PCT"] * STK_CFG["RR"])
        out = []
        for key, r in self.cell.d.items():
            sid, mo, b = key.split("|")
            if self.cell_blocked(sid, mo, b, be):
                out.append("· %s / %s / %s — 적중 %.0f%% (표본 %d)" % (sid, "정방향" if mo == "정" else "역방향", b,
                                                                  self.cell.mean(key) * 100, r[3]))
        return ("🚫 차단된 칸 (손익분기 %.0f%% 기준)\n" % (be * 100) + "\n".join(out)) if out else "차단된 칸이 없어요."


# ═════════════════════════════════════════════════════════════
# PART 3. 통합 텔레그램 & 멀티 허브
# ═════════════════════════════════════════════════════════════
class Telegram:
    def __init__(self, hub):
        self.hub = hub
        self.token = os.getenv("TELEGRAM_TOKEN", "")
        self.chat = os.getenv("TELEGRAM_CHAT_ID", "")
        self.enabled = bool(self.token)
        self.offset = 0
        self.lock = threading.Lock()

    def send(self, text, chat=None):
        chat = chat or self.chat
        with self.lock:
            if not self.enabled or not chat:
                print("\n" + text + "\n" + "─" * 40)
                return
            for part in [text[i:i + 3900] for i in range(0, len(text), 3900)]:
                try:
                    requests.post("https://api.telegram.org/bot%s/sendMessage" % self.token,
                                  json={"chat_id": chat, "text": part, "disable_web_page_preview": True}, timeout=10)
                except Exception as e:
                    log.warning("텔레그램 발송 실패: %s", e)

    def poll_forever(self):
        if not self.enabled:
            return
        while True:
            try:
                r = requests.get("https://api.telegram.org/bot%s/getUpdates" % self.token,
                                 params={"offset": self.offset, "timeout": 30}, timeout=40).json()
                for u in r.get("result", []):
                    self.offset = u["update_id"] + 1
                    msg = u.get("message") or u.get("channel_post") or {}
                    chat_id = str(msg.get("chat", {}).get("id", ""))
                    text = (msg.get("text") or "").strip()
                    if not text:
                        continue
                    if not self.chat:
                        self.send("이 채팅방의 chat_id는 %s 예요.\nTELEGRAM_CHAT_ID=%s 로 설정하고 봇을 다시 켜 주세요."
                                  % (chat_id, chat_id), chat=chat_id)
                        continue
                    if chat_id != self.chat or not text.startswith("/"):
                        continue
                    parts = text.split()
                    self.send(self.hub.command(parts[0].split("@")[0].lower(), parts[1:]))
            except Exception as e:
                log.warning("텔레그램 수신 오류: %s", e)
                time.sleep(5)


ALIASES = {
    "coin": "COIN", "코인": "COIN", "업비트": "COIN",
    "kr": "KR", "국내": "KR", "한국": "KR",
    "us": "US", "미국": "US", "미장": "US",
}


class UnifiedHub:
    def __init__(self):
        self.tg = Telegram(self)
        self.bots = {}
        enabled = [k.strip().upper() for k in os.getenv("ENABLED_BOTS", "COIN,KR,US").split(",") if k.strip()]

        # DB_DIR 환경변수를 통해 코인/국내/미국 DB와 한투 토큰 파일을 한 폴더에 영구 보관
        db_dir = os.getenv("DB_DIR", ".").strip() or "."
        os.makedirs(db_dir, exist_ok=True)

        if "COIN" in enabled:
            coin_db = os.getenv("DB_PATH") or os.path.join(db_dir, "signalbot_COIN15.db")
            self.bots["COIN"] = CoinBot(UpbitData(), coin_db, self.tg.send)

        kis_key = os.getenv("KIS_APP_KEY", "").strip()
        kis_sec = os.getenv("KIS_APP_SECRET", "").strip()
        if ("KR" in enabled or "US" in enabled):
            if kis_key and kis_sec:
                kis = KISClient(kis_key, kis_sec, token_dir=db_dir)
                if "KR" in enabled:
                    self.bots["KR"] = StockBot(STK_MARKETS["KR"], KRData(kis), os.path.join(db_dir, "swing_KR.db"), self.tg.send)
                if "US" in enabled:
                    self.bots["US"] = StockBot(STK_MARKETS["US"], USData(kis), os.path.join(db_dir, "swing_US.db"), self.tg.send)
            else:
                log.warning("KIS_APP_KEY / KIS_APP_SECRET 미설정으로 국내·미국 주식 봇은 비활성화됩니다.")

        if not self.bots:
            sys.exit("활성화된 봇이 없습니다. ENABLED_BOTS 및 API 키를 확인하세요.")

    def command(self, cmd, args):
        targets = list(self.bots.values())
        if args:
            k = ALIASES.get(args[0].lower(), args[0].upper())
            if k in self.bots:
                targets = [self.bots[k]]
            else:
                return "알 수 없는 시장이에요. 사용 가능: %s" % ", ".join(b.label for b in self.bots.values())

        if cmd in ("/start", "/help"):
            labels = ", ".join("%s %s" % (b.flag, b.label) for b in self.bots.values())
            return ("통합 신호봇 %s (가동 중: %s)\n"
                    "/stats 적중 통계  /today 최근 신호\n"
                    "/strategy 전략 상태  /flip 역신호 현황\n"
                    "/patterns 매수 상위 패턴  /blocked 차단된 칸\n"
                    "/pause · /resume 발송 중지·재개\n"
                    "/run 지금 바로 스캔·분석 실행\n"
                    "/retune 사전 학습 재실행 (주식은 과매도 조건 재조정 포함)\n"
                    "※ 뒤에 시장 지정 가능: 예) /stats 코인, /strategy 국내, /run 미국" % (VERSION, labels))

        if cmd in ("/pause", "/resume"):
            for b in targets:
                with b.lock:
                    b.paused = (cmd == "/pause")
                    b.save()
            return "%s %s 발송 %s" % ("⏸" if cmd == "/pause" else "▶️",
                                     ", ".join(b.label for b in targets),
                                     "중지 (학습은 계속)" if cmd == "/pause" else "재개")

        if cmd == "/run":
            for b in targets:
                fn = b.scan if b.key == "COIN" else b.run_day
                threading.Thread(target=lambda f=fn, bb=b: self._bg(bb, f), daemon=True).start()
            return "▶️ 즉시 스캔·분석을 시작했어요: %s" % ", ".join(b.label for b in targets)

        if cmd == "/retune":
            for b in targets:
                fn = (lambda bb=b: bb.warmup(force=True)) if b.key == "COIN" else b.retune
                threading.Thread(target=lambda f=fn, bb=b: self._bg(bb, f), daemon=True).start()
            return "🔄 재조정·재학습을 시작했어요 (몇 분 소요): %s" % ", ".join(b.label for b in targets)

        fn = {"/stats": "cmd_stats", "/today": "cmd_today", "/strategy": "cmd_strategy", "/flip": "cmd_flip",
              "/patterns": "cmd_patterns", "/blocked": "cmd_blocked"}.get(cmd)
        if not fn:
            return "모르는 명령어예요. /help 를 확인하세요."
        out = []
        for b in targets:
            with b.lock:
                out.append("%s %s\n%s" % (b.flag, b.label, getattr(b, fn)()))
        return "\n\n".join(out)

    def _bg(self, bot, fn):
        try:
            r = fn()
            if isinstance(r, str):
                bot.tg(r)
        except Exception as e:
            log.exception("[%s] 작업 오류: %s", bot.key, e)
            bot.tg("오류가 났어요: %s" % e)

    def run(self):
        threading.Thread(target=self.tg.poll_forever, daemon=True).start()
        labels = ", ".join("%s %s" % (b.flag, b.label) for b in self.bots.values())
        self.tg.send("🤖 통합 신호봇 %s 시작 (%s) — /help" % (VERSION, labels))

        # 코인봇 전용 스레드 (15분봉 주기)
        if "COIN" in self.bots:
            threading.Thread(target=self.bots["COIN"].run_loop, daemon=True).start()

        # 주식봇 메인 루프 (1분 주기 장 마감 체크)
        stk_bots = [b for k, b in self.bots.items() if k in ("KR", "US")]
        while True:
            for b in stk_bots:
                try:
                    b.maybe_run()
                except Exception as e:
                    log.exception("[%s] 오류: %s", b.key, e)
            time.sleep(60)


class HealthHandler(BaseHTTPRequestHandler):
    def do_GET(self):
        self.send_response(200)
        self.end_headers()
        self.wfile.write(b"OK")

    def do_HEAD(self):
        self.send_response(200)
        self.end_headers()

    def log_message(self, format, *args):
        pass


def start_health_server():
    HTTPServer(("0.0.0.0", int(os.environ.get("PORT", 10000))), HealthHandler).serve_forever()


def main():
    logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(message)s")
    threading.Thread(target=start_health_server, daemon=True).start()
    UnifiedHub().run()


if __name__ == "__main__":
    main()
