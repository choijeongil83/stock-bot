#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
코인 신호봇 C2.0 — 업비트 원화 마켓 15분봉 스윙 매수 신호 → 텔레그램 발송

목표: 자주 못 봐도 되는 신호. 건당 목표 +5~10%, 최대 보유 24시간, 24시간 발송.

구조 (PICK BOT V9.28 방식)
  1) 관찰 후 발송   : 모든 후보를 먼저 '그림자 신호'로 기록·채점하고, 충분히 맞는 것만 발송
  2) 패턴 학습      : 상황 태그 1~3개 조합을 기억·채점 (평소 적중률 쪽으로 당겨서 우연 걸러냄)
  3) 역신호(flip)   : 전략×방향별로, 계속 틀리고 반대가 돈이 되면 자동으로 뒤집음
                      (예: '모멘텀·하락'이 계속 틀리면 그 상황을 매수 신호로 보냄)
  4) 평균회귀 층    : 과매도 이탈을 잡고, 패턴 통계와 종합검증해서 부합할 때만 발송
  5) 전략 선택      : 전략×방향 Thompson 탐색 → 평균 수익이 마이너스면 폐기, 회복하면 자동 복귀
  6) 확률 보정      : 전략별로 예측 확률과 실제 적중률을 구간별로 맞춤
  7) 약한 칸 차단   : (전략 × 정/역 × 시간대) 칸 중 손익분기 아래인 곳은 발송 금지
  8) 오답 원인 태그 : 손절된 신호에 원인을 사후 기록
  9) 사전 학습      : 처음 켤 때 과거 14일 15분봉으로 그림자 학습을 미리 돌려 바로 신호 가능

C2.2: 과매도 반등 조건 자동 조정(앞 14일로 고르고 뒤 7일로 검증, 통과할 때만 채택),
      하루 감쇠 0.9로 장세 전환에 빨리 적응, /retune 명령, 7일마다 자동 재조정
C2.1: 하루 최대 40건(보통 20건 이상), 같은 코인 2시간 간격, 손익분기는 넘지만 여유가 부족한 신호는 '약한 신호'로 표시해 발송

C2.0 변경점 (C1.0 대비)
  - 1분봉 60분 → 15분봉 24시간, 손절 2.5~5% · 목표 = 손절×2 (5~10%)
  - 전략을 방향별로 분리(모멘텀·매수 / 모멘텀·하락 …), 하락 신호는 보내지 않고 뒤집힌 매수만 발송
  - 폐기·역신호 판단을 '적중률 50%'가 아니라 '평균 수익(비용 반영)'으로
    → 손익비 2배에선 적중 40%도 흑자인데 예전 기준은 이걸 폐기했음
  - 진입 조건(가격 상한·유효 시간)을 메시지에 표시 — 늦게 봐도 살지 말지 바로 판단
  - 결과 채점을 봉 단위로 이어서 처리(재시작해도 유지)

실행
  실전       : python coin_signal_bot_15m.py
  시뮬레이션 : python coin_signal_bot_15m.py --simulate --sim-days 20
  조정 시험  : python coin_signal_bot_15m.py --simulate --tune   (가짜 시세로 조정 과정 확인)

환경 변수
  TELEGRAM_TOKEN, TELEGRAM_CHAT_ID
  COIN_UNIVERSE=50              감시 종목 수
  COIN_EXCLUDE_WARNING=1        유의 종목 제외
  DB_PATH                       기본 signalbot_COIN15.db (1분봉 DB와 섞이지 않게 새 파일)
  SET_<설정이름>=값             설정 덮어쓰기 (예: SET_RR=2.5, SET_WARMUP_DAYS=0 이면 사전 학습 생략)

※ 정보 제공용 신호입니다. 매매 판단과 손익 책임은 사용자 본인에게 있습니다.
"""

import os
import json
import math
import time
import random
import bisect
import sqlite3
import logging
import argparse
import threading
import itertools
from datetime import datetime, timedelta
from zoneinfo import ZoneInfo
from http.server import BaseHTTPRequestHandler, HTTPServer

import requests

VERSION = "C2.2"
KST = ZoneInfo("Asia/Seoul")
log = logging.getLogger("coinbot")

# ─────────────────────────────────────────────────────────────
# 설정
# ─────────────────────────────────────────────────────────────
BAR = 15                           # 봉 길이(분)
CFG = {
    "UNIVERSE_SIZE": int(os.getenv("COIN_UNIVERSE", 50)),
    "UNIVERSE_REFRESH_MIN": 60,    # 종목군 갱신 주기(분)
    "HORIZON_MIN": 1440,           # 최대 보유(분) — 지나면 그 시점 가격으로 채점
    "STOP_MIN_PCT": 2.5,           # 최소 손절폭(%)
    "STOP_MAX_PCT": 5.0,           # 최대 손절폭(%)
    "STOP_ATR_MULT": 2.5,          # 손절폭 = 15분봉 ATR × 배수
    "RR": 2.0,                     # 목표폭 = 손절폭 × RR  → 목표 5~10%
    "COST": 0.15,                  # 왕복 비용(%) — 수수료 0.1% + 슬리피지
    "EDGE": 0.03,                  # 손익분기 대비 최소 우위(적중률)
    "MIN_SAMPLES": 20,             # 패턴이 판단에 쓰이려면 필요한 표본
    "PAT_STRAT_MIN_N": 40,         # '패턴' 전략 후보가 되려면 필요한 패턴 표본
    "PAT_SHRINK": 20.0,            # 패턴 적중률을 평소 적중률 쪽으로 당기는 세기
    "STRAT_MIN_N": 20,             # 전략이 발송 자격을 얻는 그림자 표본
    "STRAT_KILL_N": 40,            # 폐기 판단 최소 표본
    "FLIP_MARGIN": 0.3,            # 역방향 평균 수익이 이만큼(%p) 더 좋고 플러스면 역신호
    "BLOCK_MIN_N": 15,             # 약한 칸 차단 최소 표본
    "BLOCK_MARGIN": 0.05,          # 손익분기 - 이 값보다 낮으면 차단
    "OBS_EVERY_MIN": 60,           # 종목별 관찰·그림자 기록 간격(분)
    "MAX_TAGS_IN_PATTERN": 3,
    "MAX_SIGNALS_DAY": 40,         # 하루 최대 발송 수
    "SYMBOL_COOLDOWN_MIN": 120,    # 같은 종목 재발송 간격(분)
    "SEND_WEAK": 1,                # 손익분기는 넘지만 여유(EDGE)가 부족한 신호도 '약한 신호'로 발송
    "SEND_SHORT": 0,               # 하락 신호 발송 (업비트 현물이라 기본 끔, 학습은 계속)
    "DAILY_DECAY": 0.9,            # 하루마다 과거 통계 가중치 감쇠 (0.9 → 약 열흘 기억, 장세 전환에 빨리 적응)
    "ENTRY_SLIP_PCT": 1.5,         # 진입가보다 이만큼 넘게 올랐으면 매수하지 말 것
    "ENTRY_VALID_MIN": 120,        # 신호 후 이 시간이 지나면 매수하지 말 것
    "WARMUP_DAYS": 14,             # 처음 켤 때 과거 며칠로 사전 학습 (0이면 생략)
    "WARMUP_POOL": 80,             # 사전 학습에 쓸 종목 수 (그중 매 시점 거래대금 상위로 감시)
    "TUNE_TRAIN_DAYS": 14,         # 과매도 반등 조정: 조건을 고르는 기간
    "TUNE_VAL_DAYS": 7,            # 과매도 반등 조정: 처음 보는 데이터로 검증하는 기간
    "TUNE_MIN_TRAIN": 40,          # 조정 후보가 되려면 필요한 학습 기간 표본
    "TUNE_MIN_VAL": 15,            # 채택하려면 필요한 검증 기간 표본
    "RETUNE_DAYS": 7,              # 이 날수마다 자동 재조정 (0이면 끔)
}
for _k, _v in list(CFG.items()):
    _env = os.getenv("SET_" + _k)
    if _env is not None:
        CFG[_k] = type(_v)(_env)

PROXY = "KRW-BTC"
EXCLUDE_COIN = ("KRW-USDT", "KRW-USDC", "KRW-USD1")
DN = {"L": "매수", "S": "하락"}


# ─────────────────────────────────────────────────────────────
# 유틸
# ─────────────────────────────────────────────────────────────
def _tk(t):
    return t.strftime("%Y%m%d%H%M")


def _pk(key):
    return datetime.strptime(key, "%Y%m%d%H%M").replace(tzinfo=KST)


def add_min(key, m):
    return _tk(_pk(key) + timedelta(minutes=m))


def floor_bar(dt):
    return dt.replace(minute=dt.minute - dt.minute % BAR, second=0, microsecond=0)


def price_step(p, digits=4):
    if p <= 0:
        return 1
    return 10 ** (math.floor(math.log10(p)) - digits + 1)


def round_price(p, mode="near"):
    step = price_step(p)
    if mode == "down":
        v = math.floor(p / step) * step
    elif mode == "up":
        v = math.ceil(p / step) * step
    else:
        v = round(p / step) * step
    return round(v, 8)


def fmt(p):
    if p >= 100:
        return format(int(round(p)), ",") + "원"
    return ("%.4f" % p).rstrip("0").rstrip(".") + "원"


def bucket(key):
    h = int(key[8:10])
    if 9 <= h < 17:
        return "아시아장"
    if 17 <= h < 22:
        return "유럽장"
    if h >= 22 or h < 6:
        return "미국장"
    return "새벽"


def breakeven(s, t):
    return (s + CFG["COST"]) / (t + s)


def opp(d):
    return "S" if d == "L" else "L"


def dur(mins):
    h, m = divmod(int(mins), 60)
    return ("%d시간 %d분" % (h, m)) if h else ("%d분" % m)


# ─────────────────────────────────────────────────────────────
# 베타 통계
# ─────────────────────────────────────────────────────────────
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


# ─────────────────────────────────────────────────────────────
# 데이터
#   봉: {"t": 봉 시작 'YYYYMMDDHHMM'(KST), "o","h","l","c","v"} — 완성된 15분봉만, 시간순, 빈 봉 채움
# ─────────────────────────────────────────────────────────────
def fill_gaps(out, keep=200):
    if not out:
        return out
    filled = [out[0]]
    for b in out[1:]:
        prev = filled[-1]
        t = add_min(prev["t"], BAR)
        n = 0
        while t < b["t"] and n < 500:
            pc = prev["c"]
            filled.append({"t": t, "o": pc, "h": pc, "l": pc, "c": pc, "v": 0.0})
            t = add_min(t, BAR)
            n += 1
        filled.append(b)
    return filled[-keep:] if keep else filled


def parse_candles(rows, now):
    """업비트 캔들 → 완성된 봉 리스트(시간순). 마지막 거래 이후 빈 봉도 채움"""
    last_full = _tk(floor_bar(now) - timedelta(minutes=BAR))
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
        rows = self._get("/candles/minutes/%d" % BAR, {"market": code, "count": 200})
        if not isinstance(rows, list) or not rows:
            return None
        return fill_gaps(parse_candles(rows, self.now()))

    def history(self, code, days):
        """사전 학습용 과거 15분봉 (여러 페이지)"""
        need = days * 1440 // BAR + 120
        rows, to = [], None
        while len(rows) < need:
            params = {"market": code, "count": 200}
            if to:
                params["to"] = to                     # UTC 기준, 이 시각 이전 캔들
            part = self._get("/candles/minutes/%d" % BAR, params)
            if not isinstance(part, list) or not part:
                break
            rows.extend(part)
            to = part[-1].get("candle_date_time_utc")
            if len(part) < 200 or not to:
                break
        return fill_gaps(parse_candles(rows, self.now()), keep=None)

    def name(self, code):
        return "%s(%s)" % (self.names.get(code, code), code.replace("KRW-", ""))


class HistData:
    """과거 봉을 시간순으로 재생 — 사전 학습과 시뮬레이션에 같이 씀"""

    def __init__(self, hist, pool, names=None, fail_rate=0.0, seed=1):
        self.hist = {c: b for c, b in hist.items() if b}
        self.keys = {c: [b["t"] for b in bars] for c, bars in self.hist.items()}
        self.pool = [c for c in pool if c in self.hist]
        self.names = names or {}
        self.fail_rate = fail_rate
        self.rng = random.Random(seed)
        pk = self.keys[PROXY]
        self.clock = _pk(pk[min(100, len(pk) - 1)]) + timedelta(minutes=BAR)
        self.end = _pk(pk[-1]) + timedelta(minutes=BAR)

    def now(self):
        return self.clock

    def _view(self, code, n=200):
        ks = self.keys.get(code)
        if not ks:
            return []
        i = bisect.bisect_right(ks, _tk(self.clock - timedelta(minutes=BAR)))
        return self.hist[code][max(0, i - n):i]

    def bars(self, code):
        if self.fail_rate and self.rng.random() < self.fail_rate:
            return None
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
        self.clock += timedelta(minutes=BAR)

    def finished(self):
        return self.clock > self.end

    def name(self, code):
        return "%s(%s)" % (self.names.get(code, code), code.replace("KRW-", ""))


def make_sim_hist(days, n_sym=40, seed=7):
    """가짜 15분봉 — 평균회귀 + 단기 모멘텀 + 거래량 폭발 + 시장 공통 요인"""
    rng = random.Random(seed)
    syms = ["KRW-SIM%02d" % i for i in range(n_sym)]
    allc = syms + [PROXY]
    st = {s: {"p": rng.choice([0.5, 150, 3000, 900000, 140000000]) * rng.uniform(0.8, 1.2),
              "num": 0.0, "den": 0.0, "pr": 0.0, "surge": 0} for s in allc}
    hist = {s: [] for s in allc}
    t = datetime(2026, 10, 1, 0, 0, tzinfo=KST)
    mk = 0.0
    for _ in range(days * 1440 // BAR + 120):
        mk = mk * 0.3 + rng.gauss(0, 0.004)
        k = _tk(t)
        for s in allc:
            x = st[s]
            if s != PROXY and rng.random() < 0.01:
                x["surge"] = rng.randint(2, 8)
            surge = x["surge"] > 0
            x["surge"] = max(0, x["surge"] - 1)
            p = x["p"]
            vw = x["num"] / x["den"] if x["den"] else p
            dev = (p - vw) / vw
            beta = 0.0 if s == PROXY else 1.0
            r = (-0.04 * dev + 0.10 * x["pr"] + beta * mk + (0.004 if surge and x["pr"] > 0 else 0)
                 + rng.gauss(0, 0.007 * (1.6 if surge else 1)))
            o, c = p, max(1e-6, p * (1 + r))
            h = max(o, c) * (1 + abs(rng.gauss(0, 0.003)))
            l = min(o, c) * (1 - abs(rng.gauss(0, 0.003)))
            v = max(1.0, rng.lognormvariate(10, 0.5) * (4 if surge else 1))
            x["num"] = x["num"] * 0.98 + (h + l + c) / 3 * v
            x["den"] = x["den"] * 0.98 + v
            x["pr"], x["p"] = r, c
            hist[s].append({"t": k, "o": o, "h": h, "l": l, "c": c, "v": v})
        t += timedelta(minutes=BAR)
    return hist, syms, {s: "가상" + s[7:] for s in syms}


# ─────────────────────────────────────────────────────────────
# 피처 & 상황 태그 (15분봉 기준)
# ─────────────────────────────────────────────────────────────
def compute_features(bars, mbars):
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
    if gain == 0 and loss == 0:
        rsi = 50.0
    else:
        rsi = 100.0 if loss == 0 else 100 - 100 / (1 + gain / loss)

    day = bars[-96:]                                  # 최근 24시간
    num = sum((b["h"] + b["l"] + b["c"]) / 3 * b["v"] for b in day)
    den = sum(b["v"] for b in day)
    vwap = num / den if den else last
    vdev = (last / vwap - 1) * 100

    w = c[-20:]
    m20 = sum(w) / 20
    sd = math.sqrt(sum((x - m20) ** 2 for x in w) / 20) or 1e-12
    z20 = (last - m20) / sd

    base = sum(v[-36:-4]) / 32                        # 직전 8시간 평균 vs 최근 1시간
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
            "streak": streak, "mret": mret, "bucket": bucket(bars[-1]["t"]),
            "turn": bars[-1]["c"] > bars[-1]["o"]}


TAG_DESC = {
    "RSI과매도": "RSI가 25 아래로 과하게 팔린 상태",
    "RSI약세": "RSI 35 아래, 매도세 우위",
    "RSI과열": "RSI가 75 위로 과하게 오른 상태",
    "RSI강세": "RSI 65 위, 매수세 우위",
    "VWAP하단이탈": "24시간 평균 거래가격보다 4% 넘게 아래",
    "VWAP상단이탈": "24시간 평균 거래가격보다 4% 넘게 위",
    "VWAP근접": "24시간 평균 거래가격 근처",
    "Z급락": "최근 5시간 평균에서 크게 아래로 벗어남",
    "Z급등": "최근 5시간 평균에서 크게 위로 벗어남",
    "거래량폭발": "최근 1시간 거래량이 평소의 3배 이상",
    "거래량증가": "최근 1시간 거래량이 평소의 1.8배 이상",
    "거래량감소": "거래량이 평소의 절반 아래로 식음",
    "4시간급등": "4시간 동안 4% 넘게 상승",
    "4시간급락": "4시간 동안 4% 넘게 하락",
    "하루강세": "24시간 동안 8% 넘게 상승",
    "하루급등": "24시간 동안 20% 넘게 급등 — 과열 주의",
    "하루약세": "24시간 동안 8% 넘게 하락",
    "고가권": "24시간 범위의 최고가 부근",
    "저가권": "24시간 범위의 최저가 부근",
    "시장상승": "비트코인이 4시간 동안 1% 넘게 상승",
    "시장하락": "비트코인이 4시간 동안 1% 넘게 하락",
    "시장보합": "비트코인 흐름은 잠잠",
    "연속양봉": "15분봉 4개 이상 연속 상승",
    "연속음봉": "15분봉 4개 이상 연속 하락",
}


def make_tags(f):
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


def patterns_of(tags):
    out = []
    for k in range(1, CFG["MAX_TAGS_IN_PATTERN"] + 1):
        for combo in itertools.combinations(tags, k):
            out.append("+".join(combo))
    return out


# 과매도 반등(평균회귀·매수) 조건 — 조정으로 바뀜
MR_DEFAULT = {"rsi": 32, "vdev": -5.0, "z": -2.2, "btc": -99.0, "volr": 0.0, "turn": 0}
MR = dict(MR_DEFAULT)


def mr_ok(f, p=None):
    p = p or MR
    return ((f["z20"] <= p["z"] or f["vdev"] <= p["vdev"]) and f["rsi"] <= p["rsi"]
            and f["mret"] > p["btc"] and f["volr"] >= p["volr"] and (not p["turn"] or f["turn"]))


def mr_desc(p):
    parts = ["RSI ≤ %g" % p["rsi"], "(Z ≤ %g 또는 평균가 대비 ≤ %g%%)" % (p["z"], p["vdev"])]
    if p["btc"] > -50:
        parts.append("비트코인 4시간 > %+g%%" % p["btc"])
    if p["volr"] > 0:
        parts.append("거래량 ≥ %g배" % p["volr"])
    if p["turn"]:
        parts.append("직전 봉 양봉")
    return " · ".join(parts)


def rule_candidates(f):
    out = []
    if f["volr"] >= 1.8 and f["ret4h"] >= 3 and f["vdev"] > 0 and f["mret"] > -1:
        out.append(("모멘텀", "L"))
    if f["volr"] >= 1.8 and f["ret4h"] <= -3 and f["vdev"] < 0 and f["mret"] < 1:
        out.append(("모멘텀", "S"))
    if mr_ok(f):
        out.append(("평균회귀", "L"))
    if (f["z20"] >= 2.2 or f["vdev"] >= 5) and f["rsi"] >= 70:
        out.append(("평균회귀", "S"))
    if f["pos24"] >= 0.95 and f["volr"] >= 1.5 and f["ret24h"] >= 5:
        out.append(("돌파", "L"))
    if f["pos24"] <= 0.05 and f["volr"] >= 1.5 and f["ret24h"] <= -5:
        out.append(("돌파", "S"))
    return out


# ─────────────────────────────────────────────────────────────
# 텔레그램
# ─────────────────────────────────────────────────────────────
class Telegram:
    def __init__(self, bot, enabled=True):
        self.bot = bot
        self.token = os.getenv("TELEGRAM_TOKEN", "")
        self.chat = os.getenv("TELEGRAM_CHAT_ID", "")
        self.enabled = enabled and bool(self.token)
        self.offset = 0
        self.lock = threading.Lock()
        self.quiet = False

    def send(self, text, chat=None):
        if self.quiet:
            return
        chat = chat or self.chat
        with self.lock:
            if not self.enabled or not chat:
                print("\n" + text + "\n" + "─" * 40)
                return
            for part in [text[i:i + 3900] for i in range(0, len(text), 3900)]:
                try:
                    requests.post("https://api.telegram.org/bot%s/sendMessage" % self.token,
                                  json={"chat_id": chat, "text": part, "disable_web_page_preview": True},
                                  timeout=10)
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
                    self.send(self.bot.command(text.split()[0].split("@")[0].lower()))
            except Exception as e:
                log.warning("텔레그램 수신 오류: %s", e)
                time.sleep(5)


# ─────────────────────────────────────────────────────────────
# 봇
# ─────────────────────────────────────────────────────────────
MR_GRID = {                        # 첫 값이 가장 느슨한 값
    "rsi": [32, 28, 25],
    "z": [-2.2, -2.6, -3.0],
    "vdev": [-5.0, -7.0, -10.0],
    "btc": [-99.0, -1.0, -0.3],
    "volr": [0.0, 2.0],
    "turn": [0, 1],
}

STRATS = ("모멘텀", "평균회귀", "돌파", "패턴")
SIDS = tuple("%s·%s" % (s, DN[d]) for s in STRATS for d in ("L", "S"))


class CoinBot:
    def __init__(self, data, db_path, simulate=False):
        self.data = data
        self.simulate = simulate
        self.learn_only = False
        self.tgm = Telegram(self, enabled=not simulate)
        self.lock = threading.RLock()
        self.db = sqlite3.connect(db_path, check_same_thread=False)
        self.db.execute("CREATE TABLE IF NOT EXISTS kv (k TEXT PRIMARY KEY, v TEXT)")
        self.db.execute("""CREATE TABLE IF NOT EXISTS signals (
            id INTEGER PRIMARY KEY AUTOINCREMENT, day TEXT, t TEXT, code TEXT, name TEXT,
            dir TEXT, strat TEXT, mode TEXT, entry REAL, stop REAL, target REAL, prob REAL,
            pattern TEXT, result TEXT, ret REAL, how TEXT, cause TEXT)""")
        try:
            self.db.execute("ALTER TABLE signals ADD COLUMN grade TEXT")
        except sqlite3.OperationalError:
            pass
        self.db.commit()
        self.pat = BetaStats(self._load("pat"))         # 패턴|방향
        self.strat = BetaStats(self._load("strat"))     # 전략·방향|정/역
        self.cell = BetaStats(self._load("cell"))       # 전략·방향|정/역|시간대
        self.calib = BetaStats(self._load("calib"))     # 전략·방향|확률 구간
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
        MR.clear()
        MR.update(MR_DEFAULT)
        MR.update(self.state.get("mr") or {})

    def tg(self, text):
        self.tgm.send("🪙 코인 | " + text)

    # 저장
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

    # 판단 기준
    @staticmethod
    def levels(f):
        s = min(CFG["STOP_MAX_PCT"], max(CFG["STOP_MIN_PCT"], CFG["STOP_ATR_MULT"] * f["atr"]))
        return s, s * CFG["RR"]

    def calibrate(self, p, sid):
        b = "%s|b%02d" % (sid, min(19, int(p * 20)))
        if self.calib.n(b) < 5:
            return p
        k = 15.0
        r = self.calib.d[b]
        return (r[0] + p * k) / (r[0] + r[1] + k)

    def strat_mode(self, sid):
        """평균 수익(비용 반영) 기준. 손익비 2배에선 적중률 40%도 흑자라 적중률 50%로 자르면 안 됨"""
        n = self.strat.n(sid + "|정")
        rn, rf = self.strat.avg_ret(sid + "|정"), self.strat.avg_ret(sid + "|역")
        mode = "역" if (not sid.startswith("패턴") and n >= CFG["STRAT_MIN_N"]
                       and rf > rn + CFG["FLIP_MARGIN"] and rf > 0) else "정"
        best = rf if mode == "역" else rn
        killed = n >= CFG["STRAT_KILL_N"] and best < 0
        return mode, (not killed), n

    def update_states(self):
        for sid in SIDS:
            mode, active, n = self.strat_mode(sid)
            new = "폐기" if not active else ("역신호" if mode == "역" else "정상")
            old = self.state.get(sid)
            if old != new:
                self.state[sid] = new
                if old is not None and n >= CFG["STRAT_MIN_N"]:
                    self.tg("⚙️ 전략 상태 변경: %s  %s → %s (정방향 평균 %+.2f%% · 역방향 %+.2f%% · 표본 %d)"
                            % (sid, old, new, self.strat.avg_ret(sid + "|정"), self.strat.avg_ret(sid + "|역"), n))

    def cell_blocked(self, sid, mode, bkt, be):
        key = "%s|%s|%s" % (sid, mode, bkt)
        return self.cell.n(key) >= CFG["BLOCK_MIN_N"] and self.cell.mean(key) < be - CFG["BLOCK_MARGIN"]

    def pat_rate(self, key, d):
        base = self.pat.mean("_전체|" + d)
        r = self.pat.d.get(key)
        if not r:
            return base
        k = CFG["PAT_SHRINK"]
        return (r[0] + base * k) / (r[0] + r[1] + k)

    def pattern_evidence(self, tags, d, min_n=None):
        min_n = min_n or CFG["MIN_SAMPLES"]
        best, best_s = None, -1
        by_k = {}
        for p in patterns_of(tags):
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

    # 하루 경계 (KST 자정)
    def new_day(self, day):
        prev = self.day
        if prev:
            if not self.learn_only:
                self.tg("📮 일일 리포트 (%s)\n%s\n\n%s" % (prev, self.cmd_today(), self.cmd_stats()))
            gap = max(1, (datetime.strptime(day, "%Y-%m-%d") - datetime.strptime(prev, "%Y-%m-%d")).days)
            for st in (self.pat, self.strat, self.cell, self.calib):
                st.decay(CFG["DAILY_DECAY"] ** gap)
        self.day = day
        self.state["_day"] = day
        self.sent_today = 0
        if not self.learn_only and not self.simulate:
            self.save()

    # 채점 — 봉 단위로 이어서
    def process_pending(self, bars_by, now_key):
        keep = []
        C = CFG["COST"]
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
            if bars[0]["t"] > add_min(chk, BAR):          # 봇이 오래 꺼져 있어 중간 봉이 없음
                self.drop(rec)
                continue
            new = []
            for b in reversed(bars):
                if b["t"] <= chk:
                    break
                new.append(b)
            new.reverse()
            last_key = add_min(rec["end"], -BAR)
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
                if b["t"] == last_key:                     # 보유 시간 끝 → 그 봉 종가로 청산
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
                for p in patterns_of(rec["tags"]):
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
            "✅" if w else "❌", rec["name"], DN[rec["dir"]], "적중" if w else "실패", r, how, dur(mins))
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

    # 메시지
    def explain(self, tags, d):
        base = self.pat.mean("_전체|" + d)
        pro, con = [], []
        for t in tags:
            key = t + "|" + d
            if t not in TAG_DESC or self.pat.n(key) < CFG["MIN_SAMPLES"]:
                continue
            lift = (self.pat.mean(key) - base) * 100
            if lift >= 4:
                pro.append((lift, "%s (평소보다 적중 %+.0f%%p)" % (TAG_DESC[t], lift)))
            elif lift <= -4:
                con.append((lift, "%s (평소보다 적중 %+.0f%%p)" % (TAG_DESC[t], lift)))
        pro.sort(reverse=True)
        con.sort()
        return [x for _, x in pro[:3]], [x for _, x in con[:2]]

    def signal_message(self, c):
        f, d = c["f"], c["dir"]
        E = round_price(f["c"])
        if d == "L":
            stop, tgt = round_price(E * (1 - c["S"] / 100), "down"), round_price(E * (1 + c["T"] / 100), "up")
            head = "📈 [매수 신호]" if c["grade"] == "강" else "📈 [매수 신호 · 약]"
            cap = round_price(E * (1 + CFG["ENTRY_SLIP_PCT"] / 100), "down")
            entry_rule = "%s 이하일 때만" % fmt(cap)
        else:
            stop, tgt = round_price(E * (1 + c["S"] / 100), "up"), round_price(E * (1 - c["T"] / 100), "down")
            head = "📉 [하락 신호] (보유 시 매도 · 신규 매수 금지)"
            entry_rule = "보유 중이면 지금 정리"
        valid_until = (_pk(f["t"]) + timedelta(minutes=BAR + CFG["ENTRY_VALID_MIN"])).strftime("%H:%M")
        pro, con = self.explain(c["tags"], d)
        sg, tg = ("-", "+") if d == "L" else ("+", "-")
        strat_txt = "정방향"
        if c["mode"] == "역":
            strat_txt = "역신호 — '%s' 조건이 계속 반대로 가서 뒤집음" % c["sid"]
        lines = [
            "%s %s" % (head, c["name"]),
            "진입 %s | 손절 %s(%s%.1f%%) | 목표 %s(%s%.1f%%)" % (fmt(E), fmt(stop), sg, c["S"], fmt(tgt), tg, c["T"]),
            "⏱ 진입 조건: %s · %s까지만 · 최대 보유 %d시간" % (entry_rule, valid_until, CFG["HORIZON_MIN"] // 60),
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

    # 스캔
    def scan(self):
        with self.lock:
            now = self.data.now()
            day = now.strftime("%Y-%m-%d")
            if self.day != day:
                self.new_day(day)
            if not self.uni_time or (now - self.uni_time).total_seconds() >= CFG["UNIVERSE_REFRESH_MIN"] * 60:
                u = self.data.universe(CFG["UNIVERSE_SIZE"])
                if u:
                    self.universe, self.uni_time = u, now
            codes = set(self.universe) | {r["code"] for r in self.pending} | {PROXY}
            bars_by = {c: self.data.bars(c) for c in codes}
            self.mbars = bars_by.get(PROXY) or self.mbars
            now_key = _tk(now)
            self.process_pending(bars_by, now_key)
            stale = _tk(floor_bar(now) - timedelta(minutes=BAR * 3))
            for code in self.universe:
                bars = bars_by.get(code)
                if not bars or bars[-1]["t"] < stale:
                    continue
                self.scan_symbol(code, bars, now)
            self.update_states()
            if not self.learn_only and not self.simulate and time.time() - self.last_save > 300:
                self.save()

    @staticmethod
    def _mins_since(store, key, now):
        last = store.get(key)
        return 1e9 if last is None else (now - last).total_seconds() / 60

    def scan_symbol(self, code, bars, now):
        f = compute_features(bars, self.mbars)
        if not f:
            return
        tags = make_tags(f)
        S, T = self.levels(f)
        be = breakeven(S, T)
        base = {"code": code, "t0": f["t"], "end": add_min(f["t"], CFG["HORIZON_MIN"]), "chk": f["t"],
                "E": f["c"], "S": S, "T": T, "res": {},
                "m0": self.mbars[-1]["c"] if self.mbars else None,
                "v0": sum(b["v"] for b in bars[-4:]) / 4}
        every = CFG["OBS_EVERY_MIN"]

        if self._mins_since(self.last_obs, code, now) >= every:
            self.last_obs[code] = now
            self.pending.append(dict(base, kind="obs", tags=tags, dirs=["L", "S"]))

        cands = list(rule_candidates(f))
        for d in (("L", "S") if CFG["SEND_SHORT"] else ("L",)):
            _, bp = self.pattern_evidence(tags, d, CFG["PAT_STRAT_MIN_N"])
            if bp and self.pat_rate(bp + "|" + d, d) >= be + CFG["EDGE"]:
                cands.append(("패턴", d))

        best = None
        for s, d0 in cands:
            sid = "%s·%s" % (s, DN[d0])
            mode, active, n = self.strat_mode(sid)
            deff = opp(d0) if mode == "역" else d0
            mkey = sid + ("|역" if mode == "역" else "|정")
            p_pat, bp = self.pattern_evidence(tags, deff, CFG["PAT_STRAT_MIN_N"] if s == "패턴" else None)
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
            if not (active and n >= CFG["STRAT_MIN_N"]):
                continue
            if deff == "S" and not CFG["SEND_SHORT"]:
                continue
            if self.cell_blocked(sid, mode, f["bucket"], be) or p < be:
                continue
            grade = "강" if p >= be + CFG["EDGE"] else "약"
            if grade == "약" and not CFG["SEND_WEAK"]:
                continue
            if s == "평균회귀" and p_pat is not None and p_pat < be:
                continue
            score = self.strat.sample(mkey) + (p - be) + (0.1 if grade == "강" else 0)
            if not best or score > best["score"]:
                best = {"score": score, "strat": s, "sid": sid, "mode": mode, "dir": deff, "p": p, "be": be,
                        "pattern": bp, "S": S, "T": T, "f": f, "tags": tags, "code": code, "grade": grade,
                        "name": self.data.name(code)}

        if self.learn_only or not best or self.paused or self.sent_today >= CFG["MAX_SIGNALS_DAY"]:
            return
        if self._mins_since(self.last_sent, code, now) < CFG["SYMBOL_COOLDOWN_MIN"]:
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
        if not self.simulate:
            self.save()

    # 사전 학습
    def download(self, live, days):
        pool = live.universe(CFG["WARMUP_POOL"])
        hist = {c: live.history(c, days) for c in pool + [PROXY]}
        return hist, pool

    def warmup(self, live, hist=None, pool=None):
        days = CFG["WARMUP_DAYS"]
        if days <= 0 or self.state.get("_warm"):
            return
        if hist is None:
            log.info("사전 학습: 과거 %d일 15분봉 내려받는 중…", days)
            hist, pool = self.download(live, days)
        if not hist.get(PROXY):
            log.warning("사전 학습 데이터를 못 받아서 건너뜀")
            return
        replay = HistData(hist, pool, names=getattr(live, "names", {}))
        span = (replay.end - replay.clock).days
        log.info("사전 학습: 재생 시작 (%s ~ %s)", replay.clock, replay.end)
        with self.lock:
            quiet0 = self.tgm.quiet
            self.data, self.learn_only, self.tgm.quiet = replay, True, True
            try:
                while not replay.finished():
                    self.scan()
                    replay.sleep()
            finally:
                self.data, self.learn_only, self.tgm.quiet = live, False, quiet0
                self.uni_time = None
            self.state["_warm"] = datetime.now(KST).strftime("%Y-%m-%d")
            self.save()
        self.tg("📚 과거 %d일 15분봉으로 사전 학습을 마쳤어요.\n\n%s" % (span, self.cmd_strategy()))

    def reset_learning(self):
        with self.lock:
            for st in (self.pat, self.strat, self.cell, self.calib):
                st.d.clear()
            self.pending = [r for r in self.pending if r["kind"] == "sent"]
            for sid in SIDS:
                self.state.pop(sid, None)
            self.state.pop("_warm", None)
            self.last_obs, self.last_shadow = {}, {}

    # 과매도 반등 조건 조정 — 앞 기간으로 고르고, 처음 보는 뒤 기간으로 검증
    @staticmethod
    def _tune_rows(hist, pool):
        H = CFG["HORIZON_MIN"] // BAR
        C = CFG["COST"]
        btc = hist[PROXY]
        bkeys = [b["t"] for b in btc]
        rows = []
        for code in pool:
            bars = hist.get(code) or []
            for i in range(100, len(bars) - H):
                cl = bars[i]["c"]
                # 가장 느슨한 후보보다도 안 맞으면 피처 계산 생략
                j = bisect.bisect_right(bkeys, bars[i]["t"])
                f = compute_features(bars[max(0, i - 199):i + 1], btc[max(0, j - 17):j])
                if not f or f["rsi"] > MR_GRID["rsi"][0] or (f["z20"] > MR_GRID["z"][0] and f["vdev"] > MR_GRID["vdev"][0]):
                    continue
                S, T = CoinBot.levels(f)
                r = None
                for b in bars[i + 1:i + 1 + H]:
                    if b["l"] <= cl * (1 - S / 100):
                        r = -(S + C)
                        break
                    if b["h"] >= cl * (1 + T / 100):
                        r = T - C
                        break
                if r is None:
                    r = (bars[i + H]["c"] / cl - 1) * 100 - C
                rows.append((code, bars[i]["t"], f, r))
        rows.sort(key=lambda x: (x[0], x[1]))
        return rows

    @staticmethod
    def _tune_eval(rows, p, split, val_end):
        gap = CFG["OBS_EVERY_MIN"]
        last = {}
        tr, va = [], []
        for code, t, f, r in rows:
            if t > val_end or not mr_ok(f, p):
                continue
            lt = last.get(code)
            if lt and (_pk(t) - _pk(lt)).total_seconds() / 60 < gap:
                continue
            last[code] = t
            (tr if t < split else va).append(r)

        def st(x):
            return (len(x), sum(x) / len(x) if x else 0.0, sum(1 for v in x if v > 0) / len(x) if x else 0.0)
        return st(tr), st(va)

    def tune(self, live, hist=None, pool=None):
        tdays, vdays = CFG["TUNE_TRAIN_DAYS"], CFG["TUNE_VAL_DAYS"]
        if hist is None:
            log.info("과매도 반등 조정: 과거 %d일 내려받는 중…", tdays + vdays + 1)
            hist, pool = self.download(live, tdays + vdays + 1)
        if not hist.get(PROXY):
            log.warning("조정 데이터를 못 받아서 건너뜀")
            return hist, pool
        pool = [c for c in pool if hist.get(c)]
        lastk = hist[PROXY][-1]["t"]
        val_end = add_min(lastk, -CFG["HORIZON_MIN"])                    # 결과가 다 나온 시점까지만
        split = add_min(val_end, -vdays * 1440)
        log.info("과매도 반등 조정: 후보 계산 중 (학습 ~%s, 검증 ~%s)", split, val_end)
        rows = self._tune_rows(hist, pool)
        res = []
        for vals in itertools.product(*MR_GRID.values()):
            p = dict(zip(MR_GRID.keys(), vals))
            (nt, rt, wt), (nv, rv, wv) = self._tune_eval(rows, p, split, val_end)
            res.append((rt, nt, wt, nv, rv, wv, p))
        cur = next(x for x in res if x[6] == {k: MR[k] for k in MR_GRID}) if all(MR[k] in MR_GRID[k] for k in MR_GRID) else None
        base = self._tune_eval(rows, MR_DEFAULT, split, val_end)
        ranked = sorted([x for x in res if x[1] >= CFG["TUNE_MIN_TRAIN"]], key=lambda x: -x[0])
        chosen = None
        for x in ranked[:3]:                                             # 학습 상위 3개 중 검증 통과한 첫 번째
            if x[3] >= CFG["TUNE_MIN_VAL"] and x[4] > 0:
                chosen = x
                break
        lines = ["🔧 과매도 반등(평균회귀·매수) 조건 조정",
                 "학습 %d일 → 검증 %d일 (검증은 처음 보는 기간)" % (tdays, vdays),
                 "기본 조건: 학습 %d건 %+.2f%% | 검증 %d건 %+.2f%%" % (base[0][0], base[0][1], base[1][0], base[1][1])]
        lines.append("학습 성적 상위:")
        for rt, nt, wt, nv, rv, wv, p in ranked[:3]:
            lines.append("· %s\n   학습 %d건 적중 %.0f%% 평균 %+.2f%% | 검증 %d건 적중 %.0f%% 평균 %+.2f%%"
                         % (mr_desc(p), nt, wt * 100, rt, nv, wv * 100, rv))
        if chosen:
            MR.clear()
            MR.update(chosen[6])
            self.state["mr"] = dict(chosen[6])
            lines.append("✅ 채택: %s" % mr_desc(chosen[6]))
        else:
            MR.clear()
            MR.update(MR_DEFAULT)
            self.state["mr"] = dict(MR_DEFAULT)
            lines.append("⏸ 검증 기간에서도 플러스인 조건이 없어서 기본 조건을 유지해요. (지금 장에선 과매도 반등도 어려움)")
        self.state["_tuned"] = datetime.now(KST).strftime("%Y-%m-%d")
        self.save()
        self.tg("\n".join(lines))
        return hist, pool

    def retune(self, live):
        """조정 → 학습 초기화 → 같은 데이터로 사전 학습"""
        hist, pool = self.tune(live)
        if hist and hist.get(PROXY):
            self.reset_learning()
            self.warmup(live, hist, pool)

    # 명령어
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

        out = ["📊 발송 신호 성적 (비용 %.2f%% 반영)" % CFG["COST"], "전체: " + summ(rows)]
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
        mn = CFG["MIN_SAMPLES"]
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
        be = breakeven(CFG["STOP_MIN_PCT"], CFG["STOP_MIN_PCT"] * CFG["RR"])
        out = []
        for key, r in self.cell.d.items():
            sid, mo, b = key.split("|")
            if self.cell_blocked(sid, mo, b, be):
                out.append("· %s / %s / %s — 적중 %.0f%% (표본 %d)" % (sid, "정방향" if mo == "정" else "역방향", b,
                                                                  self.cell.mean(key) * 100, r[3]))
        head = "🚫 차단된 칸 (손익분기 %.0f%% 기준)" % (be * 100)
        return (head + "\n" + "\n".join(out)) if out else "차단된 칸이 없어요."

    def command(self, cmd):
        if cmd in ("/start", "/help"):
            return ("코인 신호봇 %s (15분봉 · 목표 5~10%% · 최대 24시간)\n"
                    "/stats 적중 통계  /today 오늘 신호\n/strategy 전략 상태  /flip 역신호 현황\n"
                    "/patterns 매수 상위 패턴  /blocked 차단된 칸\n/pause · /resume 발송 중지·재개\n"
                    "/retune 과매도 반등 조건 다시 조정 + 재학습 (몇 분 걸림)\n\n과매도 반등 조건: %s" % (VERSION, mr_desc(MR)))
        if cmd == "/retune":
            if self.simulate or getattr(self, "_retuning", False):
                return "이미 조정 중이에요."
            threading.Thread(target=self._retune_bg, daemon=True).start()
            return "🔧 과매도 반등 조건 재조정을 시작해요. 몇 분 뒤 결과를 보내 드릴게요."
        if cmd in ("/pause", "/resume"):
            with self.lock:
                self.paused = cmd == "/pause"
                self.save()
            return "⏸ 발송을 멈췄어요. (학습은 계속돼요)" if self.paused else "▶️ 발송을 다시 시작해요."
        fn = {"/stats": self.cmd_stats, "/today": self.cmd_today, "/strategy": self.cmd_strategy,
              "/flip": self.cmd_flip, "/patterns": self.cmd_patterns, "/blocked": self.cmd_blocked}.get(cmd)
        if not fn:
            return "모르는 명령어예요. /help 를 확인하세요."
        with self.lock:
            return "🪙 코인\n" + fn()

    # 실행
    def run_live(self):
        threading.Thread(target=self.tgm.poll_forever, daemon=True).start()
        self.tgm.send("🤖 코인 신호봇 %s 시작 (15분봉 · 매수 신호) — /help" % VERSION)
        live = self.live = self.data
        try:
            if not self.state.get("_tuned"):
                self.retune(live)
            else:
                self.warmup(live)
        except Exception as e:
            log.exception("조정·사전 학습 오류(건너뜀): %s", e)
            self.data, self.learn_only, self.tgm.quiet = live, False, False
        while True:
            try:
                self.scan()
                self._auto_retune()
            except Exception as e:
                log.exception("스캔 오류: %s", e)
            now = datetime.now(KST)
            nxt = floor_bar(now) + timedelta(minutes=BAR, seconds=10)   # 15분봉 마감 10초 뒤
            time.sleep(max(5, (nxt - now).total_seconds()))

    def _retune_bg(self):
        self._retuning = True
        try:
            self.retune(self.live)
        except Exception as e:
            log.exception("재조정 오류: %s", e)
            self.tg("재조정 중 오류가 났어요: %s" % e)
        finally:
            self._retuning = False

    def _auto_retune(self):
        n = CFG["RETUNE_DAYS"]
        last = self.state.get("_tuned")
        if n <= 0 or not last or getattr(self, "_retuning", False):
            return
        if (datetime.now(KST).date() - datetime.strptime(last, "%Y-%m-%d").date()).days >= n:
            threading.Thread(target=self._retune_bg, daemon=True).start()

    def run_sim(self):
        while not self.data.finished():
            self.scan()
            self.data.sleep()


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
    port = int(os.environ.get("PORT", 10000))
    HTTPServer(("0.0.0.0", port), HealthHandler).serve_forever()


def main():
    ap = argparse.ArgumentParser(description="코인 신호봇 " + VERSION)
    ap.add_argument("--simulate", action="store_true", help="가짜 시세로 로직 검증 (인터넷 불필요)")
    ap.add_argument("--sim-days", type=int, default=20)
    ap.add_argument("--quiet", action="store_true", help="시뮬레이션 중 개별 메시지 출력 생략")
    ap.add_argument("--tune", action="store_true", help="(--simulate와 함께) 가짜 시세로 조정→재학습 과정 시험")
    args = ap.parse_args()
    logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(message)s")

    if args.simulate:
        db = "signalbot_sim_COIN15.db"
        if os.path.exists(db):
            os.remove(db)
        hist, syms, names = make_sim_hist(args.sim_days)
        if args.tune:
            class _Live:
                pass
            live = _Live()
            live.names = names
            bot = CoinBot(None, db, simulate=True)
            bot.data = live
            bot.tune(live, hist, syms)
            bot.reset_learning()
            bot.warmup(live, hist, syms)
            print(bot.command("/help"))
            return
        bot = CoinBot(HistData(hist, syms, names=names, fail_rate=0.01), db, simulate=True)
        bot.tgm.quiet = args.quiet
        bot.run_sim()
        bot.tgm.quiet = False
        for cmd in ("/stats", "/strategy", "/flip", "/blocked"):
            print(bot.command(cmd))
            print("═" * 40)
    else:
        threading.Thread(target=start_health_server, daemon=True).start()
        bot = CoinBot(UpbitData(), os.getenv("DB_PATH", "signalbot_COIN15.db"))
        bot.run_live()


if __name__ == "__main__":
    main()
