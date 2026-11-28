#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
멀티마켓 신호봇 S1.1 — 국내 주식 · 미국 주식 · 코인 장중 단타 신호 → 텔레그램 발송

PICK BOT V9.28 구조를 시장 3곳에 옮긴 버전 (시장마다 따로 학습)
  1) 관찰 후 발송   : 모든 후보를 먼저 '그림자 신호'로 기록·채점하고, 충분히 맞는 것만 발송
  2) 패턴 학습      : 상황 태그(RSI·VWAP·거래량·시장 흐름·시간대 등) 1~3개 조합을 전부 기억·채점
  3) 역신호(flip)   : 전략이 계속 틀리고 반대 방향이 맞으면 자동으로 반대로 발송
  4) 평균회귀 층    : 과열·과매도 이탈을 잡고, 패턴 통계와 종합검증해서 부합할 때만 발송
  5) 전략 선택      : 모멘텀·평균회귀·돌파·패턴 4전략을 Thompson 탐색으로 경쟁 → 폐기·자동 복귀
  6) 확률 보정      : 전략별로 예측 확률과 실제 적중률을 구간별로 맞춤
  7) 약한 칸 차단   : (전략 × 정/역 × 시간대) 칸 중 손익분기 아래인 곳은 발송 금지
  8) 오답 원인 태그 : 손절된 신호에 원인(시장 동반 하락, 휩쏘, 거래량 소멸 등)을 사후 기록

시장 · 데이터
  KR   국내 주식 : 한국투자증권 KIS Open API — 거래대금 상위 보통주, 1분봉 (09:00~15:30)
  US   미국 주식 : 한국투자증권 KIS Open API 해외주식 1분봉 — 관심종목 목록, 정규장 (서머타임 자동)
  COIN 코인     : 업비트 공개 API(키 불필요) — 원화 마켓 거래대금 상위, 24시간

실행
  실전       : python stock_signal_bot.py                 (MARKETS 환경 변수로 시장 선택)
  시뮬레이션 : python stock_signal_bot.py --simulate --market ALL --sim-days 8

환경 변수
  MARKETS=KR,US,COIN            켤 시장 (기본 셋 다)
  COIN_UNIVERSE=50              코인 감시 종목 수 (기본 50)
  KIS_APP_KEY, KIS_APP_SECRET   한국투자증권 Open API 키 (KR·US에 필요, COIN만 쓰면 불필요)
  KIS_MOCK=1                    모의투자 서버 (순위·해외 시세가 제한될 수 있음 → 실전 키 권장)
  US_WATCHLIST                  미국 관심종목 "NAS:AAPL,NYS:JPM,..." (기본 목록 내장)
  TELEGRAM_TOKEN                BotFather에서 받은 토큰
  TELEGRAM_CHAT_ID              신호 받을 채팅방 ID (비워 두면 방에 아무 말이나 치면 ID를 알려 줌)
  SET_<설정이름>=값             공통 설정 덮어쓰기 (예: SET_RR=2.0)

※ 정보 제공용 신호입니다. 매매 판단과 손익 책임은 사용자 본인에게 있습니다.
"""

import os
import sys
import json
import math
import time
import random
import sqlite3
import logging
import argparse
import threading
import itertools
from datetime import datetime, timedelta, time as dtime
from zoneinfo import ZoneInfo
from http.server import BaseHTTPRequestHandler, HTTPServer

import requests

VERSION = "S1.1"
KST = ZoneInfo("Asia/Seoul")
log = logging.getLogger("signalbot")

# ─────────────────────────────────────────────────────────────
# 공통 설정
# ─────────────────────────────────────────────────────────────
CFG = {
    "SCAN_SEC": 60,                # 스캔 주기(초)
    "UNIVERSE_SIZE": 30,           # 감시 종목 수
    "UNIVERSE_REFRESH_MIN": 10,    # 종목군 갱신 주기(분)
    "HORIZON_MIN": 60,             # 신호 유효 시간(분) — 지나면 그 시점 가격으로 채점
    "STOP_MIN_PCT": 0.8,           # 최소 손절폭(%)
    "STOP_MAX_PCT": 3.0,           # 최대 손절폭(%)
    "STOP_ATR_MULT": 1.5,          # 손절폭 = 1분봉 ATR × 배수
    "RR": 1.5,                     # 목표폭 = 손절폭 × RR
    "EDGE": 0.03,                  # 손익분기 대비 최소 우위(공격적 기본값)
    "MIN_SAMPLES": 20,             # 패턴이 판단에 쓰이려면 필요한 표본
    "STRAT_MIN_N": 20,             # 전략이 발송 자격을 얻는 그림자 표본
    "STRAT_KILL_N": 40,            # 전략 폐기 판단 최소 표본
    "BLOCK_MIN_N": 15,             # 약한 칸 차단 최소 표본
    "BLOCK_MARGIN": 0.05,          # 손익분기 - 이 값보다 낮으면 차단
    "FLIP_MARGIN": 0.03,           # 역방향이 이만큼 더 좋으면 역신호 모드
    "OBS_EVERY_MIN": 5,            # 종목별 관찰 기록 간격(분)
    "MAX_TAGS_IN_PATTERN": 3,      # 패턴 조합 최대 태그 수
    "MAX_SIGNALS_DAY": 12,         # 시장별 하루 최대 발송 수
    "SYMBOL_COOLDOWN_MIN": 60,     # 같은 종목 재발송 간격(분)
    "SEND_SHORT": 1,               # 하락 신호(보유 시 매도·매수 금지)도 보낼지
    "DAILY_DECAY": 0.98,           # 하루마다 과거 통계 가중치 감쇠(시장 변화 적응)
}
for _k, _v in list(CFG.items()):
    _env = os.getenv("SET_" + _k)
    if _env is not None:
        CFG[_k] = type(_v)(_env)


# ─────────────────────────────────────────────────────────────
# 시장 정의
# ─────────────────────────────────────────────────────────────
def _tk(t):
    """datetime → 봉 키 'YYYYMMDDHHMM'"""
    return t.strftime("%Y%m%d%H%M")


def add_min(key, m):
    return _tk(datetime.strptime(key, "%Y%m%d%H%M") + timedelta(minutes=m))


def hm(s):
    h, m = s.split(":")
    return dtime(int(h), int(m))


def shift(t, minutes):
    return (datetime.combine(datetime(2000, 1, 1), t) + timedelta(minutes=minutes)).time()


def kr_tick(p):
    for lim, t in ((2000, 1), (5000, 5), (20000, 10), (50000, 50), (200000, 100), (500000, 500)):
        if p < lim:
            return t
    return 1000


def round_step(p, step, mode):
    if mode == "down":
        v = math.floor(p / step) * step
    elif mode == "up":
        v = math.ceil(p / step) * step
    else:
        v = round(p / step) * step
    return round(v, 8)


def sig_step(p, digits=4):
    """코인용: 유효숫자 기준 가격 단위"""
    if p <= 0:
        return 1
    return 10 ** (math.floor(math.log10(p)) - digits + 1)


class Market:
    def __init__(self, key, label, flag, tz, proxy, cost, continuous=False, session=None, signal=None,
                 force=None, over=None):
        self.key, self.label, self.flag = key, label, flag
        self.tz = ZoneInfo(tz)
        self.proxy = proxy
        self.cost = cost
        self.continuous = continuous
        self.session = session          # ("09:00", "15:30") 현지 시각
        self.signal = signal            # 발송 가능 시간
        self.force = force              # 미결 신호 강제 채점 시각
        self.over = over or {}

    def c(self, k):
        return self.over.get(k, CFG[k])

    def step(self, p):
        if self.key == "KR":
            return kr_tick(p)
        if self.key == "US":
            return 0.01 if p >= 1 else 0.0001
        return sig_step(p)

    def round_price(self, p, mode="near"):
        return round_step(p, self.step(p), mode)

    def fmt(self, p):
        if self.key == "KR":
            return format(int(round(p)), ",") + "원"
        if self.key == "US":
            return "$" + format(p, ",.2f" if p >= 1 else ",.4f")
        if p >= 100:
            return format(int(round(p)), ",") + "원"
        return ("%.4f" % p).rstrip("0").rstrip(".") + "원"

    def bucket(self, key):
        t = key[8:12]
        if self.key == "KR":
            return "장초반" if t < "0930" else "오전" if t < "1100" else "점심" if t < "1330" else "오후"
        if self.key == "US":
            return "개장초반" if t < "1000" else "오전" if t < "1200" else "점심" if t < "1330" else "오후"
        h = int(t[:2])
        if 9 <= h < 17:
            return "아시아장"
        if 17 <= h < 22:
            return "유럽장"
        if h >= 22 or h < 6:
            return "미국장"
        return "새벽"


MARKETS = {
    "KR": Market("KR", "국내", "🇰🇷", "Asia/Seoul", "069500", cost=0.25,
                 session=("09:00", "15:30"), signal=("09:05", "14:50"), force="15:15"),
    "US": Market("US", "미국", "🇺🇸", "America/New_York", "NAS:QQQ", cost=0.20,
                 session=("09:30", "16:00"), signal=("09:35", "15:00"), force="15:45"),
    "COIN": Market("COIN", "코인", "🪙", "Asia/Seoul", "KRW-BTC", cost=0.15, continuous=True,
                   over={"STOP_MIN_PCT": 1.0, "STOP_MAX_PCT": 4.0,
                         "UNIVERSE_SIZE": int(os.getenv("COIN_UNIVERSE", 50))}),
}

DEFAULT_US = ("NAS:AAPL,NAS:MSFT,NAS:NVDA,NAS:TSLA,NAS:AMZN,NAS:META,NAS:GOOGL,NAS:AMD,NAS:AVGO,"
              "NAS:NFLX,NAS:PLTR,NAS:COIN,NAS:MSTR,NAS:SMCI,NAS:MU,NAS:INTC,NAS:ARM,NAS:SOFI,"
              "NAS:HOOD,NAS:MARA,NAS:RKLB,NYS:JPM,NYS:BA,NYS:UBER,NYS:IONQ")

EXCLUDE_KR = ("KODEX", "TIGER", "KBSTAR", "ARIRANG", "HANARO", "SOL ", "ACE ", "RISE ",
              "ETN", "레버리지", "인버스", "선물", "스팩", "SPAC")
EXCLUDE_COIN = ("KRW-USDT", "KRW-USDC", "KRW-USD1")


# ─────────────────────────────────────────────────────────────
# 베타 통계 (적중/실패 + 수익률 합)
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
# 한국투자증권 공통 클라이언트 (국내·미국이 토큰 공유)
# ─────────────────────────────────────────────────────────────
class KISClient:
    REAL = "https://openapi.koreainvestment.com:9443"
    MOCK = "https://openapivts.koreainvestment.com:29443"

    def __init__(self):
        self.key = os.getenv("KIS_APP_KEY", "")
        self.secret = os.getenv("KIS_APP_SECRET", "")
        if not self.key or not self.secret:
            sys.exit("KIS_APP_KEY / KIS_APP_SECRET 환경 변수를 설정하세요. (코인만 쓰려면 MARKETS=COIN)")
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
        path = ".kis_token_mock.json" if self.mock else ".kis_token.json"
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
        with open(path, "w") as f:
            json.dump({"token": self.token, "exp": j["access_token_token_expired"]}, f)

    def get(self, path, tr_id, params):
        with self.lock:                      # 두 시장이 같은 키를 쓰므로 호출 간격을 함께 관리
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
                if j.get("msg_cd") == "EGW00201":       # 초당 호출 초과
                    time.sleep(1)
                    continue
                if j.get("msg_cd") in ("EGW00123", "EGW00121"):   # 토큰 만료
                    self.token = None
                    continue
                log.warning("KIS 응답 실패 %s: %s %s", path, j.get("msg_cd"), j.get("msg1"))
                return None
        return None


# ─────────────────────────────────────────────────────────────
# 데이터 소스: 국내 / 미국 / 코인 / 시뮬레이션
#   공통 인터페이스: now(), universe(n), bars(code), name(code), new_day()
#   봉: {"t": "YYYYMMDDHHMM"(시장 현지 시각), "o","h","l","c","v"} — 완성된 봉만, 시간순
# ─────────────────────────────────────────────────────────────
class KRData:
    def __init__(self, client):
        self.m = MARKETS["KR"]
        self.kis = client
        self.cache, self.names = {}, {}

    def now(self):
        return datetime.now(self.m.tz)

    def universe(self, size):
        j = self.kis.get("/uapi/domestic-stock/v1/quotations/volume-rank", "FHPST01710000", {
            "FID_COND_MRKT_DIV_CODE": "J", "FID_COND_SCR_DIV_CODE": "20171",
            "FID_INPUT_ISCD": "0000", "FID_DIV_CLS_CODE": "1", "FID_BLNG_CLS_CODE": "3",
            "FID_TRGT_CLS_CODE": "111111111", "FID_TRGT_EXLS_CLS_CODE": "0000000000",
            "FID_INPUT_PRICE_1": "", "FID_INPUT_PRICE_2": "", "FID_VOL_CNT": "", "FID_INPUT_DATE_1": ""})
        out = []
        for row in (j or {}).get("output", []):
            code, name = row.get("mksc_shrn_iscd", ""), row.get("hts_kor_isnm", "").strip()
            try:
                price = float(row.get("stck_prpr", 0))
            except ValueError:
                continue
            if not code or any(w in name for w in EXCLUDE_KR) or price < 1000:
                continue
            self.names[code] = name
            out.append(code)
            if len(out) >= size:
                break
        return out

    def _chart(self, code, hhmmss):
        j = self.kis.get("/uapi/domestic-stock/v1/quotations/inquire-time-itemchartprice", "FHKST03010200", {
            "FID_ETC_CLS_CODE": "", "FID_COND_MRKT_DIV_CODE": "J", "FID_INPUT_ISCD": code,
            "FID_INPUT_HOUR_1": hhmmss, "FID_PW_DATA_INCU_YN": "N"})
        today = self.now().strftime("%Y%m%d")
        bars = {}
        for row in (j or {}).get("output2", []) or []:
            if row.get("stck_bsop_date") != today:
                continue
            k = today + row.get("stck_cntg_hour", "")[:4]
            try:
                bars[k] = {"t": k, "o": float(row["stck_oprc"]), "h": float(row["stck_hgpr"]),
                           "l": float(row["stck_lwpr"]), "c": float(row["stck_prpr"]), "v": float(row["cntg_vol"])}
            except (KeyError, ValueError):
                continue
        return bars

    def bars(self, code):
        now = self.now()
        c = self.cache.setdefault(code, {})
        new = self._chart(code, now.strftime("%H%M%S"))
        c.update(new)
        if len(c) < 60 and new:                     # 처음 보는 종목은 과거 분봉을 2페이지 더 채움
            t = datetime.strptime(min(new), "%Y%m%d%H%M") - timedelta(minutes=1)
            for _ in range(2):
                if t.time() < dtime(9, 0):
                    break
                more = self._chart(code, t.strftime("%H%M00"))
                if not more:
                    break
                c.update(more)
                t = datetime.strptime(min(more), "%Y%m%d%H%M") - timedelta(minutes=1)
        cur = _tk(now)
        return [c[k] for k in sorted(c) if k < cur]

    def name(self, code):
        return "%s(%s)" % (self.names.get(code, code), code)

    def new_day(self):
        self.cache = {}


class USData:
    def __init__(self, client):
        self.m = MARKETS["US"]
        self.kis = client
        self.watch = [s.strip() for s in os.getenv("US_WATCHLIST", DEFAULT_US).split(",") if s.strip()]
        self.cache = {}
        self.warned = set()

    def now(self):
        return datetime.now(self.m.tz)

    def universe(self, size):
        return self.watch[:size]

    def bars(self, code):
        exch, sym = code.split(":")
        j = self.kis.get("/uapi/overseas-price/v1/quotations/inquire-time-itemchartprice", "HHDFS76950200", {
            "AUTH": "", "EXCD": exch, "SYMB": sym, "NMIN": "1", "PINC": "0",
            "NEXT": "", "NREC": "120", "FILL": "", "KEYB": ""})
        now = self.now()
        today = now.strftime("%Y%m%d")
        c = self.cache.setdefault(code, {})
        rows = (j or {}).get("output2", []) or []
        for row in rows:
            try:
                if row["xymd"] != today:
                    continue
                k = row["xymd"] + row["xhms"][:4]
                c[k] = {"t": k, "o": float(row["open"]), "h": float(row["high"]), "l": float(row["low"]),
                        "c": float(row["last"]), "v": float(row.get("evol") or 0)}
            except (KeyError, ValueError):
                continue
        if rows and not c and code not in self.warned:
            self.warned.add(code)
            log.warning("미국 분봉 응답은 왔지만 오늘 봉을 못 읽었어요(%s). 응답 예시: %s", code, rows[0])
        cur = _tk(now)
        return [c[k] for k in sorted(c) if k < cur]

    def name(self, code):
        return code.split(":")[1]

    def new_day(self):
        self.cache = {}


class UpbitData:
    BASE = "https://api.upbit.com/v1"

    def __init__(self):
        self.m = MARKETS["COIN"]
        self.names = {}
        self._last = 0.0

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
                return r.json()
            except Exception as e:
                log.warning("업비트 오류 %s: %s", path, e)
                time.sleep(1 + attempt)
        return None

    def now(self):
        return datetime.now(KST)

    def universe(self, size):
        mk = self._get("/market/all", {"isDetails": "false"}) or []
        krw = [m["market"] for m in mk if m.get("market", "").startswith("KRW-") and m["market"] not in EXCLUDE_COIN]
        for m in mk:
            self.names[m.get("market")] = m.get("korean_name", m.get("market"))
        tick = self._get("/ticker", {"markets": ",".join(krw)}) or []
        if not isinstance(tick, list):
            return []
        tick.sort(key=lambda x: x.get("acc_trade_price_24h", 0), reverse=True)
        return [t["market"] for t in tick[:size]]

    def bars(self, code):
        rows = self._get("/candles/minutes/1", {"market": code, "count": 200}) or []
        cur = _tk(self.now())
        out = []
        for r in reversed(rows if isinstance(rows, list) else []):
            try:
                k = r["candle_date_time_kst"].replace("-", "").replace("T", "").replace(":", "")[:12]
                if k >= cur:
                    continue
                out.append({"t": k, "o": float(r["opening_price"]), "h": float(r["high_price"]),
                            "l": float(r["low_price"]), "c": float(r["trade_price"]),
                            "v": float(r["candle_acc_trade_volume"])})
            except (KeyError, ValueError):
                continue
        return out

    def name(self, code):
        return "%s(%s)" % (self.names.get(code, code), code.replace("KRW-", ""))

    def new_day(self):
        pass


class SimData:
    """가짜 시세 — 평균회귀 + 단기 모멘텀 + 거래량 폭발 + 시장 공통 요인. 로직 검증용."""

    def __init__(self, mkt, days=8, n_sym=30, seed=7):
        self.m = mkt
        self.rng = random.Random(seed)
        self.syms = ["SIM%02d" % i for i in range(n_sym)]
        self.all = self.syms + [mkt.proxy]
        base = {"KR": [3000, 12000, 45000, 90000, 250000], "US": [8, 25, 120, 300, 600],
                "COIN": [0.5, 150, 3000, 900000, 140000000]}[mkt.key]
        self.st = {s: {"p": self.rng.choice(base) * self.rng.uniform(0.8, 1.2), "num": 0.0, "den": 0.0,
                       "pr": 0.0, "surge": 0} for s in self.all}
        self.hist = {s: [] for s in self.all}
        self.mk = 0.0
        start = datetime(2026, 11, 2, 0, 0, tzinfo=mkt.tz)
        if not mkt.continuous:
            o = hm(mkt.session[0])
            start = start.replace(hour=o.hour, minute=o.minute)
        self.clock = start
        self.end = start + timedelta(days=days if mkt.continuous else days * 1.4)

    def _open(self, t):
        if self.m.continuous:
            return True
        return t.weekday() < 5 and hm(self.m.session[0]) <= t.time() < hm(self.m.session[1])

    def _gen(self, t):
        rng = self.rng
        self.mk = self.mk * 0.2 + rng.gauss(0, 0.04)
        k = _tk(t)
        for s in self.all:
            st = self.st[s]
            if s != self.m.proxy and rng.random() < 0.006:
                st["surge"] = rng.randint(5, 20)
            surge = st["surge"] > 0
            st["surge"] = max(0, st["surge"] - 1)
            p = st["p"]
            vw = st["num"] / st["den"] if st["den"] else p
            dev = (p - vw) / vw
            beta = 0.0 if s == self.m.proxy else 1.0
            r = (-0.06 * dev + 0.15 * st["pr"] + beta * self.mk / 100
                 + (0.0008 if surge and st["pr"] > 0 else 0)
                 + rng.gauss(0, 0.0018 * (1.6 if surge else 1)))
            o, c = p, max(1e-6, p * (1 + r))
            h = max(o, c) * (1 + abs(rng.gauss(0, 0.0007)))
            l = min(o, c) * (1 - abs(rng.gauss(0, 0.0007)))
            v = max(1.0, rng.lognormvariate(8, 0.5) * (4 if surge else 1))
            st["num"] = st["num"] * (0.995 if self.m.continuous else 1) + (h + l + c) / 3 * v
            st["den"] = st["den"] * (0.995 if self.m.continuous else 1) + v
            st["pr"], st["p"] = r, c
            self.hist[s].append({"t": k, "o": o, "h": h, "l": l, "c": c, "v": v})
            if len(self.hist[s]) > 3000:
                del self.hist[s][:1000]

    def now(self):
        return self.clock

    def sleep(self, sec):
        if self._open(self.clock):
            self._gen(self.clock)                 # 방금 끝난 1분 봉 생성
        self.clock += timedelta(minutes=1)
        if not self.m.continuous and self.clock.time() > shift(hm(self.m.session[1]), 15):
            nd = self.clock.date() + timedelta(days=1)
            while nd.weekday() >= 5:
                nd += timedelta(days=1)
            o = hm(self.m.session[0])
            self.clock = datetime(nd.year, nd.month, nd.day, o.hour, o.minute, tzinfo=self.m.tz)
            for st in self.st.values():
                st["num"] = st["den"] = 0.0

    def finished(self):
        return self.clock >= self.end

    def _view(self, code):
        h = self.hist.get(code, [])
        if self.m.continuous:
            return h[-200:]
        today = self.clock.strftime("%Y%m%d")
        return [b for b in h[-500:] if b["t"][:8] == today]

    def universe(self, size):
        return sorted(self.syms, key=lambda s: sum(b["c"] * b["v"] for b in self._view(s)[-60:]), reverse=True)[:size]

    def bars(self, code):
        return self._view(code)

    def name(self, code):
        return "가상%s%s" % (self.m.label, code[3:])

    def new_day(self):
        pass


# ─────────────────────────────────────────────────────────────
# 피처 & 상황 태그
# ─────────────────────────────────────────────────────────────
def compute_features(bars, mbars, mkt):
    if len(bars) < 31:
        return None
    c = [b["c"] for b in bars]
    v = [b["v"] for b in bars]
    last = c[-1]

    def ret(k):
        return (last / c[-1 - k] - 1) * 100 if len(c) > k else 0.0

    diffs = [c[i] - c[i - 1] for i in range(len(c) - 14, len(c))]
    gain = sum(d for d in diffs if d > 0) / 14
    loss = -sum(d for d in diffs if d < 0) / 14
    rsi = 100.0 if loss == 0 else 100 - 100 / (1 + gain / loss)

    num = sum((b["h"] + b["l"] + b["c"]) / 3 * b["v"] for b in bars)
    den = sum(b["v"] for b in bars)
    vwap = num / den if den else last
    vdev = (last / vwap - 1) * 100

    w = c[-20:]
    m20 = sum(w) / 20
    sd = math.sqrt(sum((x - m20) ** 2 for x in w) / 20) or 1e-12
    z20 = (last - m20) / sd

    base = sum(v[-35:-5]) / max(1, len(v[-35:-5]))
    volr = (sum(v[-5:]) / 5) / base if base else 1.0

    trs = []
    for i in range(len(bars) - 14, len(bars)):
        b, pc = bars[i], bars[i - 1]["c"]
        trs.append(max(b["h"] - b["l"], abs(b["h"] - pc), abs(b["l"] - pc)) / pc * 100)
    atr = sum(trs) / len(trs)

    dh = max(b["h"] for b in bars)
    dl = min(b["l"] for b in bars)
    pos_day = (last - dl) / (dh - dl) if dh > dl else 0.5
    day_ret = (last / bars[0]["o"] - 1) * 100

    streak = 0
    for i in range(len(c) - 1, 0, -1):
        d = c[i] - c[i - 1]
        if d > 0 and streak >= 0:
            streak += 1
        elif d < 0 and streak <= 0:
            streak -= 1
        else:
            break

    mret15 = 0.0
    if mbars and len(mbars) > 15:
        mret15 = (mbars[-1]["c"] / mbars[-16]["c"] - 1) * 100

    return {"t": bars[-1]["t"], "c": last, "ret5": ret(5), "ret15": ret(15), "ret30": ret(30),
            "rsi": rsi, "vwap": vwap, "vdev": vdev, "z20": z20, "volr": volr, "atr": atr,
            "pos_day": pos_day, "day_ret": day_ret, "streak": streak, "mret15": mret15,
            "bucket": mkt.bucket(bars[-1]["t"])}


TAG_DESC = {
    "RSI과매도": "RSI가 25 아래로 과하게 팔린 상태",
    "RSI약세": "RSI 35 아래, 매도세 우위",
    "RSI과열": "RSI가 75 위로 과하게 오른 상태",
    "RSI강세": "RSI 65 위, 매수세 우위",
    "VWAP하단이탈": "평균 거래가격(VWAP)보다 2% 넘게 아래",
    "VWAP상단이탈": "평균 거래가격(VWAP)보다 2% 넘게 위",
    "VWAP근접": "평균 거래가격 근처",
    "Z급락": "최근 20분 평균에서 크게 아래로 벗어남",
    "Z급등": "최근 20분 평균에서 크게 위로 벗어남",
    "거래량폭발": "최근 5분 거래량이 평소의 3배 이상",
    "거래량증가": "최근 5분 거래량이 평소의 1.8배 이상",
    "거래량감소": "거래량이 평소의 절반 아래로 식음",
    "15분급등": "15분 동안 2% 넘게 상승",
    "15분급락": "15분 동안 2% 넘게 하락",
    "당일강세": "기준가 대비 5% 넘게 상승 중",
    "당일급등": "기준가 대비 12% 넘게 급등 — 과열 주의",
    "당일약세": "기준가 대비 4% 넘게 하락 중",
    "고가권": "최근 범위의 최고가 부근",
    "저가권": "최근 범위의 최저가 부근",
    "시장상승": "시장 대표 지표가 15분간 상승",
    "시장하락": "시장 대표 지표가 15분간 하락",
    "시장보합": "시장 전체 흐름은 잠잠",
    "연속양봉": "1분봉 4개 이상 연속 상승",
    "연속음봉": "1분봉 4개 이상 연속 하락",
}
MARKET_NOTE = {
    "KR": "기준가=오늘 시가, 시장 지표=KODEX 200",
    "US": "기준가=오늘 시가, 시장 지표=QQQ(나스닥100), 정규장 기준",
    "COIN": "기준가=약 3시간 전 가격, 시장 지표=비트코인",
}


def make_tags(f):
    t = []
    r = f["rsi"]
    if r < 25: t.append("RSI과매도")
    elif r < 35: t.append("RSI약세")
    elif r > 75: t.append("RSI과열")
    elif r > 65: t.append("RSI강세")
    if f["vdev"] < -2: t.append("VWAP하단이탈")
    elif f["vdev"] > 2: t.append("VWAP상단이탈")
    elif abs(f["vdev"]) < 0.3: t.append("VWAP근접")
    if f["z20"] < -2.5: t.append("Z급락")
    elif f["z20"] > 2.5: t.append("Z급등")
    if f["volr"] >= 3: t.append("거래량폭발")
    elif f["volr"] >= 1.8: t.append("거래량증가")
    elif f["volr"] < 0.5: t.append("거래량감소")
    if f["ret15"] > 2: t.append("15분급등")
    elif f["ret15"] < -2: t.append("15분급락")
    if f["day_ret"] > 12: t.append("당일급등")
    elif f["day_ret"] > 5: t.append("당일강세")
    elif f["day_ret"] < -4: t.append("당일약세")
    if f["pos_day"] > 0.95: t.append("고가권")
    elif f["pos_day"] < 0.05: t.append("저가권")
    if f["mret15"] > 0.4: t.append("시장상승")
    elif f["mret15"] < -0.4: t.append("시장하락")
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


def opp(d):
    return "S" if d == "L" else "L"


def resolve_dir(rec, d, bars, now_key, force, horizon, cost):
    """rec의 방향 d 결과. 미결이면 None, 결정되면 (win, ret%, how). 같은 봉에서 둘 다 닿으면 손절 우선(보수적)."""
    E, S, T, t0 = rec["E"], rec["S"], rec["T"], rec["t0"]
    end = add_min(t0, horizon)
    last = None
    for b in bars:
        if b["t"] <= t0:
            continue
        if b["t"] > end:
            break
        last = b
        if d == "L":
            if b["l"] <= E * (1 - S / 100):
                return False, -(S + cost), "손절"
            if b["h"] >= E * (1 + T / 100):
                return True, T - cost, "목표"
        else:
            if b["h"] >= E * (1 + S / 100):
                return False, -(S + cost), "손절"
            if b["l"] <= E * (1 - T / 100):
                return True, T - cost, "목표"
    if force or now_key > end:
        px = last["c"] if last else E
        r = (px / E - 1) * 100 * (1 if d == "L" else -1) - cost
        return r > 0, r, "시간청산"
    return None


# ─────────────────────────────────────────────────────────────
# 텔레그램 (시장 전체가 한 방 공유)
# ─────────────────────────────────────────────────────────────
class Telegram:
    def __init__(self, hub, enabled=True):
        self.hub = hub
        self.token = os.getenv("TELEGRAM_TOKEN", "")
        self.chat = os.getenv("TELEGRAM_CHAT_ID", "")
        self.enabled = enabled and bool(self.token)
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
                    parts = text.split()
                    self.send(self.hub.command(parts[0].split("@")[0].lower(), parts[1:]))
            except Exception as e:
                log.warning("텔레그램 수신 오류: %s", e)
                time.sleep(5)


# ─────────────────────────────────────────────────────────────
# 시장별 봇
# ─────────────────────────────────────────────────────────────
STRATS = ("모멘텀", "평균회귀", "돌파", "패턴")


class MarketBot:
    def __init__(self, mkt, data, db_path, send):
        self.m = mkt
        self.data = data
        self.send_raw = send
        self.lock = threading.RLock()
        self.db = sqlite3.connect(db_path, check_same_thread=False)
        self.db.execute("CREATE TABLE IF NOT EXISTS kv (k TEXT PRIMARY KEY, v TEXT)")
        self.db.execute("""CREATE TABLE IF NOT EXISTS signals (
            id INTEGER PRIMARY KEY AUTOINCREMENT, day TEXT, t TEXT, code TEXT, name TEXT,
            dir TEXT, strat TEXT, mode TEXT, entry REAL, stop REAL, target REAL, prob REAL,
            pattern TEXT, result TEXT, ret REAL, how TEXT, cause TEXT)""")
        self.db.commit()
        self.pat = BetaStats(self._load("pat"))         # 패턴|방향
        self.strat = BetaStats(self._load("strat"))     # 전략|정/역
        self.cell = BetaStats(self._load("cell"))       # 전략|정/역|시간대
        self.calib = BetaStats(self._load("calib"))     # 전략|확률 구간
        self.state = self._load("state") or {}
        self.pending = []
        self.universe, self.uni_time = [], None
        self.day = None
        self.last_obs, self.last_shadow, self.last_sent = {}, {}, {}
        self.sent_today = 0
        self.paused = False
        self.mbars = []
        self.last_save = time.time()

    def tg(self, text):
        self.send_raw("%s %s | %s" % (self.m.flag, self.m.label, text))

    # 저장
    def _load(self, k):
        row = self.db.execute("SELECT v FROM kv WHERE k=?", (k,)).fetchone()
        return json.loads(row[0]) if row else None

    def save(self):
        with self.lock:
            for k, obj in (("pat", self.pat.d), ("strat", self.strat.d), ("cell", self.cell.d),
                           ("calib", self.calib.d), ("state", self.state)):
                self.db.execute("REPLACE INTO kv VALUES (?,?)", (k, json.dumps(obj, ensure_ascii=False)))
            self.db.commit()

    # 공통 계산
    def levels(self, f):
        s = min(self.m.c("STOP_MAX_PCT"), max(self.m.c("STOP_MIN_PCT"), self.m.c("STOP_ATR_MULT") * f["atr"]))
        return s, s * self.m.c("RR")

    def breakeven(self, s, t):
        return (s + self.m.cost) / (t + s)

    def calibrate(self, p, s):
        b = "%s|b%02d" % (s, min(19, int(p * 20)))
        if self.calib.n(b) < 5:
            return p
        k = 15.0
        r = self.calib.d[b]
        return (r[0] + p * k) / (r[0] + r[1] + k)

    def strat_mode(self, s):
        m_norm, m_flip = self.strat.mean(s + "|정"), self.strat.mean(s + "|역")
        n = self.strat.n(s + "|정")
        mode = "역" if (s != "패턴" and n >= self.m.c("STRAT_MIN_N")
                       and m_flip > m_norm + self.m.c("FLIP_MARGIN")) else "정"
        best = m_flip if mode == "역" else m_norm
        killed = n >= self.m.c("STRAT_KILL_N") and best < 0.5 - 0.03
        return mode, (not killed), n

    def update_states(self):
        for s in STRATS:
            mode, active, n = self.strat_mode(s)
            new = "폐기" if not active else ("역신호" if mode == "역" else "정상")
            old = self.state.get(s)
            if old != new:
                self.state[s] = new
                if old is not None:
                    self.tg("⚙️ 전략 상태 변경: %s  %s → %s (정방향 %.0f%% · 역방향 %.0f%% · 표본 %d)"
                            % (s, old, new, self.strat.mean(s + "|정") * 100, self.strat.mean(s + "|역") * 100, n))

    def cell_blocked(self, s, mode, bucket, be):
        key = "%s|%s|%s" % (s, mode, bucket)
        return self.cell.n(key) >= self.m.c("BLOCK_MIN_N") and self.cell.mean(key) < be - self.m.c("BLOCK_MARGIN")

    def pattern_evidence(self, tags, d):
        """이 상황에 맞는 패턴들의 적중률. 넓은 패턴(태그 1개)은 평균에 가까워 신호를 흐리므로,
        표본이 충분한 것 중 가장 구체적인(태그 수가 많은) 단계의 패턴들만 표본 가중 평균한다."""
        best, best_s = None, -1
        by_k = {}
        for p in patterns_of(tags):
            key = p + "|" + d
            n = self.pat.n(key)
            if n < self.m.c("MIN_SAMPLES"):
                continue
            k = p.count("+") + 1
            w, sp = by_k.get(k, (0.0, 0.0))
            by_k[k] = (w + n, sp + self.pat.mean(key) * n)
            s = self.pat.sample(key)
            if s > best_s:
                best, best_s = p, s
        if not by_k:
            return None, None
        w, sp = by_k[max(by_k)]
        return sp / w, best

    @staticmethod
    def rule_candidates(f):
        out = []
        if f["volr"] >= 1.8 and f["ret15"] >= 1.0 and f["vdev"] > 0 and f["mret15"] > -0.3:
            out.append(("모멘텀", "L"))
        if f["volr"] >= 1.8 and f["ret15"] <= -1.0 and f["vdev"] < 0:
            out.append(("모멘텀", "S"))
        if (f["z20"] <= -2.2 or f["vdev"] <= -2.0) and f["rsi"] <= 32:
            out.append(("평균회귀", "L"))
        if (f["z20"] >= 2.2 or f["vdev"] >= 2.0) and f["rsi"] >= 70:
            out.append(("평균회귀", "S"))
        if f["pos_day"] >= 0.95 and f["volr"] >= 1.5 and f["day_ret"] >= 3:
            out.append(("돌파", "L"))
        if f["pos_day"] <= 0.05 and f["volr"] >= 1.5 and f["day_ret"] <= -3:
            out.append(("돌파", "S"))
        return out

    # 하루 경계
    def new_day(self, day):
        if self.day and self.m.continuous:
            self.tg("📮 일일 리포트 (%s)\n%s\n\n%s" % (self.day, self.cmd_today(), self.cmd_stats()))
        self.day = day
        self.sent_today = 0
        self.last_sent = {}
        if not self.m.continuous:            # 주식은 하루 단위로 초기화, 코인은 미결 신호를 이어서 채점
            self.pending = []
            self.last_obs, self.last_shadow = {}, {}
            self.universe, self.uni_time = [], None
        self.data.new_day()
        for st in (self.pat, self.strat, self.cell, self.calib):
            st.decay(self.m.c("DAILY_DECAY"))
        log.info("[%s] 새 거래일 %s", self.m.key, day)

    def session_state(self, now):
        """(스캔할지, 발송 가능한지, 강제청산 시각인지)"""
        if self.m.continuous:
            return True, True, False
        if now.weekday() >= 5:
            return False, False, False
        t = now.time()
        if t < shift(hm(self.m.session[0]), 1) or t > shift(hm(self.m.session[1]), -5):
            return False, False, False
        sig = hm(self.m.signal[0]) <= t <= hm(self.m.signal[1])
        return True, sig, t >= hm(self.m.force)

    # 채점
    def process_pending(self, bars_by, now_key, force):
        keep = []
        H, C = self.m.c("HORIZON_MIN"), self.m.cost
        for rec in self.pending:
            bars = bars_by.get(rec["code"])
            if bars is None:
                keep.append(rec)
                continue
            done = True
            for d in rec["dirs"]:
                if rec["res"].get(d) is not None:
                    continue
                r = resolve_dir(rec, d, bars, now_key, force, H, C)
                if r is None:
                    done = False
                else:
                    rec["res"][d] = r
            if rec["kind"] == "sent" and rec["res"].get(rec["dir"]) is not None and not rec.get("closed"):
                self.close_sent(rec, bars)
            if done:
                self.learn(rec)
            else:
                keep.append(rec)
        self.pending = keep

    def learn(self, rec):
        if rec["kind"] == "obs":
            for d in ("L", "S"):
                w, r, _ = rec["res"][d]
                self.pat.add("_전체|" + d, w, r)        # 기준선(평소 적중률)
                for p in patterns_of(rec["tags"]):
                    self.pat.add(p + "|" + d, w, r)
        elif rec["kind"] == "shadow":
            s, d0, b = rec["strat"], rec["d0"], rec["bucket"]
            w, r, _ = rec["res"][d0]
            wo, ro, _ = rec["res"][opp(d0)]
            self.strat.add(s + "|정", w, r)
            self.strat.add(s + "|역", wo, ro)
            self.cell.add("%s|정|%s" % (s, b), w, r)
            self.cell.add("%s|역|%s" % (s, b), wo, ro)
            we, re_, _ = rec["res"][rec["deff"]]
            self.calib.add("%s|b%02d" % (s, min(19, int(rec["praw"] * 20))), we, re_)

    def close_sent(self, rec, bars):
        rec["closed"] = True
        w, r, how = rec["res"][rec["dir"]]
        cause = "" if w else self.loss_cause(rec, bars)
        self.db.execute("UPDATE signals SET result=?, ret=?, how=?, cause=? WHERE id=?",
                        ("적중" if w else "실패", round(r, 2), how, cause, rec["id"]))
        self.db.commit()
        txt = "%s 결과: %s %s신호 → %s %+.2f%% (%s)" % (
            "✅" if w else "❌", rec["name"], "매수" if rec["dir"] == "L" else "하락",
            "적중" if w else "실패", r, how)
        if cause:
            txt += "\n원인 추정: " + cause
        self.tg(txt)

    def loss_cause(self, rec, bars):
        causes = []
        sign = 1 if rec["dir"] == "L" else -1
        mb = [b for b in self.mbars if b["t"] > rec["t0"]]
        if mb and rec.get("m0"):
            mmove = (mb[-1]["c"] / rec["m0"] - 1) * 100
            if mmove * sign < -0.4:
                causes.append("시장 전체가 반대로 움직임(%+.1f%%)" % mmove)
        after = [b for b in bars if b["t"] > rec["t0"]]
        if after:
            if rec.get("v0") and sum(b["v"] for b in after) / len(after) < rec["v0"] * 0.5:
                causes.append("거래량이 식으면서 힘이 빠짐")
            tgt = rec["E"] * (1 + sign * rec["T"] / 100)
            if any((b["h"] >= tgt) if sign > 0 else (b["l"] <= tgt) for b in after):
                causes.append("손절 후 목표가 도달(휩쏘) — 손절폭이 좁았을 가능성")
        if rec["res"][rec["dir"]][2] == "시간청산":
            causes.append("유효 시간 안에 방향이 안 나옴")
        return " · ".join(causes) or "추세 반전"

    # 메시지
    def explain(self, tags, d):
        """태그 하나하나가 평소(기준선)보다 이 방향에 유리했는지 불리했는지"""
        base = self.pat.mean("_전체|" + d)
        pro, con = [], []
        for t in tags:
            key = t + "|" + d
            if t not in TAG_DESC or self.pat.n(key) < self.m.c("MIN_SAMPLES"):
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
        f, d, M = c["f"], c["dir"], self.m
        E = M.round_price(f["c"])
        if d == "L":
            stop, tgt = M.round_price(E * (1 - c["S"] / 100), "down"), M.round_price(E * (1 + c["T"] / 100), "up")
            head = "📈 [매수 신호]"
        else:
            stop, tgt = M.round_price(E * (1 + c["S"] / 100), "up"), M.round_price(E * (1 - c["T"] / 100), "down")
            head = "📉 [하락 신호] (보유 시 매도 · 신규 매수 금지)"
        pro, con = self.explain(c["tags"], d)
        sg, tg = ("-", "+") if d == "L" else ("+", "-")
        lines = [
            "%s %s" % (head, c["name"]),
            "진입 %s | 손절 %s(%s%.1f%%) | 목표 %s(%s%.1f%%)" % (M.fmt(E), M.fmt(stop), sg, c["S"], M.fmt(tgt), tg, c["T"]),
            "예상 적중률 %.0f%% (손익분기 %.0f%%) | 유효 %d분" % (c["p"] * 100, c["be"] * 100, M.c("HORIZON_MIN")),
            "전략: %s · %s" % (c["strat"], "역신호(반대로 뒤집음)" if c["mode"] == "역" else "정방향"),
        ]
        if c["strat"] == "평균회귀":
            lines.append("🔄 평균회귀: 평균에서 %s으로 과하게 벗어나 되돌림 예상 (VWAP %+.1f%%, Z %+.1f)"
                         % ("아래" if f["vdev"] < 0 else "위", f["vdev"], f["z20"]))
        lines += ["✅ 유리: " + p for p in pro]
        lines += ["⚠️ 불리: " + x for x in con]
        if c.get("pattern"):
            key = c["pattern"] + "|" + d
            lines.append("🔎 근거 패턴: %s (표본 %d, 적중 %.0f%%)" % (c["pattern"], self.pat.n(key), self.pat.mean(key) * 100))
        lines.append("ℹ️ " + MARKET_NOTE[M.key])
        lines.append("※ 정보 제공용 신호예요. 매매 판단과 책임은 본인에게 있어요.")
        return "\n".join(lines), E, stop, tgt

    # 스캔
    def scan(self):
        now = self.data.now()
        go, sig_ok, force = self.session_state(now)
        if not go:
            return
        day = now.strftime("%Y-%m-%d")
        with self.lock:
            if self.day != day:
                self.new_day(day)
            if not self.uni_time or (now - self.uni_time).total_seconds() >= self.m.c("UNIVERSE_REFRESH_MIN") * 60:
                u = self.data.universe(self.m.c("UNIVERSE_SIZE"))
                if u:
                    self.universe, self.uni_time = u, now
            codes = set(self.universe) | {r["code"] for r in self.pending}
            self.mbars = self.data.bars(self.m.proxy)
            bars_by = {c: self.data.bars(c) for c in codes}
            self.process_pending(bars_by, _tk(now), force)
            if force:
                return
            for code in self.universe:
                self.scan_symbol(code, bars_by.get(code) or [], now, sig_ok)
            self.update_states()
            if time.time() - self.last_save > 300:
                self.save()
                self.last_save = time.time()

    def _mins_since(self, store, key, now):
        last = store.get(key)
        return 1e9 if last is None else (now - last).total_seconds() / 60

    def scan_symbol(self, code, bars, now, sig_ok):
        f = compute_features(bars, self.mbars, self.m)
        if not f:
            return
        tags = make_tags(f)
        S, T = self.levels(f)
        be = self.breakeven(S, T)
        base = {"code": code, "t0": f["t"], "E": f["c"], "S": S, "T": T, "res": {},
                "m0": self.mbars[-1]["c"] if self.mbars else None,
                "v0": sum(b["v"] for b in bars[-5:]) / 5}
        every = self.m.c("OBS_EVERY_MIN")

        # 1) 관찰 기록 → 패턴 학습 재료
        if self._mins_since(self.last_obs, code, now) >= every:
            self.last_obs[code] = now
            self.pending.append(dict(base, kind="obs", tags=tags, dirs=("L", "S")))

        # 2) 전략 후보
        cands = list(self.rule_candidates(f))
        for d in ("L", "S"):
            _, bp = self.pattern_evidence(tags, d)
            if bp and self.pat.mean(bp + "|" + d) >= be + self.m.c("EDGE"):
                cands.append(("패턴", d))

        best = None
        for s, d0 in cands:
            mode, active, n = self.strat_mode(s)
            deff = opp(d0) if mode == "역" else d0
            mkey = s + ("|역" if mode == "역" else "|정")
            p_pat, bp = self.pattern_evidence(tags, deff)
            p_strat = self.strat.mean(mkey)
            if s == "패턴" and bp:
                p_raw = self.pat.mean(bp + "|" + deff)
            elif p_pat is not None:
                p_raw = 0.5 * p_strat + 0.5 * p_pat
            else:
                p_raw = p_strat
            # 그림자 신호 — 발송 여부와 무관하게 전략을 계속 채점 (관찰 후 발송)
            sk = code + "|" + s
            if self._mins_since(self.last_shadow, sk, now) >= every:
                self.last_shadow[sk] = now
                self.pending.append(dict(base, kind="shadow", strat=s, d0=d0, deff=deff,
                                         praw=p_raw, bucket=f["bucket"], dirs=("L", "S")))
            p = self.calibrate(p_raw, s)
            if not (sig_ok and active and n >= self.m.c("STRAT_MIN_N")):
                continue
            if deff == "S" and not self.m.c("SEND_SHORT"):
                continue
            if self.cell_blocked(s, mode, f["bucket"], be) or p < be + self.m.c("EDGE"):
                continue
            if s == "평균회귀" and p_pat is not None and p_pat < be:
                continue                     # 회귀 신호는 패턴 통계와 종합검증 통과해야 발송
            score = self.strat.sample(mkey) + (p - be)
            if not best or score > best["score"]:
                best = {"score": score, "strat": s, "mode": mode, "dir": deff, "p": p, "be": be,
                        "pattern": bp, "S": S, "T": T, "f": f, "tags": tags, "code": code,
                        "name": self.data.name(code)}

        if not best or self.paused or self.sent_today >= self.m.c("MAX_SIGNALS_DAY"):
            return
        if self._mins_since(self.last_sent, code, now) < self.m.c("SYMBOL_COOLDOWN_MIN"):
            return
        self.send_signal(best, base, now)

    def send_signal(self, c, base, now):
        text, E, stop, tgt = self.signal_message(c)
        cur = self.db.execute(
            "INSERT INTO signals (day,t,code,name,dir,strat,mode,entry,stop,target,prob,pattern) "
            "VALUES (?,?,?,?,?,?,?,?,?,?,?,?)",
            (self.day, c["f"]["t"], c["code"], c["name"], c["dir"], c["strat"], c["mode"],
             E, stop, tgt, round(c["p"], 3), c.get("pattern") or ""))
        self.db.commit()
        self.pending.append(dict(base, kind="sent", id=cur.lastrowid, dir=c["dir"], dirs=(c["dir"],), name=c["name"]))
        self.last_sent[c["code"]] = now
        self.sent_today += 1
        self.tg(text)

    # 명령어 응답
    def cmd_stats(self):
        rows = self.db.execute("SELECT result, ret, strat, dir, cause, day FROM signals WHERE result IS NOT NULL").fetchall()
        if not rows:
            return "아직 채점된 신호가 없어요. (그림자 신호로 학습 중)"

        def summ(rs):
            n = len(rs)
            w = sum(1 for r in rs if r[0] == "적중")
            tot = sum(r[1] for r in rs)
            return "%d건 · 적중 %.0f%% · 평균 %+.2f%% · 누적 %+.1f%%" % (n, w / n * 100, tot / n, tot)

        out = ["📊 발송 신호 성적 (비용 %.2f%% 반영)" % self.m.cost, "전체: " + summ(rows)]
        today = [r for r in rows if r[5] == self.day]
        if today:
            out.append("오늘: " + summ(today))
        for s in STRATS:
            rs = [r for r in rows if r[2] == s]
            if rs:
                out.append("· %s: %s" % (s, summ(rs)))
        for d, nm in (("L", "매수"), ("S", "하락")):
            rs = [r for r in rows if r[3] == d]
            if rs:
                out.append("· %s신호: %s" % (nm, summ(rs)))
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
            out.append("%s:%s %s %s(%s) %s" % (t[8:10], t[10:12], name, "매수" if d == "L" else "하락", s,
                                              ("%s %+.2f%%" % (res, r)) if res else "진행 중"))
        return "\n".join(out)

    def cmd_strategy(self):
        out = ["🧠 전략 상태 (그림자 신호 기준)"]
        for s in STRATS:
            mode, active, n = self.strat_mode(s)
            out.append("· %s [%s] 표본 %d | 정 %.0f%% (%+.2f%%) | 역 %.0f%% (%+.2f%%)" % (
                s, self.state.get(s, "정상"), n, self.strat.mean(s + "|정") * 100, self.strat.avg_ret(s + "|정"),
                self.strat.mean(s + "|역") * 100, self.strat.avg_ret(s + "|역")))
        return "\n".join(out)

    def cmd_flip(self):
        out = ["🔁 역신호 현황"]
        for s in STRATS:
            mode, _, n = self.strat_mode(s)
            gap = (self.strat.mean(s + "|역") - self.strat.mean(s + "|정")) * 100
            out.append("· %s: %s (역-정 %+.0f%%p, 표본 %d)" % (s, "역신호 발송 중" if mode == "역" else "정방향", gap, n))
        rows = self.db.execute("SELECT result FROM signals WHERE mode='역' AND result IS NOT NULL").fetchall()
        if rows:
            w = sum(1 for r in rows if r[0] == "적중")
            out.append("역신호 발송 성적: %d건 중 %d건 적중 (%.0f%%)" % (len(rows), w, w / len(rows) * 100))
        return "\n".join(out)

    def cmd_patterns(self):
        mn = self.m.c("MIN_SAMPLES")
        items = sorted(((self.pat.mean(k), r[3], k, self.pat.avg_ret(k)) for k, r in self.pat.d.items()
                        if r[3] >= mn and not k.startswith("_")),
                       reverse=True)
        if not items:
            return "아직 표본 %d개를 넘은 패턴이 없어요." % mn
        out = ["🔎 상위 패턴 (전체 %d개 중 표본 충분 %d개)" % (len(self.pat.d), len(items))]
        for m, n, key, ar in items[:8]:
            p, d = key.rsplit("|", 1)
            out.append("· %s → %s | 적중 %.0f%% · 평균 %+.2f%% · 표본 %d" % (p, "매수" if d == "L" else "하락", m * 100, ar, n))
        return "\n".join(out)

    def cmd_blocked(self):
        out = []
        for key, r in self.cell.d.items():
            if r[3] >= self.m.c("BLOCK_MIN_N") and self.cell.mean(key) < 0.5 - self.m.c("BLOCK_MARGIN"):
                s, mo, b = key.split("|")
                out.append("· %s / %s / %s — 적중 %.0f%% (표본 %d)" % (s, "정방향" if mo == "정" else "역방향", b,
                                                                  self.cell.mean(key) * 100, r[3]))
        return ("🚫 차단된 칸\n" + "\n".join(out)) if out else "차단된 칸이 없어요."

    # 실행
    def report_if_closed(self):
        if self.m.continuous:
            return
        now = self.data.now()
        if now.weekday() < 5 and now.time() > hm(self.m.session[1]) and self.day == now.strftime("%Y-%m-%d") \
                and self.state.get("_report") != self.day:
            self.tg("📮 장 마감 리포트\n%s\n\n%s" % (self.cmd_today(), self.cmd_stats()))
            self.state["_report"] = self.day
            self.save()

    def run_live(self):
        while True:
            try:
                self.scan()
                self.report_if_closed()
            except Exception as e:
                log.exception("[%s] 스캔 오류: %s", self.m.key, e)
            time.sleep(max(5, self.m.c("SCAN_SEC") - datetime.now().second))


# ─────────────────────────────────────────────────────────────
# 허브: 여러 시장 봇 + 텔레그램 명령어
# ─────────────────────────────────────────────────────────────
ALIASES = {"kr": "KR", "국내": "KR", "한국": "KR", "us": "US", "미국": "US", "미장": "US",
           "coin": "COIN", "코인": "COIN", "crypto": "COIN"}


class Hub:
    def __init__(self, keys, simulate=False, sim_days=8):
        self.tg = Telegram(self, enabled=not simulate)
        self.bots = {}
        kis = None
        for k in keys:
            m = MARKETS[k]
            if simulate:
                data = SimData(m, days=sim_days if k != "COIN" else max(2, sim_days // 3))
                db = "signalbot_sim_%s.db" % k
                if os.path.exists(db):
                    os.remove(db)
            else:
                if k in ("KR", "US") and kis is None:
                    kis = KISClient()
                data = KRData(kis) if k == "KR" else USData(kis) if k == "US" else UpbitData()
                db = "signalbot_%s.db" % k
            self.bots[k] = MarketBot(m, data, db, lambda text: self.tg.send(text))

    def command(self, cmd, args):
        targets = list(self.bots.values())
        if args:
            k = ALIASES.get(args[0].lower(), args[0].upper())
            if k in self.bots:
                targets = [self.bots[k]]
        if cmd in ("/start", "/help"):
            return ("멀티마켓 신호봇 %s (켜진 시장: %s)\n"
                    "/stats 적중 통계  /today 오늘 신호\n/strategy 전략 상태  /flip 역신호 현황\n"
                    "/patterns 상위 패턴  /blocked 차단된 칸\n/pause · /resume 발송 중지·재개\n"
                    "뒤에 시장 이름을 붙이면 그 시장만: 예) /stats 코인, /today 미국, /pause 국내"
                    % (VERSION, ", ".join(b.m.label for b in self.bots.values())))
        if cmd in ("/pause", "/resume"):
            for b in targets:
                b.paused = cmd == "/pause"
            return "%s %s 발송을 %s (학습은 계속돼요)" % ("⏸" if cmd == "/pause" else "▶️",
                                                    ", ".join(b.m.label for b in targets),
                                                    "멈췄어요." if cmd == "/pause" else "다시 시작해요.")
        fn = {"/stats": "cmd_stats", "/today": "cmd_today", "/strategy": "cmd_strategy", "/flip": "cmd_flip",
              "/patterns": "cmd_patterns", "/blocked": "cmd_blocked"}.get(cmd)
        if not fn:
            return "모르는 명령어예요. /help 를 확인하세요."
        out = []
        for b in targets:
            with b.lock:
                out.append("%s %s\n%s" % (b.m.flag, b.m.label, getattr(b, fn)()))
        return "\n\n".join(out)

    def run_live(self):
        threading.Thread(target=self.tg.poll_forever, daemon=True).start()
        self.tg.send("🤖 멀티마켓 신호봇 %s 시작 (%s) — /help" % (VERSION, ", ".join(b.m.label for b in self.bots.values())))
        for b in self.bots.values():
            threading.Thread(target=b.run_live, daemon=True).start()
        while True:
            time.sleep(300)
            for b in self.bots.values():
                b.save()

    def run_sim(self):
        for b in self.bots.values():
            log.info("[%s] 시뮬레이션 시작", b.m.key)
            while not b.data.finished():
                b.scan()
                b.data.sleep(60)
            b.save()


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
    ap = argparse.ArgumentParser(description="멀티마켓 신호봇 " + VERSION)
    ap.add_argument("--simulate", action="store_true", help="가짜 시세로 로직 검증 (인터넷 불필요)")
    ap.add_argument("--market", default=os.getenv("MARKETS", "KR,US,COIN"), help="KR,US,COIN 또는 ALL")
    ap.add_argument("--sim-days", type=int, default=8)
    ap.add_argument("--quiet", action="store_true", help="시뮬레이션 중 개별 메시지 출력 생략")
    args = ap.parse_args()
    logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(message)s")
    keys = list(MARKETS) if args.market.upper() == "ALL" else [k.strip().upper() for k in args.market.split(",") if k.strip()]
    for k in keys:
        if k not in MARKETS:
            sys.exit("알 수 없는 시장: %s (KR, US, COIN 중 선택)" % k)

    hub = Hub(keys, simulate=args.simulate, sim_days=args.sim_days)
    if args.simulate:
        if args.quiet:
            hub.tg.send = lambda text, chat=None: None
        hub.run_sim()
        for cmd in ("/stats", "/strategy", "/flip"):
            print(hub.command(cmd, []))
            print("═" * 40)
    else:
        hub.run_live()


if __name__ == "__main__":
    if "--simulate" not in sys.argv:
        threading.Thread(target=start_health_server, daemon=True).start()
    main()
