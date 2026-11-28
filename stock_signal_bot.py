#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
코인 신호봇 C1.0 — 업비트 원화 마켓 장중 단타 신호 → 텔레그램 발송
(멀티마켓 S1.1에서 코인만 떼어낸 버전)

구조 (PICK BOT V9.28 방식)
  1) 관찰 후 발송   : 모든 후보를 먼저 '그림자 신호'로 기록·채점하고, 충분히 맞는 것만 발송
  2) 패턴 학습      : 상황 태그 1~3개 조합을 기억·채점 (평소 적중률 쪽으로 당겨서 우연 걸러냄)
  3) 역신호(flip)   : 전략이 계속 틀리고 반대 방향이 맞으면 자동으로 반대로 발송
  4) 평균회귀 층    : 과열·과매도 이탈을 잡고, 패턴 통계와 종합검증해서 부합할 때만 발송
  5) 전략 선택      : 모멘텀·평균회귀·돌파·패턴 4전략을 Thompson 탐색으로 경쟁 → 폐기·자동 복귀
  6) 확률 보정      : 전략별로 예측 확률과 실제 적중률을 구간별로 맞춤
  7) 약한 칸 차단   : (전략 × 정/역 × 시간대) 칸 중 손익분기 아래인 곳은 발송 금지
  8) 오답 원인 태그 : 손절된 신호에 원인을 사후 기록

C1.0 변경점 (S1.1 대비)
  - 국내·미국 제거, 코인 전용
  - 재시작해도 진행 중 신호·하루 발송 수·쿨다운 유지 (DB에 저장)
  - 재시작할 때마다 통계가 감쇠되던 문제 수정 (날짜가 바뀐 만큼만 감쇠)
  - 시세 조회 실패 시 가짜 '시간청산' 손실이 기록되던 문제 수정 (다음 스캔으로 미룸)
  - 거래 없는 분을 채워서 15분·30분 수익률이 실제 시간과 맞게
  - 관찰 간격 15분 (60분 결과끼리 덜 겹치게), 패턴 적중률은 평소 적중률 쪽으로 축소
  - 유의 종목 제외, 하락 모멘텀에도 시장 필터, /blocked 표시 기준 통일

실행
  실전       : python coin_signal_bot.py
  시뮬레이션 : python coin_signal_bot.py --simulate --sim-days 3

환경 변수
  COIN_UNIVERSE=50              감시 종목 수 (기본 50)
  COIN_EXCLUDE_WARNING=1        유의 종목 제외 (기본 1)
  TELEGRAM_TOKEN                BotFather에서 받은 토큰
  TELEGRAM_CHAT_ID              신호 받을 채팅방 ID (비워 두면 방에 아무 말이나 치면 ID를 알려 줌)
  DB_PATH                       DB 파일 경로 (기본 signalbot_COIN.db — 기존 S1.1 학습 그대로 이어짐)
  SET_<설정이름>=값             설정 덮어쓰기 (예: SET_RR=2.0)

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
from datetime import datetime, timedelta
from zoneinfo import ZoneInfo
from http.server import BaseHTTPRequestHandler, HTTPServer

import requests

VERSION = "C1.0"
KST = ZoneInfo("Asia/Seoul")
log = logging.getLogger("coinbot")

# ─────────────────────────────────────────────────────────────
# 설정
# ─────────────────────────────────────────────────────────────
CFG = {
    "SCAN_SEC": 60,                # 스캔 주기(초)
    "UNIVERSE_SIZE": int(os.getenv("COIN_UNIVERSE", 50)),
    "UNIVERSE_REFRESH_MIN": 10,    # 종목군 갱신 주기(분)
    "HORIZON_MIN": 60,             # 신호 유효 시간(분)
    "STOP_MIN_PCT": 1.0,           # 최소 손절폭(%)
    "STOP_MAX_PCT": 4.0,           # 최대 손절폭(%)
    "STOP_ATR_MULT": 1.5,          # 손절폭 = 1분봉 ATR × 배수
    "RR": 1.5,                     # 목표폭 = 손절폭 × RR
    "COST": 0.15,                  # 왕복 비용(%) — 수수료+슬리피지
    "EDGE": 0.03,                  # 손익분기 대비 최소 우위
    "MIN_SAMPLES": 20,             # 패턴이 판단에 쓰이려면 필요한 표본
    "PAT_STRAT_MIN_N": 40,         # '패턴' 전략 후보가 되려면 필요한 패턴 표본
    "PAT_SHRINK": 20.0,            # 패턴 적중률을 평소 적중률 쪽으로 당기는 세기
    "STRAT_MIN_N": 20,             # 전략이 발송 자격을 얻는 그림자 표본
    "STRAT_KILL_N": 40,            # 전략 폐기 판단 최소 표본
    "BLOCK_MIN_N": 15,             # 약한 칸 차단 최소 표본
    "BLOCK_MARGIN": 0.05,          # 손익분기 - 이 값보다 낮으면 차단
    "FLIP_MARGIN": 0.03,           # 역방향이 이만큼 더 좋으면 역신호 모드
    "OBS_EVERY_MIN": 15,           # 종목별 관찰·그림자 기록 간격(분)
    "MAX_TAGS_IN_PATTERN": 3,      # 패턴 조합 최대 태그 수
    "MAX_SIGNALS_DAY": 12,         # 하루 최대 발송 수
    "SYMBOL_COOLDOWN_MIN": 60,     # 같은 종목 재발송 간격(분)
    "SEND_SHORT": 1,               # 하락 신호(보유 시 매도·매수 금지)도 보낼지
    "DAILY_DECAY": 0.98,           # 하루마다 과거 통계 가중치 감쇠
    "STALE_MIN": 10,               # 마지막 봉이 이보다 오래되면 그 종목은 이번 스캔에서 건너뜀
}
for _k, _v in list(CFG.items()):
    _env = os.getenv("SET_" + _k)
    if _env is not None:
        CFG[_k] = type(_v)(_env)

PROXY = "KRW-BTC"                 # 시장 대표 지표
EXCLUDE_COIN = ("KRW-USDT", "KRW-USDC", "KRW-USD1")


# ─────────────────────────────────────────────────────────────
# 유틸
# ─────────────────────────────────────────────────────────────
def _tk(t):
    """datetime → 봉 키 'YYYYMMDDHHMM'"""
    return t.strftime("%Y%m%d%H%M")


def _pk(key):
    return datetime.strptime(key, "%Y%m%d%H%M")


def add_min(key, m):
    return _tk(_pk(key) + timedelta(minutes=m))


def price_step(p, digits=4):
    """유효숫자 4자리 기준 가격 단위"""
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
# 데이터 소스
#   봉: {"t": "YYYYMMDDHHMM"(KST), "o","h","l","c","v"} — 완성된 봉만, 시간순, 빈 분은 채움
#   bars()가 None이면 조회 실패 (채점을 미룸)
# ─────────────────────────────────────────────────────────────
def fill_gaps(out):
    """거래 없는 분을 직전 종가·거래량 0인 봉으로 채움 → 'N분 전' 계산이 실제 시간과 맞게"""
    if not out:
        return out
    filled = [out[0]]
    for b in out[1:]:
        prev = filled[-1]
        t = add_min(prev["t"], 1)
        n = 0
        while t < b["t"] and n < 300:
            pc = prev["c"]
            filled.append({"t": t, "o": pc, "h": pc, "l": pc, "c": pc, "v": 0.0})
            t = add_min(t, 1)
            n += 1
        filled.append(b)
    return filled[-200:]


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
        if not krw:
            return []
        tick = self._get("/ticker", {"markets": ",".join(krw)}) or []
        if not isinstance(tick, list):
            return []
        tick.sort(key=lambda x: x.get("acc_trade_price_24h", 0), reverse=True)
        return [t["market"] for t in tick[:size]]

    def bars(self, code):
        rows = self._get("/candles/minutes/1", {"market": code, "count": 200})
        if not isinstance(rows, list) or not rows:
            return None
        cur = _tk(self.now())
        out = []
        for r in reversed(rows):
            try:
                k = r["candle_date_time_kst"].replace("-", "").replace("T", "").replace(":", "")[:12]
                if k >= cur:
                    continue
                out.append({"t": k, "o": float(r["opening_price"]), "h": float(r["high_price"]),
                            "l": float(r["low_price"]), "c": float(r["trade_price"]),
                            "v": float(r["candle_acc_trade_volume"])})
            except (KeyError, ValueError):
                continue
        # 마지막 거래 이후 지금까지 빈 분도 채움
        if out:
            last_full = add_min(cur, -1)
            if out[-1]["t"] < last_full:
                out.append(dict(out[-1], t=last_full, o=out[-1]["c"], h=out[-1]["c"], l=out[-1]["c"], v=0.0))
        return fill_gaps(out)

    def name(self, code):
        return "%s(%s)" % (self.names.get(code, code), code.replace("KRW-", ""))


class SimData:
    """가짜 시세 — 평균회귀 + 단기 모멘텀 + 거래량 폭발 + 시장 공통 요인. 로직 검증용."""

    def __init__(self, days=3, n_sym=30, seed=7):
        self.rng = random.Random(seed)
        self.syms = ["SIM%02d" % i for i in range(n_sym)]
        self.all = self.syms + [PROXY]
        base = [0.5, 150, 3000, 900000, 140000000]
        self.st = {s: {"p": self.rng.choice(base) * self.rng.uniform(0.8, 1.2), "num": 0.0, "den": 0.0,
                       "pr": 0.0, "surge": 0} for s in self.all}
        self.hist = {s: [] for s in self.all}
        self.mk = 0.0
        self.clock = datetime(2026, 11, 2, 0, 0, tzinfo=KST)
        self.end = self.clock + timedelta(days=days)
        self.fail_rate = 0.01                       # 조회 실패 흉내 (채점 미룸 검증)

    def _gen(self, t):
        rng = self.rng
        self.mk = self.mk * 0.2 + rng.gauss(0, 0.04)
        k = _tk(t)
        for s in self.all:
            st = self.st[s]
            if s != PROXY and rng.random() < 0.006:
                st["surge"] = rng.randint(5, 20)
            surge = st["surge"] > 0
            st["surge"] = max(0, st["surge"] - 1)
            p = st["p"]
            vw = st["num"] / st["den"] if st["den"] else p
            dev = (p - vw) / vw
            beta = 0.0 if s == PROXY else 1.0
            r = (-0.06 * dev + 0.15 * st["pr"] + beta * self.mk / 100
                 + (0.0008 if surge and st["pr"] > 0 else 0)
                 + rng.gauss(0, 0.0018 * (1.6 if surge else 1)))
            o, c = p, max(1e-6, p * (1 + r))
            h = max(o, c) * (1 + abs(rng.gauss(0, 0.0007)))
            l = min(o, c) * (1 - abs(rng.gauss(0, 0.0007)))
            v = max(1.0, rng.lognormvariate(8, 0.5) * (4 if surge else 1))
            st["num"] = st["num"] * 0.995 + (h + l + c) / 3 * v
            st["den"] = st["den"] * 0.995 + v
            st["pr"], st["p"] = r, c
            self.hist[s].append({"t": k, "o": o, "h": h, "l": l, "c": c, "v": v})
            if len(self.hist[s]) > 3000:
                del self.hist[s][:1000]

    def now(self):
        return self.clock

    def sleep(self, sec):
        self._gen(self.clock)
        self.clock += timedelta(minutes=1)

    def finished(self):
        return self.clock >= self.end

    def universe(self, size):
        return sorted(self.syms, key=lambda s: sum(b["c"] * b["v"] for b in self.hist[s][-60:]), reverse=True)[:size]

    def bars(self, code):
        if self.rng.random() < self.fail_rate:
            return None
        return self.hist.get(code, [])[-200:]

    def name(self, code):
        return "가상코인%s" % code[3:]


# ─────────────────────────────────────────────────────────────
# 피처 & 상황 태그
# ─────────────────────────────────────────────────────────────
def compute_features(bars, mbars):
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
    if gain == 0 and loss == 0:
        rsi = 50.0                                   # 거래 없이 가격이 멈춰 있으면 중립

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
            "bucket": bucket(bars[-1]["t"])}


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
    "시장상승": "비트코인이 15분간 상승",
    "시장하락": "비트코인이 15분간 하락",
    "시장보합": "비트코인 흐름은 잠잠",
    "연속양봉": "1분봉 4개 이상 연속 상승",
    "연속음봉": "1분봉 4개 이상 연속 하락",
}
MARKET_NOTE = "기준가=약 3시간 전 가격, 시장 지표=비트코인"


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


def resolve_dir(rec, d, bars, now_key, horizon, cost):
    """rec의 방향 d 결과. 미결이면 None, 결정되면 [win, ret%, how]. 같은 봉에서 둘 다 닿으면 손절 우선(보수적).
    시간청산은 유효 시간 끝 봉이 실제로 들어왔을 때만 (조회 누락으로 진입가 청산되는 것 방지)."""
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
                return [False, -(S + cost), "손절"]
            if b["h"] >= E * (1 + T / 100):
                return [True, T - cost, "목표"]
        else:
            if b["h"] >= E * (1 + S / 100):
                return [False, -(S + cost), "손절"]
            if b["l"] <= E * (1 - T / 100):
                return [True, T - cost, "목표"]
    if now_key > end and last is not None and last["t"] >= add_min(end, -5):
        r = (last["c"] / E - 1) * 100 * (1 if d == "L" else -1) - cost
        return [r > 0, r, "시간청산"]
    return None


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
STRATS = ("모멘텀", "평균회귀", "돌파", "패턴")


class CoinBot:
    def __init__(self, data, db_path, simulate=False):
        self.data = data
        self.simulate = simulate
        self.tgm = Telegram(self, enabled=not simulate)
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
        # 재시작해도 이어지는 런타임 상태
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
        if self.pending:
            log.info("이전 실행의 미결 신호 %d건을 이어서 채점해요.", len(self.pending))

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

    # 공통 계산
    @staticmethod
    def levels(f):
        s = min(CFG["STOP_MAX_PCT"], max(CFG["STOP_MIN_PCT"], CFG["STOP_ATR_MULT"] * f["atr"]))
        return s, s * CFG["RR"]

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
        mode = "역" if (s != "패턴" and n >= CFG["STRAT_MIN_N"]
                       and m_flip > m_norm + CFG["FLIP_MARGIN"]) else "정"
        best = m_flip if mode == "역" else m_norm
        killed = n >= CFG["STRAT_KILL_N"] and best < 0.5 - 0.03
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

    def cell_blocked(self, s, mode, bkt, be):
        key = "%s|%s|%s" % (s, mode, bkt)
        return self.cell.n(key) >= CFG["BLOCK_MIN_N"] and self.cell.mean(key) < be - CFG["BLOCK_MARGIN"]

    def pat_rate(self, key, d):
        """패턴 적중률을 평소 적중률(기준선) 쪽으로 당김 — 조합이 많아 우연히 높게 나온 패턴을 걸러냄"""
        base = self.pat.mean("_전체|" + d)
        r = self.pat.d.get(key)
        if not r:
            return base
        k = CFG["PAT_SHRINK"]
        return (r[0] + base * k) / (r[0] + r[1] + k)

    def pattern_evidence(self, tags, d, min_n=None):
        """표본이 충분한 것 중 가장 구체적인 단계의 패턴들만 표본 가중 평균. (평균, Thompson으로 고른 대표 패턴)"""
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

    @staticmethod
    def rule_candidates(f):
        out = []
        if f["volr"] >= 1.8 and f["ret15"] >= 1.0 and f["vdev"] > 0 and f["mret15"] > -0.3:
            out.append(("모멘텀", "L"))
        if f["volr"] >= 1.8 and f["ret15"] <= -1.0 and f["vdev"] < 0 and f["mret15"] < 0.3:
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

    # 하루 경계 (KST 자정)
    def new_day(self, day):
        prev = self.day
        if prev:
            self.tg("📮 일일 리포트 (%s)\n%s\n\n%s" % (prev, self.cmd_today(), self.cmd_stats()))
            gap = max(1, (datetime.strptime(day, "%Y-%m-%d") - datetime.strptime(prev, "%Y-%m-%d")).days)
            for st in (self.pat, self.strat, self.cell, self.calib):
                st.decay(CFG["DAILY_DECAY"] ** gap)       # 꺼져 있던 날수만큼만 감쇠
        self.day = day
        self.state["_day"] = day
        self.sent_today = 0
        self.last_sent = {}
        self.save()
        log.info("새 날짜 %s", day)

    # 채점
    def process_pending(self, bars_by, now_key):
        keep = []
        H, C = CFG["HORIZON_MIN"], CFG["COST"]
        for rec in self.pending:
            bars = bars_by.get(rec["code"])
            if not bars:                               # 조회 실패 → 다음 스캔에서 다시
                keep.append(rec)
                continue
            done = True
            for d in rec["dirs"]:
                if rec["res"].get(d) is not None:
                    continue
                r = resolve_dir(rec, d, bars, now_key, H, C)
                if r is None:
                    done = False
                else:
                    rec["res"][d] = r
            if rec["kind"] == "sent" and rec["res"].get(rec["dir"]) is not None and not rec.get("closed"):
                self.close_sent(rec, bars)
            # 오래 미결이면(봇이 오래 꺼져 있었음 등) 학습하지 않고 버림
            if not done and now_key > add_min(rec["t0"], H + 180):
                if rec["kind"] == "sent" and not rec.get("closed"):
                    self.db.execute("UPDATE signals SET result=?, how=? WHERE id=?", ("무효", "데이터 누락", rec["id"]))
                    self.db.commit()
                continue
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
        end = add_min(rec["t0"], CFG["HORIZON_MIN"])
        mb = [b for b in self.mbars if rec["t0"] < b["t"] <= end]
        if mb and rec.get("m0"):
            mmove = (mb[-1]["c"] / rec["m0"] - 1) * 100
            if mmove * sign < -0.4:
                causes.append("비트코인이 반대로 움직임(%+.1f%%)" % mmove)
        after = [b for b in bars if rec["t0"] < b["t"] <= end]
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
            head = "📈 [매수 신호]"
        else:
            stop, tgt = round_price(E * (1 + c["S"] / 100), "up"), round_price(E * (1 - c["T"] / 100), "down")
            head = "📉 [하락 신호] (보유 시 매도 · 신규 매수 금지)"
        pro, con = self.explain(c["tags"], d)
        sg, tg = ("-", "+") if d == "L" else ("+", "-")
        lines = [
            "%s %s" % (head, c["name"]),
            "진입 %s | 손절 %s(%s%.1f%%) | 목표 %s(%s%.1f%%)" % (fmt(E), fmt(stop), sg, c["S"], fmt(tgt), tg, c["T"]),
            "예상 적중률 %.0f%% (손익분기 %.0f%%) | 유효 %d분" % (c["p"] * 100, c["be"] * 100, CFG["HORIZON_MIN"]),
            "전략: %s · %s" % (c["strat"], "역신호(반대로 뒤집음)" if c["mode"] == "역" else "정방향"),
        ]
        if c["strat"] == "평균회귀":
            lines.append("🔄 평균회귀: 평균에서 %s으로 과하게 벗어나 되돌림 예상 (VWAP %+.1f%%, Z %+.1f)"
                         % ("아래" if f["vdev"] < 0 else "위", f["vdev"], f["z20"]))
        lines += ["✅ 유리: " + p for p in pro]
        lines += ["⚠️ 불리: " + x for x in con]
        if c.get("pattern"):
            key = c["pattern"] + "|" + d
            lines.append("🔎 근거 패턴: %s (표본 %d, 보정 적중 %.0f%%)" % (c["pattern"], self.pat.n(key), self.pat_rate(key, d) * 100))
        lines.append("ℹ️ " + MARKET_NOTE)
        lines.append("※ 정보 제공용 신호예요. 매매 판단과 책임은 본인에게 있어요.")
        return "\n".join(lines), E, stop, tgt

    # 스캔
    def scan(self):
        now = self.data.now()
        day = now.strftime("%Y-%m-%d")
        with self.lock:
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
            stale = add_min(now_key, -CFG["STALE_MIN"])
            for code in self.universe:
                bars = bars_by.get(code)
                if not bars or bars[-1]["t"] < stale:
                    continue
                self.scan_symbol(code, bars, now)
            self.update_states()
            if time.time() - self.last_save > 300:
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
        base = {"code": code, "t0": f["t"], "E": f["c"], "S": S, "T": T, "res": {},
                "m0": self.mbars[-1]["c"] if self.mbars else None,
                "v0": sum(b["v"] for b in bars[-5:]) / 5}
        every = CFG["OBS_EVERY_MIN"]

        # 1) 관찰 기록 → 패턴 학습 재료
        if self._mins_since(self.last_obs, code, now) >= every:
            self.last_obs[code] = now
            self.pending.append(dict(base, kind="obs", tags=tags, dirs=["L", "S"]))

        # 2) 전략 후보
        cands = list(self.rule_candidates(f))
        for d in ("L", "S"):
            _, bp = self.pattern_evidence(tags, d, CFG["PAT_STRAT_MIN_N"])
            if bp and self.pat_rate(bp + "|" + d, d) >= be + CFG["EDGE"]:
                cands.append(("패턴", d))

        best = None
        for s, d0 in cands:
            mode, active, n = self.strat_mode(s)
            deff = opp(d0) if mode == "역" else d0
            mkey = s + ("|역" if mode == "역" else "|정")
            if s == "패턴":
                p_pat, bp = self.pattern_evidence(tags, deff, CFG["PAT_STRAT_MIN_N"])
            else:
                p_pat, bp = self.pattern_evidence(tags, deff)
            p_strat = self.strat.mean(mkey)
            if s == "패턴" and bp:
                p_raw = self.pat_rate(bp + "|" + deff, deff)
            elif p_pat is not None:
                p_raw = 0.5 * p_strat + 0.5 * p_pat
            else:
                p_raw = p_strat
            # 그림자 신호 — 발송 여부와 무관하게 전략을 계속 채점
            sk = code + "|" + s
            if self._mins_since(self.last_shadow, sk, now) >= every:
                self.last_shadow[sk] = now
                self.pending.append(dict(base, kind="shadow", strat=s, d0=d0, deff=deff,
                                         praw=p_raw, bucket=f["bucket"], dirs=["L", "S"]))
            p = self.calibrate(p_raw, s)
            if not (active and n >= CFG["STRAT_MIN_N"]):
                continue
            if deff == "S" and not CFG["SEND_SHORT"]:
                continue
            if self.cell_blocked(s, mode, f["bucket"], be) or p < be + CFG["EDGE"]:
                continue
            if s == "평균회귀" and p_pat is not None and p_pat < be:
                continue                     # 회귀 신호는 패턴 통계와 종합검증 통과해야 발송
            score = self.strat.sample(mkey) + (p - be)
            if not best or score > best["score"]:
                best = {"score": score, "strat": s, "mode": mode, "dir": deff, "p": p, "be": be,
                        "pattern": bp, "S": S, "T": T, "f": f, "tags": tags, "code": code,
                        "name": self.data.name(code)}

        if not best or self.paused or self.sent_today >= CFG["MAX_SIGNALS_DAY"]:
            return
        if self._mins_since(self.last_sent, code, now) < CFG["SYMBOL_COOLDOWN_MIN"]:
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
        self.pending.append(dict(base, kind="sent", id=cur.lastrowid, dir=c["dir"], dirs=[c["dir"]], name=c["name"]))
        self.last_sent[c["code"]] = now
        self.sent_today += 1
        self.tg(text)
        if not self.simulate:
            self.save()                         # 발송 직후 저장 → 바로 재시작돼도 결과 채점 유지

    # 명령어 응답
    def cmd_stats(self):
        rows = self.db.execute("SELECT result, ret, strat, dir, cause, day FROM signals "
                               "WHERE result IN ('적중','실패')").fetchall()
        if not rows:
            return "아직 채점된 신호가 없어요. (그림자 신호로 학습 중)"

        def summ(rs):
            n = len(rs)
            w = sum(1 for r in rs if r[0] == "적중")
            tot = sum(r[1] for r in rs)
            return "%d건 · 적중 %.0f%% · 평균 %+.2f%% · 누적 %+.1f%%" % (n, w / n * 100, tot / n, tot)

        out = ["📊 발송 신호 성적 (비용 %.2f%% 반영)" % CFG["COST"], "전체: " + summ(rows)]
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
            if res in ("적중", "실패"):
                st = "%s %+.2f%%" % (res, r)
            else:
                st = res or "진행 중"
            out.append("%s:%s %s %s(%s) %s" % (t[8:10], t[10:12], name, "매수" if d == "L" else "하락", s, st))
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
        rows = self.db.execute("SELECT result FROM signals WHERE mode='역' AND result IN ('적중','실패')").fetchall()
        if rows:
            w = sum(1 for r in rows if r[0] == "적중")
            out.append("역신호 발송 성적: %d건 중 %d건 적중 (%.0f%%)" % (len(rows), w, w / len(rows) * 100))
        return "\n".join(out)

    def cmd_patterns(self):
        mn = CFG["MIN_SAMPLES"]
        items = sorted(((self.pat_rate(k, k.rsplit("|", 1)[1]), r[3], k, self.pat.avg_ret(k))
                        for k, r in self.pat.d.items() if r[3] >= mn and not k.startswith("_")),
                       reverse=True)
        if not items:
            return "아직 표본 %d개를 넘은 패턴이 없어요." % mn
        out = ["🔎 상위 패턴 (보정 적중률 · 전체 %d개 중 표본 충분 %d개)" % (len(self.pat.d), len(items))]
        for m, n, key, ar in items[:8]:
            p, d = key.rsplit("|", 1)
            out.append("· %s → %s | 적중 %.0f%% · 평균 %+.2f%% · 표본 %d" % (p, "매수" if d == "L" else "하락", m * 100, ar, n))
        return "\n".join(out)

    def cmd_blocked(self):
        # 실제 차단은 신호마다 손익분기 기준. 표시는 손절폭이 최소일 때(가장 엄격한) 손익분기로 판단
        be = breakeven(CFG["STOP_MIN_PCT"], CFG["STOP_MIN_PCT"] * CFG["RR"])
        out = []
        for key, r in self.cell.d.items():
            if self.cell_blocked(*key.split("|"), be):
                s, mo, b = key.split("|")
                out.append("· %s / %s / %s — 적중 %.0f%% (표본 %d)" % (s, "정방향" if mo == "정" else "역방향", b,
                                                                  self.cell.mean(key) * 100, r[3]))
        head = "🚫 차단된 칸 (손익분기 %.0f%% 기준)" % (be * 100)
        return (head + "\n" + "\n".join(out)) if out else "차단된 칸이 없어요."

    def command(self, cmd):
        if cmd in ("/start", "/help"):
            return ("코인 신호봇 %s\n"
                    "/stats 적중 통계  /today 오늘 신호\n/strategy 전략 상태  /flip 역신호 현황\n"
                    "/patterns 상위 패턴  /blocked 차단된 칸\n/pause · /resume 발송 중지·재개" % VERSION)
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
        self.tgm.send("🤖 코인 신호봇 %s 시작 — /help" % VERSION)
        while True:
            try:
                self.scan()
            except Exception as e:
                log.exception("스캔 오류: %s", e)
            # 다음 분 +2초에 스캔 (직전 1분봉이 확정된 뒤)
            now = datetime.now()
            time.sleep(max(5, CFG["SCAN_SEC"] - now.second + 2))

    def run_sim(self):
        log.info("시뮬레이션 시작")
        while not self.data.finished():
            self.scan()
            self.data.sleep(60)
        self.save()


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
    ap.add_argument("--sim-days", type=int, default=3)
    ap.add_argument("--quiet", action="store_true", help="시뮬레이션 중 개별 메시지 출력 생략")
    args = ap.parse_args()
    logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(message)s")

    if args.simulate:
        db = "signalbot_sim_COIN.db"
        if os.path.exists(db):
            os.remove(db)
        bot = CoinBot(SimData(days=args.sim_days), db, simulate=True)
        bot.tgm.quiet = args.quiet
        bot.run_sim()
        bot.tgm.quiet = False
        for cmd in ("/stats", "/strategy", "/flip", "/blocked"):
            print(bot.command(cmd))
            print("═" * 40)
    else:
        threading.Thread(target=start_health_server, daemon=True).start()
        bot = CoinBot(UpbitData(), os.getenv("DB_PATH", "signalbot_COIN.db"))
        bot.run_live()


if __name__ == "__main__":
    main()
