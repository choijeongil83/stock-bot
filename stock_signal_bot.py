#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
통합 신호봇 M1.5 — 코인(업비트 15분봉) + 국내·미국 주식(일봉 스윙)을 한 프로그램에서

  🪙 코인  : 15분마다 분석, 24시간 발송. 목표 +5~10%, 손절 −2.5~5%, 최대 24시간 보유
  🇰🇷 국내 : 15:45 장 마감 후 분석 → 퇴근 후 확인 → 다음 날 09:00 예약 매수
  🇺🇸 미국 : 뉴욕 16:40(한국 아침 6~7시) 분석 → 아침에 확인 → 그날 밤 예약 매수
             주식은 목표 +6~10%, 손절 −3~5%, 최대 7거래일, 매수 상한 = 종가 +2%

학습 구조 (시장마다 따로 학습)
  관찰 후 발송 · 패턴 학습 · 전략×방향별 역신호 · 평균 수익 기준 폐기/복귀 · 확률 보정 ·
  약한 칸 차단 · 과매도 반등 조건 자동 조정(앞 기간 학습 → 처음 보는 뒤 기간 검증) · 켤 때 사전 학습

M1.5 변경점
  - 코인 감시 종목 50 → 100개 (사전 학습 후보 80 → 120개)
  - 과매도 반등 2단계: 조정된 깐깐한 조건 = '평균회귀', 그보다 느슨한 기본 조건(RSI ≤ 32 · 급락)만
    걸리면 '반등' 전략으로 따로 학습해서 항상 '약' 신호로 발송. 업데이트 후 처음 켤 때 한 번 다시 사전 학습

M1.3 변경점
  - 관심 알림을 정식 매수 신호로 통합 + 하루 한도 100건 (같은 양식·종목 쿨다운, 성적은 '학습 중 신호'로 따로 집계)

M1.2 변경점
  - 코인 👀 관심 알림: 매수 조건은 걸렸는데 아직 검증(표본·수익)이 부족한 경우도 '검증 전' 표시로 보냄
    (이미 손해로 확인된 조건은 제외, 성적은 /stats 에서 따로 집계, 끄려면 SET_SEND_WATCH=0)
  - /status : 마지막 분석 시각·오늘 걸린 조건 수·안 보낸 이유를 한눈에

M1.1 변경점
  - DB_DIR 하나로 모든 DB·KIS 토큰 저장 위치 지정 (클라우드 영구 디스크용)
  - 주식: 장 마감 직후 일봉이 늦게 올라와도 그날을 건너뛰지 않고 최대 90분간 다시 시도
  - 미국 분석 16:40으로 늦춤 + 기준일 명시해서 당일 봉 누락 방지
  - 거의 사라진 패턴 기록 자동 정리(저장 속도), DB 동시 접근 안정화(WAL)

M1.0 변경점
  - 코인 C2.2 + 주식 D1.0 통합 (텔레그램 봇 하나, 명령어 뒤에 시장 이름: /stats 코인, /stats 국내)
  - 발송 조건에 '예상 평균 수익 > 0' 추가 — 적중률만 손익분기를 넘고 실제론 손해인 신호를 걸러냄
    (기간 만료·갭 청산은 목표만큼 못 벌어서 적중률만으론 부족했음)
  - 코인 DB·학습·조정 결과는 C2.2 것을 그대로 이어서 씀 (signalbot_COIN15.db)

실행
  실전       : python signal_bot.py
  시뮬레이션 : python signal_bot.py --simulate coin   /   --simulate stock

환경 변수
  DB_DIR=/var/data              DB·토큰 저장 폴더 (Render 영구 디스크 경로 등, 기본: 현재 폴더)
  MARKETS=COIN,KR,US            켤 시장 (기본: 코인 + KIS 키가 있으면 국내·미국)
  TELEGRAM_TOKEN, TELEGRAM_CHAT_ID
  KIS_APP_KEY, KIS_APP_SECRET   한국투자증권 Open API (국내·미국에 필요)
  KIS_MOCK=1                    모의투자 서버
  COIN_UNIVERSE=50              코인 감시 종목 수
  COIN_EXCLUDE_WARNING=1        유의 종목 제외
  KR_WATCHLIST / US_WATCHLIST   주식 감시 목록 덮어쓰기
  COST_KR=0.25, COST_US=0.30    주식 왕복 비용(%)
  SET_<이름>=값                 코인 설정 덮어쓰기 (예전 방식 그대로, 예: SET_SEND_WEAK=0)
  SET_STOCK_<이름>=값           주식 설정 덮어쓰기 (예: SET_STOCK_HOLD_DAYS=5)

※ 정보 제공용 신호입니다. 매매 판단과 손익 책임은 사용자 본인에게 있습니다.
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
import argparse
import threading
import itertools
from datetime import datetime, timedelta, time as dtime
from zoneinfo import ZoneInfo
from http.server import BaseHTTPRequestHandler, HTTPServer

import requests

VERSION = "M1.5"
KST = ZoneInfo("Asia/Seoul")
log = logging.getLogger("signalbot")
DB_DIR = os.getenv("DB_DIR", ".")


def dpath(name):
    os.makedirs(DB_DIR, exist_ok=True)
    return name if os.path.isabs(name) else os.path.join(DB_DIR, name)
DN = {"L": "매수", "S": "하락"}
STRATS = ("모멘텀", "평균회귀", "반등", "돌파", "패턴")
SIDS = tuple("%s·%s" % (s, DN[d]) for s in STRATS for d in ("L", "S"))


def _override(cfg, *prefixes):
    for k, v in list(cfg.items()):
        for pre in prefixes:
            e = os.getenv(pre + k)
            if e is not None:
                cfg[k] = type(v)(e)
    return cfg


# 코인 설정
CC = _override({
    "UNIVERSE_SIZE": int(os.getenv("COIN_UNIVERSE", 100)),
    "UNIVERSE_REFRESH_MIN": 60,
    "HORIZON_MIN": 1440,
    "STOP_MIN_PCT": 2.5, "STOP_MAX_PCT": 5.0, "STOP_ATR_MULT": 2.5, "RR": 2.0,
    "COST": 0.15,
    "EDGE": 0.03,                  # 강한 신호: 적중률이 손익분기 + 이만큼
    "RET_EDGE": 0.3,               # 강한 신호: 예상 평균 수익이 이만큼(%) 이상
    "MIN_SAMPLES": 20, "PAT_STRAT_MIN_N": 40, "PAT_SHRINK": 20.0,
    "STRAT_MIN_N": 20, "STRAT_KILL_N": 40, "FLIP_MARGIN": 0.3,
    "BLOCK_MIN_N": 15, "BLOCK_MARGIN": 0.05,
    "OBS_EVERY_MIN": 60,
    "MAX_SIGNALS_DAY": 100, "SYMBOL_COOLDOWN_MIN": 120,
    "SEND_WEAK": 1, "SEND_SHORT": 0,
    "SEND_WATCH": 1,
    "DAILY_DECAY": 0.9,
    "ENTRY_SLIP_PCT": 1.5, "ENTRY_VALID_MIN": 120,
    "WARMUP_DAYS": 14, "WARMUP_POOL": 120,
    "TUNE_TRAIN_DAYS": 14, "TUNE_VAL_DAYS": 7, "TUNE_MIN_TRAIN": 40, "TUNE_MIN_VAL": 15,
    "RETUNE_DAYS": 7,
}, "SET_", "SET_COIN_")

# 주식 설정
SC = _override({
    "HOLD_DAYS": 7,
    "STOP_MIN_PCT": 3.0, "STOP_MAX_PCT": 5.0, "STOP_ATR_MULT": 1.0, "RR": 2.0,
    "ENTRY_SLIP_PCT": 2.0,
    "EDGE": 0.03, "RET_EDGE": 0.5,
    "SEND_WEAK": 1, "SEND_SHORT": 0,
    "MIN_SAMPLES": 30, "PAT_STRAT_MIN_N": 60, "PAT_SHRINK": 30.0,
    "STRAT_MIN_N": 30, "STRAT_KILL_N": 60, "FLIP_MARGIN": 0.5,
    "BLOCK_MIN_N": 20, "BLOCK_MARGIN": 0.05,
    "MAX_SIGNALS_DAY": 10, "SYMBOL_COOLDOWN_DAYS": 7,
    "DAILY_DECAY": 0.99,
    "HISTORY_DAYS": 730,
    "TUNE_VAL_DAYS": 120, "TUNE_MIN_TRAIN": 60, "TUNE_MIN_VAL": 25,
    "RETUNE_DAYS": 30,
    "KR_RANK_N": 30, "UNIVERSE_SIZE": 60,
}, "SET_STOCK_")


# ─────────────────────────────────────────────────────────────
# 공통 유틸
# ─────────────────────────────────────────────────────────────
def opp(d):
    return "S" if d == "L" else "L"


def patterns_of(tags, kmax=3):
    out = []
    for k in range(1, kmax + 1):
        for combo in itertools.combinations(tags, k):
            out.append("+".join(combo))
    return out


def day_diff(a, b):
    return (datetime.strptime(b, "%Y%m%d") - datetime.strptime(a, "%Y%m%d")).days


def dur(mins):
    h, m = divmod(int(mins), 60)
    return ("%d시간 %d분" % (h, m)) if h else ("%d분" % m)


def _f(x):
    return float(str(x).replace(",", "")) if x not in (None, "") else 0.0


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

    def shrunk_ret(self, key, k=10.0):
        """표본이 적으면 0 쪽으로 당긴 평균 수익"""
        r = self.d.get(key)
        return r[2] / (r[3] + k) if r else 0.0

    def sample(self, key):
        r = self.d.get(key) or [0, 0, 0, 0]
        return random.betavariate(r[0] + 1, r[1] + 1)

    def decay(self, f):
        for r in self.d.values():
            for i in range(4):
                r[i] *= f
        self.prune()

    def prune(self, min_n=0.5):
        """감쇠로 표본이 거의 0이 된 기록은 지움 (저장 파일이 끝없이 커지는 것 방지)"""
        for k in [k for k, r in self.d.items() if r[3] < min_n]:
            del self.d[k]


# ─────────────────────────────────────────────────────────────
# 텔레그램 (모든 시장이 한 봇·한 방 공유)
# ─────────────────────────────────────────────────────────────
class Telegram:
    def __init__(self, hub, enabled=True):
        self.hub = hub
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


# ─────────────────────────────────────────────────────────────
# 공통 학습기 (코인·주식 봇이 물려받음)
# ─────────────────────────────────────────────────────────────
class LearnerBase:
    key = label = flag = ""
    tag_desc = {}

    def _open_db(self, db_path, schema):
        self.db = sqlite3.connect(db_path, check_same_thread=False, timeout=30)
        self.db.execute("PRAGMA journal_mode=WAL")
        self.db.execute("CREATE TABLE IF NOT EXISTS kv (k TEXT PRIMARY KEY, v TEXT)")
        self.db.execute(schema)
        self.db.commit()
        self.pat = BetaStats(self._load("pat"))         # 패턴|방향
        self.strat = BetaStats(self._load("strat"))     # 전략·방향|정/역
        self.cell = BetaStats(self._load("cell"))       # 전략·방향|정/역|장세(시간대)
        self.calib = BetaStats(self._load("calib"))     # 전략·방향|확률 구간
        self.state = self._load("state") or {}
        self.why, self._watch, self.last_scan = {}, None, None

    def _load(self, k):
        row = self.db.execute("SELECT v FROM kv WHERE k=?", (k,)).fetchone()
        return json.loads(row[0]) if row else None

    def _save_kv(self, runtime):
        for k, obj in (("pat", self.pat.d), ("strat", self.strat.d), ("cell", self.cell.d),
                       ("calib", self.calib.d), ("state", self.state), ("runtime", runtime)):
            self.db.execute("REPLACE INTO kv VALUES (?,?)", (k, json.dumps(obj, ensure_ascii=False)))
        self.db.commit()

    def tg(self, text):
        if not self.quiet:
            self.send_raw("%s %s | %s" % (self.flag, self.label, text))

    def be(self, s, t):
        return (s + self.cost) / (t + s)

    def calibrate(self, p, sid):
        b = "%s|b%02d" % (sid, min(19, int(p * 20)))
        if self.calib.n(b) < 5:
            return p
        r = self.calib.d[b]
        return (r[0] + p * 15.0) / (r[0] + r[1] + 15.0)

    def strat_mode(self, sid):
        """평균 수익(비용 반영) 기준 — 손익비 2배에선 적중 40%도 흑자라 적중률로 자르면 안 됨"""
        c = self.c
        n = self.strat.n(sid + "|정")
        rn, rf = self.strat.avg_ret(sid + "|정"), self.strat.avg_ret(sid + "|역")
        mode = "역" if (not sid.startswith("패턴") and n >= c["STRAT_MIN_N"]
                       and rf > rn + c["FLIP_MARGIN"] and rf > 0) else "정"
        best = rf if mode == "역" else rn
        return mode, not (n >= c["STRAT_KILL_N"] and best < 0), n

    def update_states(self):
        for sid in SIDS:
            mode, active, n = self.strat_mode(sid)
            new = "폐기" if not active else ("역신호" if mode == "역" else "정상")
            old = self.state.get(sid)
            if old != new:
                self.state[sid] = new
                if old is not None and n >= self.c["STRAT_MIN_N"] and not self.learn_only:
                    self.tg("⚙️ 전략 상태 변경: %s  %s → %s (정 평균 %+.2f%% · 역 %+.2f%% · 표본 %d)"
                            % (sid, old, new, self.strat.avg_ret(sid + "|정"), self.strat.avg_ret(sid + "|역"), n))

    def cell_blocked(self, sid, mode, bkt, be):
        key = "%s|%s|%s" % (sid, mode, bkt)
        return self.cell.n(key) >= self.c["BLOCK_MIN_N"] and self.cell.mean(key) < be - self.c["BLOCK_MARGIN"]

    def pat_rate(self, key, d):
        base = self.pat.mean("_전체|" + d)
        r = self.pat.d.get(key)
        if not r:
            return base
        k = self.c["PAT_SHRINK"]
        return (r[0] + base * k) / (r[0] + r[1] + k)

    def pat_ret(self, key, d):
        base = self.pat.avg_ret("_전체|" + d)
        r = self.pat.d.get(key)
        if not r:
            return base
        k = self.c["PAT_SHRINK"]
        return (r[2] + base * k) / (r[3] + k)

    def pattern_evidence(self, tags, d, min_n=None):
        """(적중률, 평균 수익, 대표 패턴) — 표본 충분한 것 중 가장 구체적인 단계의 표본 가중 평균"""
        min_n = min_n or self.c["MIN_SAMPLES"]
        best, best_s, by_k = None, -1, {}
        for p in patterns_of(tags):
            key = p + "|" + d
            n = self.pat.n(key)
            if n < min_n:
                continue
            k = p.count("+") + 1
            w, sp, sr = by_k.get(k, (0.0, 0.0, 0.0))
            by_k[k] = (w + n, sp + self.pat_rate(key, d) * n, sr + self.pat_ret(key, d) * n)
            s = self.pat.sample(key)
            if s > best_s:
                best, best_s = p, s
        if not by_k:
            return None, None, None
        w, sp, sr = by_k[max(by_k)]
        return sp / w, sr / w, best

    def decide(self, f, tags, rules, S, T, base, shadow_ok, name):
        """후보 전략들을 채점하고 그림자 신호를 남긴 뒤, 발송할 만한 최고 후보를 돌려줌"""
        c = self.c
        be = self.be(S, T)
        cands = list(rules)
        for d in (("L", "S") if c["SEND_SHORT"] else ("L",)):
            _, _, bp = self.pattern_evidence(tags, d, c["PAT_STRAT_MIN_N"])
            if bp and self.pat_rate(bp + "|" + d, d) >= be and self.pat_ret(bp + "|" + d, d) >= c["RET_EDGE"]:
                cands.append(("패턴", d))
        best, self._watch = None, None
        why = self.why if not self.learn_only else {}

        def no(reason):
            why[reason] = why.get(reason, 0) + 1
        for s, d0 in cands:
            sid = "%s·%s" % (s, DN[d0])
            mode, active, n = self.strat_mode(sid)
            deff = opp(d0) if mode == "역" else d0
            mkey = sid + ("|역" if mode == "역" else "|정")
            p_pat, r_pat, bp = self.pattern_evidence(tags, deff, c["PAT_STRAT_MIN_N"] if s == "패턴" else None)
            p_strat, r_strat = self.strat.mean(mkey), self.strat.shrunk_ret(mkey)
            if s == "패턴" and bp:   # 패턴 하나만 고르면 운 좋은 패턴이 뽑히기 쉬워서 전략 전체 성적과 섞음
                p_raw = 0.5 * self.pat_rate(bp + "|" + deff, deff) + 0.5 * p_strat
                er = 0.5 * self.pat_ret(bp + "|" + deff, deff) + 0.5 * r_strat
            elif p_pat is not None:
                p_raw, er = 0.5 * p_strat + 0.5 * p_pat, 0.5 * r_strat + 0.5 * r_pat
            else:
                p_raw, er = p_strat, r_strat
            if shadow_ok(sid):
                self.pending.append(dict(base, kind="shadow", sid=sid, d0=d0, deff=deff, praw=p_raw,
                                         bucket=f["bucket"], dirs=["L", "S"]))
            p = self.calibrate(p_raw, sid)
            if deff == "S" and not c["SEND_SHORT"]:
                no("하락 방향(현물이라 안 보냄)")
                continue
            info = {"strat": s, "sid": sid, "mode": mode, "dir": deff, "p": p, "be": be, "er": er,
                    "pattern": bp, "S": S, "T": T, "f": f, "tags": tags, "name": name}
            if active and s != "패턴" and not (n >= c["STRAT_MIN_N"] and er < 0) and \
                    (not self._watch or er > self._watch["er"]):
                self._watch = dict(info, grade="관심", n=n)
            if not active:
                no("폐기된 전략(손해 확인)")
                continue
            if n < c["STRAT_MIN_N"]:
                no("학습 표본 부족")
                continue
            if self.cell_blocked(sid, mode, f["bucket"], be):
                no("이 시간대 성적 나쁨(차단)")
                continue
            if p < be:
                no("적중률 < 손익분기")
                continue
            if er < c["RET_EDGE"] / 2:
                no("예상 수익 부족")
                continue
            grade = "강" if (p >= be + c["EDGE"] and er >= c["RET_EDGE"] and s != "반등") else "약"
            if grade == "약" and not c["SEND_WEAK"]:
                no("약한 신호 꺼짐")
                continue
            if s in ("평균회귀", "반등") and p_pat is not None and p_pat < be:
                no("패턴 근거 부족")
                continue
            score = self.strat.sample(mkey) + (p - be) + er / 10 + (0.1 if grade == "강" else 0)
            if not best or score > best["score"]:
                best = dict(info, score=score, grade=grade)
        return best

    def learn(self, rec):
        res = rec["res"]
        if rec["kind"] == "obs":
            for d in ("L", "S"):
                if res[d][0] is None:
                    continue
                self.pat.add("_전체|" + d, res[d][0], res[d][1])
                for p in patterns_of(rec["tags"]):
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

    def explain(self, tags, d):
        base = self.pat.mean("_전체|" + d)
        pro, con = [], []
        for t in tags:
            key = t + "|" + d
            if t not in self.tag_desc or self.pat.n(key) < self.c["MIN_SAMPLES"]:
                continue
            lift = (self.pat.mean(key) - base) * 100
            if lift >= 4:
                pro.append((lift, "%s (평소보다 적중 %+.0f%%p)" % (self.tag_desc[t], lift)))
            elif lift <= -4:
                con.append((lift, "%s (평소보다 적중 %+.0f%%p)" % (self.tag_desc[t], lift)))
        pro.sort(reverse=True)
        con.sort()
        return [x for _, x in pro[:3]], [x for _, x in con[:2]]

    def clear_stats(self):
        for st in (self.pat, self.strat, self.cell, self.calib):
            st.d.clear()
        self.pending = [r for r in self.pending if r["kind"] == "sent"]
        for sid in SIDS:
            self.state.pop(sid, None)

    def buy_paths(self):
        return [s for s in SIDS if (s.endswith("매수") and self.state.get(s) == "정상")
                or (s.endswith("하락") and self.state.get(s) == "역신호")]

    # 공통 명령어
    def cmd_status(self):
        out = ["🩺 상태: %s" % ("조정·사전 학습 중" if self.busy else ("발송 중지됨" if self.paused else "정상 작동"))]
        out.append("마지막 분석: %s" % (self.last_scan.strftime("%m/%d %H:%M") if self.last_scan else "아직 없음"))
        if self.why:
            out.append("오늘 매수 후보를 안 보낸 이유:")
            out += ["· %s %d번" % kv for kv in sorted(self.why.items(), key=lambda x: -x[1])[:6]]
        else:
            out.append("오늘은 아직 매수 조건에 걸린 종목이 없어요.")
        out.append("매수로 이어지는 전략: " + (", ".join(self.buy_paths()) or "없음"))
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
        out.append("과매도 반등 조건: " + self.mr_text())
        out.append("매수로 이어지는 전략: " + (", ".join(self.buy_paths()) or "없음"))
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
        mn = self.c["MIN_SAMPLES"]
        items = sorted(((self.pat_ret(k, "L"), self.pat_rate(k, "L"), r[3], k) for k, r in self.pat.d.items()
                        if r[3] >= mn and not k.startswith("_") and k.endswith("|L")), reverse=True)
        if not items:
            return "아직 표본 %d개를 넘은 패턴이 없어요." % mn
        out = ["🔎 매수 상위 패턴 (보정 평균 수익순)"]
        for er, m, n, key in items[:8]:
            out.append("· %s | 평균 %+.2f%% · 적중 %.0f%% · 표본 %d" % (key[:-2], er, m * 100, n))
        return "\n".join(out)

    def cmd_blocked(self):
        c = self.c
        be = self.be(c["STOP_MIN_PCT"], c["STOP_MIN_PCT"] * c["RR"])
        out = []
        for key, r in self.cell.d.items():
            sid, mo, b = key.split("|")
            if self.cell_blocked(sid, mo, b, be):
                out.append("· %s / %s / %s — 적중 %.0f%% (표본 %d)" % (sid, "정방향" if mo == "정" else "역방향", b,
                                                                  self.cell.mean(key) * 100, r[3]))
        return ("🚫 차단된 칸 (손익분기 %.0f%% 기준)\n" % (be * 100) + "\n".join(out)) if out else "차단된 칸이 없어요."


# ═════════════════════════════════════════════════════════════
# 🪙 코인 (업비트 15분봉)
# ═════════════════════════════════════════════════════════════
BAR = 15
PROXY = "KRW-BTC"
EXCLUDE_COIN = ("KRW-USDT", "KRW-USDC", "KRW-USD1")


def _tk(t):
    return t.strftime("%Y%m%d%H%M")


def _pk(key):
    return datetime.strptime(key, "%Y%m%d%H%M").replace(tzinfo=KST)


def add_min(key, m):
    return _tk(_pk(key) + timedelta(minutes=m))


def floor_bar(dt):
    return dt.replace(minute=dt.minute - dt.minute % BAR, second=0, microsecond=0)


def coin_round(p, mode="near"):
    step = 10 ** (math.floor(math.log10(p)) - 3) if p > 0 else 1
    f = {"down": math.floor, "up": math.ceil}.get(mode, round)
    return round(f(p / step) * step, 8)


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
        need = days * 1440 // BAR + 120
        rows, to = [], None
        while len(rows) < need:
            params = {"market": code, "count": 200}
            if to:
                params["to"] = to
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


class CoinReplay:
    """과거 15분봉 재생 — 사전 학습·시뮬레이션"""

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


def coin_sim_hist(days, n_sym=40, seed=7):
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


def coin_features(bars, mbars):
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
    rsi = 50.0 if gain == 0 and loss == 0 else (100.0 if loss == 0 else 100 - 100 / (1 + gain / loss))
    day = bars[-96:]
    num = sum((b["h"] + b["l"] + b["c"]) / 3 * b["v"] for b in day)
    den = sum(b["v"] for b in day)
    vwap = num / den if den else last
    w = c[-20:]
    m20 = sum(w) / 20
    sd = math.sqrt(sum((x - m20) ** 2 for x in w) / 20) or 1e-12
    base = sum(v[-36:-4]) / 32
    trs = []
    for i in range(len(bars) - 14, len(bars)):
        b, pc = bars[i], bars[i - 1]["c"]
        trs.append(max(b["h"] - b["l"], abs(b["h"] - pc), abs(b["l"] - pc)) / pc * 100)
    dh = max(b["h"] for b in day)
    dl = min(b["l"] for b in day)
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
            "vwap": vwap, "vdev": (last / vwap - 1) * 100, "z20": (last - m20) / sd,
            "volr": (sum(v[-4:]) / 4) / base if base else 1.0, "atr": sum(trs) / len(trs),
            "pos24": (last - dl) / (dh - dl) if dh > dl else 0.5, "streak": streak, "mret": mret,
            "bucket": coin_bucket(bars[-1]["t"]), "turn": bars[-1]["c"] > bars[-1]["o"]}


COIN_TAGS = {
    "RSI과매도": "RSI가 25 아래로 과하게 팔린 상태", "RSI약세": "RSI 35 아래, 매도세 우위",
    "RSI과열": "RSI가 75 위로 과하게 오른 상태", "RSI강세": "RSI 65 위, 매수세 우위",
    "VWAP하단이탈": "24시간 평균 거래가격보다 4% 넘게 아래", "VWAP상단이탈": "24시간 평균 거래가격보다 4% 넘게 위",
    "VWAP근접": "24시간 평균 거래가격 근처", "Z급락": "최근 5시간 평균에서 크게 아래로 벗어남",
    "Z급등": "최근 5시간 평균에서 크게 위로 벗어남", "거래량폭발": "최근 1시간 거래량이 평소의 3배 이상",
    "거래량증가": "최근 1시간 거래량이 평소의 1.8배 이상", "거래량감소": "거래량이 평소의 절반 아래로 식음",
    "4시간급등": "4시간 동안 4% 넘게 상승", "4시간급락": "4시간 동안 4% 넘게 하락",
    "하루강세": "24시간 동안 8% 넘게 상승", "하루급등": "24시간 동안 20% 넘게 급등 — 과열 주의",
    "하루약세": "24시간 동안 8% 넘게 하락", "고가권": "24시간 범위의 최고가 부근", "저가권": "24시간 범위의 최저가 부근",
    "시장상승": "비트코인이 4시간 동안 1% 넘게 상승", "시장하락": "비트코인이 4시간 동안 1% 넘게 하락",
    "시장보합": "비트코인 흐름은 잠잠", "연속양봉": "15분봉 4개 이상 연속 상승", "연속음봉": "15분봉 4개 이상 연속 하락",
}


def coin_tags(f):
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


COIN_MR_DEFAULT = {"rsi": 32, "vdev": -5.0, "z": -2.2, "btc": -99.0, "volr": 0.0, "turn": 0}
COIN_MR_GRID = {"rsi": [32, 28, 25], "z": [-2.2, -2.6, -3.0], "vdev": [-5.0, -7.0, -10.0],
                "btc": [-99.0, -1.0, -0.3], "volr": [0.0, 2.0], "turn": [0, 1]}


def coin_mr_ok(f, p):
    return ((f["z20"] <= p["z"] or f["vdev"] <= p["vdev"]) and f["rsi"] <= p["rsi"]
            and f["mret"] > p["btc"] and f["volr"] >= p["volr"] and (not p["turn"] or f["turn"]))


def coin_mr_desc(p):
    parts = ["RSI ≤ %g" % p["rsi"], "(Z ≤ %g 또는 평균가 대비 ≤ %g%%)" % (p["z"], p["vdev"])]
    if p["btc"] > -50:
        parts.append("비트코인 4시간 > %+g%%" % p["btc"])
    if p["volr"] > 0:
        parts.append("거래량 ≥ %g배" % p["volr"])
    if p["turn"]:
        parts.append("직전 봉 양봉")
    return " · ".join(parts)


def coin_rules(f, mr):
    out = []
    if f["volr"] >= 1.8 and f["ret4h"] >= 3 and f["vdev"] > 0 and f["mret"] > -1:
        out.append(("모멘텀", "L"))
    if f["volr"] >= 1.8 and f["ret4h"] <= -3 and f["vdev"] < 0 and f["mret"] < 1:
        out.append(("모멘텀", "S"))
    if coin_mr_ok(f, mr):
        out.append(("평균회귀", "L"))
    elif coin_mr_ok(f, COIN_MR_DEFAULT):      # 조정된 조건엔 못 미치지만 기본 과매도 조건엔 걸림
        out.append(("반등", "L"))
    if (f["z20"] >= 2.2 or f["vdev"] >= 5) and f["rsi"] >= 70:
        out.append(("평균회귀", "S"))
    if f["pos24"] >= 0.95 and f["volr"] >= 1.5 and f["ret24h"] >= 5:
        out.append(("돌파", "L"))
    if f["pos24"] <= 0.05 and f["volr"] >= 1.5 and f["ret24h"] <= -5:
        out.append(("돌파", "S"))
    return out


def coin_levels(f):
    s = min(CC["STOP_MAX_PCT"], max(CC["STOP_MIN_PCT"], CC["STOP_ATR_MULT"] * f["atr"]))
    return s, s * CC["RR"]


class CoinBot(LearnerBase):
    key, label, flag = "COIN", "코인", "🪙"
    tag_desc = COIN_TAGS

    def __init__(self, data, db_path, send, simulate=False):
        self.c = CC
        self.cost = CC["COST"]
        self.data = self.live = data
        self.send_raw = send
        self.simulate = simulate
        self.learn_only = False
        self.quiet = False
        self.lock = threading.RLock()
        self._open_db(db_path, """CREATE TABLE IF NOT EXISTS signals (
            id INTEGER PRIMARY KEY AUTOINCREMENT, day TEXT, t TEXT, code TEXT, name TEXT,
            dir TEXT, strat TEXT, mode TEXT, entry REAL, stop REAL, target REAL, prob REAL,
            pattern TEXT, result TEXT, ret REAL, how TEXT, cause TEXT)""")
        try:
            self.db.execute("ALTER TABLE signals ADD COLUMN grade TEXT")
            self.db.commit()
        except sqlite3.OperationalError:
            pass
        rt = self._load("runtime") or {}
        self.pending = rt.get("pending", [])
        self.day = rt.get("day") or self.state.get("_day")
        self.sent_today = rt.get("sent_today", 0)
        self.watch_today = rt.get("watch_today", 0)
        self.last_watch = {}
        self.last_sent = {k: datetime.fromisoformat(v) for k, v in rt.get("last_sent", {}).items()}
        self.paused = rt.get("paused", False)
        self.mr = dict(COIN_MR_DEFAULT)
        self.mr.update(self.state.get("mr") or {})
        self.universe, self.uni_time = [], None
        self.last_obs, self.last_shadow = {}, {}
        self.mbars = []
        self.last_save = time.time()
        self.busy = False

    def mr_text(self):
        return coin_mr_desc(self.mr)

    def save(self):
        with self.lock:
            self._save_kv({"pending": self.pending, "day": self.day, "sent_today": self.sent_today,
                           "watch_today": self.watch_today, "last_sent": {k: v.isoformat() for k, v in self.last_sent.items()}, "paused": self.paused})
            self.last_save = time.time()

    def new_day(self, day):
        prev = self.day
        if prev:
            if not self.learn_only:
                self.tg("📮 일일 리포트 (%s)\n%s\n\n%s" % (prev, self.cmd_today(), self.cmd_stats()))
            gap = max(1, (datetime.strptime(day, "%Y-%m-%d") - datetime.strptime(prev, "%Y-%m-%d")).days)
            for st in (self.pat, self.strat, self.cell, self.calib):
                st.decay(CC["DAILY_DECAY"] ** gap)
        self.day = day
        self.state["_day"] = day
        self.sent_today = self.watch_today = 0
        self.why = {}
        if not self.learn_only and not self.simulate:
            self.save()

    def process_pending(self, bars_by, now_key):
        keep, C = [], CC["COST"]
        for rec in self.pending:
            bars = bars_by.get(rec["code"])
            expired = now_key > add_min(rec["end"], 360)
            if not bars:
                if expired:
                    self.drop(rec)
                else:
                    keep.append(rec)
                continue
            chk = rec.get("chk", rec["t0"])
            if bars[0]["t"] > add_min(chk, BAR):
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
            self.db.execute("UPDATE signals SET result='무효', how='데이터 누락' WHERE id=?", (rec["id"],))
            self.db.commit()

    def close_sent(self, rec, bars):
        rec["closed"] = True
        w, r, how, hit = rec["res"][rec["dir"]][:4]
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
            mm = (mb[-1]["c"] / rec["m0"] - 1) * 100
            if mm * sign < -1.5:
                causes.append("비트코인이 반대로 움직임(%+.1f%%)" % mm)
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

    def signal_message(self, c):
        f, d = c["f"], c["dir"]
        E = coin_round(f["c"])
        stop, tgt = coin_round(E * (1 - c["S"] / 100), "down"), coin_round(E * (1 + c["T"] / 100), "up")
        cap = coin_round(E * (1 + CC["ENTRY_SLIP_PCT"] / 100), "down")
        valid = (_pk(f["t"]) + timedelta(minutes=BAR + CC["ENTRY_VALID_MIN"])).strftime("%H:%M")
        pro, con = self.explain(c["tags"], d)
        lines = [
            "📈 [매수 신호%s] %s" % ("" if c["grade"] == "강" else " · 약", c["name"]),
            "진입 %s | 손절 %s(-%.1f%%) | 목표 %s(+%.1f%%)" % (coin_fmt(E), coin_fmt(stop), c["S"], coin_fmt(tgt), c["T"]),
            "⏱ 진입 조건: %s 이하일 때만 · %s까지만 · 최대 보유 %d시간" % (coin_fmt(cap), valid, CC["HORIZON_MIN"] // 60),
            "예상 적중률 %.0f%% (손익분기 %.0f%%) · 예상 평균 %+.1f%%%s" % (
                c["p"] * 100, c["be"] * 100, c["er"], {"강": "", "약": " — 약한 신호, 비중 작게"}.get(
                    c["grade"], " — 학습 중(표본 %d), 비중 작게" % c.get("n", 0))),
            "전략: %s · %s" % (c["strat"], "정방향" if c["mode"] == "정" else "역신호 — '%s' 조건이 계속 반대로 가서 뒤집음" % c["sid"]),
        ]
        if c["strat"] in ("평균회귀", "반등") and c["mode"] == "정":
            lines.append("🔄 과매도 반등: 평균가 대비 %+.1f%%, Z %+.1f" % (f["vdev"], f["z20"]))
        lines += ["✅ 유리: " + p for p in pro]
        lines += ["⚠️ 불리: " + x for x in con]
        if c.get("pattern"):
            key = c["pattern"] + "|" + d
            lines.append("🔎 근거 패턴: %s (표본 %d, 보정 적중 %.0f%%)" % (c["pattern"], self.pat.n(key), self.pat_rate(key, d) * 100))
        lines.append("💡 매수 후 업비트에 목표가 지정가 매도를 걸어 두세요.")
        lines.append("※ 정보 제공용 신호예요. 매매 판단과 책임은 본인에게 있어요.")
        return "\n".join(lines), E, stop, tgt

    @staticmethod
    def _mins_since(store, key, now):
        last = store.get(key)
        return 1e9 if last is None else (now - last).total_seconds() / 60

    def scan(self):
        with self.lock:
            now = self.data.now()
            day = now.strftime("%Y-%m-%d")
            if self.day != day:
                self.new_day(day)
            if not self.uni_time or (now - self.uni_time).total_seconds() >= CC["UNIVERSE_REFRESH_MIN"] * 60:
                u = self.data.universe(CC["UNIVERSE_SIZE"])
                if u:
                    self.universe, self.uni_time = u, now
            codes = set(self.universe) | {r["code"] for r in self.pending} | {PROXY}
            bars_by = {c: self.data.bars(c) for c in codes}
            self.mbars = bars_by.get(PROXY) or self.mbars
            self.process_pending(bars_by, _tk(now))
            stale = _tk(floor_bar(now) - timedelta(minutes=BAR * 3))
            for code in self.universe:
                bars = bars_by.get(code)
                if bars and bars[-1]["t"] >= stale:
                    self.scan_symbol(code, bars, now)
            self.update_states()
            if not self.learn_only:
                self.last_scan = now
            if not self.learn_only and not self.simulate and time.time() - self.last_save > 300:
                self.save()

    def scan_symbol(self, code, bars, now):
        f = coin_features(bars, self.mbars)
        if not f:
            return
        tags = coin_tags(f)
        S, T = coin_levels(f)
        base = {"code": code, "t0": f["t"], "end": add_min(f["t"], CC["HORIZON_MIN"]), "chk": f["t"],
                "E": f["c"], "S": S, "T": T, "res": {},
                "m0": self.mbars[-1]["c"] if self.mbars else None, "v0": sum(b["v"] for b in bars[-4:]) / 4}
        every = CC["OBS_EVERY_MIN"]
        if self._mins_since(self.last_obs, code, now) >= every:
            self.last_obs[code] = now
            self.pending.append(dict(base, kind="obs", tags=tags, dirs=["L", "S"]))

        def shadow_ok(sid):
            k = code + "|" + sid
            if self._mins_since(self.last_shadow, k, now) >= every:
                self.last_shadow[k] = now
                return True
            return False

        best = self.decide(f, tags, coin_rules(f, self.mr), S, T, base, shadow_ok, self.data.name(code))
        if self.learn_only or self.paused:
            return
        if self._mins_since(self.last_sent, code, now) < CC["SYMBOL_COOLDOWN_MIN"]:
            return
        if best and self.sent_today < CC["MAX_SIGNALS_DAY"]:
            best["code"] = code
            self.send_signal(best, base, now)
            return
        w = self._watch
        if not best and w and CC["SEND_WATCH"] and self.sent_today < CC["MAX_SIGNALS_DAY"]:
            w["code"] = code
            self.send_signal(w, base, now)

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

    # 사전 학습 · 조정
    def download(self, days):
        pool = self.live.universe(CC["WARMUP_POOL"])
        return {c: self.live.history(c, days) for c in pool + [PROXY]}, pool

    def warmup(self, hist=None, pool=None):
        if CC["WARMUP_DAYS"] <= 0 or self.state.get("_warm"):
            return
        if hist is None:
            log.info("[코인] 사전 학습: 과거 %d일 내려받는 중…", CC["WARMUP_DAYS"])
            hist, pool = self.download(CC["WARMUP_DAYS"])
        if not hist.get(PROXY):
            log.warning("[코인] 사전 학습 데이터를 못 받아서 건너뜀")
            return
        replay = CoinReplay(hist, pool, names=getattr(self.live, "names", {}))
        span = (replay.end - replay.clock).days
        with self.lock:
            q0, day0, sent0 = self.quiet, self.day, self.sent_today
            self.data, self.learn_only, self.quiet = replay, True, True
            try:
                while not replay.finished():
                    self.scan()
                    replay.sleep()
            finally:
                self.data, self.learn_only, self.quiet = self.live, False, q0
                self.uni_time = None
                if day0 == self.day:            # 실전 날짜 그대로면 오늘 발송 수 유지
                    self.sent_today = sent0
                elif not self.simulate:         # 사전 학습 끝난 날짜를 오늘로 맞춰 이중 감쇠 방지
                    self.day = self.state["_day"] = datetime.now(KST).strftime("%Y-%m-%d")
            self.state["_warm"] = datetime.now(KST).strftime("%Y-%m-%d")
            self.save()
        self.tg("📚 과거 %d일 15분봉으로 사전 학습을 마쳤어요.\n\n%s" % (span, self.cmd_strategy()))

    def reset_learning(self):
        with self.lock:
            self.clear_stats()
            self.state.pop("_warm", None)
            self.last_obs, self.last_shadow = {}, {}

    @staticmethod
    def _tune_rows(hist, pool):
        H, C = CC["HORIZON_MIN"] // BAR, CC["COST"]
        btc = hist[PROXY]
        bkeys = [b["t"] for b in btc]
        rows = []
        for code in pool:
            bars = hist.get(code) or []
            for i in range(100, len(bars) - H):
                j = bisect.bisect_right(bkeys, bars[i]["t"])
                f = coin_features(bars[max(0, i - 199):i + 1], btc[max(0, j - 17):j])
                if not f or f["rsi"] > COIN_MR_GRID["rsi"][0] or (
                        f["z20"] > COIN_MR_GRID["z"][0] and f["vdev"] > COIN_MR_GRID["vdev"][0]):
                    continue
                S, T = coin_levels(f)
                cl, r = bars[i]["c"], None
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
        gap, last, tr, va = CC["OBS_EVERY_MIN"], {}, [], []
        for code, t, f, r in rows:
            if t > val_end or not coin_mr_ok(f, p):
                continue
            lt = last.get(code)
            if lt and (_pk(t) - _pk(lt)).total_seconds() / 60 < gap:
                continue
            last[code] = t
            (tr if t < split else va).append(r)

        def st(x):
            return (len(x), sum(x) / len(x) if x else 0.0, sum(1 for v in x if v > 0) / len(x) if x else 0.0)
        return st(tr), st(va)

    def tune(self, hist=None, pool=None):
        tdays, vdays = CC["TUNE_TRAIN_DAYS"], CC["TUNE_VAL_DAYS"]
        if hist is None:
            log.info("[코인] 과매도 반등 조정: 과거 %d일 내려받는 중…", tdays + vdays + 1)
            hist, pool = self.download(tdays + vdays + 1)
        if not hist.get(PROXY):
            return hist, pool
        pool = [c for c in pool if hist.get(c)]
        val_end = add_min(hist[PROXY][-1]["t"], -CC["HORIZON_MIN"])
        split = add_min(val_end, -vdays * 1440)
        rows = self._tune_rows(hist, pool)
        res = []
        for vals in itertools.product(*COIN_MR_GRID.values()):
            p = dict(zip(COIN_MR_GRID.keys(), vals))
            (nt, rt, wt), (nv, rv, wv) = self._tune_eval(rows, p, split, val_end)
            res.append((rt, nt, wt, nv, rv, wv, p))
        base = self._tune_eval(rows, COIN_MR_DEFAULT, split, val_end)
        ranked = sorted([x for x in res if x[1] >= CC["TUNE_MIN_TRAIN"]], key=lambda x: -x[0])
        chosen = next((x for x in ranked[:3] if x[3] >= CC["TUNE_MIN_VAL"] and x[4] > 0), None)
        lines = ["🔧 과매도 반등(평균회귀·매수) 조건 조정", "학습 %d일 → 검증 %d일 (검증은 처음 보는 기간)" % (tdays, vdays),
                 "기본 조건: 학습 %d건 %+.2f%% | 검증 %d건 %+.2f%%" % (base[0][0], base[0][1], base[1][0], base[1][1]),
                 "학습 성적 상위:"]
        for rt, nt, wt, nv, rv, wv, p in ranked[:3]:
            lines.append("· %s\n   학습 %d건 적중 %.0f%% 평균 %+.2f%% | 검증 %d건 적중 %.0f%% 평균 %+.2f%%"
                         % (coin_mr_desc(p), nt, wt * 100, rt, nv, wv * 100, rv))
        self.mr = dict(chosen[6]) if chosen else dict(COIN_MR_DEFAULT)
        lines.append(("✅ 채택: " + coin_mr_desc(self.mr)) if chosen else
                     "⏸ 검증 기간에서도 플러스인 조건이 없어서 기본 조건을 유지해요.")
        self.state["mr"] = dict(self.mr)
        self.state["_tuned"] = datetime.now(KST).strftime("%Y-%m-%d")
        self.save()
        self.tg("\n".join(lines))
        return hist, pool

    def retune(self):
        if self.busy:
            return "이미 조정 중이에요."
        self.busy = True
        try:
            hist, pool = self.tune()
            if hist and hist.get(PROXY):
                self.reset_learning()
                self.warmup(hist, pool)
        finally:
            self.busy = False

    def run_day(self, report=True):
        return "코인은 15분마다 자동으로 분석해요."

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

        out = ["📊 발송 신호 성적 (비용 %.2f%% 반영)" % CC["COST"], "전체: " + summ(rows)]
        today = [r for r in rows if r[5] == self.day]
        if today:
            out.append("오늘: " + summ(today))
        for g, lab in (("강", "강한 신호"), ("약", "약한 신호"), ("관심", "학습 중 신호")):
            rs = [r for r in rows if (r[6] or "강") == g]
            if rs:
                out.append("· %s: %s" % (lab, summ(rs)))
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

    # 실행
    def run_loop(self):
        try:
            if not self.state.get("_tuned"):
                self.retune()
                self.state["_ver"] = "M1.5"
            else:
                if self.state.get("_ver") != "M1.5":      # 새 '반등' 전략·종목 100개로 한 번 다시 학습
                    self.reset_learning()
                    self.state["_ver"] = "M1.5"
                self.warmup()
        except Exception as e:
            log.exception("[코인] 조정·사전 학습 오류(건너뜀): %s", e)
            self.data, self.learn_only, self.quiet = self.live, False, False
        while True:
            try:
                self.scan()
                last = self.state.get("_tuned")
                if CC["RETUNE_DAYS"] and last and not self.busy and \
                        (datetime.now(KST).date() - datetime.strptime(last, "%Y-%m-%d").date()).days >= CC["RETUNE_DAYS"]:
                    threading.Thread(target=self.retune, daemon=True).start()
            except Exception as e:
                log.exception("[코인] 스캔 오류: %s", e)
            now = datetime.now(KST)
            nxt = floor_bar(now) + timedelta(minutes=BAR, seconds=10)
            time.sleep(max(5, (nxt - now).total_seconds()))


# ═════════════════════════════════════════════════════════════
# 🇰🇷🇺🇸 주식 (일봉 스윙)
# ═════════════════════════════════════════════════════════════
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

    def round_price(self, p, mode="near"):
        st = kr_tick(p) if self.key == "KR" else (0.01 if p >= 1 else 0.0001)
        f = {"down": math.floor, "up": math.ceil}.get(mode, round)
        return round(f(p / st) * st, 6)

    def fmt(self, p):
        if self.key == "KR":
            return format(int(round(p)), ",") + "원"
        return "$" + format(p, ",.2f" if p >= 1 else ",.4f")


MARKETS = {
    "KR": Market("KR", "국내", "🇰🇷", "Asia/Seoul", "069500", 0.25, "15:45", "시장 지표=KODEX 200"),
    "US": Market("US", "미국", "🇺🇸", "America/New_York", "NAS:QQQ", 0.30, "16:40", "시장 지표=QQQ(나스닥100), 정규장"),
}


class KISClient:
    REAL = "https://openapi.koreainvestment.com:9443"
    MOCK = "https://openapivts.koreainvestment.com:29443"

    def __init__(self):
        self.key = os.getenv("KIS_APP_KEY", "")
        self.secret = os.getenv("KIS_APP_SECRET", "")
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
        path = dpath(".kis_token_mock.json" if self.mock else ".kis_token.json")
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
                try:
                    self._auth()
                except Exception as e:
                    log.warning("KIS 인증 오류: %s", e)
                    time.sleep(65)
                    continue
                wait = self.min_gap - (time.time() - self._last)
                if wait > 0:
                    time.sleep(wait)
                self._last = time.time()
                try:
                    r = requests.get(self.base + path, params=params, timeout=10, headers={
                        "content-type": "application/json; charset=utf-8",
                        "authorization": "Bearer " + self.token,
                        "appkey": self.key, "appsecret": self.secret, "tr_id": tr_id, "custtype": "P"})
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


class KRData:
    def __init__(self, kis):
        self.m = MARKETS["KR"]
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
            if n >= SC["KR_RANK_N"]:
                break
        return out

    def _page(self, code, start, end):
        j = self.kis.get("/uapi/domestic-stock/v1/quotations/inquire-daily-itemchartprice", "FHKST03010100", {
            "FID_COND_MRKT_DIV_CODE": "J", "FID_INPUT_ISCD": code, "FID_INPUT_DATE_1": start,
            "FID_INPUT_DATE_2": end, "FID_PERIOD_DIV_CODE": "D", "FID_ORG_ADJ_PRC": "0"})
        if j is None:
            return None
        out, rows = [], j.get("output2") or []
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
        rows = self._page(code, (self.now() - timedelta(days=160)).strftime("%Y%m%d"), self.today())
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
        self.m = MARKETS["US"]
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
        j = self.kis.get("/uapi/overseas-price/v1/quotations/dailyprice", "HHDFS76240000", {
            "AUTH": "", "EXCD": exch, "SYMB": sym, "GUBN": "0", "BYMD": bymd, "MODP": "1"})
        if j is None:
            return None
        out, rows = [], j.get("output2") or []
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
        bymd, seen = "", {}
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


class StockReplay:
    def __init__(self, mkt, hist, pool, names=None, start=70, end=None):
        self.m = mkt
        self.hist = {c: b for c, b in hist.items() if b}
        self.keys = {c: [b["t"] for b in bars] for c, bars in self.hist.items()}
        self.pool_ = [c for c in pool if c in self.hist]
        self.names = names or {}
        self.dates = self.keys[mkt.proxy]
        self.start = min(start, len(self.dates) - 1)
        self.i = self.start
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
        return [c for _, c in sc[:SC["UNIVERSE_SIZE"]]]

    def advance(self):
        self.i += 1

    def finished(self):
        return self.i >= self.end

    def name(self, code):
        if self.m.key == "US":
            return code.split(":")[-1]
        return "%s(%s)" % (self.names.get(code, code), code)


def stock_sim_hist(mkt, days=600, n_sym=40, seed=11):
    rng = random.Random(seed)
    syms = ["%06d" % (100000 + i) for i in range(n_sym)]
    allc = syms + [mkt.proxy]
    st = {s: {"p": rng.choice([3000, 15000, 60000, 250000]), "ma": None, "pr": 0.0, "news": 0} for s in allc}
    hist = {s: [] for s in allc}
    d, mk, n = datetime(2024, 6, 3), 0.0, 0
    while n < days:
        if d.weekday() < 5:
            mk = 0.2 * mk + rng.gauss(0.0003, 0.011)
            k = d.strftime("%Y%m%d")
            for s in allc:
                x = st[s]
                p = x["p"]
                x["ma"] = p if x["ma"] is None else x["ma"] * 0.9 + p * 0.1
                dev = (p - x["ma"]) / x["ma"]
                if s != mkt.proxy and rng.random() < 0.015:
                    x["news"] = rng.randint(2, 6) * rng.choice([1, -1])
                drift = 0.012 * (1 if x["news"] > 0 else -1) if x["news"] else 0.0
                x["news"] -= (1 if x["news"] > 0 else -1) if x["news"] else 0
                beta = 0.0 if s == mkt.proxy else 1.2
                r = -0.08 * dev + 0.08 * x["pr"] + beta * mk + drift + rng.gauss(0, 0.022 if s != mkt.proxy else 0.004)
                o = p * (1 + rng.gauss(0, 0.008))
                c = max(1.0, p * (1 + r))
                h = max(o, c) * (1 + abs(rng.gauss(0, 0.01)))
                l = min(o, c) * (1 - abs(rng.gauss(0, 0.01)))
                v = rng.lognormvariate(13, 0.4) * (3 if x["news"] else 1)
                hist[s].append({"t": k, "o": o, "h": h, "l": l, "c": c, "v": v})
                x["p"], x["pr"] = c, r
            n += 1
        d += timedelta(days=1)
    return hist, syms, {s: "가상%s" % s[-2:] for s in syms}


def stock_features(bars, mbars):
    if len(bars) < 70:
        return None
    c = [b["c"] for b in bars]
    v = [b["v"] for b in bars]
    last = c[-1]
    diffs = [c[i] - c[i - 1] for i in range(len(c) - 14, len(c))]
    gain = sum(x for x in diffs if x > 0) / 14
    loss = -sum(x for x in diffs if x < 0) / 14
    rsi = 50.0 if gain == 0 and loss == 0 else (100.0 if loss == 0 else 100 - 100 / (1 + gain / loss))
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


STOCK_TAGS = {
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


def stock_tags(f):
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


STOCK_MR_DEFAULT = {"rsi": 30, "z": -2.0, "dev": -10.0, "mkt": -99.0, "volr": 0.0, "turn": 0}
STOCK_MR_GRID = {"rsi": [30, 25, 20], "z": [-2.0, -2.5], "dev": [-10.0, -15.0, -20.0],
                 "mkt": [-99.0, -3.0, 0.0], "volr": [0.0, 1.5], "turn": [0, 1]}


def stock_mr_ok(f, p):
    return ((f["z20"] <= p["z"] or f["dev20"] <= p["dev"]) and f["rsi"] <= p["rsi"]
            and f["mret"] > p["mkt"] and f["volr"] >= p["volr"] and (not p["turn"] or f["turn"]))


def stock_mr_desc(p):
    parts = ["RSI ≤ %g" % p["rsi"], "(Z ≤ %g 또는 20일선 대비 ≤ %g%%)" % (p["z"], p["dev"])]
    if p["mkt"] > -50:
        parts.append("지수 1주 > %+g%%" % p["mkt"])
    if p["volr"] > 0:
        parts.append("거래량 ≥ %g배" % p["volr"])
    if p["turn"]:
        parts.append("양봉 마감")
    return " · ".join(parts)


def stock_rules(f, mr):
    out = []
    if f["volr"] >= 2 and f["ret5"] >= 8 and f["dev20"] > 0 and f["mret"] > -2:
        out.append(("모멘텀", "L"))
    if f["volr"] >= 2 and f["ret5"] <= -8 and f["dev20"] < 0 and f["mret"] < 2:
        out.append(("모멘텀", "S"))
    if stock_mr_ok(f, mr):
        out.append(("평균회귀", "L"))
    if (f["z20"] >= 2.2 or f["dev20"] >= 15) and f["rsi"] >= 75:
        out.append(("평균회귀", "S"))
    if f["pos60"] >= 0.98 and f["volr"] >= 1.8 and f["ret20"] >= 10:
        out.append(("돌파", "L"))
    if f["pos60"] <= 0.02 and f["volr"] >= 1.8 and f["ret20"] <= -10:
        out.append(("돌파", "S"))
    return out


def stock_levels(f):
    s = min(SC["STOP_MAX_PCT"], max(SC["STOP_MIN_PCT"], SC["STOP_ATR_MULT"] * f["atr"]))
    return s, s * SC["RR"]


def step_trade(d, E, S, T, b, first, cost):
    """하루 봉으로 판정. 갭으로 손절·목표를 넘어 시작하면 시가 청산, 같은 날 둘 다 닿으면 손절 우선"""
    sign = 1 if d == "L" else -1
    sp, tp = E * (1 - sign * S / 100), E * (1 + sign * T / 100)
    if not first:
        if (b["o"] - sp) * sign <= 0:
            r = (b["o"] / E - 1) * 100 * sign - cost
            return r > 0, r, "갭 손절"
        if (b["o"] - tp) * sign >= 0:
            r = (b["o"] / E - 1) * 100 * sign - cost
            return r > 0, r, "갭 목표"
    worst, best = (b["l"], b["h"]) if d == "L" else (b["h"], b["l"])
    if (worst - sp) * sign <= 0:
        return False, -(S + cost), "손절"
    if (best - tp) * sign >= 0:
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


class StockBot(LearnerBase):
    tag_desc = STOCK_TAGS

    def __init__(self, mkt, data, db_path, send, simulate=False):
        self.m = mkt
        self.key, self.label, self.flag = mkt.key, mkt.label, mkt.flag
        self.c = SC
        self.cost = mkt.cost
        self.data = self.live = data
        self.send_raw = send
        self.simulate = simulate
        self.learn_only = False
        self.quiet = False
        self.lock = threading.RLock()
        self._open_db(db_path, """CREATE TABLE IF NOT EXISTS signals (
            id INTEGER PRIMARY KEY AUTOINCREMENT, day TEXT, code TEXT, name TEXT, dir TEXT, strat TEXT,
            mode TEXT, grade TEXT, close REAL, cap REAL, stop_pct REAL, target_pct REAL, prob REAL,
            pattern TEXT, entry REAL, result TEXT, ret REAL, how TEXT, days INTEGER, cause TEXT)""")
        rt = self._load("runtime") or {}
        self.pending = rt.get("pending", [])
        self.day = rt.get("day")
        self.last_sent = rt.get("last_sent", {})
        self.paused = rt.get("paused", False)
        self.mr = dict(STOCK_MR_DEFAULT)
        self.mr.update(self.state.get("mr") or {})
        self.mbars = []
        self.busy = False

    def mr_text(self):
        return stock_mr_desc(self.mr)

    def save(self):
        with self.lock:
            self._save_kv({"pending": self.pending, "day": self.day, "last_sent": self.last_sent, "paused": self.paused})

    def process_pending(self, bars_by, today):
        keep, C, H, slip = [], self.cost, SC["HOLD_DAYS"], SC["ENTRY_SLIP_PCT"]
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
            for b in [b for b in bars if b["t"] > rec["chk"]]:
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

    def close_sent(self, rec, bars):
        rec["closed"] = True
        w, r, how, t, held = rec["res"][rec["dir"]]
        if w is None:
            self.db.execute("UPDATE signals SET result='미체결', how=? WHERE id=?", (how, rec["id"]))
            self.db.commit()
            self.tg("⏭ 미체결: %s — 시가 %s가 매수 상한 %s보다 높게 시작해서 패스했어요."
                    % (rec["name"], self.m.fmt(rec["E"]), self.m.fmt(rec["c0"] * (1 + SC["ENTRY_SLIP_PCT"] / 100))))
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
        how = rec["res"][rec["dir"]][2] or ""
        mb = [b for b in self.mbars if b["t"] > rec["t0"]]
        if mb and rec.get("m0"):
            mm = (mb[-1]["c"] / rec["m0"] - 1) * 100
            if mm * sign < -2:
                causes.append("지수가 같이 빠짐(%+.1f%%)" % mm)
        if "갭" in how:
            causes.append("갭으로 손절가 아래 출발")
        after = [b for b in bars if b["t"] > rec["t0"]]
        if after and rec.get("E"):
            tgt = rec["E"] * (1 + sign * rec["T"] / 100)
            if any((b["h"] >= tgt) if sign > 0 else (b["l"] <= tgt) for b in after):
                causes.append("손절 후 목표가 도달(휩쏘)")
        if how == "기간 만료":
            causes.append("%d거래일 안에 방향이 안 나옴" % SC["HOLD_DAYS"])
        return " · ".join(causes) or "추세 반전"

    def signal_message(self, c):
        f, M = c["f"], self.m
        cap = M.round_price(f["c"] * (1 + SC["ENTRY_SLIP_PCT"] / 100), "down")
        stop = M.round_price(f["c"] * (1 - c["S"] / 100), "down")
        tgt = M.round_price(f["c"] * (1 + c["T"] / 100), "up")
        when = "내일 장 시작" if M.key == "KR" else "오늘 밤 미국장 시작"
        pro, con = self.explain(c["tags"], "L")
        lines = [
            "📈 [매수 신호%s] %s" % ("" if c["grade"] == "강" else " · 약", c["name"]),
            "종가 %s → %s 지정가 %s 이하로 매수 (더 높게 시작하면 패스)" % (M.fmt(f["c"]), when, M.fmt(cap)),
            "손절 −%.1f%% (≈%s) | 목표 +%.1f%% (≈%s) | 최대 %d거래일" % (c["S"], M.fmt(stop), c["T"], M.fmt(tgt), SC["HOLD_DAYS"]),
            "  ※ 손절·목표가는 실제 매수가 기준으로 다시 계산하세요",
            "예상 적중률 %.0f%% (손익분기 %.0f%%) · 예상 평균 %+.1f%%%s" % (
                c["p"] * 100, c["be"] * 100, c["er"], "" if c["grade"] == "강" else " — 약한 신호, 비중 작게"),
            "전략: %s · %s" % (c["strat"], "정방향" if c["mode"] == "정" else "역신호 — '%s' 조건이 계속 반대로 가서 뒤집음" % c["sid"]),
        ]
        if c["strat"] in ("평균회귀", "반등") and c["mode"] == "정":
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
                        st.decay(SC["DAILY_DECAY"])
                self.day = today
            self.mbars = mb
            if not self.learn_only:
                self.why, self.last_scan = {}, self.data.now()
            uni = self.data.universe()
            bars_by = {c: self.data.daily(c) for c in set(uni) | {r["code"] for r in self.pending}}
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
                for c in sorted(cands, key=lambda x: -x["score"]):
                    if sent >= SC["MAX_SIGNALS_DAY"]:
                        break
                    ls = self.last_sent.get(c["code"])
                    if ls and day_diff(ls, today) < SC["SYMBOL_COOLDOWN_DAYS"]:
                        continue
                    self.send_signal(c, today)
                    sent += 1
            if not self.learn_only and not self.simulate:
                self.save()
            msg = "오늘 분석 끝: %d종목 · 신호 %d건" % (len(uni), sent)
            if not self.learn_only and report and sent == 0:
                self.tg("📭 %s\n매수로 이어지는 전략: %s" % (msg, ", ".join(self.buy_paths()) or "없음 (지금 장에선 통과 전략 없음)"))
            return msg

    def scan_symbol(self, code, bars, today):
        f = stock_features(bars, self.mbars)
        if not f:
            return None
        tags = stock_tags(f)
        S, T = stock_levels(f)
        base = {"code": code, "t0": today, "chk": today, "c0": f["c"], "S": S, "T": T, "res": {},
                "m0": self.mbars[-1]["c"] if self.mbars else None}
        self.pending.append(dict(base, kind="obs", tags=tags, dirs=["L", "S"]))
        best = self.decide(f, tags, stock_rules(f, self.mr), S, T, base, lambda sid: True, self.data.name(code))
        if best:
            best["code"], best["base"] = code, base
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

    # 사전 학습 · 조정
    def download(self):
        pool = self.live.pool()
        log.info("[%s] 과거 일봉 내려받는 중 (%d종목)…", self.key, len(pool))
        return {c: self.live.history(c, SC["HISTORY_DAYS"]) for c in pool + [self.m.proxy]}, pool

    def reset_learning(self):
        with self.lock:
            self.clear_stats()
            self.day = None

    def warmup(self, hist, pool, end=None):
        if not hist.get(self.m.proxy):
            return
        replay = StockReplay(self.m, hist, pool, names=getattr(self.live, "names", {}), end=end)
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
            self.pending += sent_keep
            self.save()
        self.tg("📚 과거 %d거래일 일봉으로 사전 학습을 마쳤어요.\n\n%s" % (replay.end - replay.start, self.cmd_strategy()))

    def _tune_rows(self, hist, pool):
        H, slip, C = SC["HOLD_DAYS"], SC["ENTRY_SLIP_PCT"], self.cost
        px = hist[self.m.proxy]
        pk = [b["t"] for b in px]
        rows = []
        for code in pool:
            bars = hist.get(code) or []
            for i in range(70, len(bars) - H - 1):
                j = bisect.bisect_right(pk, bars[i]["t"])
                f = stock_features(bars[max(0, i - 149):i + 1], px[max(0, j - 30):j])
                if not f or f["rsi"] > STOCK_MR_GRID["rsi"][0] or (
                        f["z20"] > STOCK_MR_GRID["z"][0] and f["dev20"] > STOCK_MR_GRID["dev"][0]):
                    continue
                S, T = stock_levels(f)
                r = simulate_trade("L", f["c"], S, T, bars[i + 1:i + 1 + H], H, slip, C)
                if r is not None:
                    rows.append((bars[i]["t"], f, r))
        return rows

    @staticmethod
    def _tune_eval(rows, p, split):
        tr, va = [], []
        for t, f, r in rows:
            if stock_mr_ok(f, p):
                (tr if t < split else va).append(r)

        def st(x):
            return (len(x), sum(x) / len(x) if x else 0.0, sum(1 for v in x if v > 0) / len(x) if x else 0.0)
        return st(tr), st(va)

    def tune(self, hist, pool):
        px = hist.get(self.m.proxy) or []
        if len(px) < SC["TUNE_VAL_DAYS"] + 120:
            self.tg("조정할 과거 데이터가 부족해서 기본 과매도 조건을 써요.")
            self.state["_tuned"] = datetime.now(KST).strftime("%Y-%m-%d")
            return
        split = px[-(SC["TUNE_VAL_DAYS"] + SC["HOLD_DAYS"] + 1)]["t"]
        rows = self._tune_rows(hist, [c for c in pool if hist.get(c)])
        res = []
        for vals in itertools.product(*STOCK_MR_GRID.values()):
            p = dict(zip(STOCK_MR_GRID.keys(), vals))
            (nt, rt, wt), (nv, rv, wv) = self._tune_eval(rows, p, split)
            res.append((rt, nt, wt, nv, rv, wv, p))
        base = self._tune_eval(rows, STOCK_MR_DEFAULT, split)
        ranked = sorted([x for x in res if x[1] >= SC["TUNE_MIN_TRAIN"]], key=lambda x: -x[0])
        chosen = next((x for x in ranked[:3] if x[3] >= SC["TUNE_MIN_VAL"] and x[4] > 0), None)
        lines = ["🔧 과매도 반등 조건 조정 (검증 = 최근 약 %d거래일, 처음 보는 기간)" % SC["TUNE_VAL_DAYS"],
                 "기본 조건: 학습 %d건 %+.2f%% | 검증 %d건 %+.2f%%" % (base[0][0], base[0][1], base[1][0], base[1][1]),
                 "학습 성적 상위:"]
        for rt, nt, wt, nv, rv, wv, p in ranked[:3]:
            lines.append("· %s\n   학습 %d건 적중 %.0f%% 평균 %+.2f%% | 검증 %d건 적중 %.0f%% 평균 %+.2f%%"
                         % (stock_mr_desc(p), nt, wt * 100, rt, nv, wv * 100, rv))
        self.mr = dict(chosen[6]) if chosen else dict(STOCK_MR_DEFAULT)
        lines.append(("✅ 채택: " + stock_mr_desc(self.mr)) if chosen else
                     "⏸ 검증 기간에서도 플러스인 조건이 없어 기본 조건을 유지해요.")
        self.state["mr"] = dict(self.mr)
        self.state["_tuned"] = datetime.now(KST).strftime("%Y-%m-%d")
        self.save()
        self.tg("\n".join(lines))

    def retune(self):
        if self.busy:
            return "이미 조정 중이에요."
        self.busy = True
        try:
            hist, pool = self.download()
            if not hist.get(self.m.proxy):
                self.tg("과거 일봉을 못 받아서 조정을 건너뛰었어요. (API 키·권한 확인)")
                self.state["_tuned"] = datetime.now(KST).strftime("%Y-%m-%d")
                return
            self.tune(hist, pool)
            self.reset_learning()
            self.warmup(hist, pool)
        finally:
            self.busy = False

    def maybe_run(self):
        if self.busy:
            return
        now = self.live.now()
        today = now.strftime("%Y%m%d")
        last = self.state.get("_tuned")
        if not last or (SC["RETUNE_DAYS"] and day_diff(last.replace("-", ""), datetime.now(KST).strftime("%Y%m%d")) >= SC["RETUNE_DAYS"]):
            self.retune()
            return
        if now.weekday() < 5 and now.time() >= self.m.run_at and self.state.get("_last_run") != today:
            late = now - datetime.combine(now.date(), self.m.run_at).replace(tzinfo=self.m.tz) > timedelta(minutes=90)
            msg = self.run_day()
            if msg.startswith("휴장") and not late:
                return                       # 일봉이 아직 안 올라왔을 수 있음 → 1분 뒤 다시 시도
            self.state["_last_run"] = today
            self.save()
            log.info("[%s] %s", self.key, msg)

    def cmd_stats(self):
        rows = self.db.execute("SELECT result, ret, strat, grade, cause FROM signals WHERE result IN ('적중','실패')").fetchall()
        miss = self.db.execute("SELECT COUNT(*) FROM signals WHERE result='미체결'").fetchone()[0]
        if not rows:
            return "아직 채점된 신호가 없어요." + (" (미체결 %d건)" % miss if miss else "")

        def summ(rs):
            n = len(rs)
            w = sum(1 for r in rs if r[0] == "적중")
            tot = sum(r[1] for r in rs)
            return "%d건 · 적중 %.0f%% · 평균 %+.2f%% · 누적 %+.1f%%" % (n, w / n * 100, tot / n, tot)

        out = ["📊 발송 신호 성적 (비용 %.2f%% 반영, 미체결 %d건 제외)" % (self.cost, miss), "전체: " + summ(rows)]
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


# ═════════════════════════════════════════════════════════════
# 허브: 시장 봇들 + 텔레그램 명령어
# ═════════════════════════════════════════════════════════════
ALIASES = {"coin": "COIN", "코인": "COIN", "crypto": "COIN", "kr": "KR", "국내": "KR", "한국": "KR",
           "us": "US", "미국": "US", "미장": "US"}


class Hub:
    def __init__(self, keys):
        self.tg = Telegram(self)
        self.bots = {}
        kis = None
        for k in keys:
            if k == "COIN":
                self.bots[k] = CoinBot(UpbitData(), dpath(os.getenv("DB_PATH", "signalbot_COIN15.db")), self.tg.send)
            else:
                kis = kis or KISClient()
                data = KRData(kis) if k == "KR" else USData(kis)
                self.bots[k] = StockBot(MARKETS[k], data, dpath("swing_%s.db" % k), self.tg.send)

    def command(self, cmd, args):
        targets = list(self.bots.values())
        if args:
            k = ALIASES.get(args[0].lower(), args[0].upper())
            if k in self.bots:
                targets = [self.bots[k]]
        names = ", ".join(b.label for b in targets)
        if cmd in ("/start", "/help"):
            return ("통합 신호봇 %s (켜진 시장: %s)\n"
                    "/stats 적중 통계  /today 오늘·최근 신호\n/strategy 전략 상태  /flip 역신호 현황\n"
                    "/patterns 매수 상위 패턴  /blocked 차단된 칸\n/pause · /resume 발송 중지·재개\n"
                    "/status 작동 상태·안 보낸 이유\n/run 주식 지금 바로 분석  /retune 과매도 조건 재조정 + 재학습\n"
                    "뒤에 시장 이름을 붙이면 그 시장만: /stats 코인, /run 국내, /retune 미국"
                    % (VERSION, ", ".join(b.label for b in self.bots.values())))
        if cmd in ("/pause", "/resume"):
            for b in targets:
                with b.lock:
                    b.paused = cmd == "/pause"
                    b.save()
            return "%s %s 발송 %s" % ("⏸" if cmd == "/pause" else "▶️", names,
                                     "중지 (학습은 계속돼요)" if cmd == "/pause" else "재개")
        if cmd in ("/run", "/retune"):
            for b in targets:
                fn = b.run_day if cmd == "/run" else b.retune
                threading.Thread(target=self._bg, args=(b, fn), daemon=True).start()
            return "%s 시작했어요: %s" % ("분석" if cmd == "/run" else "재조정 (몇 분 걸려요)", names)
        fn = {"/status": "cmd_status", "/stats": "cmd_stats", "/today": "cmd_today", "/strategy": "cmd_strategy", "/flip": "cmd_flip",
              "/patterns": "cmd_patterns", "/blocked": "cmd_blocked"}.get(cmd)
        if not fn:
            return "모르는 명령어예요. /help 를 확인하세요."
        out = []
        for b in targets:
            with b.lock:
                out.append("%s %s\n%s" % (b.flag, b.label, getattr(b, fn)()))
        return "\n\n".join(out)

    @staticmethod
    def _bg(bot, fn):
        try:
            r = fn()
            if isinstance(r, str):
                bot.tg(r)
        except Exception as e:
            log.exception("[%s] 작업 오류: %s", bot.key, e)
            bot.tg("오류가 났어요: %s" % e)

    def _stock_loop(self):
        stocks = [b for b in self.bots.values() if isinstance(b, StockBot)]
        while True:
            for b in stocks:
                try:
                    b.maybe_run()
                except Exception as e:
                    log.exception("[%s] 오류: %s", b.key, e)
            time.sleep(60)

    def run(self):
        threading.Thread(target=self.tg.poll_forever, daemon=True).start()
        self.tg.send("🤖 통합 신호봇 %s 시작 (%s) — /help" % (VERSION, ", ".join(b.label for b in self.bots.values())))
        if "COIN" in self.bots:
            threading.Thread(target=self.bots["COIN"].run_loop, daemon=True).start()
        if any(isinstance(b, StockBot) for b in self.bots.values()):
            threading.Thread(target=self._stock_loop, daemon=True).start()
        while True:
            time.sleep(300)
            for b in self.bots.values():
                if not b.learn_only and not b.busy:
                    try:
                        b.save()
                    except Exception as e:
                        log.warning("[%s] 저장 오류: %s", b.key, e)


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


# ─────────────────────────────────────────────────────────────
# 시뮬레이션 (가짜 시세 — 로직 검증용)
# ─────────────────────────────────────────────────────────────
def sim_coin(quiet):
    db = "sim_coin.db"
    if os.path.exists(db):
        os.remove(db)
    hist, syms, names = coin_sim_hist(22)
    tgm = Telegram(None, enabled=False)

    class _Live:
        pass
    live = _Live()
    live.names = names
    bot = CoinBot(live, db, tgm.send, simulate=True)
    bot.tune(hist, syms)                                   # 조정
    bot.reset_learning()
    cut = {c: b[:int(len(b) * 0.6)] for c, b in hist.items()}
    bot.warmup(cut, syms)                                  # 앞 60%로 사전 학습
    replay = CoinReplay(hist, syms, names=names, fail_rate=0.01)
    replay.clock = _pk(cut[PROXY][-1]["t"]) + timedelta(minutes=BAR)
    bot.data = bot.live = replay
    tgm.quiet = quiet
    while not replay.finished():                           # 뒤 40%는 실전처럼 발송
        bot.scan()
        replay.sleep()
    tgm.quiet = False
    print(bot.cmd_stats())
    print("═" * 40)
    print(bot.cmd_strategy())


def sim_stock(quiet):
    m = MARKETS["KR"]
    db = "sim_stock.db"
    if os.path.exists(db):
        os.remove(db)
    hist, syms, names = stock_sim_hist(m)
    tgm = Telegram(None, enabled=False)

    class _Live:
        pass
    live = _Live()
    live.names = names
    bot = StockBot(m, live, db, tgm.send, simulate=True)
    bot.tune(hist, syms)
    bot.reset_learning()
    cut = int(len(hist[m.proxy]) * 0.75)
    bot.warmup(hist, syms, end=cut)
    replay = StockReplay(m, hist, syms, names=names, start=cut)
    bot.data = bot.live = replay
    tgm.quiet = quiet
    while not replay.finished():
        bot.run_day(report=False)
        replay.advance()
    tgm.quiet = False
    print(bot.cmd_stats())
    print("═" * 40)
    print(bot.cmd_strategy())


def main():
    ap = argparse.ArgumentParser(description="통합 신호봇 " + VERSION)
    ap.add_argument("--simulate", choices=["coin", "stock"])
    ap.add_argument("--quiet", action="store_true")
    args = ap.parse_args()
    logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(message)s")
    if args.simulate == "coin":
        return sim_coin(args.quiet)
    if args.simulate == "stock":
        return sim_stock(args.quiet)
    has_kis = bool(os.getenv("KIS_APP_KEY") and os.getenv("KIS_APP_SECRET"))
    keys = [k.strip().upper() for k in os.getenv("MARKETS", "COIN,KR,US" if has_kis else "COIN").split(",") if k.strip()]
    for k in keys:
        if k not in ("COIN", "KR", "US"):
            sys.exit("알 수 없는 시장: %s (COIN, KR, US)" % k)
        if k in ("KR", "US") and not has_kis:
            sys.exit("%s 시장은 KIS_APP_KEY / KIS_APP_SECRET 이 필요해요." % k)
    threading.Thread(target=start_health_server, daemon=True).start()
    Hub(keys).run()


if __name__ == "__main__":
    main()
