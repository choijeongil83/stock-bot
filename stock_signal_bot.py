# -*- coding: utf-8 -*-
"""
SWING-V3  ─  나만의 전문 스윙 트레이더 (일봉) · 픽봇 판정 구조 이식
  V3: 🧮 종합 추정 = 📚 비슷한 과거 50번 · 📈 시장 흐름 같은 때 · 🎯 봇 확률 보정(실전 구간별) · 📚 똑같은 조건(규칙+변동성 칸)
      · 📚 상황(52주 신고가·지수 대비 강약·거래량 급증·과열·이격) 를 표본 크기로 무게 줘 합침 → 줄마다 4단계(사세요~사지 마세요)
      /성적 에 확률 보정표·상황별·시장 흐름별 실전 성적
SWING-V2  ─  나만의 전문 스윙 트레이더 (일봉)
  사세요/조금만/패스 판정 · 예상 매도가 · 메리트·리스크·향후 흐름 설명 · 보유 중 매일 '계속 보유/팔아라' · 실전 채점
  판정 = 과거 5년 모든 날의 차트 상태와 실제 결과로 만든 기록에서
         ① 지금과 가장 비슷한 과거 50번 ② 그중 시장 흐름이 같은 때 ③ 이 신호 규칙의 검증 구간 성적 ④ 봇 실전 성적
         → 표본 크기로 무게를 줘 합친 '종합 추정 승률'을 '본전 승률'(평균 손실÷(평균 이익+평균 손실))과 비교
SWING-V1  ─  일봉 스윙 봇 (SW_MODE=short 스윙 단타 1~7일 / swing 추세 수 주) (국내 + 미국 주식)

철학: 분 단위 스캘핑(24시간 화면 감시 필요) 대신, 하루 한 번 종가 기준으로
  "큰 추세가 시작되는 종목"만 골라 며칠~몇 주 들고 가는 방식.
  - 퇴근 후/아침에 알림 한 번 확인 → 다음날 시초가에 주문 → 손절선만 올려가며 보유
  - 이익 상한 없음 (추세가 끝날 때까지), 손실은 ATR 기준으로 작게 고정
  - 봇이 시작할 때·매주 '과거 5년 백테스트'를 스스로 돌려서, 기대값이 마이너스인 시장은 알림을 끔

환경변수: TELEGRAM_TOKEN, CHAT_ID(없으면 첫 명령 보낸 방 자동 등록), PORT
          RENDER_EXTERNAL_URL (있으면 10분마다 자기 자신 호출 → 무료 플랜 잠들기 방지)
명령어: /상태  /신호  /백테스트 [kr|us]  /보유  /성적  /판단 종목  /도움말
          SW_KR_EXTRA="247540.KQ:에코프로비엠,196170.KQ:알테오젠"  SW_US_EXTRA="SOFI,RKLB"  (감시 종목 추가)
          SWING_STATE=/var/data/swing_state.json (Render 디스크 경로 권장 — 실전 기록이 남아야 판정이 정확해짐)
        샀다 NVDA 135.2   ·   팔았다 NVDA   (보유 등록 → 손절선 올리기·매도 알림)
"""
import os, re, json, time, math, threading, logging
from datetime import datetime, timezone, timedelta
from zoneinfo import ZoneInfo
import numpy as np
import requests
from flask import Flask, jsonify

VERSION = "SWING-V3"
KST = ZoneInfo("Asia/Seoul")
log = logging.getLogger("swing")
logging.basicConfig(level=logging.INFO, format="%(asctime)s %(message)s")
app = Flask(__name__)

TELEGRAM_TOKEN = os.getenv("TELEGRAM_TOKEN", "")
CHAT_ID = os.getenv("CHAT_ID", "").strip()
PORT = int(os.getenv("PORT", "10000"))
STATE_FILE = os.getenv("SWING_STATE", "/tmp/swing_state.json")

# ── 전략 파라미터 (백테스트로 검증되는 값만 쓰도록 한 곳에 모음) ──
MODE = os.getenv("SW_MODE", "short")                 # short = 스윙 단타(1~7일) / swing = 추세 스윙(수 주)
_P = {"short": dict(brk=20, vol=1.5, ret=0.05, stop=1.5, trail=2.0, hold=7, maxpos=6),
      "swing": dict(brk=55, vol=1.3, ret=0.10, stop=2.5, trail=3.0, hold=0, maxpos=5)}[MODE]
BRK_N = int(os.getenv("SW_BRK_N", _P["brk"]))       # N일 고가 돌파
VOL_MULT = float(os.getenv("SW_VOL_MULT", _P["vol"]))   # 거래량: 20일 평균 대비
RET_N, RET_MIN = 126, _P["ret"]                      # 6개월 수익률 (이미 강한 종목만)
MAX_HOLD = int(os.getenv("SW_MAX_HOLD", _P["hold"])) # 최대 보유 거래일 (0=무제한)
PULLBACK = MODE == "short"                           # 단타 모드: 상승 추세 중 급락(눌림) 뒤 반등 진입도 허용
RSI_PB = 20.0
ATR_N = 14
ATR_PCT_LO, ATR_PCT_HI = 0.012, 0.07                 # 너무 안 움직이거나 너무 거친 종목 제외
EXT_MAX = 1.06                                       # 돌파 고점 대비 6% 넘게 이미 오른 종목은 제외(늦은 추격)
SMA50_EXT = 1.35
STOP_ATR = float(os.getenv("SW_STOP_ATR", _P["stop"]))    # 첫 손절 = 진입가 - 2.5ATR
TRAIL_ATR = float(os.getenv("SW_TRAIL_ATR", _P["trail"]))  # 추적 손절 = 보유 중 최고 종가 - 3ATR (위로만 이동)
GAP_SKIP = 0.04                                      # 다음날 시초가가 종가보다 4% 넘게 높으면 건너뜀
MAX_POS = int(os.getenv("SW_MAX_POS", _P["maxpos"]))
RISK_PER_TRADE = float(os.getenv("SW_RISK", "0.01")) # 한 종목 손절 시 자본의 1% 손실
MAX_WEIGHT = 0.20
COST = {"kr": 0.0030, "us": 0.0015}                  # 왕복 비용(수수료·세금·슬리피지) 가정
GATE_MIN_TRADES = int(os.getenv("SW_GATE_N", "25"))
GATE_MIN_EXP = float(os.getenv("SW_GATE_EXP", "0.15"))
GATE_MIN_PF = float(os.getenv("SW_GATE_PF", "1.2"))   # 이 기준 미달 시장은 알림 자동 OFF

KR_UNI = {
    "005930": "삼성전자", "000660": "SK하이닉스", "373220": "LG에너지솔루션", "207940": "삼성바이오로직스",
    "005380": "현대차", "000270": "기아", "068270": "셀트리온", "035420": "NAVER", "105560": "KB금융",
    "055550": "신한지주", "005490": "POSCO홀딩스", "035720": "카카오", "012330": "현대모비스",
    "028260": "삼성물산", "066570": "LG전자", "051910": "LG화학", "006400": "삼성SDI", "003670": "포스코퓨처엠",
    "086790": "하나금융지주", "034730": "SK", "015760": "한국전력", "032830": "삼성생명", "010130": "고려아연",
    "009150": "삼성전기", "042700": "한미반도체", "009540": "HD한국조선해양", "329180": "HD현대중공업",
    "010140": "삼성중공업", "064350": "현대로템", "012450": "한화에어로스페이스", "047050": "포스코인터내셔널",
    "011200": "HMM", "017670": "SK텔레콤", "030200": "KT", "033780": "KT&G", "096770": "SK이노베이션",
    "018260": "삼성에스디에스", "034020": "두산에너빌리티", "267260": "HD현대일렉트릭", "138040": "메리츠금융지주",
    "316140": "우리금융지주", "086280": "현대글로비스", "000810": "삼성화재", "024110": "기업은행",
    "003550": "LG", "011170": "롯데케미칼", "259960": "크래프톤", "036570": "엔씨소프트", "010620": "HD현대미포",
    "000100": "유한양행", "001040": "CJ", "004020": "현대제철", "005830": "DB손해보험", "071050": "한국금융지주",
}
US_UNI = ("AAPL MSFT NVDA AMZN GOOGL META TSLA AVGO LLY JPM V UNH XOM MA COST HD PG NFLX JNJ ABBV BAC CRM ORCL "
          "AMD WMT KO PEP MRK CVX TMO ADBE LIN MCD CSCO ACN ABT WFC DIS QCOM TXN INTU IBM GE CAT AMGN ISRG NOW "
          "UBER BKNG PLTR MU AMAT PANW ANET LRCX KLAC LOW GS MS RTX HON DE BA T VZ NKE SBUX PFE MRVL CRWD "
          "DDOG SNOW ABNB COIN APP VRT SMCI ARM TTD HOOD").split()
BENCH = {"kr": "069500.KS", "us": "SPY"}


def _extra(env):
    out = {}
    for x in os.getenv(env, "").split(","):
        x = x.strip()
        if not x:
            continue
        code, _, name = x.partition(":")
        out[code.strip()] = (name or code).strip()
    return out


def ysym(mkt: str, s: str) -> str:
    if "." in s:                                   # 247540.KQ 처럼 시장 접미사를 직접 준 종목
        return s
    return f"{s}.KS" if mkt == "kr" else s


def universe(mkt: str) -> dict:
    if mkt == "kr":
        u = dict(KR_UNI); u.update(_extra("SW_KR_EXTRA")); return u
    u = {s: s for s in US_UNI}; u.update(_extra("SW_US_EXTRA")); return u


# ───────────────────────── 데이터 ─────────────────────────
_CACHE = {}


def fetch(sym: str, rng: str = "5y", ttl: int = 3600):
    """야후 일봉 → dict(t,o,h,l,c,v) numpy. 실패 시 None"""
    k = (sym, rng)
    if k in _CACHE and time.time() - _CACHE[k][0] < ttl:
        return _CACHE[k][1]
    url = f"https://query1.finance.yahoo.com/v8/finance/chart/{sym}"
    try:
        r = requests.get(url, params={"range": rng, "interval": "1d", "includeAdjustedClose": "true"},
                         headers={"User-Agent": "Mozilla/5.0"}, timeout=20)
        j = r.json()["chart"]["result"][0]
        q = j["indicators"]["quote"][0]
        adj = j["indicators"].get("adjclose", [{}])[0].get("adjclose")
        t = np.array(j["timestamp"], dtype=float)
        arr = {x: np.array([np.nan if v is None else v for v in q[x]], dtype=float) for x in ("open", "high", "low", "close", "volume")}
        if adj:
            a = np.array([np.nan if v is None else v for v in adj], dtype=float)
            f = a / arr["close"]                     # 배당·분할 보정
            for x in ("open", "high", "low", "close"):
                arr[x] = arr[x] * f
        ok = ~np.isnan(arr["close"]) & ~np.isnan(arr["high"]) & ~np.isnan(arr["low"]) & ~np.isnan(arr["open"])
        d = {"t": t[ok], "o": arr["open"][ok], "h": arr["high"][ok], "l": arr["low"][ok],
             "c": arr["close"][ok], "v": np.nan_to_num(arr["volume"][ok])}
        if len(d["c"]) < 250:
            return None
        _CACHE[k] = (time.time(), d)
        return d
    except Exception as e:
        log.info("fetch 실패 %s: %s", sym, e)
        return None


def day_key(ts: float, mkt: str) -> str:
    tz = KST if mkt == "kr" else ZoneInfo("America/New_York")
    return datetime.fromtimestamp(ts, tz).strftime("%Y-%m-%d")


# ───────────────────────── 지표 ─────────────────────────
def sma(x, n):
    o = np.full(len(x), np.nan)
    if len(x) >= n:
        cs = np.cumsum(np.insert(x, 0, 0.0))
        o[n - 1:] = (cs[n:] - cs[:-n]) / n
    return o


def atr(h, l, c, n=ATR_N):
    pc = np.roll(c, 1)
    pc[0] = c[0]
    tr = np.maximum(h - l, np.maximum(abs(h - pc), abs(l - pc)))
    return sma(tr, n)


def prior_high(h, n):
    """i 시점의 '직전 n일(i 제외)' 최고 고가"""
    o = np.full(len(h), np.nan)
    for i in range(n, len(h)):
        o[i] = h[i - n:i].max()
    return o


def rsi(c, n=3):
    dl = np.diff(c, prepend=c[0])
    up, dn = np.where(dl > 0, dl, 0.0), np.where(dl < 0, -dl, 0.0)
    au, ad = sma(up, n), sma(dn, n)
    with np.errstate(divide="ignore", invalid="ignore"):
        return 100 - 100 / (1 + au / ad)


def prep(d):
    c, h, l, v = d["c"], d["h"], d["l"], d["v"]
    d["sma50"], d["sma200"] = sma(c, 50), sma(c, 200)
    d["atr"] = atr(h, l, c)
    d["hh"] = prior_high(h, BRK_N)
    vv = sma(v, 20)
    d["vavg"] = np.roll(vv, 1)
    d["ret"] = np.full(len(c), np.nan)
    d["ret"][RET_N:] = c[RET_N:] / c[:-RET_N] - 1
    d["rsi"] = rsi(c, 3)
    return d


def regime_series(mkt: str):
    """벤치마크가 200일선 위인 날짜 집합"""
    b = fetch(BENCH[mkt], "5y")
    if not b:
        return None
    s200 = sma(b["c"], 200)
    return {day_key(b["t"][i], mkt) for i in range(len(b["c"])) if not np.isnan(s200[i]) and b["c"][i] > s200[i]}


def entry_signal(d, i, regime_ok: bool):
    """i번째 봉 종가 기준 진입 조건. 통과하면 (강도) 반환"""
    if not regime_ok or i < max(200, BRK_N) + 1:
        return None
    c = d["c"][i]
    if np.isnan(d["sma200"][i]) or np.isnan(d["hh"][i]) or np.isnan(d["vavg"][i]) or np.isnan(d["ret"][i]):
        return None
    if PULLBACK and c > d["sma200"][i] and d["sma50"][i] > d["sma200"][i] and d["ret"][i] >= RET_MIN \
            and d["rsi"][i] < RSI_PB and c < d["c"][i - 1] and ATR_PCT_LO <= d["atr"][i] / c <= ATR_PCT_HI \
            and c > d["sma50"][i] * 0.93:
        return ("눌림", float(d["ret"][i]))   # 상승 추세 종목이 단기 과매도 → 반등 노림
    if not (c > d["sma50"][i] > d["sma200"][i]):
        return None
    if c <= d["hh"][i]:                       # N일 고가 돌파
        return None
    if c > d["hh"][i] * EXT_MAX or c > d["sma50"][i] * SMA50_EXT:
        return None
    if d["vavg"][i] <= 0 or d["v"][i] < VOL_MULT * d["vavg"][i]:
        return None
    if d["ret"][i] < RET_MIN:
        return None
    ap = d["atr"][i] / c
    if not (ATR_PCT_LO <= ap <= ATR_PCT_HI):
        return None
    return ("돌파", float(d["ret"][i]))


# ───────────────────────── 백테스트 ─────────────────────────
def simulate_symbol(d, mkt, reg):
    """한 종목의 모든 거래 (겹치지 않게). 반환: [dict(entry_i, exit_i, ...)]"""
    n, trades, i = len(d["c"]), [], 0
    keys = [day_key(t, mkt) for t in d["t"]]
    while i < n - 2:
        sg = entry_signal(d, i, keys[i] in reg)
        s = sg[1] if sg else None
        if s is None:
            i += 1
            continue
        e = i + 1
        if d["o"][e] > d["c"][i] * (1 + GAP_SKIP):
            i += 1
            continue
        ent = d["o"][e]
        stop0 = ent - STOP_ATR * d["atr"][i]
        if stop0 <= 0 or stop0 >= ent:
            i += 1
            continue
        stop, hi, a, exit_i, exit_p = stop0, d["c"][i], d["atr"][i], None, None
        for j in range(e, n):
            if d["o"][j] <= stop:
                exit_i, exit_p = j, d["o"][j]
            elif d["l"][j] <= stop:
                exit_i, exit_p = j, stop
            if exit_i is not None:
                break
            if MAX_HOLD and j - e + 1 >= MAX_HOLD:      # 시간 정리: 마지막 날 종가
                exit_i, exit_p = j, d["c"][j]
                break
            hi = max(hi, d["c"][j])
            a = d["atr"][j] if not np.isnan(d["atr"][j]) else a
            stop = max(stop, hi - TRAIL_ATR * a)
        if exit_i is None:                       # 아직 보유 중 → 마지막 종가로 평가
            exit_i, exit_p = n - 1, d["c"][-1]
        risk = (ent - stop0) / ent
        cost = COST[mkt]
        ret = exit_p / ent - 1 - cost
        trades.append({"ei": e, "xi": exit_i, "t_in": d["t"][e], "t_out": d["t"][exit_i], "ent": ent, "ret": ret,
                       "risk": risk, "R": ret / risk, "strength": s, "kind": sg[0]})
        i = exit_i + 1
    return trades


def backtest_basic(mkt: str, max_syms: int = 200):
    reg = regime_series(mkt)
    if reg is None:
        return {"err": "벤치마크 데이터 없음"}
    allt, used = [], 0
    for s in list(universe(mkt))[:max_syms]:
        d = fetch(ysym(mkt, s), "5y")
        if not d:
            continue
        used += 1
        d = prep(dict(d))
        for t in simulate_symbol(d, mkt, reg):
            t["sym"] = s
            allt.append(t)
        time.sleep(0.05)
    if used < 10 or len(allt) < 5:
        return {"err": f"데이터 부족 (종목 {used}, 거래 {len(allt)})", "used": used}
    allt.sort(key=lambda t: (t["t_in"], -t["strength"]))
    eq, peak, mdd, openp, taken = 1.0, 1.0, 0.0, [], []
    for t in allt:                                # 포트폴리오: 동시 MAX_POS, 1% 리스크 사이징
        openp = [p for p in openp if p["t_out"] > t["t_in"]]
        for p in [p for p in taken if p["done"] is False and p["t_out"] <= t["t_in"]]:
            eq *= 1 + p["w"] * p["ret"]
            p["done"] = True
            peak = max(peak, eq)
            mdd = max(mdd, 1 - eq / peak)
        if len(openp) >= MAX_POS:
            continue
        w = min(MAX_WEIGHT, RISK_PER_TRADE / t["risk"])
        q = dict(t, w=w, done=False)
        openp.append(q)
        taken.append(q)
    for p in sorted([p for p in taken if not p["done"]], key=lambda p: p["t_out"]):
        eq *= 1 + p["w"] * p["ret"]
        peak = max(peak, eq)
        mdd = max(mdd, 1 - eq / peak)
    R = np.array([t["R"] for t in allt])
    wins, loss = R[R > 0], R[R <= 0]
    pf = wins.sum() / abs(loss.sum()) if len(loss) and loss.sum() != 0 else float("inf")
    yrs = (allt[-1]["t_out"] - allt[0]["t_in"]) / 86400 / 365.25
    b = fetch(BENCH[mkt], "5y")
    bh = b["c"][-1] / b["c"][0] - 1 if b else float("nan")
    hold = np.mean([(t["t_out"] - t["t_in"]) / 86400 for t in allt])
    return {"market": mkt, "symbols": used, "trades": len(allt), "taken": len(taken), "win": float((R > 0).mean()),
            "avgR": float(R.mean()), "pf": float(pf), "best": float(R.max()), "worst": float(R.min()),
            "ret": eq - 1, "cagr": eq ** (1 / max(yrs, 0.5)) - 1, "mdd": mdd, "bench": bh,
            "hold_days": float(hold), "years": yrs, "ts": time.time()}


def gate_ok(r) -> bool:
    return bool(r and "err" not in r and r["trades"] >= GATE_MIN_TRADES and r["avgR"] >= GATE_MIN_EXP and r["pf"] >= GATE_MIN_PF)


def fmt_bt(r) -> str:
    name = "🇰🇷 국내" if r.get("market") == "kr" else "🇺🇸 미국"
    if "err" in r:
        return f"{name} 학습 실패: {r['err']}"
    g = "✅ 알림 ON (검증구간 기준 통과)" if gate_ok(r) else "⛔ 알림 OFF (기준 미달 — 기대값이 불확실)"
    head = (f"🧠 <b>{name} 패턴 학습</b> · {r['symbols']}종목 · 패턴·조합 {r['tested']}개 검사\n"
            f"• 평균(아무 날이나 진입) 학습 {r['base_train']:+.2f}R / 검증 {r['base_test']:+.2f}R\n")
    if not r["rules"]:
        return head + "• 학습과 검증을 모두 통과한 패턴이 없어요 → 알림 OFF\n⚠️ 이건 '이 시장은 지금 규칙으로 못 번다'는 정직한 결과예요."
    rl = "\n".join(f"  ▸ {' + '.join(x['names'])}\n     학습 {x['trainR']:+.2f}R(n={x['trainN']}) → 검증 {x['testR']:+.2f}R(n={x['testN']})" for x in r["rules"])
    return (head + f"• 살아남은 규칙 {len(r['rules'])}개:\n{rl}\n"
            f"• <b>검증구간 성적</b>({r.get('oos_years', 0):.1f}년): 거래 {r['trades']}회 · 승률 {r['win']*100:.0f}% · 평균 {r['avgR']:+.2f}R · PF {r['pf']:.2f} · 평균 보유 {r['hold_days']:.0f}일 · 모드 {MODE}\n"
            f"• 포트폴리오(동시 {MAX_POS}종목·1%리스크): {r['ret']*100:+.0f}% · 최대낙폭 -{r['mdd']*100:.0f}% · 같은 기간 지수 {r['bench']*100:+.0f}%\n"
            f"• {g}\n• 판정 기록: 과거 {r.get('pop', 0):,}일 (비슷한 날 찾기·예상 매도가에 씀)\n⚠️ 현재 대형주 목록 기준(생존편향) + 비용 가정 포함. 수치는 '상한'으로 보세요.")


# ───────────────────────── 차트 지식 라이브러리 + 자동 선별 ─────────────────────────
def rmax(x, n):
    """i 시점 '직전 n개(i 제외)' 최대"""
    o = np.full(len(x), np.nan)
    if len(x) > n:
        w = np.lib.stride_tricks.sliding_window_view(x, n)
        o[n:] = w[:-1].max(axis=1)
    return o


def rmin(x, n):
    o = np.full(len(x), np.nan)
    if len(x) > n:
        w = np.lib.stride_tricks.sliding_window_view(x, n)
        o[n:] = w[:-1].min(axis=1)
    return o


def ema(x, n):
    k, o = 2 / (n + 1), np.empty(len(x))
    o[0] = x[0]
    for i in range(1, len(x)):
        o[i] = x[i] * k + o[i - 1] * (1 - k)
    return o


def shift(x, k):
    o = np.full(len(x), np.nan)
    o[k:] = x[:-k]
    return o


def features(d):
    """차트 패턴·지표 약 35개 → (이름 리스트, bool 행렬 n×P). 각 값은 i번째 봉 종가까지의 정보만 사용"""
    o, h, l, c, v = d["o"], d["h"], d["l"], d["c"], d["v"]
    n = len(c)
    s10, s20, s50, s200 = sma(c, 10), sma(c, 20), sma(c, 50), sma(c, 200)
    at = d["atr"] if "atr" in d else atr(h, l, c)
    r3, r14 = rsi(c, 3), rsi(c, 14)
    e12, e26 = ema(c, 12), ema(c, 26)
    macd = e12 - e26
    sig = ema(macd, 9)
    sd20 = np.full(n, np.nan)
    if n >= 20:
        sd20[19:] = np.lib.stride_tricks.sliding_window_view(c, 20).std(axis=1)
    bu, bl = s20 + 2 * sd20, s20 - 2 * sd20
    bbw = (bu - bl) / s20
    vavg = np.roll(sma(v, 20), 1)
    v5 = sma(v, 5)
    hh20, hh55, hh250 = rmax(h, 20), rmax(h, 55), rmax(h, 250)
    ll20 = rmin(l, 20)
    body, rng = abs(c - o), np.maximum(h - l, 1e-9)
    lo_sh, up_sh = np.minimum(o, c) - l, h - np.maximum(o, c)
    pc, po = shift(c, 1), shift(o, 1)
    ret1 = c / pc - 1
    ret126 = d["ret"] if "ret" in d else np.full(n, np.nan)
    with np.errstate(all="ignore"):
        bb_min = rmin(bbw, 60)
        box = (rmax(h, 20) - rmin(l, 20)) / c
        F = {
            "정배열(20>50>200)": (s20 > s50) & (s50 > s200),
            "200일선 위": c > s200,
            "50일선 상승중": s50 > shift(s50, 10),
            "20일선 위": c > s20,
            "20일 신고가 돌파": c > hh20,
            "55일 신고가 돌파": c > hh55,
            "52주 신고가 근접(3%)": c >= 0.97 * hh250,
            "박스권 돌파(좁은 20일)": (shift(box, 1) < 0.12) & (c > hh20),
            "거래량 급증 1.5배": v > 1.5 * vavg,
            "거래량 급증 2.5배": v > 2.5 * vavg,
            "거래량 마름(수축)": shift(v5, 1) < 0.7 * vavg,
            "RSI3 과매도(<15)": r3 < 15,
            "RSI14 강세구간(50~70)": (r14 >= 50) & (r14 <= 70),
            "RSI14 과열(>70)": r14 > 70,
            "MACD 골든크로스": (macd > sig) & (shift(macd, 1) <= shift(sig, 1)),
            "MACD 0선 위": macd > 0,
            "상승 다이버전스": (c <= 1.02 * ll20) & (r14 > shift(r14, 10) + 5) & (shift(r14, 10) < 40),
            "볼린저 수축(저점권)": bbw <= 1.1 * bb_min,
            "볼린저 상단 돌파": c > bu,
            "볼린저 하단 이탈 후 복귀": (shift(c, 1) < shift(bl, 1)) & (c > bl),
            "ATR 수축": at < 0.8 * shift(at, 20),
            "장대양봉": ((c - o) > 1.5 * at) & (c >= h - 0.2 * rng),
            "망치형(하락 뒤)": (lo_sh > 2 * body) & (up_sh < body + 0.1 * rng) & (c < s20),
            "상승 장악형": (c > o) & (po > pc) & (c > po) & (o < pc),
            "갭 상승 후 양봉 유지": (o > shift(h, 1) * 1.01) & (c > o),
            "3일 하락 뒤 양봉": (shift(c, 1) < shift(c, 2)) & (shift(c, 2) < shift(c, 3)) & (c > o),
            "인사이드바 상향 돌파": (shift(h, 1) < shift(h, 2)) & (shift(l, 1) > shift(l, 2)) & (c > shift(h, 1)),
            "20일선 이격 -5%": c < 0.95 * s20,
            "20일선 지지 반등": (l <= 1.01 * s20) & (c > s20) & (s20 > shift(s20, 5)),
            "50일선 지지 반등": (l <= 1.01 * s50) & (c > s50),
            "전일 급락(-3%) 뒤": shift(ret1, 1) < -0.03,
            "6개월 강세(+20%)": ret126 > 0.20,
            "10일선 위 연속 3일": (c > s10) & (shift(c, 1) > shift(s10, 1)) & (shift(c, 2) > shift(s10, 2)),
        }
    names = list(F)
    M = np.zeros((n, len(names)), dtype=bool)
    for k, nm in enumerate(names):
        a = np.asarray(F[nm])
        M[:, k] = np.where(np.isnan(a.astype(float)), False, a) if a.dtype != bool else a
    M[:210] = False                      # 200일선 등 계산 안정 구간 제외
    return names, M


HOLD_CAP = MAX_HOLD if MAX_HOLD else 40


def outcome(d, i, mkt):
    """i봉 종가에 신호 → 다음 봉 시초가 진입 → 손절/추적/기간 규칙으로 청산한 결과. 갭 과다·불가 시 None"""
    n = len(d["c"])
    e = i + 1
    if e >= n or np.isnan(d["atr"][i]):
        return None
    ent = d["o"][e]
    if ent > d["c"][i] * (1 + GAP_SKIP):
        return None
    stop0 = ent - STOP_ATR * d["atr"][i]
    if stop0 <= 0 or stop0 >= ent:
        return None
    stop, hi, a, xi, xp = stop0, d["c"][i], d["atr"][i], None, None
    for j in range(e, min(n, e + HOLD_CAP + 1)):
        if d["o"][j] <= stop:
            xi, xp = j, d["o"][j]
        elif d["l"][j] <= stop:
            xi, xp = j, stop
        if xi is not None:
            break
        if j - e + 1 >= HOLD_CAP:
            xi, xp = j, d["c"][j]
            break
        hi = max(hi, d["c"][j])
        a = d["atr"][j] if not np.isnan(d["atr"][j]) else a
        stop = max(stop, hi - TRAIL_ATR * a)
    if xi is None:
        return None
    risk = (ent - stop0) / ent
    ret = xp / ent - 1 - COST[mkt]
    return ret, risk, xi


def portfolio(trades):
    """동시 MAX_POS·1% 리스크 사이징 포트폴리오. 반환 (최종수익, 최대낙폭)"""
    trades = sorted(trades, key=lambda t: (t["t_in"], -t["strength"]))
    eq, peak, mdd, openp, taken = 1.0, 1.0, 0.0, [], []
    for t in trades:
        for p in [p for p in taken if not p["done"] and p["t_out"] <= t["t_in"]]:
            eq *= 1 + p["w"] * p["ret"]
            p["done"] = True
            peak = max(peak, eq)
            mdd = max(mdd, 1 - eq / peak)
        openp = [p for p in openp if p["t_out"] > t["t_in"]]
        if len(openp) >= MAX_POS:
            continue
        q = dict(t, w=min(MAX_WEIGHT, RISK_PER_TRADE / t["risk"]), done=False)
        openp.append(q)
        taken.append(q)
    for p in sorted([p for p in taken if not p["done"]], key=lambda p: p["t_out"]):
        eq *= 1 + p["w"] * p["ret"]
        peak = max(peak, eq)
        mdd = max(mdd, 1 - eq / peak)
    return eq - 1, mdd, len(taken)


def pick_events(mask, ev_xi, cooldown_from=0):
    """신호 날짜 중 직전 거래가 끝난 뒤의 것만 (겹침 제거)"""
    out, last = [], -1
    for i in np.flatnonzero(mask):
        if i < cooldown_from or np.isnan(ev_xi[i]) or i <= last:
            continue
        out.append(i)
        last = int(ev_xi[i])
    return out


def summarize(R):
    R = np.array(R, dtype=float)
    if len(R) == 0:
        return 0, 0.0, 0.0
    se = R.std(ddof=1) / math.sqrt(len(R)) if len(R) > 1 else 9.9
    return len(R), float(R.mean()), float(R.mean() / se) if se > 0 else 0.0


SEL_MIN_N, SEL_MIN_T, SEL_EDGE = 40, 2.5, 0.10   # 학습구간: 표본 40+, t값 2.5+, 평균 대비 +0.10R 이상
TEST_MIN_N, TEST_MIN_R = 15, 0.05                # 검증구간(뒤 30%)에서도 +0.05R 이상


def learn(mkt: str, max_syms: int = 200):
    """① 패턴 35개 계산 ② 앞 70%(학습)에서 기대값 높은 패턴·2개 조합 선별 ③ 뒤 30%(검증)에서 재확인 ④ 검증구간 성적을 보고"""
    reg = regime_series(mkt)
    if reg is None:
        return {"err": "벤치마크 데이터 없음"}
    data, names = [], None
    for s in list(universe(mkt))[:max_syms]:
        d = fetch(ysym(mkt, s), "5y")
        if not d:
            continue
        d = prep(dict(d))
        names, F = features(d)
        n = len(d["c"])
        keys = [day_key(t, mkt) for t in d["t"]]
        ok = np.array([k in reg for k in keys])
        R = np.full(n, np.nan); RISK = np.full(n, np.nan); XI = np.full(n, np.nan); RET = np.full(n, np.nan)
        MFE = np.full(n, np.nan)
        for i in range(210, n - 2):
            if not ok[i]:
                continue
            oc = outcome(d, i, mkt)
            if oc:
                RET[i], RISK[i], XI[i] = oc
                R[i] = oc[0] / oc[1]
                MFE[i] = d["h"][i + 1:oc[2] + 1].max() / d["o"][i + 1] - 1
        data.append({"sym": s, "d": d, "F": F, "ok": ok, "R": R, "RET": RET, "RISK": RISK, "XI": XI, "MFE": MFE})
        time.sleep(0.03)
    if len(data) < 10:
        return {"err": f"데이터 부족 (종목 {len(data)})"}
    allt = np.concatenate([x["d"]["t"][210:] for x in data])
    split_t = np.quantile(allt, 0.70)
    P = len(names)

    def ev(mask_fn, lo_t, hi_t):
        """(R 리스트) — 구간 [lo_t, hi_t) 안에서 겹침 제거한 이벤트"""
        out = []
        for x in data:
            m = mask_fn(x) & x["ok"] & (x["d"]["t"] >= lo_t) & (x["d"]["t"] < hi_t)
            for i in pick_events(m, x["XI"]):
                out.append(x["R"][i])
        return out

    base_tr = summarize(ev(lambda x: np.ones(len(x["ok"]), bool), 0, split_t))
    base_te = summarize(ev(lambda x: np.ones(len(x["ok"]), bool), split_t, 9e18))
    cands = []
    for k in range(P):
        n1, m1, t1 = summarize(ev(lambda x, k=k: x["F"][:, k], 0, split_t))
        cands.append(([k], n1, m1, t1))
    singles = sorted([c for c in cands if c[1] >= 20 and c[2] > base_tr[1]], key=lambda c: -c[3])[:12]
    for a in range(len(singles)):
        for b in range(a + 1, len(singles)):
            ka, kb = singles[a][0][0], singles[b][0][0]
            n1, m1, t1 = summarize(ev(lambda x, ka=ka, kb=kb: x["F"][:, ka] & x["F"][:, kb], 0, split_t))
            cands.append(([ka, kb], n1, m1, t1))
    passed = [c for c in cands if c[1] >= SEL_MIN_N and c[3] >= SEL_MIN_T and c[2] >= base_tr[1] + SEL_EDGE]
    passed.sort(key=lambda c: -c[3])
    rules = []
    for ks, n1, m1, t1 in passed:
        if len(rules) >= 4:
            break
        if any(set(r["idx"]) <= set(ks) for r in rules):      # 이미 뽑은 규칙에 포함되는 조합은 중복이라 제외
            continue
        n2, m2, t2 = summarize(ev(lambda x, ks=ks: np.logical_and.reduce([x["F"][:, k] for k in ks]), split_t, 9e18))
        if n2 >= TEST_MIN_N and m2 >= TEST_MIN_R:
            rules.append({"names": [names[k] for k in ks], "idx": ks, "trainN": n1, "trainR": round(m1, 3), "trainT": round(t1, 1),
                          "testN": n2, "testR": round(m2, 3)})
    info = {"market": mkt, "symbols": len(data), "base_train": round(base_tr[1], 3), "base_test": round(base_te[1], 3),
            "tested": len(cands), "rules": rules, "years": (allt.max() - allt.min()) / 86400 / 365.25, "ts": time.time()}
    try:
        _build_pop(mkt, data, names, split_t, rules)
        info["pop"] = int(len(POP[mkt]["ret"])) if mkt in POP else 0
    except Exception:
        log.exception("기록 만들기 오류")
    if not rules:
        info.update({"trades": 0, "avgR": 0.0, "pf": 0.0, "win": 0.0, "ret": 0.0, "cagr": 0.0, "mdd": 0.0, "hold_days": 0.0,
                     "bench": 0.0, "best": 0.0, "worst": 0.0})
        return info
    trades = []                                    # 검증구간에서 규칙 합집합으로 실제 거래한 것
    for x in data:
        fire = np.zeros(len(x["ok"]), bool)
        for r in rules:
            fire |= np.logical_and.reduce([x["F"][:, k] for k in r["idx"]])
        m = fire & x["ok"] & (x["d"]["t"] >= split_t)
        for i in pick_events(m, x["XI"]):
            xi = int(x["XI"][i])
            trades.append({"sym": x["sym"], "t_in": x["d"]["t"][i + 1], "t_out": x["d"]["t"][xi], "ret": x["RET"][i],
                           "risk": x["RISK"][i], "R": x["R"][i], "strength": x["R"][i] if False else float(x["d"]["ret"][i])})
    if len(trades) < 3:
        info.update({"trades": len(trades), "avgR": 0.0, "pf": 0.0, "win": 0.0, "ret": 0.0, "cagr": 0.0, "mdd": 0.0,
                     "hold_days": 0.0, "bench": 0.0, "best": 0.0, "worst": 0.0})
        return info
    R = np.array([t["R"] for t in trades])
    wins, loss = R[R > 0], R[R <= 0]
    pf = wins.sum() / abs(loss.sum()) if len(loss) and loss.sum() != 0 else 9.99
    ret, mdd, taken = portfolio(trades)
    yrs = max((max(t["t_out"] for t in trades) - min(t["t_in"] for t in trades)) / 86400 / 365.25, 0.3)
    b = fetch(BENCH[mkt], "5y")
    bi = np.searchsorted(b["t"], split_t) if b else 0
    bh = b["c"][-1] / b["c"][min(bi, len(b["c"]) - 1)] - 1 if b else 0.0
    info.update({"trades": len(trades), "taken": taken, "win": float((R > 0).mean()), "avgR": float(R.mean()), "pf": float(pf),
                 "best": float(R.max()), "worst": float(R.min()), "ret": ret, "cagr": (1 + ret) ** (1 / yrs) - 1, "mdd": mdd,
                 "bench": float(bh), "hold_days": float(np.mean([(t["t_out"] - t["t_in"]) / 86400 for t in trades])),
                 "oos_years": yrs})
    return info


def rule_fire(d, mkt, rules):
    """실시간: 마지막 봉에서 선별된 규칙이 켜졌는지 → (규칙, 근거 패턴 이름들) 또는 None"""
    names, F = features(d)
    i = len(d["c"]) - 1
    if i < 210:
        return None
    best = None
    for r in rules:
        if all(F[i, k] for k in r["idx"]):
            if best is None or r["trainT"] > best["trainT"]:
                best = r
    return best


def backtest(mkt: str, max_syms: int = 200):
    return learn(mkt, max_syms)


# ───────────────────────── 판정 엔진 (V2) ─────────────────────────
# 과거 5년 '모든 날'의 차트 상태(패턴 33개 켜짐/꺼짐)와 그날 샀다면의 실제 결과를 기록(POP)으로 갖고,
# 오늘과 비슷한 날들의 승률을 '본전 승률'과 비교해 사세요/조금만/패스를 정함
POP = {}
HX_K = float(os.getenv("SW_K", "30"))                 # 축소 추정: 기록이 적으면 본전 승률 쪽으로 당김
EDGE_BUY = float(os.getenv("SW_EDGE", "0.03"))        # 종합 추정이 본전보다 3%p↑ → 사세요
EDGE_SMALL = float(os.getenv("SW_EDGE_SMALL", "0.01"))  # 1%p↑ → 조금만
SIM_N, BE_N = 50, 300
_SRC_W = {"sim": 1.0, "flow": 0.5, "rule": 0.6, "cal": 0.7, "sit": 0.5}
VB_KO = {0: "변동성 낮음", 1: "변동성 보통", 2: "변동성 높음"}
SIT_KEYS = (("hi52", "52주 신고가 영역"), ("rs1", "지수보다 강함"), ("rs0", "지수보다 약함"), ("vsp", "거래량 급증(2배↑)"),
            ("hot", "과열(RSI14 70↑)"), ("ext", "20일선 이격 10%↑"))


def _vband(ap):
    return 0 if ap < 0.025 else 1 if ap < 0.045 else 2


def _bench_r6(mkt):
    b = fetch(BENCH[mkt], "5y")
    out = {}
    if b:
        c = b["c"]
        for i in range(RET_N, len(c)):
            out[day_key(b["t"][i], mkt)] = c[i] / c[i - RET_N] - 1
    return out


def _sit_arrays(d, mkt, br6):
    """날짜별 상황 (52주 신고가 영역·지수 대비 강약·거래량 급증·과열·이격·변동성 칸)"""
    c, h, v = d["c"], d["h"], d["v"]
    n = len(c)
    hi = prior_high(h, 250)
    r14 = rsi(c, 14)
    s20 = sma(c, 20)
    with np.errstate(divide="ignore", invalid="ignore"):
        out = {"hi52": np.where(np.isnan(hi), False, c >= hi * 0.97),
               "vsp": np.where(np.isnan(d["vavg"]), False, v >= 2 * d["vavg"]),
               "hot": np.nan_to_num(r14) > 70,
               "ext": np.where(np.isnan(s20), False, c / s20 - 1 > 0.10),
               "vb": np.array([_vband(x) if not np.isnan(x) else 1 for x in d["atr"] / c], dtype=np.int8)}
    rs = np.full(n, -1, dtype=np.int8)
    for i in range(n):
        r6 = d["ret"][i]
        b6 = br6.get(day_key(d["t"][i], mkt))
        if b6 is not None and not np.isnan(r6):
            rs[i] = 1 if r6 > b6 else 0
    out["rs"] = rs
    return out
FLOW_KO = {0: "약세", 1: "보합", 2: "강세"}


def _flow_map(mkt):
    """지수 20일 수익률로 날짜별 시장 흐름: 0 약세(-3%↓) / 1 보합 / 2 강세(+3%↑)"""
    b = fetch(BENCH[mkt], "5y")
    if not b:
        return {}
    c = b["c"]
    out = {}
    for i in range(20, len(c)):
        r = c[i] / c[i - 20] - 1
        out[day_key(b["t"][i], mkt)] = 0 if r < -0.03 else 2 if r > 0.03 else 1
    return out


def _build_pop(mkt, data, names, split_t, rules):
    fm = _flow_map(mkt)
    br6 = _bench_r6(mkt)
    B, RET, RISK, HOLD, MFE, T, SY, IX, FL, FI, OOS, EV = [], [], [], [], [], [], [], [], [], [], [], []
    SI = {k: [] for k in ("hi52", "vsp", "hot", "ext", "vb", "rs")}
    for x in data:
        d, F = x["d"], x["F"]
        idx = np.flatnonzero(x["ok"] & ~np.isnan(x["RET"]))
        if not len(idx):
            continue
        fire = np.full(len(d["c"]), -1, dtype=np.int16)
        for k in range(len(rules) - 1, -1, -1):       # 앞 규칙(검증 t값 높은 것)이 우선
            m = np.logical_and.reduce([F[:, j] for j in rules[k]["idx"]])
            fire[m] = k
        ev = set(pick_events((fire >= 0) & x["ok"], x["XI"]))   # 규칙 신호 중 거래가 안 겹치는 것만 (실제로 한 번씩 산 경우)
        sa = _sit_arrays(d, mkt, br6)
        for i in idx:
            for k_ in SI: SI[k_].append(sa[k_][i])
            B.append(F[i]); RET.append(x["RET"][i]); RISK.append(x["RISK"][i]); HOLD.append(x["XI"][i] - i)
            MFE.append(x["MFE"][i]); T.append(d["t"][i]); SY.append(x["sym"]); IX.append(i)
            FL.append(fm.get(day_key(d["t"][i], mkt), 1)); FI.append(fire[i]); OOS.append(d["t"][i] >= split_t); EV.append(i in ev)
    if not B:
        return
    bits = np.array(B, dtype=bool)
    POP[mkt] = {"bits": bits, "cnt": bits.sum(1).astype(np.int32), "ret": np.array(RET), "risk": np.array(RISK),
                "hold": np.array(HOLD, dtype=float), "mfe": np.array(MFE), "t": np.array(T), "sym": np.array(SY),
                "i": np.array(IX), "flow": np.array(FL, dtype=np.int8), "fire": np.array(FI, dtype=np.int16),
                "oos": np.array(OOS, dtype=bool), "ev": np.array(EV, dtype=bool), "names": list(names), "ts": time.time()}
    for k_, xs in SI.items():
        POP[mkt][k_] = np.array(xs, dtype=(np.int8 if k_ in ("vb", "rs") else bool))
    log.info("%s 기록 %d일 (패턴 %d개)", mkt, len(B), len(names))


def _similar(P, row, k, sym=None, t_now=None):
    """오늘 패턴과 겹침(자카드)이 큰 과거 날 k개. 같은 종목·5거래일 이내 중복은 하나만"""
    inter = P["bits"] @ row.astype(np.int32)
    uni = P["cnt"] + int(row.sum()) - inter
    with np.errstate(divide="ignore", invalid="ignore"):
        jac = np.where(uni > 0, inter / uni, 0.0)
    if t_now is not None:
        jac = np.where(P["t"] < t_now - 3 * 86400, jac, -1.0)   # 결과가 확정된 과거만
    m = min(len(jac), max(k * 8, 400))
    cand = np.argpartition(-jac, m - 1)[:m]
    cand = cand[np.lexsort((-P["t"][cand], -jac[cand]))]
    out, seen = [], {}
    for j in cand:
        if jac[j] < 0:
            continue
        s, ii = P["sym"][j], P["i"][j]
        if any(abs(ii - q) < 5 for q in seen.get(s, ())):
            continue
        seen.setdefault(s, []).append(ii)
        out.append(j)
        if len(out) >= k:
            break
    return np.array(out, dtype=int), (float(np.mean(jac[out])) if out else 0.0)


def _shr(w, n, be):
    return (w + HX_K * be) / (n + HX_K)


def _w4(d):
    if d is None:
        return "—"
    p = round(d * 100)
    if p >= EDGE_BUY * 100:
        return f"사세요({p:+d}%p)"
    if p >= EDGE_SMALL * 100:
        return f"조금 유리({p:+d}%p)"
    if p > -3:
        return f"비추천({p:+d}%p)"
    return f"사지 마세요({p:+d}%p)"


def _live_stats(mkt):
    # 끝까지 결과가 난 신호만 (최근 신호는 손절난 것만 먼저 채점돼 성적이 나빠 보이는 쏠림을 막음)
    old = (HOLD_CAP * 1.6 + 4) * 86400
    xs = [g for g in ST.get("sig", []) if g["mkt"] == mkt and g.get("verdict") in ("사세요", "조금만") and g.get("res") in ("W", "L")
          and time.time() - g["t"] > old]
    return len(xs), sum(1 for g in xs if g["res"] == "W")


def _pct(x):
    return f"{x * 100:.0f}%"


def _cal_lookup(mkt, e, be):
    """🎯 봇 확률 보정: 봇이 이 정도(5% 구간)로 본 실전 신호가 실제로 몇 % 맞았나 → 구간 평균 쪽으로 축소"""
    lo = int(e * 20) / 20.0
    old = (HOLD_CAP * 1.6 + 4) * 86400
    xs = [g for g in ST.get("sig", []) if g["mkt"] == mkt and g.get("auto") and g.get("res") in ("W", "L") and g.get("est0") is not None
          and time.time() - g["t"] > old and lo <= g["est0"] < lo + 0.05]
    if not xs:
        return {"n": 0, "lo": lo, "hi": lo + 0.05, "est": e, "w": 0}
    n = len(xs); w = sum(1 for g in xs if g["res"] == "W")
    em = sum(g["est0"] for g in xs) / n
    return {"n": n, "lo": lo, "hi": lo + 0.05, "w": w, "est": (w + HX_K * em) / (n + HX_K)}


def judge(mkt, sym, d, rf, rules):
    """d = prep 된 일봉. rf = 오늘 켜진 규칙(없으면 None) → 판정 dict"""
    P = POP.get(mkt)
    if not P:
        return None
    names, F = features(d)
    i = len(d["c"]) - 1
    row = F[i]
    c, a = float(d["c"][i]), float(d["atr"][i])
    sim, jm = _similar(P, row, SIM_N, sym, d["t"][i])
    wide, _ = _similar(P, row, BE_N, sym, d["t"][i])
    if len(wide) < 20:
        return None
    rw = P["ret"][wide]
    wins, loss = rw[rw > 0], -rw[rw <= 0]
    aw = float(wins.mean()) if len(wins) else 0.0
    al = float(loss.mean()) if len(loss) else 0.0
    be = al / (aw + al) if (aw + al) > 0 else 0.5
    fm = _flow_map(mkt)
    flow_now = fm.get(day_key(d["t"][i], mkt), 1)
    sa = _sit_arrays(d, mkt, _bench_r6(mkt))
    vb_now = int(sa["vb"][i])
    sit_now = []
    for key, lab in SIT_KEYS:
        on = (bool(sa["rs"][i] == 1) if key == "rs1" else bool(sa["rs"][i] == 0) if key == "rs0" else bool(sa[key][i]))
        if on: sit_now.append((key, lab))
    src = {}
    rs = P["ret"][sim]
    src["sim"] = (len(rs), int((rs > 0).sum()))
    fw = wide[P["flow"][wide] == flow_now]
    src["flow"] = (len(fw), int((P["ret"][fw] > 0).sum()))
    same_lab = None
    if rf is not None:
        k = next((q for q, r in enumerate(rules) if r is rf or r.get("names") == rf.get("names")), None)
        if k is not None:
            rm = (P["fire"] == k) & P["oos"] & P["ev"]
            rv = rm & (P["vb"] == vb_now) if "vb" in P else rm
            if int(rv.sum()) >= 20:
                rm, same_lab = rv, f"규칙 검증 구간 · {VB_KO[vb_now]}"
            else:
                same_lab = "규칙 검증 구간"
            src["rule"] = (int(rm.sum()), int((P["ret"][rm] > 0).sum()))
    sits = []
    for key, lab in sit_now:
        if key in ("rs1", "rs0"):
            if "rs" not in P: continue
            sw = wide[P["rs"][wide] == (1 if key == "rs1" else 0)]
        else:
            if key not in P: continue
            sw = wide[P[key][wide]]
        sits.append((lab, len(sw), int((P["ret"][sw] > 0).sum())))

    def mix(parts):
        num = den = 0.0
        for w_, n, wn in parts:
            if not n: continue
            wt = w_ * n / (n + HX_K)
            num += wt * (_shr(wn, n, be) - be); den += wt
        return (num / den) if den else 0.0
    parts = [(_SRC_W[kk], n, w) for kk, (n, w) in src.items()]
    ks = _SRC_W["sit"] / max(1, len(sits))
    parts += [(ks, n, w) for lab, n, w in sits]
    est0 = be + mix(parts)
    cal = _cal_lookup(mkt, est0, be)
    if cal["n"]:                                       # 보정 = 구간 실제 승률(구간 평균 쪽으로 축소)을 표본만큼 무게로 한 줄 더
        D_o = est0 - be
        den_o = sum(w_ * n / (n + HX_K) for w_, n, wn in parts if n)
        wt_c = _SRC_W["cal"] * cal["n"] / (cal["n"] + HX_K)
        D = (D_o * den_o + wt_c * (cal["est"] - be)) / (den_o + wt_c) if (den_o + wt_c) else 0.0
    else:
        D = est0 - be
    est = be + D
    if len(sim) < 20:
        verdict, why = "패스", "비슷한 과거 기록이 20번 미만이라 판단 보류"
    elif rf is None:
        verdict, why = "패스", "오늘은 검증된 진입 신호(규칙)가 켜지지 않았어요"
    elif D >= EDGE_BUY:
        verdict, why = "사세요", f"종합 추정 승률이 본전보다 {D * 100:+.0f}%p 높아요"
    elif D >= EDGE_SMALL:
        verdict, why = "조금만", f"본전보다 {D * 100:+.0f}%p — 우위가 작아 비중 절반"
    else:
        verdict, why = "패스", f"종합 추정 승률이 본전보다 {D * 100:+.0f}%p — 살 이유 부족"
    # 예상 매도가·보유일: 비슷한 300번 중 이익 낸 경우
    wr = wide[P["ret"][wide] > 0]
    tgt = None
    if len(wr) >= 5:
        q25, q50, q75 = np.percentile(P["ret"][wr], [25, 50, 75])
        tgt = {"p": c * (1 + q50), "lo": c * (1 + q25), "hi": c * (1 + q75), "r": float(q50),
               "days": float(np.median(P["hold"][wr])), "mfe": float(np.median(P["mfe"][wr]))}
    lr = wide[P["ret"][wide] <= 0]
    lose = {"r": float(np.median(P["ret"][lr])), "days": float(np.median(P["hold"][lr]))} if len(lr) else None
    stop = c - STOP_ATR * a
    risk = (c - stop) / c if c > 0 else 0.05
    w = min(MAX_WEIGHT, RISK_PER_TRADE / max(risk, 1e-4))
    if verdict == "조금만":
        w /= 2
    return {"mkt": mkt, "sym": sym, "c": c, "atr": a, "stop": stop, "risk": risk, "w": w, "tgt": tgt, "lose": lose,
            "be": be, "aw": aw, "al": al, "est": est, "est0": est0, "D": D, "src": src, "flow": flow_now, "jac": jm,
            "cal": cal, "sits": sits, "same_lab": same_lab, "vb": vb_now, "sit_now": [lab for _, lab in sit_now],
            "verdict": verdict, "why": why, "rf": rf, "row": row, "names": names, "d": d, "i": i, "nwide": len(wide)}


def _story(J):
    """메리트·리스크·향후 흐름 (숫자로만 만든 설명)"""
    d, i, mkt = J["d"], J["i"], J["mkt"]
    c, h, l, v = d["c"], d["h"], d["l"], d["v"]
    on = {n for n, b in zip(J["names"], J["row"]) if b}
    s20, s50, s200 = sma(c, 20)[i], sma(c, 50)[i], sma(c, 200)[i]
    r14 = rsi(c, 14)[i]
    hi52 = float(np.max(h[max(0, i - 250):i])) if i > 1 else float(h[i])
    lo20 = float(np.min(l[max(0, i - 20):i])) if i > 1 else float(l[i])
    vavg = float(np.mean(v[max(0, i - 20):i])) if i > 1 else float(v[i])
    vx = v[i] / vavg if vavg > 0 else 1.0
    r6 = d["ret"][i] if not np.isnan(d["ret"][i]) else None
    b = fetch(BENCH[mkt], "5y")
    br6 = None
    if b and len(b["c"]) > RET_N:
        br6 = b["c"][-1] / b["c"][-1 - RET_N] - 1
    ap = J["atr"] / J["c"]
    ext = c[i] / s20 - 1 if s20 > 0 else 0.0
    fp = lambda p: fmt_p(mkt, p)
    mer, rk = [], []
    if c[i] > s50 > s200:
        mer.append("상승 추세 정배열 (주가 > 50일선 > 200일선)")
    if r6 is not None:
        t = f"6개월 {r6 * 100:+.0f}%"
        if br6 is not None:
            t += f" (지수 {br6 * 100:+.0f}% → {'지수보다 강함' if r6 > br6 else '지수보다 약함'})"
        (mer if (br6 is None or r6 > br6) and r6 > 0 else rk).append(t)
    if c[i] >= hi52 * 0.97:
        mer.append("52주 신고가 영역 — 위에 물린 매물이 적음")
    if vx >= 1.5:
        mer.append(f"오늘 거래량 평소의 {vx:.1f}배 — 돈이 들어옴")
    elif vx < 0.8:
        rk.append(f"거래량 평소의 {vx:.1f}배 — 힘이 약함")
    for nm, txt in (("박스권 돌파(좁은 20일)", "좁은 박스권을 위로 돌파"), ("볼린저 수축(저점권)", "변동성 수축 뒤 — 크게 움직이기 직전 자리"),
                    ("MACD 골든크로스", "MACD 골든크로스 — 상승 전환 신호"), ("20일선 지지 반등", "20일선에서 지지받고 반등"),
                    ("상승 장악형", "상승 장악형 캔들"), ("장대양봉", "장대양봉 — 매수세 강함"), ("RSI3 과매도(<15)", "단기 과매도 — 반등 자리")):
        if nm in on:
            mer.append(txt)
    if r14 > 70:
        rk.append(f"RSI {r14:.0f} 과열 — 단기 숨 고르기 가능")
    if ext > 0.10:
        rk.append(f"20일선보다 {ext * 100:.0f}% 위 — 많이 벌어져 눌림 가능")
    if ap > 0.045:
        rk.append(f"하루 평균 {ap * 100:.1f}% 출렁임 — 변동성 큼")
    if J["flow"] == 0:
        rk.append("시장(지수) 최근 20일 약세")
    if hi52 > c[i] * 1.01 and hi52 < c[i] * 1.06:
        rk.append(f"52주 고점 {fp(hi52)}이 {(hi52 / c[i] - 1) * 100:.0f}% 위 — 저항 가능")
    fut = []
    t, ls = J["tgt"], J["lose"]
    if t:
        fut.append(f"오르면: 보통 {t['days']:.0f}거래일 안에 {t['r'] * 100:+.0f}% 수준에서 정리 (가는 길 고점 평균 {t['mfe'] * 100:+.0f}%)")
    if ls:
        fut.append(f"틀리면: 보통 {ls['days']:.0f}거래일 안에 {ls['r'] * 100:+.0f}%로 손절")
    fut.append(f"지지 {fp(lo20)} (최근 20일 저점) · " + (f"저항 {fp(hi52)} (52주 고점)" if hi52 > c[i] * 1.01 else "위로 저항 없음 (신고가 영역)"))
    fut.append(f"비슷한 과거 {J['nwide']}번: 평균 이익 {J['aw'] * 100:+.1f}% · 평균 손실 -{J['al'] * 100:.1f}%")
    return mer[:5], rk[:4], fut


def fmt_judge(J, head=True):
    mkt, sym = J["mkt"], J["sym"]
    nm = universe(mkt).get(sym, sym)
    fp = lambda p: fmt_p(mkt, p)
    mk = "🇰🇷 국내" if mkt == "kr" else "🇺🇸 미국"
    icon = {"사세요": "🟢", "조금만": "🟡", "패스": "⚪"}[J["verdict"]]
    L = []
    if head:
        L.append(f"{icon} <b>{J['verdict']}</b> {mk} · <b>{html_esc(nm)}</b> ({html_esc(sym)})")
    L.append(f"종가 {fp(J['c'])}")
    if J["verdict"] != "패스":
        L.append(f"🛒 <b>다음 거래일 시초가 매수</b> (시초가 {fp(J['c'] * (1 + GAP_SKIP))} 넘으면 사지 마세요)")
    L.append(f"🛑 손절 {fp(J['stop'])} ({-J['risk'] * 100:.1f}%) · 이후 종가 기준 추적 손절")
    t = J["tgt"]
    if t:
        L.append(f"💰 <b>{'산다면 ' if J['verdict'] == '패스' else ''}예상 매도가 {fp(t['p'])}</b> ({t['r'] * 100:+.1f}%) · 범위 {fp(t['lo'])}~{fp(t['hi'])} · 보통 {t['days']:.0f}거래일")
    if J["verdict"] != "패스":
        L.append(f"📦 비중: 자본의 약 {J['w'] * 100:.0f}%" + (" (조금만 → 절반)" if J["verdict"] == "조금만" else "") + f" · 손절 시 자본 -{J['w'] * J['risk'] * 100:.1f}%")
    mer, rk, fut = _story(J)
    L.append("")
    L.append("✅ <b>메리트</b>")
    L += [f" · {html_esc(x)}" for x in mer] or [" · 뚜렷한 장점 없음"]
    L.append("⚠️ <b>리스크</b>")
    L += [f" · {html_esc(x)}" for x in rk] or [" · 눈에 띄는 위험 신호 없음"]
    L.append("🔮 <b>향후 흐름</b>")
    L += [f" · {html_esc(x)}" for x in fut]
    L.append("")
    be = J["be"]
    L.append(f"🧮 <b>종합 추정 승률 {_pct(J['est'])}</b> <i>(본전 승률 {_pct(be)})</i> → {_w4(J['D'])}")
    src = J["src"]

    def line(lab, n, w):
        e = _shr(w, n, be)
        return f"{lab} {n}번: 승률 {_pct(w / n)} → 보정 {_pct(e)} <i>(본전 {_pct(be)})</i> → {_w4(e - be)}"
    if src.get("flow", (0, 0))[0]:
        L.append(line(f"📈 그중 시장 흐름 같은 때({FLOW_KO[J['flow']]})", *src["flow"]))
    c_ = J.get("cal") or {}
    if c_.get("n"):
        L.append(f"🎯 봇 확률 보정: {_pct(J['est0'])} → {_pct(c_['est'])} <i>(본전 {_pct(be)} · 봇 {c_['lo'] * 100:.0f}~{c_['hi'] * 100:.0f}% 구간 {c_['n']}번)</i> → {_w4(c_['est'] - be)}")
    else:
        L.append(f"🎯 봇 확률 보정: {_pct(J['est0'])} 구간({c_.get('lo', 0) * 100:.0f}~{c_.get('hi', 0) * 100:.0f}%) 실전 기록 쌓는 중")
    if src.get("sim", (0, 0))[0]:
        L.append(line(f"📚 비슷한 과거 (닮은 정도 {J['jac'] * 100:.0f}%)", *src["sim"]))
    if src.get("rule", (0, 0))[0]:
        L.append(line(f"📚 똑같은 조건 <i>({html_esc(J.get('same_lab') or '')})</i>", *src["rule"]))
    for lab, n, w in J.get("sits") or []:
        if n >= 5:
            L.append(line(f"📚 상황: {html_esc(lab)}", n, w))
        else:
            L.append(f"📚 상황: {html_esc(lab)} — 기록 적음 ({n}번)")
    if not J.get("sits"):
        L.append("📚 상황: 특이사항 없음")
    if J["rf"]:
        L.append(f"🔎 신호: {html_esc(' + '.join(J['rf']['names']))}")
    L.append("")
    L.append(f"🏁 <b>결론: {J['verdict']}</b> — {html_esc(J['why'])}")
    if J["verdict"] != "패스":
        L.append(f"👉 샀으면 <code>샀다 {html_esc(sym)} 가격</code>")
    return "\n".join(L)


def html_esc(x):
    return str(x).replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


def log_sig(J):
    d = J["d"]
    rec = {"id": f"{J['mkt']}:{J['sym']}:{day_key(d['t'][J['i']], J['mkt'])}", "mkt": J["mkt"], "sym": J["sym"],
           "t": float(d["t"][J["i"]]), "day": day_key(d["t"][J["i"]], J["mkt"]), "c": J["c"], "stop": J["stop"],
           "tgt": (J["tgt"] or {}).get("p"), "verdict": J["verdict"], "est": round(J["est"], 4), "be": round(J["be"], 4),
           "res": None, "ret": None, "auto": bool(J["rf"]), "est0": round(J.get("est0", J["est"]), 4),
           "sit": J.get("sit_now") or [], "flow": J.get("flow"), "vb": J.get("vb")}
    sig = ST.setdefault("sig", [])
    if any(g["id"] == rec["id"] for g in sig):
        return
    sig.append(rec)
    del sig[:-3000]


def grade_sigs():
    """기록한 신호를 실제 시세로 채점 (다음날 시초가 매수 → 손절·추적 손절·기간 규칙, 백테스트와 똑같이)"""
    done = 0
    for g in ST.get("sig", []):
        if g.get("res") is not None:
            continue
        d = fetch(ysym(g["mkt"], g["sym"]), "2y", ttl=600)
        if not d:
            continue
        d = prep(dict(d))
        idx = np.flatnonzero(np.abs(d["t"] - g["t"]) < 3600 * 12)
        if not len(idx):
            if time.time() - g["t"] > 40 * 86400:
                g["res"] = "x"
            continue
        i = int(idx[0])
        if i + 1 >= len(d["c"]):
            continue
        if d["o"][i + 1] > d["c"][i] * (1 + GAP_SKIP):
            g["res"] = "gap"
            continue
        oc = outcome(d, i, g["mkt"])
        if not oc:
            continue
        g["ret"] = round(float(oc[0]), 4)
        g["res"] = "W" if oc[0] > 0 else "L"
        done += 1
    if done:
        save()
    return done


def fmt_record():
    sig = ST.get("sig", [])
    L = ["📊 <b>실전 성적</b> (알림·판단한 신호를 실제 시세로 채점)"]
    for m in ("kr", "us"):
        L.append(f"<b>{'🇰🇷 국내' if m == 'kr' else '🇺🇸 미국'}</b>")
        for vd in ("사세요", "조금만", "패스"):
            xs = [g for g in sig if g["mkt"] == m and g["verdict"] == vd and g["auto"]]
            gr = [g for g in xs if g.get("res") in ("W", "L")]
            op = sum(1 for g in xs if g.get("res") is None)
            if not gr:
                L.append(f"  · {vd}: 채점된 것 없음" + (f" (진행 중 {op}번)" if op else ""))
                continue
            w = sum(1 for g in gr if g["res"] == "W")
            be = sum(g["be"] for g in gr) / len(gr)
            avg = sum(g["ret"] for g in gr) / len(gr)
            L.append(f"  · {vd} {len(gr)}번: 승률 {w / len(gr) * 100:.0f}% (본전 {be * 100:.0f}%) · 평균 {avg * 100:+.1f}%"
                     + (" · 표본 적음" if len(gr) < 20 else "") + (f" · 진행 중 {op}번" if op else ""))
    L.append("<i>패스 성적은 '안 산 게 맞았나' 확인용 · 진행 중인 신호는 손절난 것이 먼저 채점돼 처음엔 성적이 낮게 보여요</i>")
    gr = [g for g in sig if g.get("auto") and g.get("res") in ("W", "L")]
    L.append("")
    L.append("🎯 <b>봇 확률 보정표</b> (봇이 본 승률 구간 → 실제)")
    B = {}
    for g in gr:
        if g.get("est0") is None: continue
        lo = int(g["est0"] * 20) / 20.0
        t = B.setdefault(lo, [0, 0, 0.0]); t[0] += 1; t[1] += g["res"] == "W"; t[2] += g["est0"]
    if not B: L.append("  · 아직 없음")
    for lo in sorted(B):
        n, w, se = B[lo]
        L.append(f"  · {lo * 100:.0f}~{lo * 100 + 5:.0f}%: 봇 평균 {se / n * 100:.0f}% → 실제 {w / n * 100:.0f}% · {n}번")
    L.append("📚 <b>상황별 실전 성적</b> (괄호 = 평균 본전 승률)")
    S = {}
    for g in gr:
        for lab in (g.get("sit") or ["특이사항 없음"]):
            t = S.setdefault(lab, [0, 0, 0.0]); t[0] += 1; t[1] += g["res"] == "W"; t[2] += g["be"]
    if not S: L.append("  · 아직 없음")
    for lab, (n, w, sb) in sorted(S.items(), key=lambda x: -x[1][0]):
        L.append(f"  · {html_esc(lab)}: {w / n * 100:.0f}% ({sb / n * 100:.0f}%) · {n}번")
    L.append("📈 <b>시장 흐름별 실전 성적</b>")
    M = {}
    for g in gr:
        if g.get("flow") is None: continue
        t = M.setdefault(g["flow"], [0, 0, 0.0]); t[0] += 1; t[1] += g["res"] == "W"; t[2] += g["be"]
    if not M: L.append("  · 아직 없음")
    for fl in sorted(M):
        n, w, sb = M[fl]
        L.append(f"  · {FLOW_KO.get(fl, fl)}: {w / n * 100:.0f}% ({sb / n * 100:.0f}%) · {n}번")
    return "\n".join(L)


# ───────────────────────── 상태·텔레그램 ─────────────────────────
ST = {"pos": {}, "bt": {}, "last": {}, "chat": CHAT_ID, "offset": 0, "sig": []}
LOCK = threading.Lock()


def save():
    try:
        tmp = STATE_FILE + ".tmp"
        with open(tmp, "w") as f:
            json.dump({k: ST.get(k) for k in ("pos", "bt", "last", "chat", "offset", "sig")}, f, ensure_ascii=False)
        os.replace(tmp, STATE_FILE)
    except Exception as e:
        log.info("저장 실패 %s", e)


def load():
    try:
        with open(STATE_FILE) as f:
            ST.update(json.load(f))
    except Exception:
        pass


def tg(text: str):
    chat = ST.get("chat") or CHAT_ID
    if not (TELEGRAM_TOKEN and chat):
        log.info("TG(미전송) %s", text[:80])
        return
    for i in range(0, len(text), 3800):
        for html_mode in (True, False):
            try:
                p = {"chat_id": chat, "text": text[i:i + 3800], "disable_web_page_preview": True}
                if html_mode:
                    p["parse_mode"] = "HTML"
                r = requests.post(f"https://api.telegram.org/bot{TELEGRAM_TOKEN}/sendMessage", json=p, timeout=20)
                if r.ok:
                    break
            except Exception as e:
                log.info("TG 실패 %s", e)


def fmt_p(mkt, p):
    return f"{p:,.0f}원" if mkt == "kr" else f"${p:,.2f}"


# ───────────────────────── 실시간 스캔 ─────────────────────────
def scan(mkt: str, notify_empty: bool = False):
    """장 마감 후: 규칙이 켜진 종목마다 판정 → 사세요·조금만만 알림 (패스도 기록·채점)"""
    r = ST["bt"].get(mkt)
    reg = regime_series(mkt)
    name_mkt = "🇰🇷 국내" if mkt == "kr" else "🇺🇸 미국"
    if reg is None:
        tg(f"⚠️ {name_mkt} 시장 데이터를 못 받았어요. 잠시 후 다시 시도합니다.")
        return
    if not gate_ok(r):
        if notify_empty:
            tg(f"{name_mkt}: 백테스트 기준 미달이라 신호 알림이 꺼져 있어요. (/백테스트 {mkt})")
        return
    if mkt not in POP:
        if notify_empty:
            tg(f"{name_mkt}: 판정 기록을 만드는 중이에요. /백테스트 {mkt} 후 다시 해 주세요.")
        return
    uni = universe(mkt)
    rules = (r or {}).get("rules") or []
    held = set(ST["pos"])
    js, now_regime = [], None
    for s_ in uni:
        d = fetch(ysym(mkt, s_), "2y", ttl=600)
        if not d:
            continue
        d = prep(dict(d))
        i = len(d["c"]) - 1
        ok_now = day_key(d["t"][i], mkt) in reg
        now_regime = ok_now if now_regime is None else now_regime
        if not (ok_now and rules and not np.isnan(d["atr"][i])):
            continue
        rf = rule_fire(d, mkt, rules)
        if not rf or not (ATR_PCT_LO <= d["atr"][i] / d["c"][i] <= ATR_PCT_HI):
            continue
        J = judge(mkt, s_, d, rf, rules)
        if not J:
            continue
        log_sig(J)
        if s_ not in held:
            js.append(J)
        time.sleep(0.05)
    save()
    buys = sorted([J for J in js if J["verdict"] in ("사세요", "조금만")], key=lambda J: -J["D"])[:3]
    for J in buys:
        tg(fmt_judge(J))
    if not buys and (js or notify_empty):
        tg(f"{name_mkt} 오늘 판정: 후보 {len(js)}개" + (" — 전부 패스 (살 만한 자리 없음)" if js else " — 진입 신호 없음")
           + ("" if now_regime is not False else " · 시장 약세 구간이라 신규 진입 중단"))


def check_holdings(mkt: str = None, force: bool = False):
    """보유 종목 매일 점검 (종가 기준): 팔아라 / 예상 매도가 도달 → 손절선 바짝 / 계속 보유"""
    rows, urgent = [], []
    for s, p in list(ST["pos"].items()):
        m = p["mkt"]
        if mkt and m != mkt:
            continue
        d = fetch(ysym(m, s), "2y", ttl=600)
        if not d:
            continue
        d = prep(dict(d))
        c, a = float(d["c"][-1]), float(d["atr"][-1])
        day = day_key(d["t"][-1], m)
        if p.get("seen") == day and not force:
            continue
        p["seen"] = day
        p["hi"] = max(p.get("hi", p["entry"]), c)
        tight = p.get("tgt_hit")
        new_stop = max(p["stop"], p["hi"] - (1.0 if tight else TRAIL_ATR) * a)
        nm = universe(m).get(s, s)
        fp = lambda x: fmt_p(m, x)
        pnl = c / p["entry"] - 1
        held_days = len([1 for t in d["t"] if day_key(t, m) > p.get("day0", day)])
        tgt = p.get("tgt")
        if p.get("sell"):
            urgent.append(f"🔴 <b>팔아라 — 아직 안 파셨어요</b> {html_esc(nm)} ({html_esc(s)})\n• {p['sell']} 매도 신호가 나갔어요 · 지금 {fp(c)} ({pnl * 100:+.1f}%)\n"
                          f"• 다음 거래일 시초가에 매도 → <code>팔았다 {html_esc(s)}</code>")
            continue
        if c <= p["stop"]:
            p["sell"] = day
            urgent.append(f"🔴 <b>팔아라</b> {html_esc(nm)} ({html_esc(s)})\n• 종가 {fp(c)} · 손절선 {fp(p['stop'])} 아래로 내려옴 · 수익 {pnl * 100:+.1f}%\n"
                          f"• <b>다음 거래일 시초가</b>에 전량 매도 → 팔았으면 <code>팔았다 {html_esc(s)}</code>")
            continue
        if MAX_HOLD and held_days >= MAX_HOLD:
            p["sell"] = day
            urgent.append(f"🔴 <b>팔아라 (기간 정리)</b> {html_esc(nm)} ({html_esc(s)})\n• {held_days}거래일 보유 · {fp(c)} ({pnl * 100:+.1f}%)\n"
                          f"• <b>다음 거래일 시초가</b>에 매도 → <code>팔았다 {html_esc(s)}</code>")
            continue
        if tgt and c >= tgt and not tight:
            p["tgt_hit"] = True
            new_stop = max(p["stop"], p["hi"] - 1.0 * a)
            urgent.append(f"🎯 <b>예상 매도가 도달</b> {html_esc(nm)} ({html_esc(s)})\n• 종가 {fp(c)} ({pnl * 100:+.1f}%) ≥ 예상 매도가 {fp(tgt)}\n"
                          f"• 손절선 바짝 올림 → <b>{fp(new_stop)}</b> (고점-1ATR) · 이 가격 깨지면 팔아라, 안 깨지면 더 먹고 가요")
        if new_stop > p["stop"] * 1.005:
            rows.append(f"🔼 {html_esc(nm)} {fp(c)} ({pnl * 100:+.1f}%) · 손절선 {fp(p['stop'])} → <b>{fp(new_stop)}</b> · 계속 보유")
        else:
            rows.append(f"✋ {html_esc(nm)} {fp(c)} ({pnl * 100:+.1f}%) · 손절선 {fp(new_stop)}" + (f" · 예상 매도가 {fp(tgt)}" if tgt else "") + " · 계속 보유")
        p["stop"] = new_stop
    for u in urgent:
        tg(u)
    if rows:
        tg("📦 <b>보유 점검</b>" + (f" {'🇰🇷' if mkt == 'kr' else '🇺🇸'}" if mkt else "") + "\n" + "\n".join(rows))
    save()


def find_sym(token: str):
    t = token.strip().upper()
    for mkt in ("us", "kr"):
        u = universe(mkt)
        for k in u:
            if t == k.upper() or t == k.upper().split(".")[0]:
                return mkt, k
    for mkt in ("kr", "us"):
        for s, n in universe(mkt).items():
            if token.strip() == n:
                return mkt, s
    return None, None


def handle(text: str):
    t = text.strip()
    if t.startswith("/"):
        cmd, *arg = t.split()
        cmd = cmd.split("@")[0]
        if cmd in ("/start", "/도움말", "/help"):
            tg(f"<b>{VERSION}</b> 나만의 스윙 트레이더\n• 국내 16:00 · 미국 06:50 장 마감 후 판정 → 🟢사세요/🟡조금만만 알림\n"
               f"• 알림에 예상 매도가·손절·비중·메리트·리스크·향후 흐름\n• 샀으면 <code>샀다 종목 가격</code> → 매일 계속 보유/팔아라\n"
               f"• /판단 종목 — 아무 종목이나 지금 사도 되는지\n• /보유 /성적 /신호 /상태 /백테스트 [kr|us]")
        elif cmd == "/상태":
            lines = [f"<b>{VERSION}</b> · 보유 {len(ST['pos'])}종목"]
            for m in ("kr", "us"):
                r = ST["bt"].get(m)
                lines.append(f"• {'🇰🇷' if m == 'kr' else '🇺🇸'}: " + ("백테스트 전" if not r else
                             ("알림 ON" if gate_ok(r) else "알림 OFF") + (f" · 거래당 {r['avgR']:+.2f}R · PF {r['pf']:.2f}" if "err" not in r else " · 실패")))
            tg("\n".join(lines))
        elif cmd == "/백테스트":
            ms = [arg[0].lower()] if arg and arg[0].lower() in ("kr", "us") else ["kr", "us"]
            tg("백테스트 중… (1~3분)")
            for m in ms:
                r = backtest(m)
                r.setdefault("market", m)
                ST["bt"][m] = r
                tg(fmt_bt(r))
            save()
        elif cmd == "/성적":
            grade_sigs()
            tg(fmt_record())
        elif cmd == "/판단":
            if not arg:
                tg("예) /판단 NVDA  ·  /판단 삼성전자")
                return
            mkt, s = find_sym(" ".join(arg))
            if not s:
                tg("감시 목록에 없는 종목이에요. 알림에 나온 티커/코드로 보내 주세요. (SW_KR_EXTRA·SW_US_EXTRA로 추가 가능)")
                return
            if mkt not in POP:
                tg("판정 기록을 만드는 중이에요. 잠시 후 다시 해 주세요.")
                return
            d = fetch(ysym(mkt, s), "2y", ttl=600)
            if not d:
                tg("시세를 못 받았어요.")
                return
            d = prep(dict(d))
            rules = (ST["bt"].get(mkt) or {}).get("rules") or []
            J = judge(mkt, s, d, rule_fire(d, mkt, rules) if rules else None, rules)
            if not J:
                tg("비슷한 과거 기록이 부족해 판단할 수 없어요.")
                return
            if J["rf"]:
                log_sig(J)
                save()
            tg(fmt_judge(J))
        elif cmd == "/신호":
            tg("지금 기준으로 스캔합니다…")
            for m in ("kr", "us"):
                scan(m, notify_empty=True)
        elif cmd == "/보유":
            if not ST["pos"]:
                tg("보유 등록된 종목 없음. 샀으면: 샀다 NVDA 135.2")
            else:
                check_holdings(force=True)
        return
    m = re.match(r"^(샀다|매수)\s+(\S+)\s+([\d,\.]+)", t)
    if m:
        mkt, s = find_sym(m.group(2))
        if not s:
            tg("종목을 못 찾았어요. 알림에 나온 티커/코드로 보내주세요. 예) 샀다 NVDA 135.2")
            return
        price = float(m.group(3).replace(",", ""))
        d = fetch(ysym(mkt, s), "2y", ttl=600)
        a = prep(dict(d))["atr"][-1] if d else price * 0.04
        if np.isnan(a):
            a = price * 0.04
        g = next((g for g in reversed(ST.get("sig", [])) if g["sym"] == s and time.time() - g["t"] < 10 * 86400), None)
        tgt = None
        if g and g.get("tgt") and g.get("c"):
            tgt = price * g["tgt"] / g["c"]            # 신호 때 예상 수익률을 실제 매수가에 맞춤
        elif d and mkt in POP:
            try:
                rules = (ST["bt"].get(mkt) or {}).get("rules") or []
                dd = prep(dict(d))
                J = judge(mkt, s, dd, rule_fire(dd, mkt, rules) if rules else None, rules)
                if J and J["tgt"]:
                    tgt = price * (1 + J["tgt"]["r"])
            except Exception:
                log.exception("예상 매도가 계산 오류")
        ST["pos"][s] = {"mkt": mkt, "entry": price, "stop": price - STOP_ATR * a, "hi": price, "ts": time.time(),
                        "day0": datetime.now(KST if mkt == "kr" else ZoneInfo("America/New_York")).strftime("%Y-%m-%d"), "tgt": tgt}
        save()
        p = ST["pos"][s]
        tg(f"👀 <b>보유 등록</b> {html_esc(universe(mkt).get(s, s))} · 매수 {fmt_p(mkt, price)}\n• 손절 {fmt_p(mkt, p['stop'])} ({(p['stop'] / price - 1) * 100:.1f}%)"
           + (f"\n• 예상 매도가 {fmt_p(mkt, tgt)} ({(tgt / price - 1) * 100:+.1f}%)" if tgt else "")
           + "\n• 매일 장 마감 후 '계속 보유 / 팔아라'를 알려요 (이익 상한 없음" + (f" · 최대 {MAX_HOLD}거래일)" if MAX_HOLD else " · 기간 제한 없음)"))
        return
    m = re.match(r"^(팔았다|매도)\s+(\S+)", t)
    if m:
        mkt, s = find_sym(m.group(2))
        if s and s in ST["pos"]:
            p = ST["pos"].pop(s)
            save()
            tg(f"✅ {html_esc(universe(mkt).get(s, s))} 보유 해제 (매수 {fmt_p(mkt, p['entry'])})")
        else:
            tg("보유 목록에 없는 종목이에요.")


# ───────────────────────── 루프 ─────────────────────────
def poll_loop():
    while True:
        try:
            r = requests.get(f"https://api.telegram.org/bot{TELEGRAM_TOKEN}/getUpdates",
                             params={"offset": ST["offset"], "timeout": 25}, timeout=35).json()
            for u in r.get("result", []):
                ST["offset"] = u["update_id"] + 1
                msg = u.get("message") or {}
                if not msg.get("text"):
                    continue
                if not ST.get("chat"):
                    ST["chat"] = str(msg["chat"]["id"])
                if CHAT_ID and str(msg["chat"]["id"]) != CHAT_ID:
                    continue
                try:
                    handle(msg["text"])
                except Exception as e:
                    log.exception("명령 처리 오류")
                    tg(f"⚠️ 오류: {e}")
                save()
        except Exception as e:
            log.info("poll 오류 %s", e)
            time.sleep(5)


def due(key: str, now: datetime, hhmm: int, window: int = 30, days=(0, 1, 2, 3, 4)) -> bool:
    if now.weekday() not in days:
        return False
    hm = now.hour * 100 + now.minute
    mins = (now.hour * 60 + now.minute) - (hhmm // 100 * 60 + hhmm % 100)
    if 0 <= mins < window and ST["last"].get(key) != now.strftime("%Y-%m-%d"):
        ST["last"][key] = now.strftime("%Y-%m-%d")
        return True
    return False


def sched_loop():
    time.sleep(20)
    first = True
    while True:
        try:
            now = datetime.now(KST)
            if first or due("bt", now, 1000, 60, days=(6,)):
                first = False
                for m in ("kr", "us"):
                    if not ST["bt"].get(m) or m not in POP or time.time() - ST["bt"][m].get("ts", 0) > 6 * 86400:
                        r = backtest(m)
                        r.setdefault("market", m)
                        ST["bt"][m] = r
                        tg(fmt_bt(r))
                save()
            if due("kr", now, 1600):                     # 국내: 장마감(15:30) 후
                check_holdings("kr"); grade_sigs(); scan("kr")
            if due("us", now, 650, days=(1, 2, 3, 4, 5)):  # 미국: 장마감(한국 새벽 6시) 후, 화~토
                check_holdings("us"); grade_sigs(); scan("us")
        except Exception:
            log.exception("스케줄 오류")
        time.sleep(30)


def keepalive():
    url = os.getenv("RENDER_EXTERNAL_URL")
    while url:
        time.sleep(600)
        try:
            requests.get(url, timeout=10)
        except Exception:
            pass


@app.route("/")
def home():
    return jsonify({"bot": VERSION, "pos": len(ST["pos"]), "bt": {k: gate_ok(v) for k, v in ST["bt"].items()}})


def main():
    load()
    if CHAT_ID:
        ST["chat"] = CHAT_ID
    for fn in (poll_loop, sched_loop, keepalive):
        threading.Thread(target=fn, daemon=True).start()
    tg(f"🟢 {VERSION} 시작 — 백테스트 후 기준을 통과한 시장만 알림이 켜집니다. /도움말")
    app.run(host="0.0.0.0", port=PORT)


if __name__ == "__main__":
    main()
