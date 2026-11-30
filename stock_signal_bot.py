import os, re, math, time, html, json, queue, sqlite3, logging, threading, requests
import numpy as np
from contextlib import contextmanager
from datetime import datetime, timezone, timedelta
from zoneinfo import ZoneInfo
from collections import defaultdict, deque
from flask import Flask, jsonify

try:
    import ccxt
except ImportError:
    ccxt = None

# ============================================================
# QUANT SIGNAL BOT V1.5 (업비트·국내·미국 거래대금 상위 50 · 실전 API 전용)
#  V1.4 대비
#  [버그 수정]
#   1) 국내 1시간봉: 분봉을 30분씩 거슬러 여러 번 받아 '완성된 시간'만 저장 (부분 봉 덮어쓰기 제거)
#   2) 시장 흐름: 지수 자체의 24봉 수익률 ÷ 자기 변동성으로 판단 (종목 간 상대값 X)
#   3) 채점: 익절(W)·손절(L)·만기(T) 3분류, 기대값은 실제 손절 비율·만기 평균 수익률로 계산
#      기존 기록 중 만기 청산은 자동으로 T로 이전
#   4) 최대 보유: 시장별 봉 수 (코인 72봉=3일, 주식 21봉≈3거래일)
#   5) ETF·ETN·레버리지·인버스·스팩 제외, 모의모드 제거(실전 API만)
#  [추가 분석 기법]
#   A) 장기 추세 필터(100봉 이동평균 위치·기울기): 상승추세 눌림목 우대, 하락추세 '떨어지는 칼날' 경고
#   B) 반전 캔들 확인(음봉 뒤 아래꼬리 양봉): 과매도 반등 신뢰도 보강
#   C) 볼린저 스퀴즈 돌파 신규 전략: 변동성 수축 후 상단 돌파
#   D) 자금흐름지수(MFI 14): 거래대금 기준 과매도·과열 판단
#   E) 목표 도달 확률 상한: 종목 변동성으로 3일 안에 +10% 도달 가능성을 계산해 확률 상한·변동성 부족 차단
#   F) 기법 자동 학습: 그림자 기록으로 각 지표의 실제 효과를 학습 → 시간분할 검증 통과 시에만 확률 보정
#   G) 같은 종목·전략 중복 그림자 기록 방지 (학습 표본 왜곡 제거)
#  [운영]
#   텔레그램 발송 큐(재시도·429 대기·HTML 오류 시 일반 텍스트 재전송·긴 메시지 분할)
#   상태 명령 /상태 /시장 /보류 /학습 /테스트, 수집 연속 실패·복구 알림, 매일 08:30 상태 보고
# ============================================================
VERSION = "SIGNAL-V1.5.2-TOP50"
app = Flask(__name__)
UTC = timezone.utc
KST = ZoneInfo("Asia/Seoul")
NYT = ZoneInfo("America/New_York")

# --- 기본 인프라 ---
TELEGRAM_TOKEN = os.getenv("TELEGRAM_TOKEN", "")
CHAT_ID = os.getenv("CHAT_ID", "").strip()        # 비어 있으면 처음 명령을 보낸 채팅방을 자동 등록 (V1.5.1)
PORT = int(os.getenv("PORT", "10000"))
DB_PATH = os.getenv("DB_PATH", "quant_signal_v1_4.db")          # 기존 학습 기록 그대로 이어 씀
SCAN_INTERVAL = int(os.getenv("SCAN_INTERVAL_SECONDS", "900"))
TIMEFRAME = "1h"

# --- 진입 가격·시간 제한, 쿨다운 ---
MAX_CHASE_PCT = float(os.getenv("MAX_CHASE_PCT", "0.020"))
MAX_DROP_PCT = float(os.getenv("MAX_DROP_PCT", "0.020"))
SIGNAL_VALID_MINS = int(os.getenv("SIGNAL_VALID_MINS", "60"))
SL_COOLDOWN_HOURS = int(os.getenv("SL_COOLDOWN_HOURS", "12"))

# --- 시장·종목 수 ---
SUPPORTED_VENUES = ("upbit", "kr_stock", "us_stock")
VENUES = [v.strip() for v in os.getenv("VENUES", "upbit,kr_stock,us_stock").split(",") if v.strip() in SUPPORTED_VENUES]
CRYPTO_TOP_N = int(os.getenv("CRYPTO_TOP_N", "50"))
KR_TOP_N = int(os.getenv("KR_TOP_N", "50"))
US_TOP_N = int(os.getenv("US_TOP_N", "50"))
KR_BENCHMARK = os.getenv("KR_BENCHMARK", "069500")             # KODEX 200 (시장 흐름 판단 전용, 신호 대상 아님)
US_BENCHMARK = os.getenv("US_BENCHMARK", "SPY")                # 시장 흐름 판단 전용

# --- 한국투자증권 실전 API ---
KIS_APP_KEY = os.getenv("KIS_APP_KEY", "")
KIS_APP_SECRET = os.getenv("KIS_APP_SECRET", "")
KIS_BASE = "https://openapi.koreainvestment.com:9443"
KIS_SLEEP = float(os.getenv("KIS_SLEEP", "0.08"))              # 실전 초당 20건 한도 이내
KIS_TOKEN = {"tok": None, "since": None, "last_try": 0.0}   # V1.5.2 토큰 메모리 보관
KIS_STATS = defaultdict(int)

# --- 익절·손절·보유 ---
TP1_PCT = float(os.getenv("TP1_PCT", "0.050"))
TP_PCT = float(os.getenv("TP_PCT", "0.100"))
SL_PCT = float(os.getenv("SL_PCT", "0.045"))
HOLD_BARS = {
    "upbit": int(os.getenv("HOLD_BARS_UPBIT", "72")),          # 72시간 = 3일
    "kr_stock": int(os.getenv("HOLD_BARS_KR", "21")),          # 하루 7봉 × 3거래일
    "us_stock": int(os.getenv("HOLD_BARS_US", "21")),          # 하루 7봉 × 3거래일
}
HOLD_TEXT = {"upbit": "3일(72시간)", "kr_stock": "3거래일", "us_stock": "3거래일"}
FEE_SLIPPAGE = {
    "upbit": float(os.getenv("FEE_UPBIT", "0.0015")),
    "kr_stock": float(os.getenv("FEE_KR", "0.0020")),
    "us_stock": float(os.getenv("FEE_US", "0.0015")),
}

# --- 통계 검증·보정·자동 보류 ---
MIN_RAW_PROB = float(os.getenv("MIN_RAW_PROB", "0.30"))
MIN_NET_EV = float(os.getenv("MIN_NET_EV", "0.0080"))
MAX_SIGNALS_PER_SCAN = int(os.getenv("MAX_SIGNALS_PER_SCAN", "5"))
RS_SHRINK = float(os.getenv("RS_SHRINK", "10.0"))
RS_VETO_Z = float(os.getenv("RS_VETO_Z", "1.4"))

CAL_ENABLE = os.getenv("CAL_ENABLE", "1") == "1"
CAL_MIN_N = int(os.getenv("CAL_MIN_N", "80"))
CAL_L2 = float(os.getenv("CAL_L2", "10.0"))
CAL_B_MIN, CAL_B_MAX = 0.2, 1.5

TUNE_ENABLE = os.getenv("TUNE_ENABLE", "1") == "1"
TUNE_CELL_MIN_N = int(os.getenv("TUNE_CELL_MIN_N", "40"))
TUNE_Z = float(os.getenv("TUNE_Z", "1.8"))
PERF_DAYS = int(os.getenv("PERF_DAYS", "90"))

# --- E) 목표 도달 확률 ---
VOL_CAP_ENABLE = os.getenv("VOL_CAP_ENABLE", "1") == "1"
VOL_REACH_VETO = float(os.getenv("VOL_REACH_VETO", "3.0"))     # 목표가 3σ 넘게 멀면 차단

# --- F) 기법 자동 학습 ---
FEAT_ENABLE = os.getenv("FEAT_ENABLE", "1") == "1"
FEAT_MIN_N = int(os.getenv("FEAT_MIN_N", "200"))
FEAT_CAP = float(os.getenv("FEAT_CAP", "0.5"))                 # 로짓 보정 최대치 (50% 근처 ±12%p)
FEAT_L2 = float(os.getenv("FEAT_L2", "5.0"))
FEAT_MIN_GAIN = float(os.getenv("FEAT_MIN_GAIN", "0.002"))
FEAT_EVERY_H = float(os.getenv("FEAT_EVERY_H", "6"))
FEATS = ["down_streak", "ema20_z", "rsi", "vol_ratio", "rs_z", "bench_z", "trend_z", "trend_slope",
         "mfi", "rev_candle", "sq_pct", "reach"]
FEAT_NAME = {
    "down_streak": "연속 하락", "ema20_z": "20봉 평균 이탈", "rsi": "RSI", "vol_ratio": "거래량 배수",
    "rs_z": "상대강도", "bench_z": "시장 흐름", "trend_z": "100봉 추세 위치", "trend_slope": "100봉 추세 기울기",
    "mfi": "자금흐름(MFI)", "rev_candle": "반전 캔들", "sq_pct": "변동성 수축도", "reach": "목표 도달 난이도",
}

# --- 운영 ---
DAILY_REPORT_HHMM = int(os.getenv("DAILY_REPORT_HHMM", "830"))
FAIL_ALERT_N = int(os.getenv("FAIL_ALERT_N", "3"))

# --- API 실패 시 사용하는 기본 목록 (ETF 제외) ---
KR_FALLBACK_TOP50 = [
    ("005930", "삼성전자"), ("000660", "SK하이닉스"), ("373220", "LG에너지솔루션"),
    ("207940", "삼성바이오로직스"), ("005380", "현대차"), ("000270", "기아"),
    ("068270", "셀트리온"), ("105560", "KB금융"), ("055550", "신한지주"),
    ("035420", "NAVER"), ("035720", "카카오"), ("005490", "POSCO홀딩스"),
    ("012330", "현대모비스"), ("028260", "삼성물산"), ("066570", "LG전자"),
    ("003670", "포스코퓨처엠"), ("086520", "에코프로"), ("247540", "에코프로비엠"),
    ("196170", "알테오젠"), ("042700", "한미반도체"), ("012450", "한화에어로스페이스"),
    ("042660", "한화오션"), ("329180", "HD현대중공업"), ("010140", "삼성중공업"),
    ("267260", "HD현대일렉트릭"), ("009540", "HD한국조선해양"), ("034020", "두산에너빌리티"),
    ("000100", "유한양행"), ("259960", "크래프톤"), ("015760", "한국전력"),
    ("032830", "삼성생명"), ("086790", "하나금융지주"), ("316140", "우리금융지주"),
    ("138040", "메리츠금융지주"), ("003550", "LG"), ("051910", "LG화학"),
    ("006400", "삼성SDI"), ("096770", "SK이노베이션"), ("017670", "SK텔레콤"),
    ("030200", "KT"), ("018260", "삼성에스디에스"), ("009150", "삼성전기"),
    ("011070", "LG이노텍"), ("047810", "한국항공우주"), ("079550", "LIG넥스원"),
    ("272210", "한화시스템"), ("005935", "삼성전자우"), ("010130", "고려아연"),
    ("064350", "현대로템"), ("000810", "삼성화재"),
]
US_FALLBACK_TOP50 = [
    ("NVDA", "NAS"), ("TSLA", "NAS"), ("AAPL", "NAS"), ("MSFT", "NAS"), ("AMZN", "NAS"),
    ("META", "NAS"), ("GOOGL", "NAS"), ("AVGO", "NAS"), ("AMD", "NAS"), ("PLTR", "NAS"),
    ("MSTR", "NAS"), ("COIN", "NAS"), ("NFLX", "NAS"), ("MU", "NAS"), ("QCOM", "NAS"),
    ("INTC", "NAS"), ("ARM", "NAS"), ("SMCI", "NAS"), ("CRWD", "NAS"), ("PANW", "NAS"),
    ("APP", "NAS"), ("HOOD", "NAS"), ("SOFI", "NAS"), ("MARA", "NAS"), ("RIVN", "NAS"),
    ("JPM", "NYS"), ("BAC", "NYS"), ("WMT", "NYS"), ("LLY", "NYS"), ("UNH", "NYS"),
    ("V", "NYS"), ("MA", "NYS"), ("XOM", "NYS"), ("ORCL", "NYS"), ("CRM", "NYS"),
    ("UBER", "NYS"), ("SHOP", "NYS"), ("SNOW", "NYS"), ("GE", "NYS"), ("BA", "NYS"),
    ("DIS", "NYS"), ("TSM", "NYS"), ("NVO", "NYS"), ("BABA", "NYS"), ("COST", "NAS"),
    ("ADBE", "NAS"), ("AMAT", "NAS"), ("LRCX", "NAS"), ("TXN", "NAS"), ("ASML", "NAS"),
]

# --- ETF·ETN·레버리지·인버스 제외 규칙 ---
KR_ETF_PREFIX = ("KODEX", "TIGER", "KBSTAR", "RISE ", "RISE", "ACE ", "SOL ", "HANARO", "ARIRANG", "KOSEF",
                 "PLUS ", "TIMEFOLIO", "KoAct", "WON ", "1Q ", "마이다스", "히어로즈", "UNICORN", "TRUSTON",
                 "에셋플러스", "파워 ", "FOCUS", "TREX", "VITA", "DAISHIN343", "BNK ", "KCGI", "HK ")
KR_ETF_WORDS = ("ETN", "레버리지", "인버스", "선물", "스팩", "액티브", "합성", "채권", "TOP10", "커버드콜")
US_ETF_EXCLUDE = {
    "SPY", "QQQ", "TQQQ", "SQQQ", "SOXL", "SOXS", "IWM", "IBIT", "FBTC", "TSLL", "NVDL", "TSLQ", "UVXY", "SVXY",
    "TLT", "GLD", "SLV", "ARKK", "XLF", "XLE", "SMH", "SOXX", "VOO", "VTI", "DIA", "HYG", "LQD", "EEM", "FXI",
    "KWEB", "MSTU", "MSTX", "CONL", "BITX", "ETHA", "ETHU", "NVDX", "AMDL", "TSLT", "GDX", "USO", "UCO", "SPXL",
    "SPXS", "TNA", "TZA", "LABU", "LABD", "YINN", "BOIL", "KOLD", "QLD", "SSO", "UPRO", "SDS", "SH", "PSQ",
    "TECL", "FNGU", "BULZ", "NVDU", "SCHD", "JEPI", "JEPQ", "BITO", "SVIX", "VXX", "XBI", "IEF", "SHY", "BIL",
    "SGOV", "IAU", "EWZ", "EWJ", "EWY", "INDA", "KRE", "XLK", "XLV", "XLY", "XLI", "XLU", "XLP", "XOP", "XRT",
    "ITB", "TSLZ", "PLTU", "QQQM", "SPLG", "RSP", "IVV", "VUG", "VGT", "SQQQ", "TMF", "TBT", "UVIX", "GDXJ",
}
US_ETF_WORDS = (" ETF", "PROSHARES", "DIREXION", "ISHARES", "SPDR", "INVESCO QQQ", " 2X", " 3X", " BULL", " BEAR",
                "ULTRA", "LEVERAGED", "INVERSE", "DAILY TARGET", "T-REX", "GRANITESHARES", "DEFIANCE")
STABLES = {"USDT/KRW", "USDC/KRW", "USDS/KRW", "DAI/KRW", "TUSD/KRW", "USDE/KRW", "PYUSD/KRW"}


def is_kr_etf(name: str) -> bool:
    n = (name or "").strip()
    return any(n.startswith(p) for p in KR_ETF_PREFIX) or any(w in n for w in KR_ETF_WORDS)


def is_us_etf(sym: str, name: str = "") -> bool:
    nm = " " + (name or "").upper()
    return sym in US_ETF_EXCLUDE or any(w in nm for w in US_ETF_WORDS)


SYMBOL_NAMES = {("kr_stock", code): name for code, name in KR_FALLBACK_TOP50}
SYMBOL_NAMES[("kr_stock", KR_BENCHMARK)] = "KODEX 200"
US_EXCD_CACHE = {sym: excd for sym, excd in US_FALLBACK_TOP50}
US_EXCD_CACHE["SPY"] = "AMS"

VENUE_META = {"upbit": ("🇰🇷🪙", "업비트"), "kr_stock": ("🇰🇷📈", "국내주식"), "us_stock": ("🇺🇸📈", "미국주식")}
SETUP_NAME = {"MEAN_REV": "과매도 반등 스윙", "MOM_BREAK": "거래량 돌파 추세 스윙", "SQUEEZE_BREAK": "변동성 수축 후 돌파 스윙"}
RESULT_NAME = {"W": "익절", "L": "손절", "T": "만기"}

logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(message)s")
logger = logging.getLogger("quant-signal")
http_session = requests.Session()
http_session.headers.update({"User-Agent": "QuantSignal/1.5"})

_db_lock = threading.RLock()
_started = False
CAL_CACHE = {"ts": 0.0, "data": {}}
STAT_CACHE = {"ts": 0.0, "data": {}}
TUNER = {"loaded": False, "block": {}}
FEAT_MODEL = {"ts": 0.0, "models": {}, "report": {}}
STATE = {
    "started_at": datetime.now(KST), "scan_count": 0, "last_scan_kst": None, "next_scan_ts": None,
    "venues": {v: {} for v in SUPPORTED_VENUES}, "fail_streak": defaultdict(int), "fail_alerted": set(),
    "errors": deque(maxlen=15), "kis_token_ok": None, "kis_token_err": None,
}


def note_error(where: str, err):
    txt = f"{datetime.now(KST).strftime('%m-%d %H:%M')} [{where}] {str(err)[:160]}"
    STATE["errors"].appendleft(txt)
    logger.warning(txt)


def fmt_symbol(venue: str, symbol: str) -> str:
    name = SYMBOL_NAMES.get((venue, symbol))
    return f"{name}({symbol})" if name and name != symbol else symbol


def fmt_price(venue: str, price: float) -> str:
    if venue == "us_stock":
        return f"${price:,.2f}"
    if price >= 1000:
        return f"{price:,.0f}원"
    if price >= 100:
        return f"{price:,.1f}원"
    return f"{price:,.4f}원"


def norm_cdf(x: float) -> float:
    return 0.5 * (1.0 + math.erf(x / math.sqrt(2.0)))


# ============================================================
# 1. SQLite
# ============================================================
@contextmanager
def db():
    with _db_lock:
        c = sqlite3.connect(DB_PATH, timeout=30)
        try:
            c.execute("PRAGMA journal_mode=WAL")
            c.execute("PRAGMA busy_timeout=30000")
            yield c
            c.commit()
        except Exception:
            c.rollback()
            raise
        finally:
            c.close()


def state_get(key: str, default=None):
    with db() as c:
        r = c.execute("SELECT val FROM tuner_state WHERE key=?", (key,)).fetchone()
    return r[0] if r else default


def state_set(key: str, val: str):
    with db() as c:
        c.execute("INSERT OR REPLACE INTO tuner_state VALUES(?,?,?)", (key, val, datetime.now(UTC).isoformat()))


def init_db():
    with db() as c:
        c.execute("""CREATE TABLE IF NOT EXISTS candles(
            venue TEXT, symbol TEXT, ts TEXT, open REAL, high REAL, low REAL, close REAL, volume REAL,
            PRIMARY KEY(venue, symbol, ts))""")
        c.execute("CREATE INDEX IF NOT EXISTS idx_candles_lookup ON candles(venue, symbol, ts)")
        c.execute("""CREATE TABLE IF NOT EXISTS signals(
            sig_id TEXT PRIMARY KEY, venue TEXT, symbol TEXT, side TEXT, setup TEXT,
            entry_ts TEXT, entry_price REAL, max_entry_price REAL, min_entry_price REAL,
            valid_until TEXT, tp1_price REAL, tp_price REAL, sl_price REAL,
            raw_prob REAL, cal_prob REAL, ev REAL, tier TEXT, detail TEXT, feat_json TEXT,
            status TEXT, exit_ts TEXT, exit_price REAL, net_ret REAL, result TEXT,
            graded_at TEXT, brier REAL)""")
        cols = {r[1] for r in c.execute("PRAGMA table_info(signals)").fetchall()}
        for col, ctype in [("max_entry_price", "REAL"), ("min_entry_price", "REAL"), ("valid_until", "TEXT"), ("tp1_price", "REAL")]:
            if col not in cols:
                c.execute(f"ALTER TABLE signals ADD COLUMN {col} {ctype}")
        c.execute("CREATE INDEX IF NOT EXISTS idx_sig_status ON signals(status, venue, entry_ts)")
        c.execute("""CREATE TABLE IF NOT EXISTS shadow_signals(
            sig_id TEXT PRIMARY KEY, venue TEXT, symbol TEXT, side TEXT, setup TEXT,
            entry_ts TEXT, entry_price REAL, raw_prob REAL, feat_json TEXT,
            status TEXT, exit_ts TEXT, exit_price REAL, net_ret REAL, result TEXT, graded_at TEXT)""")
        c.execute("CREATE INDEX IF NOT EXISTS idx_shadow_status ON shadow_signals(status, venue, entry_ts)")
        c.execute("CREATE INDEX IF NOT EXISTS idx_shadow_open ON shadow_signals(venue, symbol, setup, status)")
        c.execute("CREATE TABLE IF NOT EXISTS tuner_state(key TEXT PRIMARY KEY, val TEXT, since TEXT)")
        c.execute("CREATE TABLE IF NOT EXISTS tuner_log(ts TEXT, kind TEXT, key TEXT, detail TEXT)")

        # V1.5 이전: 만기 청산도 W/L로 기록됨 → 익절·손절 수익률이 아니면 T로 이전
        done = c.execute("SELECT 1 FROM tuner_state WHERE key='mig_v15_timeout'").fetchone()
        if not done:
            for v, fee in FEE_SLIPPAGE.items():
                for tbl in ("signals", "shadow_signals"):
                    c.execute(f"""UPDATE {tbl} SET result='T' WHERE venue=? AND result IN ('W','L') AND net_ret IS NOT NULL
                                  AND ABS(net_ret-?)>0.0001 AND ABS(net_ret-?)>0.0001""",
                              (v, round(TP_PCT - fee, 5), round(-SL_PCT - fee, 5)))
            c.execute("INSERT OR REPLACE INTO tuner_state VALUES('mig_v15_timeout','1',?)", (datetime.now(UTC).isoformat(),))


def store_candles(venue: str, symbol: str, rows: list):
    if not rows:
        return
    with db() as c:
        c.executemany("INSERT OR REPLACE INTO candles VALUES(?,?,?,?,?,?,?,?)",
                      [(venue, symbol, ts, o, h, l, cl, v) for ts, o, h, l, cl, v in rows])


def load_candles(venue: str, symbol: str, limit: int = 220) -> list:
    with db() as c:
        rows = c.execute("""SELECT ts, open, high, low, close, volume FROM candles
                            WHERE venue=? AND symbol=? ORDER BY ts DESC LIMIT ?""", (venue, symbol, limit)).fetchall()
    return list(reversed(rows))


def last_candle_ts(venue: str, symbol: str):
    with db() as c:
        r = c.execute("SELECT MAX(ts) FROM candles WHERE venue=? AND symbol=?", (venue, symbol)).fetchone()
    return r[0] if r else None


def load_candles_after(venue: str, symbol: str, entry_ts: str) -> list:
    with db() as c:
        return c.execute("""SELECT ts, open, high, low, close, volume FROM candles
                            WHERE venue=? AND symbol=? AND ts>? ORDER BY ts ASC""", (venue, symbol, entry_ts)).fetchall()


def has_open_signal(venue: str, symbol: str) -> bool:
    with db() as c:
        return c.execute("SELECT 1 FROM signals WHERE venue=? AND symbol=? AND status='OPEN' LIMIT 1",
                         (venue, symbol)).fetchone() is not None


def has_open_shadow(venue: str, symbol: str, setup: str) -> bool:
    with db() as c:
        return c.execute("SELECT 1 FROM shadow_signals WHERE venue=? AND symbol=? AND setup=? AND status='OPEN' LIMIT 1",
                         (venue, symbol, setup)).fetchone() is not None


def is_in_sl_cooldown(venue: str, symbol: str) -> bool:
    if SL_COOLDOWN_HOURS <= 0:
        return False
    cutoff = (datetime.now(UTC) - timedelta(hours=SL_COOLDOWN_HOURS)).isoformat()
    with db() as c:
        return c.execute("SELECT 1 FROM signals WHERE venue=? AND symbol=? AND result='L' AND graded_at>=? LIMIT 1",
                         (venue, symbol, cutoff)).fetchone() is not None


# ============================================================
# 2. 시세 수집 어댑터
# ============================================================
class UpbitAdapter:
    venue = "upbit"

    def __init__(self):
        self.ex = ccxt.upbit({"enableRateLimit": True}) if ccxt else None

    def market_phase(self, now_kst: datetime) -> str:
        return "open"                                   # 24시간

    def get_symbols(self) -> list:
        fallback = ["BTC/KRW", "ETH/KRW", "XRP/KRW", "SOL/KRW", "DOGE/KRW", "SUI/KRW", "AVAX/KRW", "LINK/KRW", "ADA/KRW", "TRX/KRW"]
        if not self.ex:
            note_error("upbit", "ccxt 미설치")
            return fallback
        try:
            tickers = self.ex.fetch_tickers()
            krw = [(s, float(t.get("quoteVolume") or 0.0)) for s, t in tickers.items()
                   if s.endswith("/KRW") and s not in STABLES]
            krw.sort(key=lambda x: -x[1])
            top = [s for s, _ in krw[:CRYPTO_TOP_N]] or fallback
            return list(dict.fromkeys(top + ["BTC/KRW"]))   # BTC는 시장 흐름 기준
        except Exception as e:
            note_error("upbit 종목", e)
            return fallback

    def fetch_ohlcv(self, symbol: str) -> list:
        if not self.ex:
            return []
        raw = self.ex.fetch_ohlcv(symbol, timeframe=TIMEFRAME, limit=200)
        completed = raw[:-1] if len(raw) > 1 else raw
        return [(datetime.fromtimestamp(r[0] / 1000, tz=UTC).isoformat(), float(r[1]), float(r[2]), float(r[3]), float(r[4]), float(r[5]))
                for r in completed]

    def fetch_live_price(self, symbol: str):
        if not self.ex:
            return None
        try:
            p = float(self.ex.fetch_ticker(symbol).get("last") or 0.0)
            return p if p > 0 else None
        except Exception:
            return None


class KISAdapter:
    """한국투자증권 실전 OpenAPI (국내·미국 거래대금 상위 50, 1시간봉)"""

    def __init__(self, venue: str):
        self.venue = venue

    # --- 장 상태: open(신호 발송) / data(봉 마감 수집만) / closed ---
    def market_phase(self, now_kst: datetime) -> str:
        if self.venue == "kr_stock":
            if now_kst.weekday() >= 5:
                return "closed"
            hm = now_kst.hour * 100 + now_kst.minute
            if 905 <= hm <= 1520:
                return "open"
            if 1520 < hm <= 1545:
                return "data"                            # 15시 봉 마감(15:30) 수집
            return "closed"
        ny = now_kst.astimezone(NYT)                     # 서머타임 자동 반영
        if ny.weekday() >= 5:
            return "closed"
        hm = ny.hour * 100 + ny.minute
        if 935 <= hm <= 1550:
            return "open"
        if 1550 < hm <= 1610:
            return "data"
        return "closed"

    # --- 토큰 ---
    def _get_token(self, force: bool = False):
        """토큰은 메모리·DB에 보관해 재사용. 강제 재발급은 진짜 만료일 때만, 그리고 1분에 1번까지 (KIS 발급 한도)"""
        if not KIS_APP_KEY or not KIS_APP_SECRET:
            STATE["kis_token_ok"], STATE["kis_token_err"] = False, "KIS_APP_KEY/SECRET 미설정"
            return None
        now = datetime.now(UTC)
        cached = KIS_TOKEN.get("tok")
        if not cached:
            with db() as c:
                row = c.execute("SELECT val, since FROM tuner_state WHERE key='kis_token_real'").fetchone()
            if row and row[0] and row[1]:
                try:
                    if now - datetime.fromisoformat(row[1]) < timedelta(hours=12):
                        cached = row[0]
                        KIS_TOKEN.update({"tok": cached, "since": datetime.fromisoformat(row[1])})
                except Exception:
                    pass
        if cached and KIS_TOKEN.get("since") and now - KIS_TOKEN["since"] >= timedelta(hours=12):
            force = True                                   # 12시간 지나면 미리 갱신
        if cached and not force:
            STATE["kis_token_ok"] = True
            return cached
        if time.time() - KIS_TOKEN.get("last_try", 0.0) < 65:  # 1분 1회 한도 → 기존 토큰 계속 사용
            return cached
        KIS_TOKEN["last_try"] = time.time()
        try:
            r = http_session.post(f"{KIS_BASE}/oauth2/tokenP",
                                  json={"grant_type": "client_credentials", "appkey": KIS_APP_KEY, "appsecret": KIS_APP_SECRET},
                                  timeout=15)
            js = r.json() if r.content else {}
            token = js.get("access_token")
            if r.status_code == 200 and token:
                with db() as c:
                    c.execute("INSERT OR REPLACE INTO tuner_state VALUES('kis_token_real',?,?)", (token, now.isoformat()))
                KIS_TOKEN.update({"tok": token, "since": now})
                STATE["kis_token_ok"], STATE["kis_token_err"] = True, None
                return token
            raise RuntimeError(f"{r.status_code} {js.get('error_code', '')} {js.get('error_description', '') or r.text[:120]}")
        except Exception as e:
            STATE["kis_token_err"] = str(e)[:200]
            if not cached:
                STATE["kis_token_ok"] = False
            note_error("KIS 토큰", e)
            return cached                                  # 재발급 실패해도 기존 토큰이 있으면 계속 사용

    def _get(self, path: str, tr_id: str, params: dict):
        """GET. 한도 초과·서버 오류는 같은 토큰으로 잠시 후 재시도, 토큰 만료일 때만 재발급."""
        force = False
        for attempt in range(3):
            tok = self._get_token(force=force)
            if not tok:
                return None
            hdr = {"content-type": "application/json; charset=utf-8", "authorization": f"Bearer {tok}",
                   "appkey": KIS_APP_KEY, "appsecret": KIS_APP_SECRET, "tr_id": tr_id, "custtype": "P"}
            try:
                r = http_session.get(f"{KIS_BASE}{path}", headers=hdr, params=params, timeout=15)
                js = r.json() if r.content else {}
            except Exception as e:
                if attempt < 2:
                    time.sleep(0.5)
                    continue
                note_error(f"KIS {tr_id}", e)
                return None
            msg = f"{js.get('msg_cd', '')} {js.get('msg1', '')}".strip()
            if "EGW00201" in msg or r.status_code == 429:  # 초당 한도 초과 → 쉬었다 재시도 (토큰 재발급 X)
                KIS_STATS["rate_limited"] += 1
                time.sleep(1.0 + attempt)
                continue
            if "EGW00123" in msg or "EGW00121" in msg or "만료" in msg or r.status_code == 401:
                note_error(f"KIS {tr_id}", f"토큰 만료/무효 → 재발급 ({r.status_code} {msg[:60]})")
                force = True
                continue
            if r.status_code != 200 or str(js.get("rt_cd", "0")) not in ("0", ""):
                if r.status_code >= 500 and attempt < 2:
                    time.sleep(0.7)
                    continue
                note_error(f"KIS {tr_id}", f"{r.status_code} {msg[:120]}")
                return None
            KIS_STATS["ok"] += 1
            return js
        return None

    def get_symbols(self) -> list:
        return self._get_kr_top_symbols() if self.venue == "kr_stock" else self._get_us_top_symbols()

    def _get_kr_top_symbols(self) -> list:
        ranked = {}
        for mkt_code in ("0001", "1001"):                # 코스피 상위 30 + 코스닥 상위 30
            js = self._get("/uapi/domestic-stock/v1/quotations/volume-rank", "FHPST01710000", {
                "FID_COND_MRKT_DIV_CODE": "J", "FID_COND_SCR_DIV_CODE": "20171", "FID_INPUT_ISCD": mkt_code,
                "FID_DIV_CLS_CODE": "1",                 # 1 = 보통주만
                "FID_BLNG_CLS_CODE": "3",                # 3 = 거래대금순
                "FID_TRGT_CLS_CODE": "111111111",
                "FID_TRGT_EXLS_CLS_CODE": "1110011101",  # 위험·관리·정리매매·거래정지·ETF·ETN·스팩 제외
                "FID_INPUT_PRICE_1": "", "FID_INPUT_PRICE_2": "", "FID_VOL_CNT": "", "FID_INPUT_DATE_1": "",
            })
            for it in (js or {}).get("output") or []:
                code = (it.get("mksc_shrn_iscd") or "").strip()
                name = (it.get("hts_kor_isnm") or "").strip()
                val = float(it.get("acml_tr_pbmn") or 0.0)
                if len(code) == 6 and code.isalnum() and not is_kr_etf(name):
                    if name:
                        SYMBOL_NAMES[("kr_stock", code)] = name
                    ranked[code] = max(ranked.get(code, 0.0), val)
            time.sleep(KIS_SLEEP)
        if len(ranked) >= 10:
            top = [c for c, _ in sorted(ranked.items(), key=lambda x: -x[1])[:KR_TOP_N]]
            STATE["venues"]["kr_stock"]["list_src"] = f"실시간 순위 {len(top)}개"
        else:
            top = [code for code, _ in KR_FALLBACK_TOP50[:KR_TOP_N]]
            STATE["venues"]["kr_stock"]["list_src"] = "기본 목록(순위 조회 실패)"
        return list(dict.fromkeys(top + [KR_BENCHMARK]))

    def _get_us_top_symbols(self) -> list:
        ranked = {}
        for excd in ("NAS", "NYS"):
            js = self._get("/uapi/overseas-stock/v1/ranking/trade-pbmn", "HHDFS76320010",
                           {"KEYB": "", "AUTH": "", "EXCD": excd, "NDAY": "0", "VOL_RANG": "0", "PRC1": "", "PRC2": ""})
            if js is None:                               # 일부 계정은 구 TR ID 사용
                js = self._get("/uapi/overseas-stock/v1/ranking/trade-pbmn", "HHDFS76321001",
                               {"KEYB": "", "AUTH": "", "EXCD": excd, "NDAY": "0", "VOL_RANG": "0", "PRC1": "", "PRC2": ""})
            for it in (js or {}).get("output2") or []:
                sym = (it.get("symb") or "").strip().upper()
                name = it.get("ename") or it.get("name") or ""
                tamt = float(it.get("tamt") or 0.0)
                if sym and sym.isalpha() and len(sym) <= 5 and not is_us_etf(sym, name):
                    US_EXCD_CACHE[sym] = excd
                    ranked[sym] = max(ranked.get(sym, 0.0), tamt)
            time.sleep(KIS_SLEEP)
        if len(ranked) >= 10:
            top = [s for s, _ in sorted(ranked.items(), key=lambda x: -x[1])[:US_TOP_N]]
            STATE["venues"]["us_stock"]["list_src"] = f"실시간 순위 {len(top)}개"
        else:
            top = [sym for sym, _ in US_FALLBACK_TOP50[:US_TOP_N]]
            STATE["venues"]["us_stock"]["list_src"] = "기본 목록(순위 조회 실패)"
        return list(dict.fromkeys(top + [US_BENCHMARK]))

    def fetch_live_price(self, symbol: str):
        if self.venue == "kr_stock":
            js = self._get("/uapi/domestic-stock/v1/quotations/inquire-price", "FHKST01010100",
                           {"FID_COND_MRKT_DIV_CODE": "J", "FID_INPUT_ISCD": symbol})
            p = float(((js or {}).get("output") or {}).get("stck_prpr") or 0.0)
            return p if p > 0 else None
        cached = US_EXCD_CACHE.get(symbol)
        for excd in ([cached] if cached else []) + [e for e in ("NAS", "NYS", "AMS") if e != cached]:
            js = self._get("/uapi/overseas-price/v1/quotations/price", "HHDFS00000300", {"AUTH": "", "EXCD": excd, "SYMB": symbol})
            p = float(((js or {}).get("output") or {}).get("last") or 0.0)
            if p > 0:
                US_EXCD_CACHE[symbol] = excd
                return p
        return None

    def fetch_ohlcv(self, symbol: str) -> list:
        return self._fetch_kr_ohlcv(symbol) if self.venue == "kr_stock" else self._fetch_us_ohlcv(symbol)

    # --- 국내: 분봉 30개씩 거슬러 받아 '완성된 1시간봉'만 생성 ---
    def _kr_minute_page(self, symbol: str, hhmmss: str) -> list:
        js = self._get("/uapi/domestic-stock/v1/quotations/inquire-time-itemchartprice", "FHKST03010200", {
            "FID_ETC_CLS_CODE": "", "FID_COND_MRKT_DIV_CODE": "J", "FID_INPUT_ISCD": symbol,
            "FID_INPUT_HOUR_1": hhmmss, "FID_PW_DATA_INCU_YN": "Y"})
        out = []
        for it in (js or {}).get("output2") or []:
            d, t = it.get("stck_bsop_date", ""), it.get("stck_cntg_hour", "")
            if len(d) != 8 or len(t) != 6:
                continue
            try:
                out.append((d, t, float(it["stck_oprc"]), float(it["stck_hgpr"]), float(it["stck_lwpr"]),
                            float(it["stck_prpr"]), float(it.get("cntg_vol") or 0)))
            except Exception:
                continue
        return out

    def _fetch_kr_ohlcv(self, symbol: str) -> list:
        now = datetime.now(KST)
        today = now.strftime("%Y%m%d")
        start = now.replace(hour=9, minute=0, second=0, microsecond=0)
        last = last_candle_ts("kr_stock", symbol)
        if last:
            try:
                lk = datetime.fromisoformat(last).astimezone(KST)
                if lk.date() == now.date():
                    start = max(start, lk + timedelta(hours=1))     # 이미 저장된 완성 봉 다음 시간부터
            except Exception:
                pass
        if now < start + timedelta(minutes=2):
            self.last_resp = True                        # 이미 최신 완성 봉까지 저장됨
            return []
        mins = {}
        self.last_resp = False
        t = min(now, now.replace(hour=15, minute=31, second=0, microsecond=0))
        for _ in range(16):
            rows = [r for r in self._kr_minute_page(symbol, t.strftime("%H%M%S")) if r[0] == today]
            time.sleep(KIS_SLEEP)
            if rows:
                self.last_resp = True                    # API 응답 정상 (완성 봉이 없어도 수집은 성공)
            if not rows:
                break
            for r in rows:
                mins[r[1]] = r
            earliest = min(r[1] for r in rows)
            et = datetime.strptime(today + earliest, "%Y%m%d%H%M%S").replace(tzinfo=KST)
            if et <= start:
                break
            nt = et - timedelta(minutes=1)
            if nt >= t:
                break
            t = nt
        buckets = defaultdict(list)
        for tm in sorted(mins):
            r = mins[tm]
            h = int(tm[:2])
            hs = now.replace(hour=h, minute=0, second=0, microsecond=0)
            if hs < start:
                continue
            buckets[hs].append(r)
        hm_now = now.hour * 100 + now.minute
        out = []
        for hs in sorted(buckets):
            complete = (hm_now >= 1531) if hs.hour == 15 else (now >= hs + timedelta(hours=1))
            if not complete:
                continue
            arr = buckets[hs]
            out.append((hs.astimezone(UTC).isoformat(), arr[0][2], max(x[3] for x in arr), min(x[4] for x in arr),
                        arr[-1][5], sum(x[6] for x in arr)))
        return out

    def _fetch_us_ohlcv(self, symbol: str) -> list:
        self.last_resp = False
        cached = US_EXCD_CACHE.get(symbol)
        for excd in ([cached] if cached else []) + [e for e in ("NAS", "NYS", "AMS") if e != cached]:
            js = self._get("/uapi/overseas-price/v1/quotations/inquire-time-itemchartprice", "HHDFS76950200",
                           {"AUTH": "", "EXCD": excd, "SYMB": symbol, "NMIN": "60", "PINC": "1", "NEXT": "",
                            "NREC": "120", "FILL": "", "KEYB": ""})
            items = (js or {}).get("output2") or []
            if not items:
                continue
            US_EXCD_CACHE[symbol] = excd
            self.last_resp = True
            out = []
            for it in reversed(items):
                d, t = it.get("kymd", ""), it.get("khms", "")
                if len(d) != 8 or len(t) < 4:
                    continue
                try:
                    dt = datetime.strptime(f"{d}{t[:4]}00", "%Y%m%d%H%M%S").replace(tzinfo=KST).astimezone(UTC)
                    out.append((dt.isoformat(), float(it["open"]), float(it["high"]), float(it["low"]),
                                float(it["last"]), float(it.get("evol") or 0)))
                except Exception:
                    continue
            return out[:-1] if len(out) > 1 else out     # 진행 중인 마지막 봉 제외
        return []


ADAPTERS = {"upbit": UpbitAdapter(), "kr_stock": KISAdapter("kr_stock"), "us_stock": KISAdapter("us_stock")}
BENCH = {"upbit": "BTC/KRW", "kr_stock": KR_BENCHMARK, "us_stock": US_BENCHMARK}


# ============================================================
# 3. 상대강도·시장 흐름·차트 지표
# ============================================================
def compute_cross_sectional_rs(venue_candles: dict, bench_sym: str) -> dict:
    rets, vols, counts = {}, {}, {}
    for sym, rows in venue_candles.items():
        if len(rows) < 25 or sym == bench_sym:
            continue
        c_now, c_prev = rows[-1][4], rows[-25][4]
        if c_prev <= 0:
            continue
        v_recent = sum(x[5] for x in rows[-5:]) / 5.0
        v_base = sum(x[5] for x in rows[-25:-5]) / 20.0
        rets[sym] = (c_now - c_prev) / c_prev
        vols[sym] = math.log((v_recent + 1e-9) / (v_base + 1e-9))
        counts[sym] = len(rows)
    if len(rets) < 4:
        return {s: (0.0, 0.0) for s in venue_candles}
    rv, vv = list(rets.values()), list(vols.values())
    mr, mv = sum(rv) / len(rv), sum(vv) / len(vv)
    sr = math.sqrt(sum((x - mr) ** 2 for x in rv) / len(rv)) or 1.0
    sv = math.sqrt(sum((x - mv) ** 2 for x in vv) / len(vv)) or 1.0
    out = {}
    for sym in venue_candles:
        if sym not in rets:
            out[sym] = (0.0, 0.0)
            continue
        k = counts[sym] / (counts[sym] + RS_SHRINK)
        out[sym] = (round((rets[sym] - mr) / sr * k, 3), round((vols[sym] - mv) / sv * k, 3))
    return out


def market_regime_z(rows: list) -> float:
    """지수 자체 24봉 수익률 ÷ (시간당 변동성 × √24) → 시장이 실제로 오르는지/빠지는지"""
    if not rows or len(rows) < 50:
        return 0.0
    closes = np.array([x[4] for x in rows[-49:]], dtype=float)
    lr = np.diff(np.log(np.maximum(closes, 1e-12)))
    sd = float(np.std(lr)) or 1e-9
    r24 = math.log(closes[-1] / closes[-25])
    return round(r24 / (sd * math.sqrt(24)), 3)


def extract_features(rows: list, rs_z: float, vol_z: float, bench_z: float, venue: str):
    if len(rows) < 30:
        return None
    opens = np.array([x[1] for x in rows], dtype=float)
    highs = np.array([x[2] for x in rows], dtype=float)
    lows = np.array([x[3] for x in rows], dtype=float)
    closes = np.array([x[4] for x in rows], dtype=float)
    vols = np.array([x[5] for x in rows], dtype=float)
    n = len(closes)

    down_streak = 0
    for i in range(n - 1, 0, -1):
        if closes[i] < closes[i - 1]:
            down_streak += 1
        else:
            break
    win20 = closes[-20:]
    ma20 = float(np.mean(win20))
    sd20 = float(np.std(win20)) or 1e-9
    ema20_z = (float(closes[-1]) - ma20) / sd20

    deltas = np.diff(closes[-15:])
    avg_g = float(np.mean(np.where(deltas > 0, deltas, 0.0)))
    avg_l = float(np.mean(np.where(deltas < 0, -deltas, 0.0))) or 1e-9
    rsi = 100.0 - 100.0 / (1.0 + avg_g / avg_l)

    avg_vol20 = float(np.mean(vols[-21:-1])) or 1e-9
    vol_ratio = float(vols[-1]) / avg_vol20
    is_breakout = float(closes[-1]) > float(np.max(highs[-21:-1]))

    # A) 장기 추세 (100봉)
    trend_z, trend_slope, ma100 = None, None, None
    if n >= 120:
        ma100 = float(np.mean(closes[-100:]))
        ma100_prev = float(np.mean(closes[-120:-20]))
        sd100 = float(np.std(closes[-100:])) or 1e-9
        trend_z = round((float(closes[-1]) - ma100) / sd100, 3)
        trend_slope = round((ma100 - ma100_prev) / ma100_prev, 4)

    # B) 반전 캔들: 직전 음봉 → 현재 양봉 + 종가가 봉 상단 40% 안 + 아래꼬리
    rng = float(highs[-1] - lows[-1]) or 1e-9
    rev_candle = int(closes[-2] < opens[-2] and closes[-1] > opens[-1]
                     and (closes[-1] - lows[-1]) / rng >= 0.6 and (min(opens[-1], closes[-1]) - lows[-1]) / rng >= 0.25)

    # C) 볼린저 밴드 폭 수축도 (직전 봉 폭이 최근 100봉 중 하위 몇 %)
    sq_pct, bb_upper = None, ma20 + 2 * sd20
    m = min(100, n - 20)
    if m >= 40:
        widths = []
        for i in range(n - m, n):
            w = closes[i - 19:i + 1]
            mu = float(np.mean(w))
            widths.append(4 * float(np.std(w)) / (mu or 1e-9))
        prev_w = widths[-2]
        sq_pct = round(sum(1 for x in widths[:-1] if x <= prev_w) / (len(widths) - 1), 3)

    # D) MFI 14
    tp = (highs + lows + closes) / 3.0
    mf = tp * vols
    pos = sum(mf[i] for i in range(n - 14, n) if tp[i] > tp[i - 1])
    neg = sum(mf[i] for i in range(n - 14, n) if tp[i] < tp[i - 1])
    mfi = 100.0 - 100.0 / (1.0 + pos / neg) if neg > 0 else 100.0

    # E) 목표 도달 난이도: +10%가 보유기간 변동성의 몇 σ인가
    lr = np.diff(np.log(np.maximum(closes[-49:], 1e-12)))
    sig = float(np.std(lr)) or 1e-9
    hold = HOLD_BARS.get(venue, 72)
    reach = math.log(1 + TP_PCT) / (sig * math.sqrt(hold))
    p_cap = min(0.99, 2.0 * (1.0 - norm_cdf(reach)))   # 무작위 보행에서 +10%를 한 번이라도 찍을 확률 (상한)

    return {
        "close": float(closes[-1]), "ts": rows[-1][0], "down_streak": down_streak,
        "ema20_z": round(ema20_z, 3), "rsi": round(rsi, 2), "vol_ratio": round(vol_ratio, 3),
        "is_breakout": int(is_breakout), "rs_z": rs_z, "vol_z": vol_z, "bench_z": round(bench_z, 3),
        "trend_z": trend_z, "trend_slope": trend_slope, "above_ma100": (int(closes[-1] > ma100) if ma100 else None),
        "rev_candle": rev_candle, "sq_pct": sq_pct, "above_bb": int(float(closes[-1]) > bb_upper),
        "mfi": round(mfi, 1), "reach": round(reach, 3), "p_cap": round(p_cap, 4), "hour_vol": round(sig, 5),
    }


# ============================================================
# 4. 교차 검증 게이트
# ============================================================
def holistic_evaluate_long(setup: str, f: dict) -> dict:
    support, conflict, pros, cons = set(), set(), [], []
    breakout_type = setup in ("MOM_BREAK", "SQUEEZE_BREAK")

    if setup == "MEAN_REV":
        if f["down_streak"] >= 4 or f["rsi"] <= 30:
            support.add("price_action")
            pros.append(f"단기 과매도 ({f['down_streak']}연속 하락, RSI {f['rsi']:.0f})")
        if f["rev_candle"]:
            support.add("candle")
            pros.append("반전 캔들 확인 (음봉 뒤 아래꼬리 양봉)")
    elif setup == "MOM_BREAK" and f["is_breakout"]:
        support.add("price_action")
        pros.append("20봉 박스권 상단 돌파")
    elif setup == "SQUEEZE_BREAK":
        support.add("price_action")
        pros.append(f"변동성 수축(하위 {f['sq_pct']*100:.0f}%) 후 볼린저 상단 돌파")

    if f["rs_z"] >= 0.4:
        support.add("relative_strength")
        pros.append(f"시장 대비 상대강도 양호 (RS {f['rs_z']:+.2f})")
    elif f["rs_z"] <= -RS_VETO_Z:
        conflict.add("relative_strength")
        cons.append(f"시장 대비 지나친 약세 (RS {f['rs_z']:+.2f})")

    if f["vol_ratio"] >= 1.5:
        support.add("volume_flow")
        pros.append(f"거래량 급증 ({f['vol_ratio']:.1f}배)")
    elif f["vol_ratio"] < 0.65:
        conflict.add("volume_flow")
        cons.append(f"거래량 부족 ({f['vol_ratio']:.1f}배)")

    if f["bench_z"] >= 0.5:
        support.add("market_regime")
        pros.append(f"시장 전체 상승 흐름 (지수 z={f['bench_z']:+.2f})")
    elif f["bench_z"] <= -1.2:
        conflict.add("market_regime")
        cons.append(f"시장 전체 급락세 (지수 z={f['bench_z']:+.2f})")

    # A) 장기 추세
    if f["trend_slope"] is not None:
        if setup == "MEAN_REV":
            if f["above_ma100"] and f["trend_slope"] > 0:
                support.add("trend")
                pros.append("상승 추세 속 눌림목 (100봉 평균 위)")
            elif f["trend_slope"] < -0.03:
                conflict.add("trend")
                cons.append(f"장기 하락 추세 (100봉 기울기 {f['trend_slope']*100:+.1f}%) → 떨어지는 칼날 주의")
        elif breakout_type:
            if f["above_ma100"] and f["trend_slope"] > 0:
                support.add("trend")
                pros.append("장기 상승 추세와 같은 방향 돌파")
            elif not f["above_ma100"] and f["trend_slope"] < 0:
                conflict.add("trend")
                cons.append("장기 하락 추세 속 돌파 → 되밀림 주의")

    # D) 자금흐름
    if setup == "MEAN_REV" and f["mfi"] <= 20:
        support.add("money_flow")
        pros.append(f"자금흐름 과매도 (MFI {f['mfi']:.0f})")
    elif breakout_type:
        if f["mfi"] >= 85:
            conflict.add("money_flow")
            cons.append(f"자금흐름 과열 (MFI {f['mfi']:.0f})")
        elif f["mfi"] >= 60:
            support.add("money_flow")
            pros.append(f"매수 자금 유입 (MFI {f['mfi']:.0f})")

    # E) 변동성 부족
    if VOL_CAP_ENABLE and f["reach"] >= 2.0:
        cons.append(f"목표 +{TP_PCT*100:.0f}%가 변동성 대비 먼 편 ({f['reach']:.1f}σ)")

    veto = (len(conflict) >= 2 and len(support) <= 1) or (abs(f["rs_z"]) >= RS_VETO_Z * 1.3 and "relative_strength" in conflict)
    if VOL_CAP_ENABLE and f["reach"] >= VOL_REACH_VETO:
        veto = True
    return {"veto": veto, "pros": pros, "cons": cons, "n_support": len(support), "n_conflict": len(conflict)}


def scan_symbol_candidates(venue: str, symbol: str, f: dict) -> list:
    cands = []
    if f["down_streak"] >= 4 or (f["rsi"] <= 29.0 and f["ema20_z"] <= -1.7):
        score = 0.12 + 0.04 * min(f["down_streak"], 6) + 0.08 * max(0.0, (32.0 - f["rsi"]) / 15.0) + 0.05 * min(f["vol_ratio"], 2.5)
        cands.append(("MEAN_REV", min(0.58, max(0.30, 0.37 + score * 0.35))))
    if f["is_breakout"] and f["vol_ratio"] >= 1.7 and f["rs_z"] >= 0.4 and f["rsi"] < 72.0:
        score = 0.10 + 0.07 * min(f["vol_ratio"] - 1.0, 2.5) + 0.06 * min(f["rs_z"], 2.0)
        cands.append(("MOM_BREAK", min(0.57, max(0.30, 0.37 + score * 0.32))))
    if f["sq_pct"] is not None and f["sq_pct"] <= 0.20 and f["above_bb"] and f["vol_ratio"] >= 1.3 and f["rsi"] < 75.0:
        score = 0.10 + 0.06 * min(f["vol_ratio"] - 1.0, 2.0) + 0.10 * (0.20 - f["sq_pct"]) / 0.20
        cands.append(("SQUEEZE_BREAK", min(0.55, max(0.30, 0.36 + score * 0.32))))

    out = []
    for setup, raw_p in cands:
        hol = holistic_evaluate_long(setup, f)
        if hol["veto"]:
            continue
        raw_p += 0.01 * (hol["n_support"] - hol["n_conflict"])
        if VOL_CAP_ENABLE:
            raw_p = min(raw_p, f["p_cap"])
        raw_p = min(0.60, max(0.05, raw_p))
        out.append({"venue": venue, "symbol": symbol, "setup": setup, "side": "LONG", "raw_prob": raw_p, "feat": f, "holistic": hol})
    return out


# ============================================================
# 5. 확률 보정 · 기대값 · 자동 보류 · 기법 학습
# ============================================================
def _logit(p: float) -> float:
    p = min(0.999, max(0.001, float(p)))
    return math.log(p / (1.0 - p))


def _sigm(z: float) -> float:
    return 1.0 / (1.0 + math.exp(-max(-30.0, min(30.0, z))))


def _platt_fit(xs, ys, lam=CAL_L2, iters=30):
    x, y = np.asarray(xs, float), np.asarray(ys, float)
    a, b = 0.0, 1.0
    for _ in range(iters):
        p = 1.0 / (1.0 + np.exp(-np.clip(a + b * x, -30, 30)))
        w = p * (1.0 - p)
        ga = float(np.sum(p - y)) + lam * a
        gb = float(np.sum((p - y) * x)) + lam * (b - 1.0)
        haa, hab, hbb = float(np.sum(w)) + lam, float(np.sum(w * x)), float(np.sum(w * x * x)) + lam
        det = haa * hbb - hab * hab
        if abs(det) < 1e-12:
            break
        da, db_ = (hbb * ga - hab * gb) / det, (haa * gb - hab * ga) / det
        a, b = a - da, b - db_
        if abs(da) < 1e-6 and abs(db_) < 1e-6:
            break
    return a, min(CAL_B_MAX, max(CAL_B_MIN, b))


def cal_models(force: bool = False) -> dict:
    if not force and time.time() - CAL_CACHE["ts"] < 600:
        return CAL_CACHE["data"]
    cutoff = (datetime.now(UTC) - timedelta(days=PERF_DAYS)).isoformat()
    with db() as c:
        rows = c.execute("""SELECT venue, setup, side, raw_prob, result FROM shadow_signals
                            WHERE result IN ('W','L','T') AND graded_at>=?""", (cutoff,)).fetchall()
    groups = defaultdict(list)
    for v, st, sd, p, r in rows:
        y = 1 if r == "W" else 0                         # 목표 = +10% 익절 도달
        groups[(v, st, sd)].append((float(p), y))
        groups[(v, None, None)].append((float(p), y))
    out = {}
    for key, vals in groups.items():
        if len(vals) < CAL_MIN_N:
            continue
        a, b = _platt_fit([_logit(p) for p, _ in vals], [y for _, y in vals])
        out[key] = {"a": a, "b": b, "n": len(vals)}
    CAL_CACHE.update({"ts": time.time(), "data": out})
    return out


def platt_prob(venue: str, setup: str, side: str, raw_p: float) -> float:
    if not CAL_ENABLE:
        return raw_p
    m = cal_models()
    mod = m.get((venue, setup, side)) or m.get((venue, None, None))
    if not mod:
        return raw_p
    return min(0.99, max(0.01, _sigm(mod["a"] + mod["b"] * _logit(raw_p))))


def feat_delta(setup: str, f: dict):
    mdl = FEAT_MODEL["models"].get(setup) if FEAT_ENABLE else None
    if not mdl:
        return 0.0, []
    z, used = 0.0, []
    for k, (mu, sd, beta) in mdl["coef"].items():
        v = f.get(k)
        x = 0.0 if v is None else (float(v) - mu) / sd
        z += beta * x
        if abs(beta * x) >= 0.08:
            used.append((k, beta * x))
    return max(-FEAT_CAP, min(FEAT_CAP, z)), used


def calibrate_prob(venue: str, setup: str, side: str, raw_p: float, f: dict):
    p = platt_prob(venue, setup, side, raw_p)
    dz, used = feat_delta(setup, f)
    return (min(0.99, max(0.01, _sigm(_logit(p) + dz))) if dz else p), used


def cell_stats(force: bool = False) -> dict:
    """시장×전략별 실제 손절 비율·만기 평균 수익률 (사전값과 섞어 안정화)"""
    if not force and time.time() - STAT_CACHE["ts"] < 600:
        return STAT_CACHE["data"]
    cutoff = (datetime.now(UTC) - timedelta(days=PERF_DAYS)).isoformat()
    with db() as c:
        rows = c.execute("""SELECT venue, setup, result, COUNT(*), SUM(net_ret) FROM shadow_signals
                            WHERE result IN ('W','L','T') AND graded_at>=? GROUP BY venue, setup, result""", (cutoff,)).fetchall()
    d = defaultdict(lambda: {"W": 0, "L": 0, "T": 0, "t_sum": 0.0})
    for v, st, r, n, s in rows:
        d[(v, st)][r] += n
        if r == "T":
            d[(v, st)]["t_sum"] += float(s or 0.0)
    STAT_CACHE.update({"ts": time.time(), "data": dict(d)})
    return STAT_CACHE["data"]


def calc_expected_value(venue: str, setup: str, p_tp: float) -> float:
    fee = FEE_SLIPPAGE.get(venue, 0.0015)
    s = cell_stats().get((venue, setup), {"L": 0, "T": 0, "t_sum": 0.0})
    k = 10.0
    q_sl = (s["L"] + 0.6 * k) / (s["L"] + s["T"] + k)                 # 익절 못 한 경우 중 손절 비율 (사전 60%)
    avg_t = (s["t_sum"] + (-fee) * k) / (s["T"] + k)                   # 만기 평균 수익률 (사전 -수수료)
    return p_tp * (TP_PCT - fee) + (1.0 - p_tp) * (q_sl * (-SL_PCT - fee) + (1.0 - q_sl) * avg_t)


def load_tuner(force: bool = False):
    if TUNER["loaded"] and not force:
        return
    with db() as c:
        rows = c.execute("SELECT key, val FROM tuner_state").fetchall()
    TUNER["block"] = {k[6:]: v for k, v in rows if k.startswith("block|")}
    TUNER["loaded"] = True


def autotune_run():
    """실제 평균 수익률의 신뢰상한이 0 미만인 전략 칸 → 알림 보류, 평균이 플러스로 회복 → 재개"""
    if not TUNE_ENABLE:
        return
    load_tuner()
    cutoff = (datetime.now(UTC) - timedelta(days=PERF_DAYS)).isoformat()
    with db() as c:
        rows = c.execute("""SELECT venue, setup, side, net_ret FROM shadow_signals
                            WHERE result IN ('W','L','T') AND graded_at>=?""", (cutoff,)).fetchall()
    groups = defaultdict(list)
    for v, st, sd, r in rows:
        groups[f"{v}|{st}|{sd}"].append(float(r or 0.0))
    now = datetime.now(UTC).isoformat()
    old, new, msgs = dict(TUNER["block"]), {}, []
    for key, arr in groups.items():
        n = len(arr)
        if n < TUNE_CELL_MIN_N:
            if key in old:
                new[key] = old[key]
            continue
        mu = sum(arr) / n
        sd = math.sqrt(sum((x - mu) ** 2 for x in arr) / max(n - 1, 1))
        ub = mu + TUNE_Z * sd / math.sqrt(n)
        detail = f"평균 {mu*100:+.2f}%/건 ({n}건, 신뢰상한 {ub*100:+.2f}%)"
        if ub < 0 or (key in old and mu <= 0):
            new[key] = detail
    with db() as c:
        for k, detail in new.items():
            c.execute("INSERT OR REPLACE INTO tuner_state VALUES(?,?,?)", ("block|" + k, detail, now))
            if k not in old:
                c.execute("INSERT INTO tuner_log VALUES(?,?,?,?)", (now, "block", k, detail))
                msgs.append(f"🛑 <b>알림 자동 보류</b> [{html.escape(k)}]\n{detail}\n→ 해당 조건 알림을 멈추고 뒤에서 성적 회복만 추적합니다.")
        for k in old:
            if k not in new:
                c.execute("DELETE FROM tuner_state WHERE key=?", ("block|" + k,))
                c.execute("INSERT INTO tuner_log VALUES(?,?,?,?)", (now, "unblock", k, ""))
                msgs.append(f"✅ <b>알림 자동 재개</b> [{html.escape(k)}]\n평균 수익률이 플러스로 회복되어 알림을 다시 보냅니다.")
    TUNER["block"] = new
    for m in msgs:
        send_telegram(m)


def _offset_logit_fit(X, y, off, l2):
    X, y, off = np.asarray(X, float), np.asarray(y, float), np.asarray(off, float)
    b = np.zeros(X.shape[1])
    for _ in range(30):
        p = 1 / (1 + np.exp(-np.clip(off + X @ b, -30, 30)))
        g = X.T @ (y - p) - l2 * b
        H = (X * (p * (1 - p))[:, None]).T @ X + l2 * np.eye(X.shape[1])
        step = np.linalg.solve(H, g)
        b += step
        if np.max(np.abs(step)) < 1e-6:
            break
    return b


def _ll(y, p):
    return -sum(math.log(max(pi, 1e-6)) if yi else math.log(max(1 - pi, 1e-6)) for yi, pi in zip(y, p)) / max(len(y), 1)


def learn_features(force: bool = False):
    """F) 기법 자동 학습: 전략별로 각 지표가 '익절 도달'에 미친 실제 효과를 학습.
       앞 70%로 학습 → 뒤 30%에서 기본 보정보다 오차가 확실히 줄 때만 채택 (아니면 보정 끔)."""
    if not FEAT_ENABLE:
        return
    if not force and time.time() - FEAT_MODEL["ts"] < FEAT_EVERY_H * 3600:
        return
    FEAT_MODEL["ts"] = time.time()
    cutoff = (datetime.now(UTC) - timedelta(days=PERF_DAYS)).isoformat()
    with db() as c:
        rows = c.execute("""SELECT venue, setup, side, raw_prob, feat_json, result, entry_ts FROM shadow_signals
                            WHERE result IN ('W','L','T') AND graded_at>=? ORDER BY entry_ts""", (cutoff,)).fetchall()
    by = defaultdict(list)
    for v, st, sd, p, fj, r, _t in rows:
        try:
            f = json.loads(fj or "{}")
        except Exception:
            continue
        by[st].append((_logit(platt_prob(v, st, sd, float(p))), f, 1 if r == "W" else 0))
    models, report, notes = {}, {}, []
    prev = set(FEAT_MODEL["models"])
    for st, arr in by.items():
        n = len(arr)
        if n < FEAT_MIN_N:
            report[st] = {"n": n, "status": f"표본 부족 ({n}/{FEAT_MIN_N})"}
            continue
        keys = [k for k in FEATS if sum(1 for _o, f, _y in arr if f.get(k) is not None) >= 0.6 * n]
        if not keys:
            report[st] = {"n": n, "status": "사용 가능한 지표 없음"}
            continue
        cut = int(n * 0.7)
        tr = arr[:cut]
        stats = {}
        for k in keys:
            vals = [float(f[k]) for _o, f, _y in tr if f.get(k) is not None]
            mu = sum(vals) / len(vals)
            sd = math.sqrt(sum((x - mu) ** 2 for x in vals) / max(len(vals) - 1, 1)) or 1.0
            stats[k] = (mu, sd)

        def mat(part):
            return [[0.0 if f.get(k) is None else (float(f[k]) - stats[k][0]) / stats[k][1] for k in keys] for _o, f, _y in part]
        beta = _offset_logit_fit(mat(tr), [y for *_, y in tr], [o for o, *_ in tr], FEAT_L2)
        te = arr[cut:]
        Xte = mat(te)
        base_p = [_sigm(o) for o, *_ in te]
        adj_p = [_sigm(o + max(-FEAT_CAP, min(FEAT_CAP, float(np.dot(x, beta))))) for (o, *_), x in zip(te, Xte)]
        y_te = [y for *_, y in te]
        ll0, ll1 = _ll(y_te, base_p), _ll(y_te, adj_p)
        gain = ll0 - ll1
        if gain >= FEAT_MIN_GAIN:
            beta_all = _offset_logit_fit(mat(arr), [y for *_, y in arr], [o for o, *_ in arr], FEAT_L2)
            coef = {k: (stats[k][0], stats[k][1], float(b)) for k, b in zip(keys, beta_all)}
            models[st] = {"coef": coef, "n": n}
            top = sorted(coef.items(), key=lambda kv: -abs(kv[1][2]))[:4]
            report[st] = {"n": n, "status": "채택", "test_gain": round(gain, 4),
                          "top": [f"{FEAT_NAME.get(k, k)} {'↑' if b > 0 else '↓'}" for k, (_m, _s, b) in top]}
        else:
            report[st] = {"n": n, "status": "검증 미통과 → 미사용", "test_gain": round(gain, 4)}
    for st in set(models) - prev:
        notes.append(f"🧠 기법 학습 채택 [{SETUP_NAME.get(st, st)}] " + ", ".join(report[st]["top"]))
    for st in prev - set(models):
        notes.append(f"🧠 기법 학습 해제 [{SETUP_NAME.get(st, st)}] (검증 미통과)")
    FEAT_MODEL["models"], FEAT_MODEL["report"] = models, report
    try:
        state_set("feat_model", json.dumps({st: {"coef": m["coef"], "n": m["n"]} for st, m in models.items()}))
    except Exception as e:
        note_error("기법 학습 저장", e)
    for t in notes:
        send_telegram(t)


def load_feat_model():
    try:
        raw = json.loads(state_get("feat_model", "{}") or "{}")
        FEAT_MODEL["models"] = {st: {"coef": {k: tuple(v) for k, v in m["coef"].items()}, "n": m.get("n")} for st, m in raw.items()}
    except Exception as e:
        note_error("기법 학습 불러오기", e)


# ============================================================
# 6. 채점 (익절 W / 손절 L / 만기 T)
# ============================================================
def grade_triple_barrier(future: list, entry_price: float, venue: str):
    fee = FEE_SLIPPAGE.get(venue, 0.0015)
    hold = HOLD_BARS.get(venue, 72)
    tp_price, sl_price = entry_price * (1.0 + TP_PCT), entry_price * (1.0 - SL_PCT)
    for ts, _o, high, low, _c, _v in future[:hold]:
        if low <= sl_price:                              # 같은 봉에서 둘 다 닿으면 보수적으로 손절
            return "L", -SL_PCT - fee, ts, sl_price
        if high >= tp_price:
            return "W", TP_PCT - fee, ts, tp_price
    if len(future) >= hold:
        ts, _o, _h, _l, close, _v = future[hold - 1]
        return "T", (close - entry_price) / entry_price - fee, ts, close
    return None, 0.0, "", 0.0


def grade_all_open():
    now_iso = datetime.now(UTC).isoformat()
    with db() as c:
        open_shadow = c.execute("SELECT sig_id, venue, symbol, entry_ts, entry_price FROM shadow_signals WHERE status='OPEN'").fetchall()
        open_alerts = c.execute("SELECT sig_id, venue, symbol, setup, entry_ts, entry_price, cal_prob FROM signals WHERE status='OPEN'").fetchall()
    for sig_id, venue, symbol, entry_ts, entry_price in open_shadow:
        res, net, ets, epx = grade_triple_barrier(load_candles_after(venue, symbol, entry_ts), float(entry_price), venue)
        if res:
            with db() as c:
                c.execute("""UPDATE shadow_signals SET status='CLOSED', exit_ts=?, exit_price=?, net_ret=?, result=?, graded_at=?
                             WHERE sig_id=?""", (ets, epx, round(net, 5), res, now_iso, sig_id))
    for sig_id, venue, symbol, setup, entry_ts, entry_price, cal_prob in open_alerts:
        res, net, ets, epx = grade_triple_barrier(load_candles_after(venue, symbol, entry_ts), float(entry_price), venue)
        if not res:
            continue
        brier = (float(cal_prob) - (1.0 if res == "W" else 0.0)) ** 2
        with db() as c:
            c.execute("""UPDATE signals SET status='CLOSED', exit_ts=?, exit_price=?, net_ret=?, result=?, graded_at=?, brier=?
                         WHERE sig_id=?""", (ets, epx, round(net, 5), res, now_iso, round(brier, 5), sig_id))
        icon, vname = VENUE_META.get(venue, ("", venue))
        if res == "W":
            res_txt, cd = f"✅ +{TP_PCT*100:.0f}% 목표 익절 도달", ""
        elif res == "L":
            res_txt, cd = "❌ 손절", f"\n• 보호조치: 동일 종목 <b>{SL_COOLDOWN_HOURS}시간 재진입 쿨다운</b>"
        else:
            res_txt, cd = f"⏱ 보유기간({HOLD_TEXT.get(venue, '')}) 만기 청산", ""
        send_telegram(
            f"📢 <b>스윙 시그널 최종 결과</b>\n{icon} {vname} · <b>{html.escape(fmt_symbol(venue, symbol))}</b>\n"
            f"• 전략: {SETUP_NAME.get(setup, setup)}\n• 결과: <b>{res_txt}</b> ({net*100:+.2f}% 수수료 차감)\n"
            f"• 포착가 {fmt_price(venue, entry_price)} → 청산가 {fmt_price(venue, epx)}{cd}")
    CAL_CACHE["ts"] = 0.0
    STAT_CACHE["ts"] = 0.0
    autotune_run()
    learn_features()


# ============================================================
# 7. 텔레그램: 발송 큐 (재시도·한도 대기·HTML 오류 대비)
# ============================================================
TG_Q = queue.Queue(maxsize=1000)
TG_STATS = {"sent": 0, "failed": 0, "retries": 0, "plain_fallback": 0, "last_ok": None, "last_err": None,
            "poll_ok": None, "poll_err": None, "dropped": 0}


def _split_msg(text: str, limit: int = 3800) -> list:
    if len(text) <= limit:
        return [text]
    parts, cur = [], ""
    for line in text.split("\n"):
        while len(line) > limit:
            if cur:
                parts.append(cur)
                cur = ""
            parts.append(line[:limit])
            line = line[limit:]
        if len(cur) + len(line) + 1 > limit:
            parts.append(cur)
            cur = line
        else:
            cur = f"{cur}\n{line}" if cur else line
    if cur:
        parts.append(cur)
    return parts


def send_telegram(message: str) -> bool:
    """큐에 넣고 바로 반환 (발송은 전용 스레드가 재시도하며 처리)"""
    if not TELEGRAM_TOKEN:
        return False
    if not CHAT_ID:
        TG_STATS["no_chat"] = TG_STATS.get("no_chat", 0) + 1     # 채팅방 미등록으로 못 보낸 알림
        return False
    ok = True
    for part in _split_msg(message):
        try:
            TG_Q.put_nowait(part)
        except queue.Full:
            TG_STATS["dropped"] += 1
            ok = False
    return ok


def _tg_post_once(text: str, use_html: bool):
    payload = {"chat_id": CHAT_ID, "text": text, "disable_web_page_preview": True}
    if use_html:
        payload["parse_mode"] = "HTML"
    return requests.post(f"https://api.telegram.org/bot{TELEGRAM_TOKEN}/sendMessage", json=payload, timeout=20)


def telegram_sender_loop():
    last = 0.0
    while True:
        text = TG_Q.get()
        use_html, ok, err = True, False, ""
        for attempt in range(6):
            gap = 1.05 - (time.time() - last)             # 같은 채팅방 초당 1건
            if gap > 0:
                time.sleep(gap)
            try:
                r = _tg_post_once(text if use_html else html.unescape(re.sub(r"<[^>]+>", "", text)), use_html)
                last = time.time()
                if r.ok:
                    ok = True
                    break
                err = f"{r.status_code} {r.text[:150]}"
                if r.status_code == 429:
                    ra = 5
                    try:
                        ra = int(r.json().get("parameters", {}).get("retry_after", 5))
                    except Exception:
                        pass
                    TG_STATS["retries"] += 1
                    time.sleep(ra + 1)
                    continue
                if r.status_code == 400 and use_html and ("parse" in r.text.lower() or "entities" in r.text.lower()):
                    use_html = False                     # HTML 태그 오류 → 일반 텍스트로 재전송
                    TG_STATS["plain_fallback"] += 1
                    continue
                if r.status_code in (400, 401, 403, 404):
                    break                                # 재시도해도 안 되는 오류 (토큰·채팅방 ID 확인 필요)
                TG_STATS["retries"] += 1
                time.sleep(min(30, 2 ** attempt))
            except Exception as e:
                err = str(e)[:150]
                TG_STATS["retries"] += 1
                time.sleep(min(30, 2 ** attempt))
        if ok:
            TG_STATS["sent"] += 1
            TG_STATS["last_ok"] = datetime.now(KST).strftime("%m-%d %H:%M:%S")
        else:
            TG_STATS["failed"] += 1
            TG_STATS["last_err"] = f"{datetime.now(KST).strftime('%m-%d %H:%M')} {err}"
            logger.warning("Telegram send failed: %s", err)


# ============================================================
# 8. 상태·성적 응답
# ============================================================
def _ago(dt):
    if not dt:
        return "-"
    s = int((datetime.now(KST) - dt).total_seconds())
    return f"{s//60}분 전" if s < 3600 else f"{s//3600}시간 {s%3600//60}분 전"


PHASE_TXT = {"open": "장중", "data": "봉 마감 수집", "closed": "휴장"}


def build_status_reply() -> str:
    with db() as c:
        open_n = c.execute("SELECT COUNT(*) FROM signals WHERE status='OPEN'").fetchone()[0]
        sh_n = c.execute("SELECT COUNT(*) FROM shadow_signals").fetchone()[0]
        sh_done = c.execute("SELECT COUNT(*) FROM shadow_signals WHERE status='CLOSED'").fetchone()[0]
        today0 = datetime.now(KST).replace(hour=0, minute=0, second=0, microsecond=0).astimezone(UTC).isoformat()
        sent_today = c.execute("SELECT COUNT(*) FROM signals WHERE entry_ts>=?", (today0,)).fetchone()[0]
    up = datetime.now(KST) - STATE["started_at"]
    nxt = STATE["next_scan_ts"]
    nxt_txt = f"약 {max(0, int((nxt - time.time()) // 60))}분 후" if nxt else "진행 중"
    kis = ("정상" + (f" (조회 {KIS_STATS['ok']}건, 한도 대기 {KIS_STATS['rate_limited']}회)" if KIS_STATS["ok"] else "")) if STATE["kis_token_ok"] else ("미확인" if STATE["kis_token_ok"] is None else f"⚠️ 실패 ({STATE['kis_token_err']})")
    tg_ok = TG_STATS["poll_ok"] or "-"
    lines = [
        f"🤖 <b>봇 상태 ({VERSION})</b>",
        f"• 가동: {STATE['started_at'].strftime('%m-%d %H:%M')}부터 ({up.days}일 {up.seconds//3600}시간)",
        f"• 스캔: {STATE['scan_count']}회 · 마지막 {_ago(STATE['last_scan_kst'])} · 다음 {nxt_txt}",
        f"• 텔레그램: 발송 {TG_STATS['sent']} · 실패 {TG_STATS['failed']} · 대기 {TG_Q.qsize()} · 명령 수신 {tg_ok}",
        f"• 한국투자 API 토큰: {kis}",
        f"• 알림 채팅방: {CHAT_ID or '⚠️ 미등록 (아무 명령이나 보내면 자동 등록)'}"
        + (f" · 미등록 중 못 보낸 알림 {TG_STATS['no_chat']}건" if TG_STATS.get("no_chat") else ""),
        "",
    ]
    for v in VENUES:
        s = STATE["venues"].get(v) or {}
        icon, name = VENUE_META[v]
        if not s:
            lines.append(f"{icon} {name}: 아직 스캔 전")
            continue
        warn = " ⚠️" if STATE["fail_streak"].get(v, 0) >= FAIL_ALERT_N else ""
        lines.append(f"{icon} <b>{name}</b>{warn} · {PHASE_TXT.get(s.get('phase'), '-')} · {s.get('time', '-')}")
        if s.get("phase") != "closed":
            lines.append(f"   종목 {s.get('symbols', 0)} ({s.get('list_src', '-')}) · 시세 {s.get('candles_ok', 0)} 성공/{s.get('fetch_err', 0)} 실패 · 새 봉 {s.get('new_bars', 0)}"
                         f" · 후보 {s.get('candidates', 0)} · 발송 {s.get('sent', 0)}")
    lines += [
        "",
        f"• 추적 중 알림 {open_n}건 · 오늘 발송 {sent_today}건",
        f"• 학습 표본 {sh_n}건 (채점 완료 {sh_done}) · 보류 전략 {len(TUNER['block'])}개 · 기법 학습 채택 {len(FEAT_MODEL['models'])}개",
    ]
    if STATE["errors"]:
        lines.append("\n⚠️ 최근 오류")
        lines += [f"  {html.escape(e)}" for e in list(STATE["errors"])[:3]]
    if TG_STATS["last_err"]:
        lines.append(f"  텔레그램: {html.escape(TG_STATS['last_err'])}")
    return "\n".join(lines)


def build_market_reply() -> str:
    lines = ["🗺 <b>시장별 상세</b>"]
    for v in VENUES:
        s = STATE["venues"].get(v) or {}
        icon, name = VENUE_META[v]
        lines.append(f"\n{icon} <b>{name}</b> ({PHASE_TXT.get(s.get('phase'), '스캔 전')})")
        if not s:
            continue
        lines.append(f"• 마지막: {s.get('time', '-')} · 소요 {s.get('secs', '-')}초")
        lines.append(f"• 목록: {s.get('list_src', '-')} · 시세 확보 {s.get('candles_ok', 0)}/{s.get('symbols', 0)}")
        lines.append(f"• 분석 가능(30봉 이상) {s.get('analyzable', 0)}개 · 시장 흐름 z={s.get('bench_z', 0):+.2f}")
        lines.append(f"• 후보 {s.get('candidates', 0)} → 통과 {s.get('qualified', 0)} → 발송 {s.get('sent', 0)} (가격 이탈 제외 {s.get('drift', 0)})")
        if s.get("warmup"):
            lines.append(f"• 데이터 쌓는 중: {s['warmup']}")
    return "\n".join(lines)


def build_block_reply() -> str:
    load_tuner(force=True)
    if not TUNER["block"]:
        return "✅ 현재 보류된 전략이 없습니다."
    return "🛑 <b>보류 중인 전략</b>\n" + "\n".join(f"• {html.escape(k)}: {html.escape(v)}" for k, v in TUNER["block"].items())


def build_learn_reply() -> str:
    lines = ["🧠 <b>기법 자동 학습 현황</b>"]
    rep = FEAT_MODEL["report"]
    if not rep and not FEAT_MODEL["models"]:
        return "🧠 아직 학습 전입니다. (전략별 채점 완료 표본 200건 이상부터 시작)"
    for st in SETUP_NAME:
        r = rep.get(st)
        if r:
            extra = f" · {', '.join(r['top'])}" if r.get("top") else ""
            g = f" (검증 개선 {r['test_gain']:+.4f})" if "test_gain" in r else ""
            lines.append(f"• {SETUP_NAME[st]}: {r['status']}{g} · 표본 {r['n']}{extra}")
        elif st in FEAT_MODEL["models"]:
            lines.append(f"• {SETUP_NAME[st]}: 채택 (이전 학습)")
    cs = cell_stats()
    if cs:
        lines.append("\n📐 <b>전략별 결과 분포 (익절/손절/만기)</b>")
        for (v, st), s in sorted(cs.items()):
            n = s["W"] + s["L"] + s["T"]
            if n:
                lines.append(f"• {VENUE_META.get(v, ('', v))[1]} {SETUP_NAME.get(st, st)}: {s['W']}/{s['L']}/{s['T']}"
                             f" (만기 평균 {(s['t_sum']/s['T']*100 if s['T'] else 0):+.2f}%)")
    return "\n".join(lines)


def build_open_reply() -> str:
    with db() as c:
        rows = c.execute("""SELECT venue, symbol, setup, entry_price, tp1_price, tp_price, sl_price, entry_ts
                            FROM signals WHERE status='OPEN' ORDER BY entry_ts DESC LIMIT 15""").fetchall()
    if not rows:
        return "📭 현재 추적 중인 알림이 없습니다."
    lines = [f"📡 <b>추적 중인 알림 ({len(rows)}건)</b>\n"]
    for v, sym, st, ep, tp1, tp, sl, ets in rows:
        live = None
        try:
            live = ADAPTERS[v].fetch_live_price(sym)
        except Exception:
            pass
        now_txt = f" | 현재 {fmt_price(v, live)} ({(live/ep-1)*100:+.1f}%)" if live else ""
        lines.append(f"{VENUE_META.get(v, ('', v))[0]} <b>{html.escape(fmt_symbol(v, sym))}</b> ({SETUP_NAME.get(st, st)})\n"
                     f"  진입 {fmt_price(v, ep)}{now_txt}\n  1차 {fmt_price(v, tp1 or ep * (1 + TP1_PCT))} | 목표 {fmt_price(v, tp)} | 손절 {fmt_price(v, sl)}")
    return "\n".join(lines)


def build_perf_reply() -> str:
    with db() as c:
        alerts = c.execute("""SELECT venue, result, COUNT(*), AVG(net_ret) FROM signals
                              WHERE result IN ('W','L','T') GROUP BY venue, result""").fetchall()
    lines = ["📈 <b>실전 알림 누적 성적</b>\n"]
    agg = defaultdict(lambda: {"W": 0, "L": 0, "T": 0, "sum": 0.0})
    for v, r, n, avg in alerts:
        agg[v][r] += n
        agg[v]["sum"] += (avg or 0.0) * n
    if not agg:
        lines.append("• 아직 청산된 알림이 없습니다.")
    for v, a in agg.items():
        n = a["W"] + a["L"] + a["T"]
        lines.append(f"• {VENUE_META[v][1]}: 익절 {a['W']} · 손절 {a['L']} · 만기 {a['T']} (익절률 {a['W']/n*100:.1f}%) 평균 {a['sum']/n*100:+.2f}%/건")
    s = build_daily_summary()
    if s:
        lines.append("\n" + s)
    return "\n".join(lines)


def build_daily_summary():
    cutoff = (datetime.now(UTC) - timedelta(days=14)).isoformat()
    with db() as c:
        rows = c.execute("""SELECT venue, setup, COUNT(*), SUM(result='W'), SUM(result='L'), SUM(result='T'), AVG(net_ret)
                            FROM shadow_signals WHERE result IN ('W','L','T') AND graded_at>=? GROUP BY venue, setup""", (cutoff,)).fetchall()
    lines = ["📊 <b>최근 14일 전체 후보 추적 성적 (익절/손절/만기)</b>"]
    for v, st, n, w, l, t, avg in rows:
        if n >= 3:
            lines.append(f"• {VENUE_META[v][1]} {SETUP_NAME.get(st, st)}: {w}/{l}/{t} · 평균 {(avg or 0)*100:+.2f}%/건")
    return "\n".join(lines) if len(lines) > 1 else None


HELP_TXT = ("🧭 <b>명령어</b>\n"
            "• /상태 — 봇 가동·스캔·텔레그램·API 상태 한눈에\n"
            "• /시장 — 업비트·국내·미국 시장별 상세\n"
            "• /추적 — 추적 중인 알림 (현재가 포함)\n"
            "• /성적 — 익절·손절·만기 누적 성적\n"
            "• /보류 — 자동 보류된 전략\n"
            "• /학습 — 기법 자동 학습 현황\n"
            "• /테스트 — 알림 수신 테스트")


def register_chat(cid: str):
    """CHAT_ID 환경변수가 비어 있을 때: 처음 명령을 보낸 채팅방을 알림 수신방으로 등록·저장"""
    global CHAT_ID
    CHAT_ID = str(cid)
    try:
        state_set("chat_id", CHAT_ID)
    except Exception as e:
        note_error("채팅방 저장", e)
    missed = TG_STATS.get("no_chat", 0)
    send_telegram(f"✅ 이 채팅방을 알림 수신방으로 등록했습니다 (ID {CHAT_ID}).\n"
                  + (f"등록 전 못 보낸 알림 {missed}건은 /추적 에서 확인하세요.\n" if missed else "")
                  + "Render 환경변수 CHAT_ID에 이 번호를 넣어두면 더 확실합니다.")


def load_chat_id():
    global CHAT_ID
    if not CHAT_ID:
        saved = state_get("chat_id")
        if saved:
            CHAT_ID = saved


def telegram_command_loop():
    offset = 0
    if TELEGRAM_TOKEN:
        try:                                             # 웹훅이 걸려 있으면 명령 수신이 안 되므로 해제
            requests.get(f"https://api.telegram.org/bot{TELEGRAM_TOKEN}/deleteWebhook", timeout=10)
        except Exception:
            pass
    while True:
        if not TELEGRAM_TOKEN:
            time.sleep(10)
            continue
        try:
            r = requests.get(f"https://api.telegram.org/bot{TELEGRAM_TOKEN}/getUpdates",
                             params={"offset": offset, "timeout": 25, "allowed_updates": '["message"]'}, timeout=35)
            if r.status_code == 409:
                TG_STATS["poll_err"] = "409: 같은 토큰으로 다른 봇 인스턴스가 실행 중"
                note_error("텔레그램 수신", TG_STATS["poll_err"])
                time.sleep(30)
                continue
            if not r.ok:
                TG_STATS["poll_err"] = f"{r.status_code}"
                time.sleep(5)
                continue
            TG_STATS["poll_ok"] = "정상"
            for upd in r.json().get("result", []):
                offset = upd["update_id"] + 1
                msg = upd.get("message") or {}
                cid = str(msg.get("chat", {}).get("id", ""))
                if not CHAT_ID and cid:
                    register_chat(cid)
                if cid != str(CHAT_ID):
                    continue
                text = (msg.get("text") or "").strip()
                if not text:
                    continue
                cmd = text.split()[0].lower().split("@")[0]
                try:
                    if cmd in ("/상태", "/status", "/health"):
                        send_telegram(build_status_reply())
                    elif cmd in ("/시장", "/market"):
                        send_telegram(build_market_reply())
                    elif cmd in ("/추적", "/open"):
                        send_telegram(build_open_reply())
                    elif cmd in ("/성적", "/perf"):
                        send_telegram(build_perf_reply())
                    elif cmd in ("/보류", "/block"):
                        send_telegram(build_block_reply())
                    elif cmd in ("/학습", "/learn"):
                        send_telegram(build_learn_reply())
                    elif cmd in ("/테스트", "/test"):
                        send_telegram(f"🔔 알림 테스트 정상 ({datetime.now(KST).strftime('%H:%M:%S')})\n발송 대기 {TG_Q.qsize()}건 · 누적 발송 {TG_STATS['sent']}건")
                    elif cmd in ("/도움", "/help", "/start"):
                        send_telegram(HELP_TXT)
                except Exception as e:
                    note_error("명령 처리", e)
                    send_telegram(f"⚠️ 명령 처리 중 오류: {html.escape(str(e)[:200])}")
        except Exception as e:
            TG_STATS["poll_err"] = str(e)[:150]
            time.sleep(5)


def build_signal_message(sig: dict) -> str:
    v = sig["venue"]
    icon, vname = VENUE_META.get(v, ("", v))
    hol, f = sig["holistic"], sig["feat"]
    pros = " / ".join(hol["pros"][:4]) if hol["pros"] else "기본 조건 충족"
    cons = " / ".join(hol["cons"][:3]) if hol["cons"] else "특이 악재 없음"
    learn = ""
    if sig.get("feat_used"):
        top = sorted(sig["feat_used"], key=lambda t: -abs(t[1]))[:3]
        learn = "\n🧠 학습 보정: " + ", ".join(f"{FEAT_NAME.get(k, k)} {'↑' if b > 0 else '↓'}" for k, b in top)
    trend = f" · 추세 {f['trend_slope']*100:+.1f}%" if f.get("trend_slope") is not None else ""
    return (
        f"🎯 <b>스윙 매수 타점 [{sig['tier']}등급]</b>\n"
        f"{icon} {vname} · <b>{html.escape(fmt_symbol(v, sig['symbol']))}</b>\n"
        f"• 전략: {SETUP_NAME.get(sig['setup'], sig['setup'])}\n"
        f"• 기준가: <b>{fmt_price(v, sig['entry_price'])}</b>\n"
        f"• 진입 허용: <b>{fmt_price(v, sig['min_entry_price'])} ~ {fmt_price(v, sig['max_entry_price'])}</b>"
        f" (초과 시 추격 금지)\n"
        f"• 유효: <b>{sig['valid_until']} KST까지</b>\n"
        f"• 1차 반익절: <b>{fmt_price(v, sig['tp1_price'])}</b> (+{TP1_PCT*100:.1f}%)\n"
        f"• 최종 익절: <b>{fmt_price(v, sig['tp_price'])}</b> (+{TP_PCT*100:.1f}%)\n"
        f"• 손절: <b>{fmt_price(v, sig['sl_price'])}</b> (-{SL_PCT*100:.1f}%)\n"
        f"• 최대 보유: {HOLD_TEXT.get(v, '')}\n"
        f"• 익절 도달 확률: <b>{sig['cal_prob']*100:.1f}%</b> · 건당 순기대값 {sig['ev']*100:+.2f}%\n\n"
        f"✅ 유리: {html.escape(pros)}\n⚠️ 체크: {html.escape(cons)}{learn}\n"
        f"📊 RSI {f['rsi']:.0f} · MFI {f['mfi']:.0f} · 거래량 {f['vol_ratio']:.1f}배 · RS {f['rs_z']:+.2f}"
        f" · 목표거리 {f['reach']:.1f}σ{trend}"
    )


# ============================================================
# 9. 스캔
# ============================================================
def scan_venue(venue: str, now_kst: datetime, all_candidates: list):
    adapter = ADAPTERS[venue]
    phase = adapter.market_phase(now_kst)
    st = STATE["venues"].setdefault(venue, {})
    st.update({"phase": phase, "time": now_kst.strftime("%m-%d %H:%M")})
    if phase == "closed":
        return
    t0 = time.time()
    symbols = adapter.get_symbols()
    venue_candles, ok, err, resp = {}, 0, 0, 0
    for sym in symbols:
        try:
            rows = adapter.fetch_ohlcv(sym)
            if rows or getattr(adapter, "last_resp", False):
                resp += 1                                # 시세 응답 성공 (새 완성 봉 여부와 무관)
            if rows:
                store_candles(venue, sym, rows)
                ok += 1
            cached = load_candles(venue, sym, limit=220)
            if len(cached) >= 30:
                venue_candles[sym] = cached
            time.sleep(0.12 if venue == "upbit" else KIS_SLEEP)
        except Exception as e:
            err += 1
            note_error(f"{venue} {sym}", e)
    bench_sym = BENCH[venue]
    real = [s for s in symbols if s != bench_sym or venue == "upbit"]
    st.update({"symbols": len(real), "candles_ok": resp, "new_bars": ok, "fetch_err": err, "analyzable": len(venue_candles)})
    if venue != "upbit" and len(venue_candles) < len(real) * 0.5:
        st["warmup"] = f"30봉 이상 {len(venue_candles)}/{len(real)}종목 (주식은 약 5거래일 필요)"
    else:
        st.pop("warmup", None)

    # 수집 연속 실패 감시 → 알림 / 복구 알림
    failed = resp == 0 and len(symbols) > 0           # 응답이 하나도 없을 때만 실패
    if failed:
        STATE["fail_streak"][venue] += 1
        if STATE["fail_streak"][venue] >= FAIL_ALERT_N and venue not in STATE["fail_alerted"]:
            STATE["fail_alerted"].add(venue)
            last_err = STATE["errors"][0] if STATE["errors"] else "-"
            send_telegram(f"⚠️ <b>[{VENUE_META[venue][1]}] 시세 수집 {STATE['fail_streak'][venue]}회 연속 실패</b>\n"
                          f"최근 오류: {html.escape(last_err)}\n/상태 로 확인하세요.")
    else:
        if venue in STATE["fail_alerted"]:
            send_telegram(f"✅ <b>[{VENUE_META[venue][1]}] 시세 수집 복구</b>")
            STATE["fail_alerted"].discard(venue)
        STATE["fail_streak"][venue] = 0

    if not venue_candles:
        st.update({"candidates": 0, "secs": round(time.time() - t0)})
        return
    rs_map = compute_cross_sectional_rs(venue_candles, bench_sym)
    bench_z = market_regime_z(venue_candles.get(bench_sym) or load_candles(venue, bench_sym, 220))
    st["bench_z"] = bench_z
    n_c = 0
    for sym, rows in venue_candles.items():
        if sym == bench_sym and venue != "upbit":
            continue
        rs_z, vol_z = rs_map.get(sym, (0.0, 0.0))
        feat = extract_features(rows, rs_z, vol_z, bench_z, venue)
        if not feat:
            continue
        for c in scan_symbol_candidates(venue, sym, feat):
            cal_p, used = calibrate_prob(venue, c["setup"], c["side"], c["raw_prob"], feat)
            c.update({"cal_prob": cal_p, "feat_used": used, "ev": calc_expected_value(venue, c["setup"], cal_p),
                      "candle_close": feat["close"], "entry_ts": feat["ts"], "sig_id": f"{venue}|{sym}|{c['setup']}|{feat['ts']}",
                      "alert_ok": phase == "open"})
            all_candidates.append(c)
            n_c += 1
    st.update({"candidates": n_c, "secs": round(time.time() - t0)})


def scan_once():
    now_kst = datetime.now(KST)
    load_tuner()
    all_candidates = []
    for venue in VENUES:
        try:
            scan_venue(venue, now_kst, all_candidates)
        except Exception as e:
            note_error(f"{venue} 스캔", e)
            logger.exception("venue scan error")

    # G) 그림자 기록: 같은 종목·전략이 추적 중이면 중복 기록 안 함
    for c in all_candidates:
        if has_open_shadow(c["venue"], c["symbol"], c["setup"]):
            continue
        with db() as conn:
            conn.execute("""INSERT OR IGNORE INTO shadow_signals
                            (sig_id, venue, symbol, side, setup, entry_ts, entry_price, raw_prob, feat_json, status)
                            VALUES(?,?,?,?,?,?,?,?,?,'OPEN')""",
                         (c["sig_id"], c["venue"], c["symbol"], c["side"], c["setup"], c["entry_ts"], c["candle_close"],
                          c["raw_prob"], json.dumps(c["feat"])))

    valid = []
    for c in all_candidates:
        if not c["alert_ok"]:
            continue
        if f"{c['venue']}|{c['setup']}|{c['side']}" in TUNER["block"]:
            continue
        if c["cal_prob"] < MIN_RAW_PROB or c["ev"] < MIN_NET_EV:
            continue
        if has_open_signal(c["venue"], c["symbol"]) or is_in_sl_cooldown(c["venue"], c["symbol"]):
            continue
        c["tier"] = "A" if (c["ev"] >= 0.020 and c["holistic"]["n_support"] >= 3) else "B"
        valid.append(c)
    valid.sort(key=lambda x: (-x["ev"], -x["cal_prob"]))
    per_v_q = defaultdict(int)
    for c in valid:
        per_v_q[c["venue"]] += 1

    sent = defaultdict(int)
    drift_n = defaultdict(int)
    for c in valid[:MAX_SIGNALS_PER_SCAN]:
        with db() as conn:
            if conn.execute("SELECT 1 FROM signals WHERE sig_id=?", (c["sig_id"],)).fetchone():
                continue
        live_p = ADAPTERS[c["venue"]].fetch_live_price(c["symbol"]) or c["candle_close"]
        drift = (live_p - c["candle_close"]) / c["candle_close"]
        if drift > MAX_CHASE_PCT or drift < -MAX_DROP_PCT:
            drift_n[c["venue"]] += 1
            continue
        c.update({
            "entry_price": live_p, "max_entry_price": live_p * (1 + MAX_CHASE_PCT), "min_entry_price": live_p * (1 - MAX_DROP_PCT),
            "tp1_price": live_p * (1 + TP1_PCT), "tp_price": live_p * (1 + TP_PCT), "sl_price": live_p * (1 - SL_PCT),
            "valid_until": (datetime.now(KST) + timedelta(minutes=SIGNAL_VALID_MINS)).strftime("%H:%M"),
        })
        with db() as conn:
            conn.execute("""INSERT OR IGNORE INTO signals
                            (sig_id, venue, symbol, side, setup, entry_ts, entry_price, max_entry_price, min_entry_price,
                             valid_until, tp1_price, tp_price, sl_price, raw_prob, cal_prob, ev, tier, detail, feat_json, status)
                            VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,'OPEN')""",
                         (c["sig_id"], c["venue"], c["symbol"], c["side"], c["setup"], c["entry_ts"], c["entry_price"],
                          c["max_entry_price"], c["min_entry_price"], c["valid_until"], c["tp1_price"], c["tp_price"],
                          c["sl_price"], c["raw_prob"], c["cal_prob"], c["ev"], c["tier"],
                          " | ".join(c["holistic"]["pros"][:3]), json.dumps(c["feat"])))
        send_telegram(build_signal_message(c))
        sent[c["venue"]] += 1

    for v in VENUES:
        STATE["venues"].setdefault(v, {}).update({"qualified": per_v_q[v], "sent": sent[v], "drift": drift_n[v]})
    STATE["scan_count"] += 1
    STATE["last_scan_kst"] = now_kst


def daily_report_check():
    now = datetime.now(KST)
    if now.hour * 100 + now.minute < DAILY_REPORT_HHMM:
        return
    today = now.strftime("%Y-%m-%d")
    if state_get("daily_report_date") == today:
        return
    state_set("daily_report_date", today)
    send_telegram("☀️ <b>일일 상태 보고</b>\n\n" + build_status_reply())
    s = build_daily_summary()
    if s:
        send_telegram(s)


# ============================================================
# 10. 웹 상태 확인
# ============================================================
@app.route("/")
def index():
    return f"{VERSION} running · /health /status /performance /autotune /learn"


@app.route("/health")
def health():
    alive = STATE["last_scan_kst"] is not None and (datetime.now(KST) - STATE["last_scan_kst"]).total_seconds() < SCAN_INTERVAL * 3
    return jsonify({"status": "running" if alive or STATE["scan_count"] == 0 else "stalled", "version": VERSION,
                    "last_scan_kst": STATE["last_scan_kst"].isoformat() if STATE["last_scan_kst"] else None}), (200 if alive or STATE["scan_count"] == 0 else 503)


@app.route("/status")
def status_route():
    with db() as c:
        open_n = c.execute("SELECT COUNT(*) FROM signals WHERE status='OPEN'").fetchone()[0]
        sh_n = c.execute("SELECT COUNT(*) FROM shadow_signals").fetchone()[0]
    return jsonify({
        "version": VERSION, "started_at": STATE["started_at"].isoformat(), "scan_count": STATE["scan_count"],
        "last_scan_kst": STATE["last_scan_kst"].isoformat() if STATE["last_scan_kst"] else None,
        "venues": STATE["venues"], "fail_streak": dict(STATE["fail_streak"]),
        "telegram": dict(TG_STATS, queue=TG_Q.qsize()), "kis_token_ok": STATE["kis_token_ok"], "kis_token_err": STATE["kis_token_err"],
        "open_signals": open_n, "learning_samples": sh_n, "blocked": TUNER["block"],
        "feature_models": {st: {k: round(v[2], 3) for k, v in m["coef"].items()} for st, m in FEAT_MODEL["models"].items()},
        "recent_errors": list(STATE["errors"]),
        "config": {"top_n": {"upbit": CRYPTO_TOP_N, "kr_stock": KR_TOP_N, "us_stock": US_TOP_N}, "hold_bars": HOLD_BARS,
                   "tp": TP_PCT, "sl": SL_PCT, "min_ev": MIN_NET_EV},
    })


@app.route("/performance")
def performance_route():
    with db() as c:
        rows = c.execute("""SELECT venue, setup, COUNT(*), SUM(result='W'), SUM(result='L'), SUM(result='T'), AVG(net_ret), AVG(brier)
                            FROM signals WHERE result IN ('W','L','T') GROUP BY venue, setup""").fetchall()
    return jsonify({"version": VERSION, "alert_performance": [
        {"venue": v, "setup": st, "samples": n, "tp": w, "sl": l, "timeout": t,
         "tp_rate": round((w or 0) / n * 100, 2), "avg_net_ret_pct": round((r or 0) * 100, 3),
         "brier": round(b, 4) if b is not None else None} for v, st, n, w, l, t, r, b in rows]})


@app.route("/autotune")
def autotune_route():
    load_tuner(force=True)
    with db() as c:
        logs = c.execute("SELECT ts, kind, key, detail FROM tuner_log ORDER BY ts DESC LIMIT 30").fetchall()
    return jsonify({"version": VERSION, "blocked_cells": TUNER["block"],
                    "recent_logs": [dict(zip(("ts", "kind", "key", "detail"), r)) for r in logs]})


@app.route("/learn")
def learn_route():
    learn_features(force=True)
    return jsonify({"report": FEAT_MODEL["report"],
                    "models": {st: {FEAT_NAME.get(k, k): round(v[2], 3) for k, v in m["coef"].items()} for st, m in FEAT_MODEL["models"].items()}})


# ============================================================
# 11. 실행 루프
# ============================================================
def background_loop():
    tok = "미사용"
    if any(v in VENUES for v in ("kr_stock", "us_stock")):
        tok = "정상" if ADAPTERS["kr_stock"]._get_token() else f"⚠️ 실패 ({STATE['kis_token_err']})"
    send_telegram(
        f"🟢 <b>퀀트 스윙 봇 가동 ({VERSION})</b>\n"
        f"• 감시: 업비트 상위{CRYPTO_TOP_N} · 국내 상위{KR_TOP_N} · 미국 상위{US_TOP_N} (거래대금, ETF 제외)\n"
        f"• 전략: 과매도 반등 · 거래량 돌파 · 변동성 수축 돌파\n"
        f"• 목표 +{TP_PCT*100:.0f}% / 손절 -{SL_PCT*100:.1f}% / 최대 3일(주식 거래일)\n"
        f"• 한국투자 API: {tok}\n• 명령어: /상태 /시장 /추적 /성적 /보류 /학습 /테스트")
    while True:
        try:
            scan_once()
        except Exception as e:
            note_error("스캔", e)
            logger.exception("Scan cycle error")
        try:
            grade_all_open()
        except Exception as e:
            note_error("채점", e)
            logger.exception("Grading cycle error")
        STATE["next_scan_ts"] = time.time() + SCAN_INTERVAL
        time.sleep(SCAN_INTERVAL)
        STATE["next_scan_ts"] = None


def daily_report_loop():
    """V1.5.2: 1분마다 확인 → 08:30 정각에 보고"""
    time.sleep(30)
    while True:
        try:
            daily_report_check()
        except Exception as e:
            note_error("일일 보고", e)
        time.sleep(60)


def start_background():
    global _started
    with _db_lock:
        if _started:
            return
        _started = True
    threading.Thread(target=telegram_sender_loop, daemon=True, name="tg-sender").start()
    threading.Thread(target=telegram_command_loop, daemon=True, name="tg-poll").start()
    threading.Thread(target=background_loop, daemon=True, name="scanner").start()
    threading.Thread(target=daily_report_loop, daemon=True, name="daily-report").start()


init_db()
load_chat_id()
load_feat_model()
start_background()

if __name__ == "__main__":
    app.run(host="0.0.0.0", port=PORT)
