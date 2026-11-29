import os, math, time, html, json, sqlite3, logging, threading, requests
import numpy as np
from contextlib import contextmanager
from datetime import datetime, timezone, timedelta
from zoneinfo import ZoneInfo
from collections import defaultdict
from flask import Flask, jsonify

try:
    import ccxt
except ImportError:
    ccxt = None

# ============================================================
# QUANT SIGNAL BOT V1.4 (업비트 25 + 국내 상위 50 + 미국 상위 50)
# ============================================================
VERSION = "SIGNAL-V1.4-TOP50"
app = Flask(__name__)
UTC = timezone.utc
KST = ZoneInfo("Asia/Seoul")

# --- 기본 인프라 설정 ---
TELEGRAM_TOKEN = os.getenv("TELEGRAM_TOKEN", "")
CHAT_ID = os.getenv("CHAT_ID", "")
PORT = int(os.getenv("PORT", "10000"))
DB_PATH = os.getenv("DB_PATH", "quant_signal_v1_4.db")
SCAN_INTERVAL = int(os.getenv("SCAN_INTERVAL_SECONDS", "900"))   # 15분마다 스캔
TIMEFRAME = os.getenv("TIMEFRAME", "1h")                         # 1시간봉 기준

# --- 스윙용 진입 가격·시간 제한 및 쿨다운 설정 ---
MAX_CHASE_PCT = float(os.getenv("MAX_CHASE_PCT", "0.020"))       # 기준가 대비 +2.0% 초과 급등 시 추격매수 금지
MAX_DROP_PCT = float(os.getenv("MAX_DROP_PCT", "0.020"))         # 기준가 대비 -2.0% 초과 추가급락 시 진입 금지
SIGNAL_VALID_MINS = int(os.getenv("SIGNAL_VALID_MINS", "60"))    # 알림 발송 후 60분 이내만 진입 유효
SL_COOLDOWN_HOURS = int(os.getenv("SL_COOLDOWN_HOURS", "12"))    # 손절 발생한 종목은 12시간 동안 재진입 금지

# --- 시장별 상위 거래대금 종목 수 설정 ---
SUPPORTED_VENUES = ("upbit", "kr_stock", "us_stock")
VENUES = [v.strip() for v in os.getenv("VENUES", "upbit,kr_stock,us_stock").split(",") if v.strip() in SUPPORTED_VENUES]
CRYPTO_TOP_N = int(os.getenv("CRYPTO_TOP_N", "25"))              # 업비트 거래대금 상위 25개
KR_TOP_N = int(os.getenv("KR_TOP_N", "50"))                      # 국내주식 거래대금 상위 50개
US_TOP_N = int(os.getenv("US_TOP_N", "50"))                      # 미국주식 거래대금 상위 50개

KR_BENCHMARK = os.getenv("KR_BENCHMARK", "069500")               # KODEX 200
US_BENCHMARK = os.getenv("US_BENCHMARK", "SPY")

# --- 한국투자증권 시세 조회용 키 ---
KIS_APP_KEY = os.getenv("KIS_APP_KEY", "")
KIS_APP_SECRET = os.getenv("KIS_APP_SECRET", "")
KIS_MOCK = os.getenv("KIS_MOCK", "1") == "1"

# --- 익절 / 손절 / 보유시간 가이드라인 (10% 스윙 기준) ---
TP1_PCT = float(os.getenv("TP1_PCT", "0.050"))                   # 1차 분할익절 참고선 +5.0%
TP_PCT = float(os.getenv("TP_PCT", "0.100"))                     # 최종 목표 익절 +10.0%
SL_PCT = float(os.getenv("SL_PCT", "0.045"))                     # 손절 기준 -4.5%
MAX_HOLD_BARS = int(os.getenv("MAX_HOLD_BARS", "72"))            # 최대 보유 시간 (72시간 = 3일)
FEE_SLIPPAGE = {
    "upbit": float(os.getenv("FEE_UPBIT", "0.0015")),
    "kr_stock": float(os.getenv("FEE_KR", "0.0020")),
    "us_stock": float(os.getenv("FEE_US", "0.0015")),
}

# --- 통계 검증·보정·자동 차단 파라미터 ---
MIN_RAW_PROB = float(os.getenv("MIN_RAW_PROB", "0.38"))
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
TUNE_MARGIN = float(os.getenv("TUNE_MARGIN", "0.02"))
PERF_DAYS = int(os.getenv("PERF_DAYS", "90"))

# --- 모의투자(KIS_MOCK=1) 또는 랭킹 API 제한 시 사용하는 국내·미국 거래대금 핵심 50종목 ---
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
    ("272210", "한화시스템"), ("005935", "삼성전자우"), ("122630", "KODEX 레버리지"),
    ("233740", "KODEX 코스닥150레버리지"), ("252670", "KODEX 200선물인버스2X"),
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
    ("DIS", "NYS"), ("TSM", "NYS"), ("NVO", "NYS"), ("BABA", "NYS"), ("SPY", "AMS"),
    ("QQQ", "NAS"), ("TQQQ", "NAS"), ("SOXL", "AMS"), ("IWM", "AMS"), ("IBIT", "NAS"),
]

SYMBOL_NAMES = {("kr_stock", code): name for code, name in KR_FALLBACK_TOP50}
SYMBOL_NAMES[("kr_stock", "069500")] = "KODEX 200"
US_EXCD_CACHE = {sym: excd for sym, excd in US_FALLBACK_TOP50}

VENUE_META = {
    "upbit": ("🇰🇷🪙", "업비트"),
    "kr_stock": ("🇰🇷📈", "국내주식"),
    "us_stock": ("🇺🇸📈", "미국주식"),
}
SETUP_NAME = {
    "MEAN_REV": "과매도 반등 스윙",
    "MOM_BREAK": "거래량 돌파 추세 스윙",
}

logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(message)s")
logger = logging.getLogger("quant-signal")
http_session = requests.Session()
http_session.headers.update({"User-Agent": "QuantSignal/1.4"})

_db_lock = threading.RLock()
_started = False
LAST_SCAN = {}
CAL_CACHE = {"ts": 0.0, "data": {}}
TUNER = {"loaded": False, "block": {}}
LAST_SUMMARY_TS = 0.0


def fmt_symbol(venue: str, symbol: str) -> str:
    name = SYMBOL_NAMES.get((venue, symbol))
    if name and name != symbol:
        return f"{name}({symbol})"
    return symbol


def fmt_price(venue: str, price: float) -> str:
    if venue == "us_stock":
        return f"${price:,.2f}"
    if price >= 1000:
        return f"{price:,.0f}원"
    if price >= 100:
        return f"{price:,.1f}원"
    return f"{price:,.4f}원"


# ============================================================
# 1. SQLite 데이터베이스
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


def init_db():
    with db() as c:
        c.execute("""CREATE TABLE IF NOT EXISTS candles(
            venue TEXT, symbol TEXT, ts TEXT,
            open REAL, high REAL, low REAL, close REAL, volume REAL,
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
            status TEXT, exit_ts TEXT, exit_price REAL, net_ret REAL, result TEXT,
            graded_at TEXT)""")
        c.execute("CREATE INDEX IF NOT EXISTS idx_shadow_status ON shadow_signals(status, venue, entry_ts)")

        c.execute("CREATE TABLE IF NOT EXISTS tuner_state(key TEXT PRIMARY KEY, val TEXT, since TEXT)")
        c.execute("CREATE TABLE IF NOT EXISTS tuner_log(ts TEXT, kind TEXT, key TEXT, detail TEXT)")


def store_candles(venue: str, symbol: str, rows: list[tuple]):
    if not rows:
        return
    with db() as c:
        c.executemany(
            "INSERT OR REPLACE INTO candles VALUES(?,?,?,?,?,?,?,?)",
            [(venue, symbol, ts, o, h, l, cl, v) for ts, o, h, l, cl, v in rows],
        )


def load_candles(venue: str, symbol: str, limit: int = 200) -> list[tuple]:
    with db() as c:
        rows = c.execute(
            """SELECT ts, open, high, low, close, volume FROM candles
               WHERE venue=? AND symbol=? ORDER BY ts DESC LIMIT ?""",
            (venue, symbol, limit),
        ).fetchall()
    return list(reversed(rows))


def load_candles_after(venue: str, symbol: str, entry_ts: str) -> list[tuple]:
    with db() as c:
        return c.execute(
            """SELECT ts, open, high, low, close, volume FROM candles
               WHERE venue=? AND symbol=? AND ts>? ORDER BY ts ASC""",
            (venue, symbol, entry_ts),
        ).fetchall()


def has_open_signal(venue: str, symbol: str) -> bool:
    with db() as c:
        r = c.execute(
            "SELECT 1 FROM signals WHERE venue=? AND symbol=? AND status='OPEN' LIMIT 1",
            (venue, symbol),
        ).fetchone()
    return r is not None


def is_in_sl_cooldown(venue: str, symbol: str) -> bool:
    if SL_COOLDOWN_HOURS <= 0:
        return False
    cutoff = (datetime.now(UTC) - timedelta(hours=SL_COOLDOWN_HOURS)).isoformat()
    with db() as c:
        r = c.execute(
            """SELECT 1 FROM signals
               WHERE venue=? AND symbol=? AND result='L' AND graded_at>=? LIMIT 1""",
            (venue, symbol, cutoff),
        ).fetchone()
    return r is not None


# ============================================================
# 2. 시세 수집 어댑터 (Upbit 상위25 / KIS 국내·미국 거래대금 상위50)
# ============================================================
class UpbitAdapter:
    venue = "upbit"

    def __init__(self):
        self.ex = ccxt.upbit({"enableRateLimit": True}) if ccxt else None

    def is_market_open(self, now_kst: datetime) -> bool:
        return True

    def get_symbols(self) -> list[str]:
        fallback = ["BTC/KRW", "ETH/KRW", "XRP/KRW", "SOL/KRW", "DOGE/KRW", "SUI/KRW", "AVAX/KRW", "LINK/KRW", "ADA/KRW", "TRX/KRW"]
        if not self.ex:
            return fallback
        try:
            tickers = self.ex.fetch_tickers()
            krw = [
                (sym, float(t.get("quoteVolume") or 0.0))
                for sym, t in tickers.items()
                if sym.endswith("/KRW") and sym not in ("USDT/KRW", "USDC/KRW")
            ]
            krw.sort(key=lambda x: -x[1])
            return [s for s, _ in krw[:CRYPTO_TOP_N]] or fallback
        except Exception as e:
            logger.warning("Upbit tickers fetch error: %s", e)
            return fallback

    def fetch_ohlcv(self, symbol: str, timeframe: str = TIMEFRAME, limit: int = 160) -> list[tuple]:
        if not self.ex:
            return []
        raw = self.ex.fetch_ohlcv(symbol, timeframe=timeframe, limit=limit)
        completed = raw[:-1] if len(raw) > 1 else raw
        return [
            (datetime.fromtimestamp(r[0] / 1000, tz=UTC).isoformat(), float(r[1]), float(r[2]), float(r[3]), float(r[4]), float(r[5]))
            for r in completed
        ]

    def fetch_live_price(self, symbol: str) -> float | None:
        if not self.ex:
            return None
        try:
            t = self.ex.fetch_ticker(symbol)
            p = float(t.get("last") or 0.0)
            return p if p > 0 else None
        except Exception:
            return None


class KISAdapter:
    """한국투자증권 OpenAPI 시세 & 거래대금 상위 50종목 조회 어댑터"""

    def __init__(self, venue: str):
        self.venue = venue
        self.base_url = "https://openapivts.koreainvestment.com:29443" if KIS_MOCK else "https://openapi.koreainvestment.com:9443"

    def is_market_open(self, now_kst: datetime) -> bool:
        wd = now_kst.weekday()
        hm = now_kst.hour * 100 + now_kst.minute
        if self.venue == "kr_stock":
            return wd < 5 and (905 <= hm <= 1520)
        if wd < 5 and hm >= 2335:
            return True
        if 1 <= wd <= 5 and hm <= 550:
            return True
        return False

    def _get_token(self) -> str | None:
        if not KIS_APP_KEY or not KIS_APP_SECRET:
            return None
        now = datetime.now(UTC)
        with db() as c:
            row = c.execute("SELECT val, since FROM tuner_state WHERE key='kis_token'").fetchone()
        if row and row[0] and row[1]:
            try:
                if now - datetime.fromisoformat(row[1]) < timedelta(hours=12):
                    return row[0]
            except Exception:
                pass
        try:
            r = http_session.post(
                f"{self.base_url}/oauth2/tokenP",
                json={"grant_type": "client_credentials", "appkey": KIS_APP_KEY, "appsecret": KIS_APP_SECRET},
                timeout=15,
            )
            r.raise_for_status()
            token = r.json().get("access_token")
            if token:
                with db() as c:
                    c.execute("INSERT OR REPLACE INTO tuner_state VALUES('kis_token',?,?)", (token, now.isoformat()))
            return token
        except Exception as e:
            logger.warning("KIS token error: %s", e)
            return None

    def _headers(self, tr_id: str) -> dict | None:
        tok = self._get_token()
        if not tok:
            return None
        return {
            "content-type": "application/json; charset=utf-8",
            "authorization": f"Bearer {tok}",
            "appkey": KIS_APP_KEY,
            "appsecret": KIS_APP_SECRET,
            "tr_id": tr_id,
        }

    def get_symbols(self) -> list[str]:
        if self.venue == "kr_stock":
            return self._get_kr_top_symbols()
        return self._get_us_top_symbols()

    def _get_kr_top_symbols(self) -> list[str]:
        ranked = []
        if not KIS_MOCK:
            hdr = self._headers("FHPST01710000")
            if hdr:
                for mkt_code in ("0001", "1001"):  # 코스피 상위 30 + 코스닥 상위 30
                    try:
                        params = {
                            "FID_COND_MRKT_DIV_CODE": "J",
                            "FID_COND_SCR_DIV_CODE": "20171",
                            "FID_INPUT_ISCD": mkt_code,
                            "FID_DIV_CLS_CODE": "0",
                            "FID_BLNG_CLS_CODE": "3",  # 3 = 거래대금순
                            "FID_TRGT_CLS_CODE": "111111111",
                            "FID_TRGT_EXLS_CLS_CODE": "000000",
                            "FID_INPUT_PRICE_1": "",
                            "FID_INPUT_PRICE_2": "",
                            "FID_VOL_CNT": "",
                            "FID_INPUT_DATE_1": "",
                        }
                        r = http_session.get(
                            f"{self.base_url}/uapi/domestic-stock/v1/quotations/volume-rank",
                            headers=hdr, params=params, timeout=12
                        )
                        if r.ok:
                            for it in (r.json().get("output") or []):
                                code = (it.get("mksc_shrn_iscd") or "").strip()
                                name = (it.get("hts_kor_isnm") or "").strip()
                                val = float(it.get("acml_tr_pbmn") or 0.0)
                                if len(code) == 6 and code.isdigit():
                                    if name:
                                        SYMBOL_NAMES[("kr_stock", code)] = name
                                    ranked.append((code, val))
                        time.sleep(0.15)
                    except Exception as e:
                        logger.warning("KR volume-rank fetch error: %s", e)

        if ranked:
            dedup = {}
            for code, val in ranked:
                dedup[code] = max(dedup.get(code, 0.0), val)
            top = [c for c, _ in sorted(dedup.items(), key=lambda x: -x[1])[:KR_TOP_N]]
        else:
            top = [code for code, _ in KR_FALLBACK_TOP50[:KR_TOP_N]]

        return list(dict.fromkeys(top + [KR_BENCHMARK]))

    def _get_us_top_symbols(self) -> list[str]:
        ranked = []
        if not KIS_MOCK:
            hdr = self._headers("HHDFS76321001")
            if hdr:
                for excd in ("NAS", "NYS"):
                    try:
                        params = {"AUTH": "", "EXCD": excd, "NDAY": "0", "VOL_RANG": "0", "PRC1": "", "PRC2": ""}
                        r = http_session.get(
                            f"{self.base_url}/uapi/overseas-stock/v1/ranking/trade-pbmn",
                            headers=hdr, params=params, timeout=12
                        )
                        if r.ok:
                            for it in (r.json().get("output2") or []):
                                sym = (it.get("symb") or "").strip().upper()
                                tamt = float(it.get("tamt") or 0.0)
                                if sym and sym.isalpha() and len(sym) <= 5:
                                    US_EXCD_CACHE[sym] = excd
                                    ranked.append((sym, tamt))
                        time.sleep(0.15)
                    except Exception as e:
                        logger.warning("US trade-pbmn fetch error: %s", e)

        if ranked:
            dedup = {}
            for sym, val in ranked:
                dedup[sym] = max(dedup.get(sym, 0.0), val)
            top = [s for s, _ in sorted(dedup.items(), key=lambda x: -x[1])[:US_TOP_N]]
        else:
            top = [sym for sym, _ in US_FALLBACK_TOP50[:US_TOP_N]]

        return list(dict.fromkeys(top + [US_BENCHMARK]))

    def fetch_live_price(self, symbol: str) -> float | None:
        try:
            if self.venue == "kr_stock":
                hdr = self._headers("FHKST01010100")
                if not hdr:
                    return None
                r = http_session.get(
                    f"{self.base_url}/uapi/domestic-stock/v1/quotations/inquire-price",
                    headers=hdr,
                    params={"FID_COND_MRKT_DIV_CODE": "J", "FID_INPUT_ISCD": symbol},
                    timeout=10,
                )
                p = float(r.json().get("output", {}).get("stck_prpr") or 0.0)
                return p if p > 0 else None
            else:
                hdr = self._headers("HHDFS00000300")
                if not hdr:
                    return None
                cached_ex = US_EXCD_CACHE.get(symbol)
                ex_list = [cached_ex] + [e for e in ("NAS", "NYS", "AMS") if e != cached_ex] if cached_ex else ["NAS", "NYS", "AMS"]
                for excd in ex_list:
                    r = http_session.get(
                        f"{self.base_url}/uapi/overseas-price/v1/quotations/price",
                        headers=hdr,
                        params={"AUTH": "", "EXCD": excd, "SYMB": symbol},
                        timeout=10,
                    )
                    p = float(r.json().get("output", {}).get("last") or 0.0)
                    if p > 0:
                        US_EXCD_CACHE[symbol] = excd
                        return p
        except Exception:
            pass
        return None

    def fetch_ohlcv(self, symbol: str, timeframe: str = TIMEFRAME, limit: int = 120) -> list[tuple]:
        if self.venue == "kr_stock":
            return self._fetch_kr_ohlcv(symbol)
        return self._fetch_us_ohlcv(symbol)

    def _fetch_kr_ohlcv(self, symbol: str) -> list[tuple]:
        hdr = self._headers("FHKST03010200")
        if not hdr:
            return []
        now_str = datetime.now(KST).strftime("%H%M%S")
        params = {
            "FID_ETC_CLS_CODE": "",
            "FID_COND_MRKT_DIV_CODE": "J",
            "FID_INPUT_ISCD": symbol,
            "FID_INPUT_HOUR_1": now_str,
            "FID_PW_DATA_INCU_YN": "Y",
        }
        r = http_session.get(f"{self.base_url}/uapi/domestic-stock/v1/quotations/inquire-time-itemchartprice", headers=hdr, params=params, timeout=15)
        r.raise_for_status()
        items = r.json().get("output2") or []
        buckets = defaultdict(list)
        for it in reversed(items):
            d, t = it.get("stck_bsop_date", ""), it.get("stck_cntg_hour", "")
            if len(d) != 8 or len(t) < 4:
                continue
            dt = datetime.strptime(f"{d}{t[:2]}0000", "%Y%m%d%H%M%S").replace(tzinfo=KST).astimezone(UTC)
            buckets[dt.isoformat()].append((
                float(it["stck_oprc"]), float(it["stck_hgpr"]), float(it["stck_lwpr"]),
                float(it["stck_prpr"]), float(it.get("cntg_vol", 0))
            ))
        out = []
        for ts_iso in sorted(buckets.keys()):
            arr = buckets[ts_iso]
            out.append((ts_iso, arr[0][0], max(x[1] for x in arr), min(x[2] for x in arr), arr[-1][3], sum(x[4] for x in arr)))
        return out[:-1] if len(out) > 1 else out

    def _fetch_us_ohlcv(self, symbol: str) -> list[tuple]:
        hdr = self._headers("HHDFS76950200")
        if not hdr:
            return []
        cached_ex = US_EXCD_CACHE.get(symbol)
        ex_list = [cached_ex] + [e for e in ("NAS", "NYS", "AMS") if e != cached_ex] if cached_ex else ["NAS", "NYS", "AMS"]
        for excd in ex_list:
            params = {"AUTH": "", "EXCD": excd, "SYMB": symbol, "NMIN": "60", "PINC": "1", "NEXT": "", "NREC": "120", "FILL": "", "KEYB": ""}
            r = http_session.get(f"{self.base_url}/uapi/overseas-price/v1/quotations/inquire-time-itemchartprice", headers=hdr, params=params, timeout=15)
            if r.status_code != 200:
                continue
            items = r.json().get("output2") or []
            if not items:
                continue
            US_EXCD_CACHE[symbol] = excd
            out = []
            for it in reversed(items):
                d, t = it.get("kymd", ""), it.get("khms", "")
                if len(d) != 8 or len(t) < 4:
                    continue
                dt = datetime.strptime(f"{d}{t[:4]}00", "%Y%m%d%H%M%S").replace(tzinfo=KST).astimezone(UTC)
                out.append((dt.isoformat(), float(it["open"]), float(it["high"]), float(it["low"]), float(it["last"]), float(it.get("evol", 0))))
            return out[:-1] if len(out) > 1 else out
        return []


ADAPTERS = {
    "upbit": UpbitAdapter(),
    "kr_stock": KISAdapter("kr_stock"),
    "us_stock": KISAdapter("us_stock"),
}


# ============================================================
# 3. 시점별 상대강도 & 차트 지표 계산
# ============================================================
def compute_cross_sectional_rs(venue_candles: dict[str, list[tuple]]) -> dict[str, tuple[float, float]]:
    rets, vols, counts = {}, {}, {}
    for sym, rows in venue_candles.items():
        if len(rows) < 25:
            continue
        c_now, c_prev = rows[-1][4], rows[-25][4]
        if c_prev <= 0:
            continue
        r24 = (c_now - c_prev) / c_prev
        v_recent = sum(x[5] for x in rows[-5:]) / 5.0
        v_base = sum(x[5] for x in rows[-25:-5]) / 20.0
        v_surge = math.log((v_recent + 1e-9) / (v_base + 1e-9))
        rets[sym], vols[sym], counts[sym] = r24, v_surge, len(rows)

    if len(rets) < 4:
        return {s: (0.0, 0.0) for s in venue_candles}

    r_vals, v_vals = list(rets.values()), list(vols.values())
    mr, mv = sum(r_vals) / len(r_vals), sum(v_vals) / len(v_vals)
    sr = math.sqrt(sum((x - mr) ** 2 for x in r_vals) / len(r_vals)) or 1.0
    sv = math.sqrt(sum((x - mv) ** 2 for x in v_vals) / len(v_vals)) or 1.0

    out = {}
    for sym in venue_candles:
        if sym not in rets:
            out[sym] = (0.0, 0.0)
            continue
        shrink = counts[sym] / (counts[sym] + RS_SHRINK)
        out[sym] = (round(((rets[sym] - mr) / sr) * shrink, 3), round(((vols[sym] - mv) / sv) * shrink, 3))
    return out


def extract_features(rows: list[tuple], rs_z: float, vol_z: float, bench_z: float) -> dict | None:
    if len(rows) < 30:
        return None
    closes = np.array([x[4] for x in rows], dtype=float)
    highs = np.array([x[2] for x in rows], dtype=float)
    vols = np.array([x[5] for x in rows], dtype=float)

    down_streak = 0
    for i in range(len(closes) - 1, 0, -1):
        if closes[i] < closes[i - 1]:
            down_streak += 1
        else:
            break

    win20 = closes[-20:]
    ma20 = float(np.mean(win20))
    sd20 = float(np.std(win20)) or 1e-9
    ema20_z = (float(closes[-1]) - ma20) / sd20

    deltas = np.diff(closes[-15:])
    gains = np.where(deltas > 0, deltas, 0.0)
    losses = np.where(deltas < 0, -deltas, 0.0)
    avg_g = float(np.mean(gains))
    avg_l = float(np.mean(losses)) or 1e-9
    rsi = 100.0 - (100.0 / (1.0 + (avg_g / avg_l)))

    avg_vol20 = float(np.mean(vols[-21:-1])) or 1e-9
    vol_ratio = float(vols[-1]) / avg_vol20
    prev_high20 = float(np.max(highs[-21:-1]))
    is_breakout = float(closes[-1]) > prev_high20

    return {
        "close": float(closes[-1]),
        "ts": rows[-1][0],
        "down_streak": down_streak,
        "ema20_z": round(ema20_z, 3),
        "rsi": round(rsi, 2),
        "vol_ratio": round(vol_ratio, 3),
        "is_breakout": int(is_breakout),
        "rs_z": rs_z,
        "vol_z": vol_z,
        "bench_z": round(bench_z, 3),
    }


# ============================================================
# 4. 4중 교차 검증 게이트
# ============================================================
def holistic_evaluate_long(setup: str, f: dict) -> dict:
    support, conflict = set(), set()
    pros, cons = [], []

    if setup == "MEAN_REV":
        if f["down_streak"] >= 4 or f["rsi"] <= 30:
            support.add("price_action")
            pros.append(f"단기 과매도 구간 ({f['down_streak']}연속 하락, RSI {f['rsi']:.0f}) → 큰 폭 기술적 반등 기대")
    elif setup == "MOM_BREAK" and f["is_breakout"]:
        support.add("price_action")
        pros.append("최근 20시간 박스권 상단 돌파 → 상승 추세 시작")

    if f["rs_z"] >= 0.4:
        support.add("relative_strength")
        pros.append(f"시장 대비 상대강도 양호 (RS {f['rs_z']:+.2f})")
    elif f["rs_z"] <= -RS_VETO_Z:
        conflict.add("relative_strength")
        cons.append(f"시장 대비 지나친 약세 종목 (RS {f['rs_z']:+.2f}) → 낙폭과대 함정 주의")

    if f["vol_ratio"] >= 1.5:
        support.add("volume_flow")
        pros.append(f"거래량 급증 수반 (평균 대비 {f['vol_ratio']:.1f}배)")
    elif f["vol_ratio"] < 0.65:
        conflict.add("volume_flow")
        cons.append(f"거래량 부족 ({f['vol_ratio']:.1f}배) → 반등 탄력 약함")

    if f["bench_z"] >= 0.5:
        support.add("market_regime")
        pros.append(f"시장 전체 상승 흐름 (지수 z={f['bench_z']:+.2f})")
    elif f["bench_z"] <= -1.2:
        conflict.add("market_regime")
        cons.append(f"시장 전체 급락세 (지수 z={f['bench_z']:+.2f}) → 하락장 역풍 주의")

    veto = (len(conflict) >= 2 and len(support) <= 1) or (abs(f["rs_z"]) >= RS_VETO_Z * 1.3 and "relative_strength" in conflict)
    return {"veto": veto, "pros": pros, "cons": cons}


def scan_symbol_candidates(venue: str, symbol: str, f: dict) -> list[dict]:
    cands = []
    if f["down_streak"] >= 4 or (f["rsi"] <= 29.0 and f["ema20_z"] <= -1.7):
        score = 0.12 + 0.04 * min(f["down_streak"], 6) + 0.08 * max(0.0, (32.0 - f["rsi"]) / 15.0) + 0.05 * min(f["vol_ratio"], 2.5)
        raw_p = min(0.58, max(0.36, 0.37 + score * 0.35))
        cands.append({"venue": venue, "symbol": symbol, "setup": "MEAN_REV", "side": "LONG", "raw_prob": raw_p, "feat": f})

    if f["is_breakout"] and f["vol_ratio"] >= 1.7 and f["rs_z"] >= 0.4 and f["rsi"] < 72.0:
        score = 0.10 + 0.07 * min(f["vol_ratio"] - 1.0, 2.5) + 0.06 * min(f["rs_z"], 2.0)
        raw_p = min(0.57, max(0.36, 0.37 + score * 0.32))
        cands.append({"venue": venue, "symbol": symbol, "setup": "MOM_BREAK", "side": "LONG", "raw_prob": raw_p, "feat": f})

    evaluated = []
    for c in cands:
        hol = holistic_evaluate_long(c["setup"], f)
        if not hol["veto"]:
            c["holistic"] = hol
            evaluated.append(c)
    return evaluated


# ============================================================
# 5. Platt 승률 보정 & 성적 미달 전략 자동 차단
# ============================================================
def _logit(p: float) -> float:
    p = min(0.999, max(0.001, float(p)))
    return math.log(p / (1.0 - p))


def _platt_fit(xs: list[float], ys: list[int], lam: float = CAL_L2, iters: int = 30) -> tuple[float, float]:
    x = np.asarray(xs, dtype=float)
    y = np.asarray(ys, dtype=float)
    a, b = 0.0, 1.0
    for _ in range(iters):
        p = 1.0 / (1.0 + np.exp(-np.clip(a + b * x, -30, 30)))
        w = p * (1.0 - p)
        ga = float(np.sum(p - y)) + lam * a
        gb = float(np.sum((p - y) * x)) + lam * (b - 1.0)
        haa = float(np.sum(w)) + lam
        hab = float(np.sum(w * x))
        hbb = float(np.sum(w * x * x)) + lam
        det = haa * hbb - hab * hab
        if abs(det) < 1e-12:
            break
        da = (hbb * ga - hab * gb) / det
        db_ = (haa * gb - hab * ga) / det
        a -= da
        b -= db_
        if abs(da) < 1e-6 and abs(db_) < 1e-6:
            break
    return a, min(CAL_B_MAX, max(CAL_B_MIN, b))


def cal_models(force: bool = False) -> dict:
    if not force and time.time() - CAL_CACHE["ts"] < 600:
        return CAL_CACHE["data"]
    cutoff = (datetime.now(UTC) - timedelta(days=PERF_DAYS)).isoformat()
    with db() as c:
        rows = c.execute(
            """SELECT venue, setup, side, raw_prob, result FROM shadow_signals
               WHERE result IN ('W','L') AND graded_at>=?""",
            (cutoff,),
        ).fetchall()
    groups = defaultdict(list)
    for v, st, sd, p, r in rows:
        y = 1 if r == "W" else 0
        groups[(v, st, sd)].append((float(p), y))
        groups[(v, None, None)].append((float(p), y))
    out = {}
    for key, vals in groups.items():
        if len(vals) < CAL_MIN_N:
            continue
        a, b = _platt_fit([_logit(p) for p, _ in vals], [y for _, y in vals])
        out[key] = {"a": a, "b": b, "n": len(vals), "hit": round(sum(y for _, y in vals) / len(vals), 4)}
    CAL_CACHE.update({"ts": time.time(), "data": out})
    return out


def calibrate_prob(venue: str, setup: str, side: str, raw_p: float) -> float:
    if not CAL_ENABLE:
        return raw_p
    m = cal_models()
    mod = m.get((venue, setup, side)) or m.get((venue, None, None))
    if not mod:
        return raw_p
    return min(0.99, max(0.01, 1.0 / (1.0 + math.exp(-(mod["a"] + mod["b"] * _logit(raw_p))))))


def calc_expected_value(venue: str, cal_p: float) -> float:
    fee = FEE_SLIPPAGE.get(venue, 0.0015)
    return cal_p * (TP_PCT - fee) - (1.0 - cal_p) * (SL_PCT + fee)


def _wilson_upper(w: int, n: int, z: float = TUNE_Z) -> float:
    if n <= 0:
        return 1.0
    ph = w / n
    d = 1.0 + (z * z) / n
    return (ph + (z * z) / (2.0 * n) + z * math.sqrt((ph * (1.0 - ph)) / n + (z * z) / (4.0 * n * n))) / d


def load_tuner(force: bool = False):
    if TUNER["loaded"] and not force:
        return
    with db() as c:
        rows = c.execute("SELECT key, val FROM tuner_state").fetchall()
    TUNER["block"] = {k[6:]: v for k, v in rows if k.startswith("block|")}
    TUNER["loaded"] = True


def autotune_run():
    if not TUNE_ENABLE:
        return
    load_tuner()
    cutoff = (datetime.now(UTC) - timedelta(days=PERF_DAYS)).isoformat()
    with db() as c:
        rows = c.execute(
            """SELECT venue, setup, side, COUNT(*), SUM(CASE WHEN result='W' THEN 1 ELSE 0 END)
               FROM shadow_signals WHERE result IN ('W','L') AND graded_at>=?
               GROUP BY venue, setup, side""",
            (cutoff,),
        ).fetchall()

    now = datetime.now(UTC).isoformat()
    old = dict(TUNER["block"])
    new = {}
    msgs = []

    for v, st, sd, n, w in rows:
        w = int(w or 0)
        if n < TUNE_CELL_MIN_N:
            continue
        fee = FEE_SLIPPAGE.get(v, 0.0015)
        breakeven_p = (SL_PCT + fee) / (TP_PCT + SL_PCT)
        key = f"{v}|{st}|{sd}"
        ub = _wilson_upper(w, n)
        margin = TUNE_MARGIN * (0.5 if key in old else 1.0)
        if ub < breakeven_p - margin:
            new[key] = f"실측 승률 {w/n*100:.1f}% ({w}/{n}건, 본전 승률 {breakeven_p*100:.1f}% 미달)"

    with db() as c:
        for k, detail in new.items():
            c.execute("INSERT OR REPLACE INTO tuner_state VALUES(?,?,?)", ("block|" + k, detail, now))
            if k not in old:
                c.execute("INSERT INTO tuner_log VALUES(?,?,?,?)", (now, "block", k, detail))
                msgs.append(f"🛑 <b>알림 자동 보류</b> [{k}]\n{detail}\n→ 당분간 해당 조건의 텔레그램 알림을 멈추고 뒤에서 성적 회복만 추적합니다.")
        for k in old:
            if k not in new:
                c.execute("DELETE FROM tuner_state WHERE key=?", ("block|" + k,))
                c.execute("INSERT INTO tuner_log VALUES(?,?,?,?)", (now, "unblock", k, ""))
                msgs.append(f"✅ <b>알림 자동 재개</b> [{k}]\n승률이 본전 이상으로 회복되어 타점 알림을 다시 보냅니다.")
    TUNER["block"] = new
    for m in msgs:
        send_telegram(m)


# ============================================================
# 6. 사후 추적 채점기 (+10% 익절 / -4.5% 손절 / 72시간 만기)
# ============================================================
def grade_triple_barrier(future_candles: list[tuple], entry_price: float, venue: str) -> tuple[str | None, float, str, float]:
    fee = FEE_SLIPPAGE.get(venue, 0.0015)
    tp_price = entry_price * (1.0 + TP_PCT)
    sl_price = entry_price * (1.0 - SL_PCT)

    for _ts, _o, high, low, close, _v in future_candles[:MAX_HOLD_BARS]:
        if low <= sl_price:
            return "L", -SL_PCT - fee, _ts, sl_price
        if high >= tp_price:
            return "W", TP_PCT - fee, _ts, tp_price

    if len(future_candles) >= MAX_HOLD_BARS:
        last_ts, _o, _h, _l, last_close, _v = future_candles[MAX_HOLD_BARS - 1]
        net_ret = ((last_close - entry_price) / entry_price) - fee
        return ("W" if net_ret > 0 else "L"), net_ret, last_ts, last_close

    return None, 0.0, "", 0.0


def grade_all_open():
    now_iso = datetime.now(UTC).isoformat()
    with db() as c:
        open_shadow = c.execute("SELECT sig_id, venue, symbol, entry_ts, entry_price FROM shadow_signals WHERE status='OPEN'").fetchall()
        open_alerts = c.execute("SELECT sig_id, venue, symbol, setup, entry_ts, entry_price, cal_prob FROM signals WHERE status='OPEN'").fetchall()

    for sig_id, venue, symbol, entry_ts, entry_price in open_shadow:
        fut = load_candles_after(venue, symbol, entry_ts)
        res, net_ret, exit_ts, exit_price = grade_triple_barrier(fut, float(entry_price), venue)
        if res:
            with db() as c:
                c.execute(
                    """UPDATE shadow_signals SET status='CLOSED', exit_ts=?, exit_price=?, net_ret=?, result=?, graded_at=?
                       WHERE sig_id=?""",
                    (exit_ts, exit_price, round(net_ret, 5), res, now_iso, sig_id),
                )

    for sig_id, venue, symbol, setup, entry_ts, entry_price, cal_prob in open_alerts:
        fut = load_candles_after(venue, symbol, entry_ts)
        res, net_ret, exit_ts, exit_price = grade_triple_barrier(fut, float(entry_price), venue)
        if res:
            y = 1.0 if res == "W" else 0.0
            brier = (float(cal_prob) - y) ** 2
            with db() as c:
                c.execute(
                    """UPDATE signals SET status='CLOSED', exit_ts=?, exit_price=?, net_ret=?, result=?, graded_at=?, brier=?
                       WHERE sig_id=?""",
                    (exit_ts, exit_price, round(net_ret, 5), res, now_iso, round(brier, 5), sig_id),
                )
            icon, vname = VENUE_META.get(venue, ("", venue))
            disp_sym = fmt_symbol(venue, symbol)
            if res == "W":
                res_txt = "✅ +10% 목표 익절 도달"
                cd_note = ""
            else:
                res_txt = "❌ 손절/만기 청산"
                cd_note = f"\n• 보호조치: 동일 종목 <b>{SL_COOLDOWN_HOURS}시간 재진입 쿨다운</b> 적용"
            send_telegram(
                f"📢 <b>스윙 시그널 최종 추적 결과</b>\n"
                f"{icon} {vname} · <b>{html.escape(disp_sym)}</b>\n"
                f"• 전략: {SETUP_NAME.get(setup, setup)}\n"
                f"• 결과: <b>{res_txt}</b> ({net_ret*100:+.2f}% 수수료 차감)\n"
                f"• 포착가 {fmt_price(venue, entry_price)} → 도달가 {fmt_price(venue, exit_price)}"
                f"{cd_note}"
            )

    CAL_CACHE["ts"] = 0.0
    autotune_run()


# ============================================================
# 7. 텔레그램 알림 & 명령어 응답 (/상태, /추적, /성적, /도움)
# ============================================================
def send_telegram(message: str) -> bool:
    if not TELEGRAM_TOKEN or not CHAT_ID:
        return False
    try:
        r = requests.post(
            f"https://api.telegram.org/bot{TELEGRAM_TOKEN}/sendMessage",
            json={"chat_id": CHAT_ID, "text": message[:3900], "parse_mode": "HTML", "disable_web_page_preview": True},
            timeout=15,
        )
        return r.ok
    except Exception as e:
        logger.warning("Telegram error: %s", e)
        return False


def build_status_reply() -> str:
    with db() as c:
        open_n = c.execute("SELECT COUNT(*) FROM signals WHERE status='OPEN'").fetchone()[0]
        sh_n = c.execute("SELECT COUNT(*) FROM shadow_signals").fetchone()[0]
    last_t = LAST_SCAN.get("time_kst", "첫 스캔 진행 중...")
    cand_n = LAST_SCAN.get("raw_candidates", 0)
    sent_n = LAST_SCAN.get("sent", 0)
    blocked_n = len(TUNER["block"])
    return (
        f"🤖 <b>봇 실시간 작동 상태 ({VERSION})</b>\n"
        f"• 상태: <b>정상 가동 중</b>\n"
        f"• 마지막 스캔: <b>{last_t}</b>\n"
        f"• 직전 스캔 결과: 후보 {cand_n}건 → 알림 발송 {sent_n}건\n"
        f"• 현재 추적 중 시그널: <b>{open_n}건</b>\n"
        f"• 누적 AI 학습 표본: {sh_n}건 (보류 전략 {blocked_n}개)\n"
        f"• 감시 범위: 업비트 상위{CRYPTO_TOP_N} · 국내 상위{KR_TOP_N} · 미국 상위{US_TOP_N}"
    )


def build_open_reply() -> str:
    with db() as c:
        rows = c.execute(
            """SELECT venue, symbol, setup, entry_price, tp1_price, tp_price, sl_price
               FROM signals WHERE status='OPEN' ORDER BY entry_ts DESC LIMIT 10"""
        ).fetchall()
    if not rows:
        return "📭 현재 추적 중인 진행 시그널이 없습니다.\n15분마다 거래대금 상위 종목의 10% 스윙 타점을 감시하고 있습니다."
    lines = [f"📡 <b>현재 추적 중인 시그널 ({len(rows)}건)</b>\n"]
    for v, sym, st, ep, tp1, tp, sl in rows:
        icon, _ = VENUE_META.get(v, ("", v))
        disp_sym = fmt_symbol(v, sym)
        lines.append(
            f"{icon} <b>{html.escape(disp_sym)}</b> ({SETUP_NAME.get(st, st)})\n"
            f"  진입 {fmt_price(v, ep)} | 1차 {fmt_price(v, tp1 or ep*1.05)} | 목표 {fmt_price(v, tp)} | 손절 {fmt_price(v, sl)}"
        )
    return "\n".join(lines)


def build_perf_reply() -> str:
    with db() as c:
        alerts = c.execute(
            """SELECT venue, COUNT(*), SUM(CASE WHEN result='W' THEN 1 ELSE 0 END), AVG(net_ret)
               FROM signals WHERE result IN ('W','L') GROUP BY venue"""
        ).fetchall()
    lines = ["📈 <b>실전 알림 누적 성적표</b>\n"]
    if not alerts:
        lines.append("• 아직 청산 완료된 알림이 없습니다. (최대 72시간 추적 후 집계)")
    else:
        for v, n, w, avg_r in alerts:
            w = int(w or 0)
            lines.append(f"• {VENUE_META[v][1]}: {w}/{n}승 ({w/n*100:.1f}%) 평균 {(avg_r or 0)*100:+.2f}%")
    summary = build_daily_summary()
    if summary:
        lines.append("\n" + summary)
    return "\n".join(lines)


def telegram_command_loop():
    offset = 0
    while True:
        if not TELEGRAM_TOKEN or not CHAT_ID:
            time.sleep(10)
            continue
        try:
            r = requests.get(
                f"https://api.telegram.org/bot{TELEGRAM_TOKEN}/getUpdates",
                params={"offset": offset, "timeout": 25, "allowed_updates": '["message"]'},
                timeout=35,
            )
            if not r.ok:
                time.sleep(5)
                continue
            for upd in r.json().get("result", []):
                offset = upd["update_id"] + 1
                msg = upd.get("message") or {}
                cid = str(msg.get("chat", {}).get("id", ""))
                if cid != str(CHAT_ID):
                    continue
                raw_text = (msg.get("text") or "").strip()
                if not raw_text:
                    continue
                cmd = raw_text.split()[0].lower()
                if cmd in ("/상태", "/status", "/health"):
                    send_telegram(build_status_reply())
                elif cmd in ("/추적", "/open"):
                    send_telegram(build_open_reply())
                elif cmd in ("/성적", "/perf"):
                    send_telegram(build_perf_reply())
                elif cmd in ("/도움", "/help", "/start"):
                    send_telegram(
                        "🧭 <b>사용 가능한 텔레그램 명령어</b>\n\n"
                        "• <b>/상태</b> — 봇 정상 가동 여부 및 마지막 스캔 시간 확인\n"
                        "• <b>/추적</b> — 현재 익절/손절 감시 중인 종목 목록 확인\n"
                        "• <b>/성적</b> — 지금까지 포착된 타점의 누적 승률·수익률 확인"
                    )
        except Exception as e:
            logger.warning("Telegram polling error: %s", e)
            time.sleep(5)


def build_signal_message(sig: dict) -> str:
    v = sig["venue"]
    icon, vname = VENUE_META.get(v, ("", v))
    disp_sym = fmt_symbol(v, sig["symbol"])
    hol = sig["holistic"]
    f = sig["feat"]
    pros = " / ".join(hol["pros"][:3]) if hol["pros"] else "기본 조건 충족"
    cons = " / ".join(hol["cons"][:2]) if hol["cons"] else "특이 악재 없음"
    return (
        f"🎯 <b>스윙 매수 타점 포착 [{sig['tier']}등급]</b>\n"
        f"{icon} {vname} · <b>{html.escape(disp_sym)}</b>\n"
        f"• 전략: {SETUP_NAME.get(sig['setup'], sig['setup'])}\n"
        f"• 현재 기준가: <b>{fmt_price(v, sig['entry_price'])}</b>\n"
        f"• 진입 허용구간: <b>{fmt_price(v, sig['min_entry_price'])} ~ {fmt_price(v, sig['max_entry_price'])}</b>\n"
        f"  <i>(※ {fmt_price(v, sig['max_entry_price'])} 초과 시 추격매수 금지)</i>\n"
        f"• 유효 시간: <b>{sig['valid_until']} KST 까지</b> (1시간 이내 진입)\n"
        f"• 1차 반익절(50%): <b>{fmt_price(v, sig['tp1_price'])}</b> (+{TP1_PCT*100:.1f}%)\n"
        f"• 최종 익절가(100%): <b>{fmt_price(v, sig['tp_price'])}</b> (+{TP_PCT*100:.1f}%)\n"
        f"• 손절 기준가: <b>{fmt_price(v, sig['sl_price'])}</b> (-{SL_PCT*100:.1f}%)\n"
        f"• 기대 승률: <b>{sig['cal_prob']*100:.1f}%</b> (건당 순기댓값 {sig['ev']*100:+.2f}%)\n\n"
        f"✅ 유리한 점: {html.escape(pros)}\n"
        f"⚠️ 체크할 점: {html.escape(cons)}\n"
        f"📊 차트 수치: RSI {f['rsi']:.0f} · 거래량 {f['vol_ratio']:.1f}배 · 상대강도 {f['rs_z']:+.2f}"
    )


def build_daily_summary() -> str | None:
    cutoff = (datetime.now(UTC) - timedelta(days=14)).isoformat()
    with db() as c:
        rows = c.execute(
            """SELECT venue, setup, COUNT(*), SUM(CASE WHEN result='W' THEN 1 ELSE 0 END), AVG(net_ret)
               FROM shadow_signals WHERE result IN ('W','L') AND graded_at>=?
               GROUP BY venue, setup""",
            (cutoff,),
        ).fetchall()
    if not rows:
        return None
    lines = ["📊 <b>최근 14일 10% 스윙 시그널 추적 성적표</b>\n"]
    for v, st, n, w, avg_r in rows:
        if n < 3:
            continue
        lines.append(f"• {VENUE_META[v][1]} ({SETUP_NAME.get(st, st)}): {w}/{n}승 ({w/n*100:.1f}%) 평균 {avg_r*100:+.2f}%")
    return "\n".join(lines) if len(lines) > 1 else None


def scan_once():
    global LAST_SUMMARY_TS
    now_kst = datetime.now(KST)
    load_tuner()
    all_candidates = []

    for venue in VENUES:
        adapter = ADAPTERS[venue]
        if not adapter.is_market_open(now_kst):
            continue
        symbols = adapter.get_symbols()
        venue_candles = {}
        sleep_sec = 0.55 if (venue in ("kr_stock", "us_stock") and KIS_MOCK) else 0.15
        for sym in symbols:
            try:
                rows = adapter.fetch_ohlcv(sym, timeframe=TIMEFRAME, limit=150)
                if rows:
                    store_candles(venue, sym, rows)
                cached = load_candles(venue, sym, limit=200)
                if len(cached) >= 30:
                    venue_candles[sym] = cached
                time.sleep(sleep_sec)
            except Exception as e:
                logger.warning("[%s] %s fetch error: %s", venue, sym, e)

        if not venue_candles:
            continue

        rs_map = compute_cross_sectional_rs(venue_candles)
        bench_sym = "BTC/KRW" if venue == "upbit" else KR_BENCHMARK if venue == "kr_stock" else US_BENCHMARK
        bench_z = rs_map.get(bench_sym, (0.0, 0.0))[0]

        for sym, rows in venue_candles.items():
            if sym in (KR_BENCHMARK, US_BENCHMARK) and venue in ("kr_stock", "us_stock"):
                continue
            rs_z, vol_z = rs_map.get(sym, (0.0, 0.0))
            feat = extract_features(rows, rs_z, vol_z, bench_z)
            if not feat:
                continue
            for c in scan_symbol_candidates(venue, sym, feat):
                cal_p = calibrate_prob(venue, c["setup"], c["side"], c["raw_prob"])
                ev = calc_expected_value(venue, cal_p)
                c["cal_prob"] = cal_p
                c["ev"] = ev
                c["candle_close"] = feat["close"]
                c["entry_ts"] = feat["ts"]
                c["sig_id"] = f"{venue}|{sym}|{c['setup']}|{feat['ts']}"
                all_candidates.append(c)

    for c in all_candidates:
        with db() as conn:
            conn.execute(
                """INSERT OR IGNORE INTO shadow_signals
                   (sig_id, venue, symbol, side, setup, entry_ts, entry_price, raw_prob, feat_json, status)
                   VALUES(?,?,?,?,?,?,?,?,?,'OPEN')""",
                (c["sig_id"], c["venue"], c["symbol"], c["side"], c["setup"], c["entry_ts"], c["candle_close"], c["raw_prob"], json.dumps(c["feat"])),
            )

    valid = []
    for c in all_candidates:
        cell_key = f"{c['venue']}|{c['setup']}|{c['side']}"
        if cell_key in TUNER["block"]:
            continue
        if c["cal_prob"] < MIN_RAW_PROB or c["ev"] < MIN_NET_EV:
            continue
        if has_open_signal(c["venue"], c["symbol"]):
            continue
        if is_in_sl_cooldown(c["venue"], c["symbol"]):
            logger.info("Cooldown skip: %s %s", c["venue"], c["symbol"])
            continue
        c["tier"] = "A" if (c["cal_prob"] >= 0.46 and c["ev"] >= 0.020) else "B"
        valid.append(c)

    valid.sort(key=lambda x: (-x["ev"], -x["cal_prob"]))
    sent_cnt = 0
    skipped_drift = 0

    for c in valid[:MAX_SIGNALS_PER_SCAN]:
        with db() as conn:
            exists = conn.execute("SELECT 1 FROM signals WHERE sig_id=?", (c["sig_id"],)).fetchone()
        if exists:
            continue

        live_p = ADAPTERS[c["venue"]].fetch_live_price(c["symbol"]) or c["candle_close"]
        drift = (live_p - c["candle_close"]) / c["candle_close"]
        if drift > MAX_CHASE_PCT or drift < -MAX_DROP_PCT:
            logger.info("Skipped drifted signal %s %s: drift=%+.2f%%", c["venue"], c["symbol"], drift * 100)
            skipped_drift += 1
            continue

        valid_until_str = (datetime.now(KST) + timedelta(minutes=SIGNAL_VALID_MINS)).strftime("%H:%M")
        c["entry_price"] = live_p
        c["max_entry_price"] = live_p * (1.0 + MAX_CHASE_PCT)
        c["min_entry_price"] = live_p * (1.0 - MAX_DROP_PCT)
        c["tp1_price"] = live_p * (1.0 + TP1_PCT)
        c["tp_price"] = live_p * (1.0 + TP_PCT)
        c["sl_price"] = live_p * (1.0 - SL_PCT)
        c["valid_until"] = valid_until_str

        detail = " | ".join(c["holistic"]["pros"][:3])
        with db() as conn:
            conn.execute(
                """INSERT OR IGNORE INTO signals
                   (sig_id, venue, symbol, side, setup, entry_ts, entry_price,
                    max_entry_price, min_entry_price, valid_until, tp1_price, tp_price, sl_price,
                    raw_prob, cal_prob, ev, tier, detail, feat_json, status)
                   VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,'OPEN')""",
                (c["sig_id"], c["venue"], c["symbol"], c["side"], c["setup"], c["entry_ts"],
                 c["entry_price"], c["max_entry_price"], c["min_entry_price"], c["valid_until"],
                 c["tp1_price"], c["tp_price"], c["sl_price"], c["raw_prob"], c["cal_prob"],
                 c["ev"], c["tier"], detail, json.dumps(c["feat"])),
            )
        send_telegram(build_signal_message(c))
        sent_cnt += 1
        time.sleep(0.8)

    LAST_SCAN.update({
        "time_kst": now_kst.isoformat(timespec="seconds"),
        "raw_candidates": len(all_candidates),
        "qualified_signals": len(valid),
        "skipped_price_drift": skipped_drift,
        "sent": sent_cnt,
    })

    if time.time() - LAST_SUMMARY_TS > 24 * 3600:
        summary = build_daily_summary()
        if summary and send_telegram(summary):
            LAST_SUMMARY_TS = time.time()


# ============================================================
# 8. 상태 확인 웹 라우트
# ============================================================
@app.route("/")
def index():
    return f"{VERSION} Manual Swing Signal Assistant Running"


@app.route("/health")
def health():
    with db() as c:
        open_n = c.execute("SELECT COUNT(*) FROM signals WHERE status='OPEN'").fetchone()[0]
        sh_n = c.execute("SELECT COUNT(*) FROM shadow_signals").fetchone()[0]
    return jsonify({
        "status": "running",
        "version": VERSION,
        "mode": "SWING_10PCT_TOP50",
        "scan_counts": {"upbit": CRYPTO_TOP_N, "kr_stock": KR_TOP_N, "us_stock": US_TOP_N},
        "venues": VENUES,
        "tracking_open_signals": open_n,
        "total_learning_samples": sh_n,
        "last_scan": LAST_SCAN,
    })


@app.route("/performance")
def performance_route():
    with db() as c:
        rows = c.execute(
            """SELECT venue, setup, COUNT(*),
                      SUM(CASE WHEN result='W' THEN 1 ELSE 0 END),
                      AVG(net_ret), AVG(brier)
               FROM signals WHERE result IN ('W','L')
               GROUP BY venue, setup"""
        ).fetchall()
    return jsonify({
        "version": VERSION,
        "alert_performance": [
            {
                "venue": v, "setup": st,
                "samples": n, "wins": w or 0, "hit_rate": round((w or 0) / n * 100, 2),
                "avg_net_ret_pct": round((ret or 0) * 100, 3),
                "brier": round(br, 4) if br is not None else None,
            }
            for v, st, n, w, ret, br in rows
        ],
    })


@app.route("/autotune")
def autotune_route():
    load_tuner(force=True)
    with db() as c:
        logs = c.execute("SELECT ts, kind, key, detail FROM tuner_log ORDER BY ts DESC LIMIT 30").fetchall()
    return jsonify({
        "version": VERSION,
        "blocked_cells": TUNER["block"],
        "recent_logs": [dict(zip(("ts", "kind", "key", "detail"), r)) for r in logs],
    })


# ============================================================
# 9. 백그라운드 실행 루프
# ============================================================
def background_loop():
    send_telegram(
        f"🟢 <b>퀀트 스윙 봇 가동 시작 ({VERSION})</b>\n"
        f"• 스캔 범위: 업비트 상위{CRYPTO_TOP_N} · 국내 상위{KR_TOP_N} · 미국 상위{US_TOP_N}\n"
        f"• 명령어 확인: <b>/상태</b> · <b>/추적</b> · <b>/성적</b>"
    )
    while True:
        try:
            scan_once()
        except Exception:
            logger.exception("Scan cycle error")
        try:
            grade_all_open()
        except Exception:
            logger.exception("Grading cycle error")
        time.sleep(SCAN_INTERVAL)


def start_background():
    global _started
    with _db_lock:
        if _started:
            return
        _started = True
    threading.Thread(target=background_loop, daemon=True).start()
    threading.Thread(target=telegram_command_loop, daemon=True).start()


init_db()
start_background()

if __name__ == "__main__":
    app.run(host="0.0.0.0", port=PORT)
