import os, re, math, time, html, json, queue, sqlite3, logging, threading, bisect, requests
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
#
#  V1.6 (PICK BOT 검증 구조 대입)
#   1) 채점 갭 처리: 시가가 이미 손절가 아래(갭하락)면 시가로 손절, 손절가 위 갭상승은 시가로 익절
#      기대값은 실제 평균 손절폭·익절폭으로 계산 (갭 손실이 기대값에 반영)
#   2) 재배포 대비 과거봉 채우기: 업비트 1000봉, 국내 일별분봉 20거래일 → 국내도 바로 분석
#   3) 과거 재현 학습: 시작 시 과거봉으로 신호를 그대로 재현·채점 → 그림자 표본을 수천 건 확보해
#      확률 보정·자동 보류·기법 학습을 바로 가동 (재배포해도 매번 다시 만들어짐)
#   4) 복기: 기록마다 최대 상승폭(MFE)·최대 하락폭(MAE) 저장 → 결과 알림에 😤털림/🍀아슬 표시,
#      /복기 에서 전략별 털림 비율과 익절·손절 폭 시뮬레이션 비교
#   5) 분산: 한 번 스캔에 시장당 최대 2건, 같은 시장에서 서로 상관 높은 종목(0.75↑)은 1건만
#   6) 켈리 비중: 신호마다 1/4 켈리 권장 비중 표시 (상한 15%)
#   7) /쏠림: 시장·전략·등급별 발송 비율과 성적
#   8) 채점을 알림 안내와 일치: +5% 1차 반익절, 이후 남은 절반 손절선을 매수가로(본절) — 설정으로 끌 수 있음
#      /복기 에서 전량·반익절·반익절+본절 운용을 같은 진입으로 비교
#   9) 차단 규칙 검증: 재현 학습 때 차단된 후보도 채점해, 차단 사유별로 실제로 도움이 됐는지 /복기 에 표시
#
#  V1.7 실시간 동행 모드 (자동매매 아님 — 판단만 알림)
#   '샀다' 보낸 종목(V1.8.1부터 자동 신호도 '샀다' 필요, /감시 직접 등록 포함)을 1분봉으로 1분마다 따라가며
#   "대기(더 오를 여지) / 절반 매도 / 매도(다 올랐다·아니다 싶다·과열·손절선)"을 판단이 바뀔 때만 알림
#   동행 판단 수익 vs 고정 규칙 수익을 /동행 에서 비교
#
#  V1.8 종목 물어보기: 텔레그램에 종목을 보내면 실시간 신호와 같은 분석으로
#   🟢사세요 / 🟡지켜보기 / 🔴사지 마세요 / ⚪자리 아님 + 이유 + "이렇게 되면 매수 자리"
#  V1.9 실시간 진입 + 시장별 목표·손절 + 조건 완화
#   1) ⚡실시간 진입: 1시간봉 마감을 기다리지 않고 '진행 중인 봉(1분봉으로 조립) + 1분 흐름'으로 1분마다 즉시 판단
#      (과매도 반등=새 저점 멈춤+1분 평균선 위 / 돌파=1분 흐름 강+거래량). /실시간 으로 후보→확인→통과→발송 단계 확인
#   2) 시장별 목표·손절: 코인 +5/-2.5, 주식 +3/-1.5 (1차 반익절은 목표의 50%). 동행 판단의 추적폭·조기매도도 손절폭에 비례
#   3) 완화: 확률 문턱 30%→12%(실제 문턱은 기대값 +0.3%), 확률 상한(터치확률)은 원확률의 절반 아래로 못 깎음,
#      후보 조건(연속하락 3봉·RSI 32·돌파 거래량 1.5배·수축 25%), 과매도 반등은 거래량 부족·장기 하락을 차단 근거로 안 침,
#      자동 보류는 표본 80건·Z 2.0부터
#   4) KIS 호출은 모든 스레드 합쳐 초당 약 16건 이하로 제한, 분석 명령(/분석)도 진행 중 봉 + 1분 확인 반영
#   5) DB 파일 새 이름(quant_signal_v1_9.db): 목표·손절이 바뀌어 옛 학습 표본과 섞지 않음
#
#  V2.0 급등 단타 전용 (1시간봉 스윙은 기본 꺼짐: HOURLY_ENABLE=1 로 되살릴 수 있음)
#   1) 1분봉 급등 엔진(섹션 15): 업비트 전체 시세 + 국내·미국 순위 API → 거래량 폭증·3분 상승·직전 고점 돌파·매수 우위
#   2) 시장가 진입 알림 → 자동으로 따라가며(20초) 손절·이익 잠금·고점 추적·불발·윗꼬리 폭발·시간·장 마감 매도 알림 (반익절 없음)
#   3) 방어: 연속 손절 휴식·하루 손실 한도·시장 급락 중단·쿨다운·동시 보유 상한, 차단 신호는 가상 추적해 효과 비교
#   4) 대기 목록(곧 움직일 후보) + 적중률 집계, 거래량 기준 자동 조정, /급등 현황
# ============================================================
VERSION = "SURGE-V2.6"
app = Flask(__name__)
UTC = timezone.utc
KST = ZoneInfo("Asia/Seoul")
NYT = ZoneInfo("America/New_York")

# --- 기본 인프라 ---
TELEGRAM_TOKEN = os.getenv("TELEGRAM_TOKEN", "")
CHAT_ID = os.getenv("CHAT_ID", "").strip()        # 비어 있으면 처음 명령을 보낸 채팅방을 자동 등록 (V1.5.1)
PORT = int(os.getenv("PORT", "10000"))
DB_PATH = os.getenv("DB_PATH", "quant_signal_v2_0.db")          # V2.0: 급등 단타용 새 파일 (옛 1시간봉 학습 기록과 분리)
HOURLY_ENABLE = os.getenv("HOURLY_ENABLE", "0") == "1"            # V2.0: 1시간봉 스윙 신호 (기본 꺼짐)
SCAN_INTERVAL = int(os.getenv("SCAN_INTERVAL_SECONDS", "900"))
TIMEFRAME = "1h"

# --- 진입 가격·시간 제한, 쿨다운 ---
MAX_CHASE_PCT = float(os.getenv("MAX_CHASE_PCT", "0.020"))
MAX_DROP_PCT = float(os.getenv("MAX_DROP_PCT", "0.020"))
SIGNAL_VALID_MINS = int(os.getenv("SIGNAL_VALID_MINS", "60"))
SL_COOLDOWN_HOURS = int(os.getenv("SL_COOLDOWN_HOURS", "12"))

# --- 시장·종목 수 ---
SUPPORTED_VENUES = ("upbit", "kr_stock", "us_stock")
VENUES = [v.strip() for v in os.getenv("VENUES", "kr_stock,us_stock").split(",") if v.strip() in SUPPORTED_VENUES]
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
_KIS_RL = {"lock": threading.Lock(), "last": 0.0}
KIS_MIN_GAP = float(os.getenv("KIS_MIN_GAP", "0.06"))          # V1.9: 모든 스레드 합쳐 초당 약 16건 이하


def _kis_throttle():
    with _KIS_RL["lock"]:
        wait = KIS_MIN_GAP - (time.time() - _KIS_RL["last"])
        if wait > 0:
            time.sleep(wait)
        _KIS_RL["last"] = time.time()

# --- 익절·손절·보유 ---
PARTIAL_TP1 = os.getenv("PARTIAL_TP1", "0") == "1"           # V1.6: 1차 도달 시 절반 익절 (알림 안내와 채점 일치)
BE_AFTER_TP1 = os.getenv("BE_AFTER_TP1", "1") == "1"         # V1.6: 1차 익절 후 남은 절반 손절선을 진입가로
# V1.9: 시장별 목표·손절 (코인 +5/-2.5, 주식 +3/-1.5). 1차 반익절은 목표의 TP1_RATIO배 지점
TP1_RATIO = float(os.getenv("TP1_RATIO", "0.5"))
TP_V = {"upbit": float(os.getenv("TP_UPBIT", "0.05")), "kr_stock": float(os.getenv("TP_KR", "0.03")),
        "us_stock": float(os.getenv("TP_US", "0.03"))}
SL_V = {"upbit": float(os.getenv("SL_UPBIT", "0.025")), "kr_stock": float(os.getenv("SL_KR", "0.015")),
        "us_stock": float(os.getenv("SL_US", "0.015"))}
TP_PCT = float(os.getenv("TP_PCT", "0.05"))          # 시장을 모르는 곳의 기본값
SL_PCT = float(os.getenv("SL_PCT", "0.025"))
TP1_PCT = TP_PCT * TP1_RATIO


def tp_of(v):
    return TP_V.get(v, TP_PCT)


def sl_of(v):
    return SL_V.get(v, SL_PCT)


def tp1_of(v):
    return tp_of(v) * TP1_RATIO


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
MIN_RAW_PROB = float(os.getenv("MIN_RAW_PROB", "0.12"))          # V1.9: 최소 안전선만 (실제 문턱은 기대값)
MIN_NET_EV = float(os.getenv("MIN_NET_EV", "0.0030"))
MAX_SIGNALS_PER_SCAN = int(os.getenv("MAX_SIGNALS_PER_SCAN", "5"))
RS_SHRINK = float(os.getenv("RS_SHRINK", "10.0"))
RS_VETO_Z = float(os.getenv("RS_VETO_Z", "1.4"))

CAL_ENABLE = os.getenv("CAL_ENABLE", "1") == "1"
CAL_MIN_N = int(os.getenv("CAL_MIN_N", "80"))
CAL_L2 = float(os.getenv("CAL_L2", "10.0"))
CAL_B_MIN, CAL_B_MAX = 0.2, 1.5

TUNE_ENABLE = os.getenv("TUNE_ENABLE", "1") == "1"
TUNE_CELL_MIN_N = int(os.getenv("TUNE_CELL_MIN_N", "80"))
TUNE_Z = float(os.getenv("TUNE_Z", "2.0"))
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

# --- V1.6 과거 재현 학습·분산·켈리 ---
BOOT_ENABLE = os.getenv("BOOT_ENABLE", "1") == "1"
UPBIT_BOOT_BARS = int(os.getenv("UPBIT_BOOT_BARS", "1000"))     # 약 42일
KR_BOOT_DAYS = int(os.getenv("KR_BOOT_DAYS", "20"))             # 국내 과거 거래일 (하루 7봉)
BOOT_MIN_BARS = int(os.getenv("BOOT_MIN_BARS", "130"))          # 이만큼 있으면 채우기 생략
BOOT_SLEEP = float(os.getenv("BOOT_SLEEP", "0.12"))
MAX_PER_VENUE_SCAN = int(os.getenv("MAX_PER_VENUE_SCAN", "2"))
CORR_MAX = float(os.getenv("CORR_MAX", "0.75"))
KELLY_FRAC = float(os.getenv("KELLY_FRAC", "0.25"))
KELLY_CAP = float(os.getenv("KELLY_CAP", "0.15"))
KELLY_SLOTS = float(os.getenv("KELLY_SLOTS", "8"))              # 동시에 들고 있을 수 있는 신호 수 → 켈리를 나눠 씀
GRID_TP = (0.03, 0.04, 0.05, 0.07)
GRID_SL = (0.015, 0.025, 0.035)
GRID_BY = {"upbit": ((0.03, 0.04, 0.05, 0.07, 0.10), (0.015, 0.025, 0.035, 0.045)),
           "kr_stock": ((0.02, 0.03, 0.04, 0.05), (0.01, 0.015, 0.02, 0.03)),
           "us_stock": ((0.02, 0.03, 0.04, 0.05), (0.01, 0.015, 0.02, 0.03))}
# V1.9 후보 진입 조건 (이전보다 완화)
MR_STREAK = int(os.getenv("MR_STREAK", "3"))
MR_RSI = float(os.getenv("MR_RSI", "32"))
MR_Z = float(os.getenv("MR_Z", "-1.4"))
BO_VOL = float(os.getenv("BO_VOL", "1.5"))
BO_RS = float(os.getenv("BO_RS", "0.3"))
SQ_PCT_MAX = float(os.getenv("SQ_PCT_MAX", "0.25"))
SQ_VOL = float(os.getenv("SQ_VOL", "1.2"))
PCAP_SOFT = float(os.getenv("PCAP_SOFT", "0.5"))               # 터치확률 상한이 원확률의 이 비율 아래로는 못 깎음 (반등 전략 보호)
RT_SYMS = {}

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
RESULT_NAME = {"W": "익절", "L": "손절선 청산", "T": "만기"}   # V1.6: 손절선에는 본절(1차 반익절 후) 청산 포함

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
        for tbl in ("signals", "shadow_signals"):            # V1.6 복기용 최대 상승·하락폭
            tcols = {r[1] for r in c.execute(f"PRAGMA table_info({tbl})").fetchall()}
            for col in ("mfe", "mae"):
                if col not in tcols:
                    c.execute(f"ALTER TABLE {tbl} ADD COLUMN {col} REAL")
        c.execute("""CREATE TABLE IF NOT EXISTS veto_audit(
            sig_id TEXT PRIMARY KEY, venue TEXT, symbol TEXT, setup TEXT, entry_ts TEXT, why TEXT, result TEXT, net_ret REAL)""")
        c.execute("CREATE TABLE IF NOT EXISTS tuner_state(key TEXT PRIMARY KEY, val TEXT, since TEXT)")
        c.execute("CREATE TABLE IF NOT EXISTS tuner_log(ts TEXT, kind TEXT, key TEXT, detail TEXT)")

        # V1.5 이전: 만기 청산도 W/L로 기록됨 → 익절·손절 수익률이 아니면 T로 이전
        done = c.execute("SELECT 1 FROM tuner_state WHERE key='mig_v15_timeout'").fetchone()
        if not done:
            for v, fee in FEE_SLIPPAGE.items():
                for tbl in ("signals", "shadow_signals"):
                    c.execute(f"""UPDATE {tbl} SET result='T' WHERE venue=? AND result IN ('W','L') AND net_ret IS NOT NULL
                                  AND ABS(net_ret-?)>0.0001 AND ABS(net_ret-?)>0.0001""",
                              (v, round(tp_of(v) - fee, 5), round(-sl_of(v) - fee, 5)))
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
        return c.execute("SELECT 1 FROM signals WHERE venue=? AND symbol=? AND result='L' AND net_ret<0 AND graded_at>=? LIMIT 1",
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

    def backfill(self, symbol: str, bars: int) -> int:
        """V1.6: 과거 1시간봉을 200개씩 앞으로 넘기며 받아 저장 (완성된 봉만)"""
        if not self.ex:
            return 0
        now_ms = int(time.time() * 1000)
        since = now_ms - bars * 3600 * 1000
        n = 0
        for _ in range(bars // 200 + 2):
            raw = self.ex.fetch_ohlcv(symbol, timeframe=TIMEFRAME, since=since, limit=200)
            done = [r for r in raw if r[0] + 3600 * 1000 <= now_ms]
            if done:
                store_candles("upbit", symbol, [(datetime.fromtimestamp(r[0] / 1000, tz=UTC).isoformat(), float(r[1]), float(r[2]),
                                                 float(r[3]), float(r[4]), float(r[5])) for r in done])
                n += len(done)
            if not raw or raw[-1][0] + 3600 * 1000 >= now_ms - 3600 * 1000:
                break
            since = raw[-1][0] + 3600 * 1000
            time.sleep(BOOT_SLEEP)
        return n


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
            _kis_throttle()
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

    # --- V1.6 국내 과거 거래일 분봉 → 1시간봉 (재배포 후 바로 분석되도록) ---
    def _kr_past_minute_page(self, symbol: str, ymd: str, hhmmss: str) -> list:
        js = self._get("/uapi/domestic-stock/v1/quotations/inquire-time-dailychartprice", "FHKST03010230", {
            "FID_COND_MRKT_DIV_CODE": "J", "FID_INPUT_ISCD": symbol, "FID_INPUT_HOUR_1": hhmmss,
            "FID_INPUT_DATE_1": ymd, "FID_PW_DATA_INCU_YN": "Y", "FID_FAKE_TICK_INCU_YN": ""})
        out = []
        for it in (js or {}).get("output2") or []:
            d, t = it.get("stck_bsop_date", ""), it.get("stck_cntg_hour", "")
            if d != ymd or len(t) != 6:
                continue
            try:
                out.append((d, t, float(it["stck_oprc"]), float(it["stck_hgpr"]), float(it["stck_lwpr"]),
                            float(it["stck_prpr"]), float(it.get("cntg_vol") or 0)))
            except Exception:
                continue
        return out

    def _kr_day_bars(self, symbol: str, day: datetime) -> list:
        ymd = day.strftime("%Y%m%d")
        mins, t = {}, "153100"
        for _ in range(8):
            rows = self._kr_past_minute_page(symbol, ymd, t)
            time.sleep(BOOT_SLEEP)
            if not rows:
                break
            for r in rows:
                mins[r[1]] = r
            earliest = min(r[1] for r in rows)
            if earliest <= "090100":
                break
            nt = (datetime.strptime(ymd + earliest, "%Y%m%d%H%M%S") - timedelta(minutes=1)).strftime("%H%M%S")
            if nt >= t:
                break
            t = nt
        buckets = defaultdict(list)
        for tm in sorted(mins):
            buckets[int(tm[:2])].append(mins[tm])
        out = []
        for h in sorted(buckets):
            if h < 9 or h > 15:
                continue
            arr = buckets[h]
            hs = day.replace(hour=h, minute=0, second=0, microsecond=0, tzinfo=KST)
            out.append((hs.astimezone(UTC).isoformat(), arr[0][2], max(x[3] for x in arr), min(x[4] for x in arr),
                        arr[-1][5], sum(x[6] for x in arr)))
        return out

    def backfill(self, symbol: str, days: int) -> int:
        """국내만: 어제부터 거슬러 거래일 days일치 1시간봉 저장 (휴장일은 빈 응답이라 건너뜀)"""
        if self.venue != "kr_stock":
            return 0
        d = datetime.now(KST).replace(hour=0, minute=0, second=0, microsecond=0, tzinfo=None)
        got, tries, n = 0, 0, 0
        while got < days and tries < days + 15:
            d -= timedelta(days=1)
            if d.weekday() >= 5:
                continue
            tries += 1
            bars = self._kr_day_bars(symbol, d)
            if bars:
                store_candles("kr_stock", symbol, bars)
                got += 1
                n += len(bars)
            elif tries >= 3 and got == 0:
                break                                    # 3거래일 연속 응답 없음 → API 미지원으로 보고 중단
        return n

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
    reach = math.log(1 + tp_of(venue)) / (sig * math.sqrt(hold))
    p_cap = min(0.99, 2.0 * (1.0 - norm_cdf(reach)))   # 무작위 보행에서 +10%를 한 번이라도 찍을 확률 (상한)

    return {
        "close": float(closes[-1]), "ts": rows[-1][0], "venue": venue, "down_streak": down_streak,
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
        if f["down_streak"] >= MR_STREAK or f["rsi"] <= 30:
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
    elif f["vol_ratio"] < 0.65 and setup != "MEAN_REV":      # V1.9: 과매도 반등은 거래량이 말라도 반대 근거로 안 침
        conflict.add("volume_flow")
        cons.append(f"거래량 부족 ({f['vol_ratio']:.1f}배)")

    if f["bench_z"] >= 0.5:
        support.add("market_regime")
        pros.append(f"시장 전체 상승 흐름 (지수 z={f['bench_z']:+.2f})")
    elif f["bench_z"] <= (-2.0 if setup == "MEAN_REV" else -1.2):   # V1.9: 반등 전략은 시장이 많이 빠질 때만 반대
        conflict.add("market_regime")
        cons.append(f"시장 전체 급락세 (지수 z={f['bench_z']:+.2f})")

    # A) 장기 추세
    if f["trend_slope"] is not None:
        if setup == "MEAN_REV":
            if f["above_ma100"] and f["trend_slope"] > 0:
                support.add("trend")
                pros.append("상승 추세 속 눌림목 (100봉 평균 위)")
            elif f["trend_slope"] < -0.03:                  # V1.9: 경고만 (차단 근거로는 안 침 — 반등 전략은 원래 하락 뒤를 노림)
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
        cons.append(f"목표 +{tp_of(f.get('venue'))*100:.1f}%가 변동성 대비 먼 편 ({f['reach']:.1f}σ)")

    veto = (len(conflict) >= 2 and len(support) <= 1) or (abs(f["rs_z"]) >= RS_VETO_Z * 1.3 and "relative_strength" in conflict)
    if VOL_CAP_ENABLE and f["reach"] >= VOL_REACH_VETO:
        veto = True
    why = sorted(conflict) if veto else []
    if VOL_CAP_ENABLE and f["reach"] >= VOL_REACH_VETO:
        why.append("reach")
    return {"veto": veto, "pros": pros, "cons": cons, "n_support": len(support), "n_conflict": len(conflict), "veto_why": why}


def scan_symbol_candidates(venue: str, symbol: str, f: dict, include_veto: bool = False) -> list:
    cands = []
    if f["down_streak"] >= MR_STREAK or (f["rsi"] <= MR_RSI and f["ema20_z"] <= MR_Z):
        score = 0.12 + 0.04 * min(f["down_streak"], 6) + 0.08 * max(0.0, (32.0 - f["rsi"]) / 15.0) + 0.05 * min(f["vol_ratio"], 2.5)
        cands.append(("MEAN_REV", min(0.58, max(0.30, 0.37 + score * 0.35))))
    if f["is_breakout"] and f["vol_ratio"] >= BO_VOL and f["rs_z"] >= BO_RS and f["rsi"] < 72.0:
        score = 0.10 + 0.07 * min(f["vol_ratio"] - 1.0, 2.5) + 0.06 * min(f["rs_z"], 2.0)
        cands.append(("MOM_BREAK", min(0.57, max(0.30, 0.37 + score * 0.32))))
    if f["sq_pct"] is not None and f["sq_pct"] <= SQ_PCT_MAX and f["above_bb"] and f["vol_ratio"] >= SQ_VOL and f["rsi"] < 75.0:
        score = 0.10 + 0.06 * min(f["vol_ratio"] - 1.0, 2.0) + 0.10 * max(0.0, SQ_PCT_MAX - f["sq_pct"]) / SQ_PCT_MAX
        cands.append(("SQUEEZE_BREAK", min(0.55, max(0.30, 0.36 + score * 0.32))))

    out = []
    for setup, raw_p in cands:
        hol = holistic_evaluate_long(setup, f)
        if hol["veto"]:
            if include_veto:                             # V1.6 차단 규칙 검증용 (발송·학습에는 안 씀)
                out.append({"venue": venue, "symbol": symbol, "setup": setup, "side": "LONG", "raw_prob": raw_p,
                            "feat": f, "holistic": hol, "vetoed": True})
            continue
        raw_p += 0.01 * (hol["n_support"] - hol["n_conflict"])
        if VOL_CAP_ENABLE:
            raw_p = max(min(raw_p, f["p_cap"]), PCAP_SOFT * raw_p)   # V1.9: 터치확률 상한이 원확률의 절반 아래로는 못 깎음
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
    d = defaultdict(lambda: {"W": 0, "L": 0, "T": 0, "t_sum": 0.0, "w_sum": 0.0, "l_sum": 0.0})
    for v, st, r, n, s in rows:
        d[(v, st)][r] += n
        d[(v, st)][{"T": "t_sum", "W": "w_sum", "L": "l_sum"}[r]] += float(s or 0.0)
    STAT_CACHE.update({"ts": time.time(), "data": dict(d)})
    return STAT_CACHE["data"]


def outcome_parts(venue: str, setup: str):
    """V1.6: (평균 익절 수익, 익절 외 손절 비율, 평균 손절 손실, 만기 평균) — 갭 청산이 반영된 실제 평균에 사전값을 섞음"""
    fee = FEE_SLIPPAGE.get(venue, 0.0015)
    tp, tp1, sl = tp_of(venue), tp1_of(venue), sl_of(venue)
    s = cell_stats().get((venue, setup), {})
    W, L, T = s.get("W", 0), s.get("L", 0), s.get("T", 0)
    k = 10.0
    q_sl = (L + 0.6 * k) / (L + T + k)                                 # 익절 못 한 경우 중 손절 비율 (사전 60%)
    w0 = (0.5 * tp1 + 0.5 * tp) if (PARTIAL_TP1 and tp1 < tp) else tp
    avg_w = (s.get("w_sum", 0.0) + (w0 - fee) * k) / (W + k)           # 반익절이면 사전값 +7.5%, 갭상승은 더 큼
    avg_l = (s.get("l_sum", 0.0) + (-sl - fee) * k) / (L + k)          # 갭하락 손절이면 손절폭보다 큼
    avg_t = (s.get("t_sum", 0.0) + (-fee) * k) / (T + k)               # 만기 평균 수익률 (사전 -수수료)
    return avg_w, q_sl, avg_l, avg_t


def calc_expected_value(venue: str, setup: str, p_tp: float) -> float:
    avg_w, q_sl, avg_l, avg_t = outcome_parts(venue, setup)
    return p_tp * avg_w + (1.0 - p_tp) * (q_sl * avg_l + (1.0 - q_sl) * avg_t)


def kelly_weight(venue: str, setup: str, p_tp: float) -> float:
    """V1.6: 결과 3갈래(익절·손절·만기)의 평균·제곱평균으로 켈리 비중 근사 (f ≈ μ/E[x²]).
       손절폭이 4.5%로 묶여 있어 한 건만 보면 켈리가 매우 크게 나옴 → 동시 보유 슬롯 수로 나누고 1/4만, 상한 15%"""
    avg_w, q_sl, avg_l, avg_t = outcome_parts(venue, setup)
    ps = (p_tp, (1 - p_tp) * q_sl, (1 - p_tp) * (1 - q_sl))
    xs = (avg_w, avg_l, avg_t)
    mu = sum(p * x for p, x in zip(ps, xs))
    m2 = sum(p * x * x for p, x in zip(ps, xs)) or 1e-9
    return max(0.0, min(KELLY_CAP, KELLY_FRAC * mu / m2 / KELLY_SLOTS))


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
def grade_triple_barrier(future: list, entry_price: float, venue: str, tp: float = None, sl: float = None, plan=None):
    """V1.6: (결과, 순수익, 청산시각, 청산가, MFE, MAE, 청산방식) — 알림에 적힌 운용 그대로 채점
       - 1차(+5%) 도달 시 절반 익절(PARTIAL_TP1), 이후 남은 절반 손절선을 진입가로(BE_AFTER_TP1)
       - 시가가 이미 손절선 아래(갭하락) → 시가로 청산 / 최종 익절가 위(갭상승) → 시가로 익절
       - 같은 봉에서 손절선과 목표가 둘 다 닿으면 보수적으로 손절, 1차 도달 봉에서는 옮긴 손절선을 적용하지 않음
       - 결과 W=최종 목표 도달, L=손절선(본절 포함) 청산, T=만기 / 청산방식: tp·gap_tp·sl·gap_sl·be·gap_be·time"""
    tp = tp_of(venue) if tp is None else tp
    sl = sl_of(venue) if sl is None else sl
    tp1 = tp * TP1_RATIO
    partial, be = (PARTIAL_TP1, BE_AFTER_TP1) if plan is None else plan
    partial = partial and tp1 < tp
    fee = FEE_SLIPPAGE.get(venue, 0.0015)
    hold = HOLD_BARS.get(venue, 72)
    e = float(entry_price)
    tp_price, tp1_price = e * (1.0 + tp), e * (1.0 + tp1)
    stop = e * (1.0 - sl)
    realized, left, got1 = 0.0, 1.0, False
    mfe = mae = 0.0

    def done(res, px, ts, how):
        r = (px - e) / e
        return res, realized + left * r - fee, ts, px, max(mfe, r), min(mae, r), how

    for ts, o, high, low, _c, _v in future[:hold]:
        if o <= stop:
            return done("L", o, ts, "gap_be" if got1 and be else "gap_sl")
        if o >= tp_price:
            return done("W", o, ts, "gap_tp")
        if partial and not got1 and o >= tp1_price:      # 시가부터 1차 위 → 시가에 절반 익절
            realized, left, got1 = 0.5 * (o - e) / e, 0.5, True
            mfe = max(mfe, (o - e) / e)
            if be:
                stop = e
        if low <= stop:
            return done("L", stop, ts, "be" if got1 and be and stop >= e else "sl")
        new_stop = stop
        if partial and not got1 and high >= tp1_price:
            realized, left, got1 = 0.5 * tp1, 0.5, True
            if be:
                new_stop = e                             # 다음 봉부터 적용
        if high >= tp_price:
            mae = min(mae, (low - e) / e)
            return done("W", tp_price, ts, "tp")
        mfe, mae = max(mfe, (high - e) / e), min(mae, (low - e) / e)
        stop = new_stop
    if len(future) >= hold:
        ts, _o, _h, _l, close, _v = future[hold - 1]
        return done("T", close, ts, "time")
    return None, 0.0, "", 0.0, mfe, mae, ""


HOW_TXT = {"tp": "✅ 최종 목표 익절", "gap_tp": "✅ 갭상승 시가 익절", "sl": "❌ 손절", "gap_sl": "❌ 갭하락 시가 손절",
           "be": "🔒 1차 반익절 후 본절 청산", "gap_be": "🔒 1차 반익절 후 갭하락 청산", "time": "⏱ 보유기간 만기 청산"}


def review_tag(res: str, mfe, mae, venue: str = "") -> str:
    """V1.6 복기: 😤털림 = 손절 전 1차 익절가(+5%)까지 갔었음 / 🍀아슬 = 익절 전 손절선 2/3까지 밀림"""
    if mfe is None or mae is None:
        return ""
    t1, sl_ = (tp1_of(venue), sl_of(venue)) if venue else (TP1_PCT, SL_PCT)
    if res == "L" and mfe >= t1:
        return "🔒 반익절로 방어" if PARTIAL_TP1 else "😤 털림"
    if res == "W" and mae <= -sl_ * 0.67:
        return "🍀 아슬"
    if res == "T" and mfe >= t1:
        return "⏳ 1차 도달 후 만기"
    return ""


def grade_all_open():
    now_iso = datetime.now(UTC).isoformat()
    with db() as c:
        open_shadow = c.execute("SELECT sig_id, venue, symbol, entry_ts, entry_price FROM shadow_signals WHERE status='OPEN'").fetchall()
        open_alerts = c.execute("SELECT sig_id, venue, symbol, setup, entry_ts, entry_price, cal_prob FROM signals WHERE status='OPEN'").fetchall()
    for sig_id, venue, symbol, entry_ts, entry_price in open_shadow:
        res, net, ets, epx, mfe, mae, _how = grade_triple_barrier(load_candles_after(venue, symbol, entry_ts), float(entry_price), venue)
        if res:
            with db() as c:
                c.execute("""UPDATE shadow_signals SET status='CLOSED', exit_ts=?, exit_price=?, net_ret=?, result=?, graded_at=?,
                             mfe=?, mae=? WHERE sig_id=?""",
                          (ets, epx, round(net, 5), res, now_iso, round(mfe, 5), round(mae, 5), sig_id))
    for sig_id, venue, symbol, setup, entry_ts, entry_price, cal_prob in open_alerts:
        res, net, ets, epx, mfe, mae, how = grade_triple_barrier(load_candles_after(venue, symbol, entry_ts), float(entry_price), venue)
        if not res:
            continue
        brier = (float(cal_prob) - (1.0 if res == "W" else 0.0)) ** 2
        with db() as c:
            c.execute("""UPDATE signals SET status='CLOSED', exit_ts=?, exit_price=?, net_ret=?, result=?, graded_at=?, brier=?,
                         mfe=?, mae=? WHERE sig_id=?""",
                      (ets, epx, round(net, 5), res, now_iso, round(brier, 5), round(mfe, 5), round(mae, 5), sig_id))
        icon, vname = VENUE_META.get(venue, ("", venue))
        res_txt = HOW_TXT.get(how, RESULT_NAME.get(res, res))
        if how == "time":
            res_txt = f"⏱ 보유기간({HOLD_TEXT.get(venue, '')}) 만기 청산"
        cd = f"\n• 보호조치: 동일 종목 <b>{SL_COOLDOWN_HOURS}시간 재진입 쿨다운</b>" if how in ("sl", "gap_sl") else ""
        if WATCH_ENABLE and _is_watched(sig_id):
            continue                                     # V1.7: 동행 모드가 매도 판단을 알리므로 고정 규칙 결과 알림은 생략 (채점·학습은 그대로)
        tag = review_tag(res, mfe, mae, venue)
        rv = f"\n• 복기: 최고 {mfe*100:+.1f}% · 최저 {mae*100:+.1f}%" + (f" → <b>{tag}</b>" if tag else "")
        send_telegram(
            f"📢 <b>스윙 시그널 최종 결과</b>\n{icon} {vname} · <b>{html.escape(fmt_symbol(venue, symbol))}</b>\n"
            f"• 전략: {SETUP_NAME.get(setup, setup)}\n• 결과: <b>{res_txt}</b> ({net*100:+.2f}% 수수료 차감)\n"
            f"• 포착가 {fmt_price(venue, entry_price)} → 청산가 {fmt_price(venue, epx)}{rv}{cd}")
    CAL_CACHE["ts"] = 0.0
    STAT_CACHE["ts"] = 0.0
    autotune_run()
    learn_features()


# ============================================================
# 6-1. V1.6 과거봉 채우기 + 과거 재현 학습
# ============================================================
BOOT = {"state": "대기", "detail": {}, "done": False}


def _bars_count(venue: str, symbol: str) -> int:
    with db() as c:
        return c.execute("SELECT COUNT(*) FROM candles WHERE venue=? AND symbol=?", (venue, symbol)).fetchone()[0]


def backfill_venue(venue: str) -> int:
    """업비트·국내만 (미국은 첫 수집에 120봉이 같이 옴). 이미 충분히 있는 종목은 건너뜀."""
    if venue == "us_stock":
        return 0
    ad = ADAPTERS[venue]
    try:
        symbols = ad.get_symbols()
    except Exception as e:
        note_error(f"{venue} 채우기 목록", e)
        return 0
    need = int(UPBIT_BOOT_BARS * 0.9) if venue == "upbit" else BOOT_MIN_BARS   # 업비트는 첫 수집에 이미 199봉이 있음
    n = 0
    for sym in symbols:
        if _bars_count(venue, sym) >= need:
            continue
        try:
            n += ad.backfill(sym, UPBIT_BOOT_BARS if venue == "upbit" else KR_BOOT_DAYS)
        except Exception as e:
            note_error(f"{venue} {sym} 채우기", e)
    return n


def replay_venue(venue: str) -> dict:
    """저장된 과거봉으로 실시간과 똑같은 규칙(지표·상대강도·시장흐름·후보·차단)을 시간 순서대로 재현하고
       익절·손절·만기를 채점해 그림자 표본으로 저장. 같은 종목·전략은 앞 기록이 끝나야 다음 기록(실시간과 동일)."""
    bench_sym = BENCH[venue]
    hold = HOLD_BARS.get(venue, 72)
    with db() as c:
        syms = [r[0] for r in c.execute("SELECT DISTINCT symbol FROM candles WHERE venue=?", (venue,)).fetchall()]
    data = {s: load_candles(venue, s, limit=3000) for s in syms}
    data = {s: r for s, r in data.items() if len(r) >= 30 + hold}
    if not data:
        return {"n": 0}
    idx = {s: {row[0]: i for i, row in enumerate(r)} for s, r in data.items()}
    bench = data.get(bench_sym) or load_candles(venue, bench_sym, limit=3000)
    bench_ts = [r[0] for r in bench]
    all_ts = sorted({row[0] for r in data.values() for row in r})
    busy = {}
    out, vout, cnt = [], [], defaultdict(int)
    for ts in all_ts:
        sl = {}
        for s, r in data.items():
            i = idx[s].get(ts)
            if i is not None and i >= 29:
                sl[s] = (i, r[max(0, i - 219):i + 1])
        if not sl:
            continue
        rs_map = compute_cross_sectional_rs({s: v[1] for s, v in sl.items()}, bench_sym)
        bi = bisect.bisect_right(bench_ts, ts)
        bench_z = market_regime_z(bench[max(0, bi - 220):bi]) if bi else 0.0
        for s, (i, rows) in sl.items():
            if s == bench_sym and venue != "upbit":
                continue
            full = data[s]
            if len(full) - 1 - i < hold:                 # 보유기간 끝까지 봉이 없으면 채점 불가 → 제외
                continue
            rs_z, vol_z = rs_map.get(s, (0.0, 0.0))
            feat = extract_features(rows, rs_z, vol_z, bench_z, venue)
            if not feat:
                continue
            for cnd in scan_symbol_candidates(venue, s, feat, include_veto=True):
                key = (s, cnd["setup"], bool(cnd.get("vetoed")))
                if busy.get(key, -1) >= i:
                    continue
                res, net, ets, epx, mfe, mae, _how = grade_triple_barrier(full[i + 1:], feat["close"], venue)
                if not res:
                    continue
                if cnd.get("vetoed"):
                    busy[key] = idx[s].get(ets, i + hold)
                    vout.append((f"{venue}|{s}|{cnd['setup']}|{ts}", venue, s, cnd["setup"], ts,
                                 ",".join(cnd["holistic"]["veto_why"]), res, round(net, 5)))
                    continue
                busy[key] = idx[s].get(ets, i + hold)
                out.append((f"{venue}|{s}|{cnd['setup']}|{ts}", venue, s, "LONG", cnd["setup"], ts, feat["close"], cnd["raw_prob"],
                            json.dumps(feat), "CLOSED", ets, epx, round(net, 5), res, ets, round(mfe, 5), round(mae, 5)))   # 채점 시각 = 실제 청산 시각
                cnt[res] += 1
    if out:
        with db() as c:
            c.executemany("""INSERT OR IGNORE INTO shadow_signals
                             (sig_id, venue, symbol, side, setup, entry_ts, entry_price, raw_prob, feat_json, status,
                              exit_ts, exit_price, net_ret, result, graded_at, mfe, mae)
                             VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)""", out)
    if vout:
        with db() as c:
            c.executemany("INSERT OR IGNORE INTO veto_audit VALUES(?,?,?,?,?,?,?,?)", vout)
    return {"n": len(out), "W": cnt["W"], "L": cnt["L"], "T": cnt["T"], "symbols": len(data), "veto": len(vout)}


def boot_learning():
    """첫 스캔이 끝난 뒤(미국 120봉 확보) → 업비트·국내 과거봉 채우기 → 3개 시장 재현 학습 → 보정·보류·기법 학습 갱신"""
    if not BOOT_ENABLE:
        BOOT["state"] = "꺼짐"
        return
    t_wait = time.time()
    while STATE["scan_count"] < 1 and time.time() - t_wait < 3600:
        time.sleep(10)
    t0 = time.time()
    for v in VENUES:
        BOOT["state"] = f"{VENUE_META[v][1]} 과거봉 채우는 중"
        try:
            BOOT["detail"].setdefault(v, {})["bars"] = backfill_venue(v)
        except Exception as e:
            note_error(f"{v} 과거봉", e)
    lines = []
    for v in VENUES:
        BOOT["state"] = f"{VENUE_META[v][1]} 과거 재현 중"
        try:
            r = replay_venue(v)
        except Exception as e:
            note_error(f"{v} 재현 학습", e)
            logger.exception("replay error")
            r = {"n": 0}
        BOOT["detail"].setdefault(v, {}).update(r)
        if r.get("n"):
            lines.append(f"• {VENUE_META[v][1]}: {r['n']}건 (익절 {r['W']} / 손절선 {r['L']} / 만기 {r['T']}) · {r['symbols']}종목"
                         + (f" · 차단 검증 {r['veto']}건" if r.get("veto") else ""))
        else:
            lines.append(f"• {VENUE_META[v][1]}: 재현할 과거봉 부족")
    CAL_CACHE["ts"] = 0.0
    STAT_CACHE["ts"] = 0.0
    try:
        autotune_run()
        learn_features(force=True)
    except Exception as e:
        note_error("재현 후 학습", e)
    BOOT.update({"state": f"완료 ({int(time.time() - t0)}초)", "done": True})
    send_telegram("🧪 <b>과거 재현 학습 완료</b>\n" + "\n".join(lines)
                  + f"\n• 확률 보정·자동 보류·기법 학습에 바로 반영 · /학습 /보류 /복기 로 확인")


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
        f"• 과거 재현 학습: {BOOT['state']}",
        f"• 실시간 동행: {'켜짐' if WATCH_ENABLE else '꺼짐'} · 마지막 확인 {WATCH_STATS['last'] or '-'} · 오류 {WATCH_STATS['err']}",
        f"• ⚡ 실시간 진입: {'켜짐' if RT_ENABLE else '꺼짐'} · 마지막 확인 {RT_STATS['last'] or '-'} · 발송 {RT_STATS['sent']} · 오류 {RT_STATS['err']}",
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
        r = RT_STATS["venues"].get(v)
        if r:
            lines.append(f"• ⚡ 실시간({r['time']}): 종목 {r['symbols']} → 후보 {r['cands']} → 1분 확인 통과 {r['confirmed']} → 기준 통과 {r['passed']} → 발송 {r['sent']} ({r['secs']}초)")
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
        lines.append("\n📐 <b>전략별 결과 분포 (익절/손절선/만기)</b>")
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
                     f"  진입 {fmt_price(v, ep)}{now_txt}\n  1차 {fmt_price(v, tp1 or ep * (1 + tp1_of(v)))} | 목표 {fmt_price(v, tp)} | 손절 {fmt_price(v, sl)}")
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
        lines.append(f"• {VENUE_META[v][1]}: 익절 {a['W']} · 손절선 {a['L']} · 만기 {a['T']} (익절률 {a['W']/n*100:.1f}%) 평균 {a['sum']/n*100:+.2f}%/건")
    s = build_daily_summary()
    if s:
        lines.append("\n" + s)
    return "\n".join(lines)


def build_daily_summary():
    cutoff = (datetime.now(UTC) - timedelta(days=14)).isoformat()
    with db() as c:
        rows = c.execute("""SELECT venue, setup, COUNT(*), SUM(result='W'), SUM(result='L'), SUM(result='T'), AVG(net_ret)
                            FROM shadow_signals WHERE result IN ('W','L','T') AND graded_at>=? GROUP BY venue, setup""", (cutoff,)).fetchall()
    lines = ["📊 <b>최근 14일 전체 후보 추적 성적 (익절/손절선/만기)</b>"]
    for v, st, n, w, l, t, avg in rows:
        if n >= 3:
            lines.append(f"• {VENUE_META[v][1]} {SETUP_NAME.get(st, st)}: {w}/{l}/{t} · 평균 {(avg or 0)*100:+.2f}%/건")
    return "\n".join(lines) if len(lines) > 1 else None


def build_review_reply() -> str:
    """V1.6 복기: 전략별 털림·아슬 비율 + 익절·손절 폭 시뮬레이션 (최근 PERF_DAYS일 그림자 표본)"""
    cutoff = (datetime.now(UTC) - timedelta(days=PERF_DAYS)).isoformat()
    with db() as c:
        rows = c.execute("""SELECT venue, setup, symbol, entry_ts, entry_price, result, net_ret, mfe, mae FROM shadow_signals
                            WHERE result IN ('W','L','T') AND graded_at>=? AND mfe IS NOT NULL
                            ORDER BY entry_ts DESC""", (cutoff,)).fetchall()
    if not rows:
        return "🔎 아직 복기할 기록이 없습니다. (과거 재현 학습이 끝나면 바로 생깁니다)"
    by = defaultdict(list)
    for r in rows:
        by[(r[0], r[1])].append(r)
    lines = [f"🔎 <b>복기 (최근 {PERF_DAYS}일 전체 후보)</b>",
             f"🔒/😤 = 손절선 청산 전 1차 익절가(목표의 {TP1_RATIO*100:.0f}%)까지 갔던 건 · 🍀아슬 = 손절폭의 2/3까지 밀렸다 익절",
             "운용: " + ("1차 반익절" + (" + 본절" if BE_AFTER_TP1 else "") if PARTIAL_TP1 else "전량 목표·손절")]
    for (v, st), arr in sorted(by.items()):
        n = len(arr)
        if n < 10:
            continue
        L = [r for r in arr if r[5] == "L"]
        W = [r for r in arr if r[5] == "W"]
        T = [r for r in arr if r[5] == "T"]
        shaken = sum(1 for r in L if r[7] >= tp1_of(v))
        close = sum(1 for r in W if r[8] <= -sl_of(v) * 0.67)
        avg = sum(r[6] for r in arr) / n
        gap_l = [r[6] for r in L if r[6] < -sl_of(v) - FEE_SLIPPAGE.get(v, 0.0015) - 0.001]
        be_n = sum(1 for r in L if r[6] > -0.01)
        lines.append(f"\n{VENUE_META.get(v, ('', v))[0]} <b>{VENUE_META.get(v, ('', v))[1]} {SETUP_NAME.get(st, st)}</b> · {n}건 · 평균 {avg*100:+.2f}%")
        lines.append(f"• 익절 {len(W)} (🍀{close}) · 손절선 청산 {len(L)} ({'🔒' if PARTIAL_TP1 else '😤'}{shaken}"
                     + (f", 본절 {be_n}" if be_n else "") + f") · 만기 {len(T)}"
                     + (f" · 만기 중 최고 평균 {sum(r[7] for r in T)/len(T)*100:+.1f}%" if T else ""))
        if gap_l:
            lines.append(f"• 갭 손절 {len(gap_l)}건 (평균 {sum(gap_l)/len(gap_l)*100:+.1f}%)")
        if n >= 60:
            best = tp_sl_grid(v, arr[:400])
            if best:
                (btp, bsl, bavg), cur, plans = best
                lines.append("• 운용 비교: " + " · ".join(f"{k} {x*100:+.2f}%" for k, x in plans))
                if btp == tp_of(v) and bsl == sl_of(v):
                    lines.append(f"• 익절·손절 폭: 지금 설정(+{tp_of(v)*100:.0f}/-{sl_of(v)*100:.1f})이 가장 좋음")
                else:
                    lines.append(f"• 익절·손절 폭 시뮬: +{btp*100:.0f}/-{bsl*100:.1f}이면 평균 {bavg*100:+.2f}% (지금 {cur*100:+.2f}%)")
    lines += veto_audit_lines()
    return "\n".join(lines)


VETO_KO = {"relative_strength": "상대강도 약세", "volume_flow": "거래량 부족", "market_regime": "시장 급락",
           "trend": "장기 추세 역행", "money_flow": "자금흐름 과열", "reach": "목표가 너무 멂"}


def veto_audit_lines() -> list:
    """차단된 후보의 실제 성적 vs 통과 후보 성적 (과거 재현 기준). 차단이 손해면 ⚠️"""
    with db() as c:
        vrows = c.execute("SELECT venue, setup, why, net_ret FROM veto_audit WHERE result IS NOT NULL").fetchall()
        prow = dict(((v, st), (n, a)) for v, st, n, a in c.execute(
            "SELECT venue, setup, COUNT(*), AVG(net_ret) FROM shadow_signals WHERE result IN ('W','L','T') GROUP BY venue, setup").fetchall())
    if not vrows:
        return []
    out = ["\n🚧 <b>차단 규칙 검증</b> (차단된 후보를 그냥 샀다면)"]
    by = defaultdict(list)
    for v, st, why, net in vrows:
        for w in (why or "").split(","):
            if w:
                by[(v, w)].append(net)
    for (v, w), arr in sorted(by.items(), key=lambda kv: -len(kv[1])):
        if len(arr) < 15:
            continue
        mu = sum(arr) / len(arr)
        base = [a for (vv, _st), (n, a) in prow.items() if vv == v and a is not None]
        pav = sum(base) / len(base) if base else 0.0
        sd = math.sqrt(sum((x - mu) ** 2 for x in arr) / max(len(arr) - 1, 1))
        lo = mu - 1.8 * sd / math.sqrt(len(arr))
        flag = " ⚠️ 차단이 오히려 손해" if lo > pav else (" ✅ 차단 효과" if mu < pav else "")
        out.append(f"• {VENUE_META.get(v, ('', v))[1]} {VETO_KO.get(w, w)}: {len(arr)}건 평균 {mu*100:+.2f}% (통과 {pav*100:+.2f}%){flag}")
    return out if len(out) > 1 else []


def tp_sl_grid(venue: str, arr: list):
    """같은 진입들을 익절·손절 폭만 바꿔 다시 채점 → (가장 좋은 (tp, sl, 평균), 지금 설정 평균)"""
    paths = []
    for r in arr:
        fut = load_candles_after(venue, r[2], r[3])
        if len(fut) >= HOLD_BARS.get(venue, 72):         # 보유기간 전체가 있는 것만 (폭을 바꿔도 공정하게 비교)
            paths.append((fut, float(r[4])))
    if len(paths) < 40:
        return None
    res = {}
    gtp, gsl = GRID_BY.get(venue, (GRID_TP, GRID_SL))
    gtp, gsl = sorted(set(gtp) | {tp_of(venue)}), sorted(set(gsl) | {sl_of(venue)})
    for tp in gtp:
        for sl in gsl:
            vals = [grade_triple_barrier(f, e, venue, tp, sl) for f, e in paths]
            vals = [x[1] for x in vals if x[0]]
            if vals:
                res[(tp, sl)] = sum(vals) / len(vals)
    if not res:
        return None
    (btp, bsl), bavg = max(res.items(), key=lambda kv: kv[1])
    plans = []
    for name, pl in (("전량", (False, False)), ("반익절", (True, False)), ("반익절+본절", (True, True))):
        vals = [grade_triple_barrier(f, e, venue, plan=pl) for f, e in paths]
        vals = [x[1] for x in vals if x[0]]
        if vals:
            plans.append((name, sum(vals) / len(vals)))
    return (btp, bsl, bavg), res.get((tp_of(venue), sl_of(venue)), 0.0), plans


def build_mix_reply() -> str:
    """V1.6 쏠림 점검: 최근 30일 실제 발송 알림의 시장·전략·등급 비율과 성적"""
    cutoff = (datetime.now(UTC) - timedelta(days=30)).isoformat()
    with db() as c:
        rows = c.execute("SELECT venue, setup, tier, result, net_ret FROM signals WHERE entry_ts>=?", (cutoff,)).fetchall()
    if not rows:
        return "🧩 최근 30일 발송한 알림이 없습니다."
    n = len(rows)
    lines = [f"🧩 <b>쏠림 점검 (최근 30일 발송 {n}건)</b>"]
    for title, ix, name in (("시장", 0, lambda k: VENUE_META.get(k, ("", k))[1]),
                            ("전략", 1, lambda k: SETUP_NAME.get(k, k)),
                            ("등급", 2, lambda k: f"{k}등급")):
        g = defaultdict(list)
        for r in rows:
            g[r[ix]].append(r)
        lines.append(f"\n<b>{title}</b>")
        for k, arr in sorted(g.items(), key=lambda kv: -len(kv[1])):
            done = [r for r in arr if r[3] in ("W", "L", "T")]
            perf = (f" · 익절 {sum(1 for r in done if r[3]=='W')}/{len(done)} · 평균 {sum(r[4] or 0 for r in done)/len(done)*100:+.2f}%"
                    if done else " · 채점 전")
            lines.append(f"• {name(k)}: {len(arr)}건 ({len(arr)/n*100:.0f}%){perf}")
    cnt = defaultdict(int)
    for r in rows:
        cnt[r[0]] += 1
    top = max(cnt, key=cnt.get)
    share = cnt[top] / n
    if share >= 0.7 and len(VENUES) > 1:
        lines.append(f"\n⚠️ {VENUE_META.get(top, ('', top))[1]}에 {share*100:.0f}% 쏠림 — 다른 시장 후보가 기준을 못 넘는 중")
    return "\n".join(lines)


HELP_TXT = ("🧭 <b>명령어</b>\n"
            "• /상태 — 봇 가동·스캔·텔레그램·API 상태 한눈에\n"
            "• /시장 — 업비트·국내·미국 시장별 상세\n"
            "• /추적 — 추적 중인 알림 (현재가 포함)\n"
            "• /성적 — 익절·손절·만기 누적 성적\n"
            "• /보류 — 자동 보류된 전략\n"
            "• /학습 — 기법 자동 학습 현황\n"
            "• /복기 — 털림·아슬·갭 손절, 익절·손절 폭 시뮬\n"
            "• /쏠림 — 시장·전략·등급별 발송 비율과 성적\n"
            "• /동행 — 따라가는 종목의 지금 판단(대기·매도)\n"
            "• /감시 종목 [매수가] — 직접 산 종목도 1분마다 따라가기\n"
            "• /감시해제 종목 — 따라가기 중단\n"
            "• /분석 종목 — 사세요·지켜보기·사지 마세요 판단 (그냥 '삼성전자', 'BTC 사?'처럼 보내도 됨)\n"
            "• 샀다 [매수가] — 방금 '사세요' 받은 종목 동행 시작 (예: 샀다 · 샀다 71000 · BTC 샀다)\n"
            "• /실시간 — 실시간 진입 단계 현황 (후보→확인→통과)\n"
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
                    elif cmd in ("/복기", "/review"):
                        send_telegram(build_review_reply())
                    elif cmd in ("/쏠림", "/mix"):
                        send_telegram(build_mix_reply())
                    elif cmd in ("/동행", "/watch"):
                        send_telegram(build_watch_reply())
                    elif cmd in ("/감시해제", "/unwatch"):
                        send_telegram(cmd_watch_del(text))
                    elif cmd in ("/감시", "/add"):
                        send_telegram(cmd_watch_add(text))
                    elif cmd in ("/급등", "/surge"):
                        send_telegram(build_surge_reply())
                    elif cmd in ("/실시간", "/rt"):
                        send_telegram(build_rt_reply())
                    elif cmd in ("/테스트", "/test"):
                        send_telegram(f"🔔 알림 테스트 정상 ({datetime.now(KST).strftime('%H:%M:%S')})\n발송 대기 {TG_Q.qsize()}건 · 누적 발송 {TG_STATS['sent']}건")
                    elif cmd in ("/도움", "/help", "/start"):
                        send_telegram(HELP_TXT)
                    elif cmd in ("/분석", "/ask", "/사"):
                        ask_handle(text)
                    elif not text.startswith("/"):
                        if not bought_handle(text):      # V1.8: "샀다" → 동행 시작
                            ask_handle(text)             # V1.8: 종목만 보내도 분석 ("삼성전자", "BTC 사?")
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
    if sig.get("rt_why"):
        learn += f"\n⚡ 실시간 확인: {html.escape(sig['rt_why'])}"
    return (
        f"🎯 <b>{'⚡실시간 ' if sig.get('rt_why') else ''}매수 [{sig['tier']}등급]</b>"
        + (f" · 사셨으면 <b>샀다</b> (또는 '{html.escape(sig['symbol'].split('/')[0])} 샀다 매수가') → 1분마다 동행\n" if WATCH_ENABLE else "\n") +
        f"{icon} {vname} · <b>{html.escape(fmt_symbol(v, sig['symbol']))}</b>\n"
        f"• 전략: {SETUP_NAME.get(sig['setup'], sig['setup'])}\n"
        f"• 기준가: <b>{fmt_price(v, sig['entry_price'])}</b>\n"
        f"• 진입 허용: <b>{fmt_price(v, sig['min_entry_price'])} ~ {fmt_price(v, sig['max_entry_price'])}</b>"
        f" (초과 시 추격 금지)\n"
        f"• 유효: <b>{sig['valid_until']} KST까지</b>\n"
        f"• 1차 반익절: <b>{fmt_price(v, sig['tp1_price'])}</b> (+{tp1_of(v)*100:.1f}%)"
        + (" → 동행 중이면 흐름 보고 <b>대기/절반 매도</b> 알림\n" if WATCH_ENABLE
           else (" → 남은 절반 손절선을 <b>매수가로</b>\n" if PARTIAL_TP1 and BE_AFTER_TP1 else "\n")) +
        f"• 최종 익절: <b>{fmt_price(v, sig['tp_price'])}</b> (+{tp_of(v)*100:.1f}%)" + (" → 동행 중이면 추세 강할 때 대기 알림\n" if WATCH_ENABLE else "\n") +
        f"• 손절: <b>{fmt_price(v, sig['sl_price'])}</b> (-{sl_of(v)*100:.1f}%)\n"
        f"• 최대 보유: {HOLD_TEXT.get(v, '')}\n"
        f"• 익절 도달 확률: <b>{sig['cal_prob']*100:.1f}%</b> · 건당 순기대값 {sig['ev']*100:+.2f}%\n"
        f"• 권장 비중: <b>자금의 {sig.get('kelly', 0)*100:.0f}%</b> (1/4 켈리, 최대 {KELLY_CAP*100:.0f}%)\n\n"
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
    RT_SYMS[venue] = list(symbols)                       # V1.9: 실시간 진입 단계가 같은 종목 목록을 씀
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


def open_symbols(venue: str) -> list:
    with db() as c:
        return [r[0] for r in c.execute("SELECT symbol FROM signals WHERE venue=? AND status='OPEN'", (venue,)).fetchall()]


def ret_corr(venue: str, a: str, b: str, n: int = 48) -> float:
    """V1.6: 최근 n봉 1시간 수익률 상관계수 (같은 시각 봉끼리 맞춰서). 겹치는 봉 30개 미만이면 0"""
    ra = {r[0]: r[4] for r in load_candles(venue, a, n + 1)}
    rb = {r[0]: r[4] for r in load_candles(venue, b, n + 1)}
    ts = sorted(set(ra) & set(rb))
    if len(ts) < 31:
        return 0.0
    xa = np.diff(np.log(np.maximum([ra[t] for t in ts], 1e-12)))
    xb = np.diff(np.log(np.maximum([rb[t] for t in ts], 1e-12)))
    if np.std(xa) == 0 or np.std(xb) == 0:
        return 0.0
    return float(np.corrcoef(xa, xb)[0, 1])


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
    picked = []
    for c in valid:                                      # V1.6 분산: 시장당 최대 N건 + 상관 높은 종목 1건만
        if len(picked) >= MAX_SIGNALS_PER_SCAN:
            break
        with db() as conn:
            if conn.execute("SELECT 1 FROM signals WHERE sig_id=?", (c["sig_id"],)).fetchone():
                continue
        if sum(1 for p in picked if p["venue"] == c["venue"]) >= MAX_PER_VENUE_SCAN:
            c["skip"] = "시장당 한도"
            continue
        peers = [p["symbol"] for p in picked if p["venue"] == c["venue"]] + open_symbols(c["venue"])
        hit = next((p for p in peers if p != c["symbol"] and ret_corr(c["venue"], c["symbol"], p) >= CORR_MAX), None)
        if hit:
            c["skip"] = f"{fmt_symbol(c['venue'], hit)}와 상관 높음"
            continue
        live_p = ADAPTERS[c["venue"]].fetch_live_price(c["symbol"]) or c["candle_close"]
        drift = (live_p - c["candle_close"]) / c["candle_close"]
        if drift > MAX_CHASE_PCT or drift < -MAX_DROP_PCT:   # 가격 이탈은 자리를 차지하지 않고 다음 후보로
            drift_n[c["venue"]] += 1
            continue
        c["live_p"] = live_p
        picked.append(c)
    for c in picked:
        live_p = c["live_p"]
        c.update({
            "entry_price": live_p, "max_entry_price": live_p * (1 + MAX_CHASE_PCT), "min_entry_price": live_p * (1 - MAX_DROP_PCT),
            "tp1_price": live_p * (1 + tp1_of(c["venue"])), "tp_price": live_p * (1 + tp_of(c["venue"])), "sl_price": live_p * (1 - sl_of(c["venue"])),
            "valid_until": (datetime.now(KST) + timedelta(minutes=SIGNAL_VALID_MINS)).strftime("%H:%M"),
            "kelly": kelly_weight(c["venue"], c["setup"], c["cal_prob"]),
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
        set_last_ctx(c["venue"], c["symbol"], c["entry_price"], c["setup"], c["sig_id"])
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
    s = build_daily_summary() if HOURLY_ENABLE else None
    if s:
        send_telegram(s)


# ============================================================
# 10. 웹 상태 확인
# ============================================================
@app.route("/")
def index():
    return f"{VERSION} running · /health /status /surge /performance /autotune /learn"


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
        "recent_errors": list(STATE["errors"]), "surge": surge_status_json(),
        "config": {"top_n": {"upbit": CRYPTO_TOP_N, "kr_stock": KR_TOP_N, "us_stock": US_TOP_N}, "hold_bars": HOLD_BARS,
                   "tp": TP_V, "sl": SL_V, "min_ev": MIN_NET_EV, "rt": RT_ENABLE},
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
    send_telegram(startup_message() if not HOURLY_ENABLE else
        f"🟢 <b>퀀트 스윙 봇 가동 ({VERSION})</b>\n"
        f"• 감시: 업비트 상위{CRYPTO_TOP_N} · 국내 상위{KR_TOP_N} · 미국 상위{US_TOP_N} (거래대금, ETF 제외)\n"
        f"• 전략: 과매도 반등 · 거래량 돌파 · 변동성 수축 돌파\n"
        f"• 목표/손절: 코인 +{TP_V['upbit']*100:.0f}/-{SL_V['upbit']*100:.1f}% · 주식 +{TP_V['kr_stock']*100:.0f}/-{SL_V['kr_stock']*100:.1f}% · 최대 3일(주식 거래일)\n"
        f"• ⚡ 실시간 진입: 진행 중인 1시간봉 + 1분 흐름으로 즉시 판단 ({'켜짐' if RT_ENABLE else '꺼짐'})\n"
        f"• 한국투자 API: {tok}\n• 분산: 한 번에 시장당 {MAX_PER_VENUE_SCAN}건, 상관 {CORR_MAX:.2f}↑ 종목은 1건\n"
        f"• 과거 재현 학습: 첫 스캔 후 자동 시작 (끝나면 알림)\n"
        f"• 실시간 동행: '샀다' 보낸 종목을 1분마다 따라가며 대기·매도 판단 알림 (/동행 /감시)\n"
        f"• 종목 물어보기: 종목만 보내면 사세요/사지 마세요 판단 (예: 삼성전자, BTC 사?)\n"
        f"• 명령어: /분석 /상태 /시장 /동행 /감시 /추적 /성적 /보류 /학습 /복기 /쏠림 /테스트")
    while not HOURLY_ENABLE:                                 # V2.0: 1시간봉 스캔·채점·재현 학습은 끔 (급등 엔진이 대신 일함)
        time.sleep(1800)
        try:
            surge_tune()
        except Exception as e:
            note_error("급등 튜닝", e)
        try:
            surge_learn()
        except Exception as e:
            note_error("급등 학습", e)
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
    if HOURLY_ENABLE:
        threading.Thread(target=boot_learning, daemon=True, name="boot-learning").start()
        threading.Thread(target=rt_loop, daemon=True, name="realtime").start()
    threading.Thread(target=watch_loop, daemon=True, name="watch").start()
    threading.Thread(target=guard_loop, daemon=True, name="guard").start()
    for i, v in enumerate(VENUES):
        threading.Thread(target=surge_loop, args=(v, 12 + 4 * i), daemon=True, name=f"surge-{v}").start()


# ============================================================
# 12. V1.7 실시간 동행 모드: 신호 종목을 1분마다 따라가며 "대기 / 절반 매도 / 매도" 판단
#   - 고정 규칙(+5%·+10%·-4.5%)을 그대로 따르지 않고, 1분봉 흐름을 보고 판단
#     · 흐름 강함(1분 EMA9>EMA21, 15분 상승) → 1차·목표가에 와도 "더 오를 수 있으니 대기"
#     · 고점 대비 일정폭(변동성 비례) 밀리면 → "다 올랐다, 매도" (반익절 후에는 최소 본전 보호)
#     · 과열(1분 RSI 80↑ + 거래량 폭증 + 윗꼬리·음봉 반전) → "과열, 매도"
#     · 진입 30분 뒤에도 -2.5% 아래 + 흐름 약함 → "아니다 싶으면 매도" (손절선 전에 빠져나오기)
#     · -4.5% 손절선, 보유기간 만기는 그대로
#   - 판단이 바뀔 때만 알림 (같은 말 반복 안 함), /동행 으로 언제든 현재 판단 확인
#   - /감시 종목 [매수가] 로 직접 산 종목도 추가 가능, /감시해제 종목
#   - 동행 판단으로 끝낸 수익과 고정 규칙 수익을 /동행 에서 비교 (어느 쪽이 나은지 검증)
# ============================================================
WATCH_ENABLE = os.getenv("WATCH_ENABLE", "1") == "1"
WATCH_EVERY = int(os.getenv("WATCH_EVERY", "20"))
THESIS_K = float(os.getenv("THESIS_K", "0.55"))                # V1.9: 손절폭의 이 비율만큼 밀리고 흐름 약하면 조기 매도
TRAIL_START_K = float(os.getenv("TRAIL_START_K", "0.6"))        # 고점 수익이 1차 목표의 이 비율을 넘으면 추적 매도선 가동
TRAIL_MIN_K = float(os.getenv("TRAIL_MIN_K", "0.33"))           # 추적 폭 하한·상한은 손절폭에 비례
TRAIL_MAX_K = float(os.getenv("TRAIL_MAX_K", "0.90"))
THESIS_MIN_MINS = int(os.getenv("THESIS_MIN_MINS", "30"))
TRAIL_START = float(os.getenv("TRAIL_START", "0.03"))          # 고점 수익이 이만큼 넘으면 추적 매도선 가동
TRAIL_K = float(os.getenv("TRAIL_K", "2.5"))                   # 추적 폭 = 1시간 변동성 × K
TRAIL_MIN, TRAIL_MAX = float(os.getenv("TRAIL_MIN", "0.015")), float(os.getenv("TRAIL_MAX", "0.04"))
WATCH_MSG_GAP = int(os.getenv("WATCH_MSG_GAP", "600"))         # 같은 종목 대기 계열 알림 최소 간격(초)
WATCH_STATS = {"loops": 0, "last": None, "err": 0}


def init_watch_db():
    with db() as c:
        c.execute("""CREATE TABLE IF NOT EXISTS watch(
            wid TEXT PRIMARY KEY, venue TEXT, symbol TEXT, setup TEXT, source TEXT, entry_price REAL, start_ts REAL,
            peak REAL, half INTEGER DEFAULT 0, half_px REAL, state TEXT, advice TEXT, advice_ts REAL,
            closed INTEGER DEFAULT 0, exit_px REAL, exit_ret REAL, exit_why TEXT, closed_ts REAL)""")
        wcols = {r[1] for r in c.execute("PRAGMA table_info(watch)").fetchall()}
        for col, ctype in (("kind", "TEXT"), ("stop_pct", "REAL"), ("feat_json", "TEXT"), ("path_json", "TEXT"), ("mae", "REAL"), ("mfe", "REAL"), ("post_done", "INTEGER"), ("bought", "INTEGER")):
            if col not in wcols:
                c.execute(f"ALTER TABLE watch ADD COLUMN {col} {ctype}")
        c.execute("CREATE INDEX IF NOT EXISTS idx_watch_open ON watch(closed, venue)")


def watch_add(venue: str, symbol: str, entry_price: float, setup: str = "", source: str = "signal", wid: str = None,
              kind: str = "", stop_pct: float = None, feat: dict = None):
    wid = wid or f"{source}|{venue}|{symbol}|{int(time.time())}"
    with db() as c:
        c.execute("""INSERT OR IGNORE INTO watch(wid, venue, symbol, setup, source, entry_price, start_ts, peak, state, advice, advice_ts, kind, stop_pct, feat_json)
                     VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?,?)""",
                  (wid, venue, symbol, setup, source, float(entry_price), time.time(), float(entry_price), "new", "", 0.0, kind, stop_pct,
                   json.dumps(feat) if feat else None))
    return wid


# ---------- 1분봉 ----------
def _fetch_minutes(venue: str, symbol: str, n: int = 60) -> list:
    """[(epoch초, o, h, l, c, v)] 오래된 순. 진행 중인 봉 포함 (현재가 판단용)"""
    ad = ADAPTERS[venue]
    if venue == "upbit":
        if not ad.ex:
            return []
        raw = ad.ex.fetch_ohlcv(symbol, timeframe="1m", limit=n)
        return [(r[0] / 1000.0, float(r[1]), float(r[2]), float(r[3]), float(r[4]), float(r[5])) for r in raw]
    if venue == "kr_stock":
        now = datetime.now(KST)
        rows = ad._kr_minute_page(symbol, min(now, now.replace(hour=15, minute=30, second=0)).strftime("%H%M%S"))
        out = []
        today = now.strftime("%Y%m%d")
        for d, t, o, h, l, c, v in rows:
            if d != today:
                continue
            try:
                ts = datetime.strptime(d + t, "%Y%m%d%H%M%S").replace(tzinfo=KST).timestamp()
                out.append((ts, o, h, l, c, v))
            except Exception:
                continue
        return sorted(out)[-n:]
    cached = US_EXCD_CACHE.get(symbol)
    for excd in ([cached] if cached else []) + [e for e in ("NAS", "NYS", "AMS") if e != cached]:
        js = ad._get("/uapi/overseas-price/v1/quotations/inquire-time-itemchartprice", "HHDFS76950200",
                     {"AUTH": "", "EXCD": excd, "SYMB": symbol, "NMIN": "1", "PINC": "0", "NEXT": "",
                      "NREC": str(n), "FILL": "", "KEYB": ""})
        items = (js or {}).get("output2") or []
        if not items:
            continue
        US_EXCD_CACHE[symbol] = excd
        out = []
        for it in items:
            try:
                ts = datetime.strptime(f"{it['kymd']}{it['khms'][:4]}00", "%Y%m%d%H%M%S").replace(tzinfo=KST).timestamp()
                out.append((ts, float(it["open"]), float(it["high"]), float(it["low"]), float(it["last"]), float(it.get("evol") or 0)))
            except Exception:
                continue
        return sorted(out)[-n:]
    return []


def _is_watched(sig_id: str) -> bool:
    with db() as c:
        return c.execute("SELECT 1 FROM watch WHERE wid=?", (sig_id,)).fetchone() is not None


def watch_market_open(venue: str, now_kst: datetime) -> bool:
    """동행 확인 시간: 신호 스캔(장 시작 5분 뒤부터)보다 넓게 — 국내 09:00~15:20, 미국 09:30~16:00(현지), 코인 24시간"""
    if venue == "upbit":
        return True
    if venue == "kr_stock":
        hm = now_kst.hour * 100 + now_kst.minute
        return now_kst.weekday() < 5 and 900 <= hm <= 1520
    ny = now_kst.astimezone(NYT)
    hm = ny.hour * 100 + ny.minute
    return ny.weekday() < 5 and 930 <= hm <= 1600


def _ema(xs, n):
    k, e = 2.0 / (n + 1), xs[0]
    for x in xs[1:]:
        e = x * k + e * (1 - k)
    return e


def minute_read(bars: list) -> dict:
    """1분봉으로 지금 흐름 읽기"""
    cl = [b[4] for b in bars]
    p = cl[-1]
    lr = np.diff(np.log(np.maximum(cl, 1e-12)))
    sig_h = float(np.std(lr)) * math.sqrt(60) if len(lr) >= 10 else 0.01       # 1시간 변동성
    e9, e21 = _ema(cl[-30:], 9), _ema(cl[-30:], 21)
    m15 = p / cl[-16] - 1 if len(cl) >= 16 else 0.0
    d = np.diff(cl[-15:])
    g, l = float(np.mean(np.where(d > 0, d, 0))), float(np.mean(np.where(d < 0, -d, 0))) or 1e-12
    rsi = 100 - 100 / (1 + g / l)
    dp = np.diff(cl[-16:-1])                              # 반전 봉 직전까지의 RSI (과열 판단용)
    gp, lp = float(np.mean(np.where(dp > 0, dp, 0))), float(np.mean(np.where(dp < 0, -dp, 0))) or 1e-12
    rsi_prev = 100 - 100 / (1 + gp / lp)
    vols = [b[5] for b in bars]
    v5 = sum(vols[-5:]) / 5
    vbase = (sum(vols[:-5]) / max(len(vols) - 5, 1)) or 1e-9
    o, h, lo, c = bars[-1][1], bars[-1][2], bars[-1][3], bars[-1][4]
    rng = (h - lo) or 1e-12
    reversal = (c < o and (h - max(o, c)) / rng >= 0.4) or (len(bars) >= 2 and c < bars[-2][3])
    mom = "강" if (e9 > e21 and m15 > 0) else ("약" if (e9 < e21 and m15 < 0) else "중립")
    return {"p": p, "sig_h": sig_h, "mom": mom, "m15": m15, "rsi": rsi, "rsi_prev": rsi_prev, "vsurge": v5 / vbase, "reversal": reversal,
            "hi": max(b[2] for b in bars), "lo": min(b[3] for b in bars)}


# ---------- 판단 ----------
def watch_decide(w: dict, r: dict, now: float) -> tuple:
    """(행동, 이유) 행동: sell_all / sell_half / hold_up / hold / none  (V1.9: 목표·손절·추적폭을 시장별 값에 비례)"""
    if w.get("kind") == "surge":                          # V2.0: 급등 단타 청산 규칙
        return surge_exit(w, r, now)
    e, p, peak = w["entry_price"], r["p"], w["peak"]
    v = w["venue"]
    TP_, SL_, TP1_ = tp_of(v), sl_of(v), tp1_of(v)
    ret, peak_ret = p / e - 1, peak / e - 1
    mins = (now - w["start_ts"]) / 60.0
    trail = min(SL_ * TRAIL_MAX_K, max(SL_ * TRAIL_MIN_K, TRAIL_K * r["sig_h"]))
    trail_start = TP1_ * TRAIL_START_K
    if v == "upbit":
        expired = now - w["start_ts"] >= HOLD_BARS.get("upbit", 72) * 3600
    else:                                                # 주식: 거래일 3일 (주말 제외)
        d0 = datetime.fromtimestamp(w["start_ts"], KST).date()
        d1 = datetime.fromtimestamp(now, KST).date()
        expired = int(np.busday_count(d0, d1)) >= round(HOLD_BARS.get(v, 21) / 7)
    if ret <= -SL_:
        return "sell_all", f"손절선 -{SL_*100:.1f}% 이탈"
    if w["half"]:
        floor = max(e, peak * (1 - trail))
        if p <= floor:
            return "sell_all", ("본전까지 밀림 → 남은 절반 정리 (앞서 판 절반으로 수익 확보)" if p <= e
                                else f"고점 대비 -{trail*100:.1f}% 밀림 → 다 올랐다, 남은 절반 매도")
    elif peak_ret >= trail_start and p <= peak * (1 - trail):
        return "sell_all", (f"고점 +{peak_ret*100:.1f}%에서 -{trail*100:.1f}% 밀림 → 다 올랐다, 매도" if peak_ret >= TP1_
                            else f"+{peak_ret*100:.1f}%까지 갔다가 -{trail*100:.1f}% 꺾임 → 상승 끝, 매도")
    if ret >= TP_ * 0.3 and r["rsi_prev"] >= 80 and r["vsurge"] >= 3 and r["reversal"]:
        return "sell_all", f"과열 (1분 RSI {r['rsi_prev']:.0f}, 거래량 {r['vsurge']:.1f}배 급증 뒤 반전) → 매도"
    if mins >= THESIS_MIN_MINS and not w["half"] and ret <= -SL_ * THESIS_K and r["mom"] == "약":
        return "sell_all", f"{ret*100:+.1f}%에 흐름도 약함 → 아니다 싶으면 매도 (손절선 전에 정리)"
    if expired:
        return "sell_all", "보유기간 끝 → 정리"
    if ret >= TP_:
        if r["mom"] == "강":
            return "hold_up", f"목표 +{TP_*100:.0f}% 넘었지만 추세 강함 → 대기 (고점 -{trail*100:.1f}% 밀리면 매도)"
        return "sell_all", f"목표 +{TP_*100:.0f}% 도달, 추세 둔화 → 매도"
    if ret >= TP1_ and not w["half"]:
        if r["mom"] == "강":
            return "hold_up", f"+{ret*100:.1f}%, 상승 흐름 강함 → 더 오를 수 있으니 대기"
        if not PARTIAL_TP1:                                # V2.0: 반익절 없음 → 전량
            return "sell_all", f"+{ret*100:.1f}%, 흐름 둔화 → 매도"
        return "sell_half", f"+{ret*100:.1f}%, 흐름 둔화 → 절반 매도, 나머지는 본전 보호"
    if r["mom"] == "강" and ret > 0:
        return "hold", "상승 흐름 유지 → 대기"
    return "none", ""


def _watch_msg(w, act, why, r):
    if w.get("kind") == "surge":
        return _surge_watch_msg(w, act, why, r)
    v = w["venue"]
    icon = VENUE_META.get(v, ("", v))[0]
    head = {"sell_all": "🔴 <b>매도</b>", "sell_half": "🟡 <b>절반 매도</b>", "hold_up": "🟢 <b>대기 (더 오를 여지)</b>",
            "hold": "🟢 <b>대기</b>"}[act]
    if act == "sell_all" and r["p"] > w["entry_price"]:
        head = "💰 <b>매도 (수익 실현)</b>"
    ret = r["p"] / w["entry_price"] - 1
    src = "" if w["source"] == "signal" else " · 직접 등록"
    return (f"{head} {icon} <b>{html.escape(fmt_symbol(v, w['symbol']))}</b>{src}\n"
            f"• 현재 {fmt_price(v, r['p'])} ({ret*100:+.1f}%) · 매수가 {fmt_price(v, w['entry_price'])} · 고점 {(w['peak']/w['entry_price']-1)*100:+.1f}%\n"
            f"• 판단: {html.escape(why)}\n"
            f"• 흐름: {r['mom']} (15분 {r['m15']*100:+.1f}%, RSI {r['rsi']:.0f})")


def watch_tick():
    with db() as c:
        rows = c.execute("""SELECT wid, venue, symbol, setup, source, entry_price, start_ts, peak, half, half_px, state, advice, advice_ts, kind, stop_pct, bought
                            FROM watch WHERE closed=0""").fetchall()
    cols = ("wid", "venue", "symbol", "setup", "source", "entry_price", "start_ts", "peak", "half", "half_px", "state", "advice", "advice_ts", "kind", "stop_pct", "bought")
    now = time.time()
    now_kst = datetime.now(KST)
    for row in rows:
        w = dict(zip(cols, row))
        try:
            if not watch_market_open(w["venue"], now_kst):
                if w.get("kind") == "surge" and w["venue"] != "upbit" and now - w["start_ts"] > 6 * 3600:
                    with db() as c:                          # 장이 닫힌 채로 남은 급등 추적은 정리 (성적 집계 제외)
                        c.execute("UPDATE watch SET closed=1, exit_why='장 마감 후 자동 종료', closed_ts=? WHERE wid=?", (now, w["wid"]))
                continue
            bars = _fetch_minutes(w["venue"], w["symbol"], 60)
            bars = [b for b in bars if b[4] > 0]
            if not bars or now - bars[-1][0] > 600:         # 10분 넘게 새 봉 없음 → 휴장·거래정지·지연 데이터
                continue
            if len(bars) < 16:                               # 장 시작 직후: 흐름은 못 읽어도 손절선·갭은 확인
                p0 = bars[-1][4]
                if p0 / w["entry_price"] - 1 > -sl_of(w["venue"]):
                    continue
                bars = [bars[0]] * (16 - len(bars)) + bars
            r = minute_read(bars)
            r["bars"] = bars
            since = [b for b in bars if b[0] + 60 > w["start_ts"]]
            w["peak"] = max([w["peak"]] + [(b[4] if w.get("kind") == "surge" else b[2]) for b in since])   # 급등: 종가 기준 고점(윗꼬리 한 번에 속지 않게)
            act, why = watch_decide(w, r, now)
            upd = {"peak": w["peak"]}
            if w.get("kind") == "surge":
                _path_add(w["wid"], (now - w["start_ts"]) / 60.0, r["p"] / w["entry_price"] - 1)
            send = False
            if act in ("sell_all", "sell_half"):
                send = True
            if w.get("kind") == "surge" and not w.get("bought"):   # V2.5: 산다고 하신 것만 알림 — 나머지는 조용히 따라가며 학습
                send = False
            elif w["source"] in ("virtual", "shadow"):          # 가상 추적(차단된 신호)은 알림 없이 기록만
                send = False
            elif act in ("hold_up", "hold") and act != w["state"] and now - (w["advice_ts"] or 0) >= WATCH_MSG_GAP:
                send = act == "hold_up" or w["state"] in ("weak",)   # 단순 '대기'는 약세에서 회복했을 때만 알림
            if act == "sell_half":
                upd.update({"half": 1, "half_px": r["p"], "state": "half"})
            elif act == "sell_all":
                half_r = (w["half_px"] / w["entry_price"] - 1) if w["half"] else None
                rr = r["p"] / w["entry_price"] - 1
                net = (0.5 * half_r + 0.5 * rr if half_r is not None else rr) - (SG_FEE[w["venue"]] if w.get("kind") == "surge" else FEE_SLIPPAGE.get(w["venue"], 0.0015))
                upd.update({"closed": 1, "exit_px": r["p"], "exit_ret": round(net, 5), "exit_why": why, "closed_ts": now, "state": "closed"})
                if w.get("kind") == "surge" and PATHS.get(w["wid"]):
                    upd["path_json"] = json.dumps(PATHS[w["wid"]])
            elif act in ("hold_up", "hold"):
                upd["state"] = act
            elif r["mom"] == "약" and w.get("kind") != "surge":
                upd["state"] = "weak"
            if send:
                upd.update({"advice": why, "advice_ts": now})
                msg = _watch_msg(w, act, why, r)
                if act == "sell_all" and w.get("kind") == "surge":
                    msg += f"\n• 예상 결과 <b>{upd['exit_ret']*100:+.2f}%</b> (수수료·슬리피지 {SG_FEE[w['venue']]*100:.2f}% 반영) · 시장가로 정리하세요"
                elif act == "sell_all":
                    msg += f"\n• 동행 결과: <b>{upd['exit_ret']*100:+.2f}%</b> (수수료 차감" + (", 절반은 앞서 매도" if w["half"] else "") + ")"
                    msg += f"\n• 따라가기 종료 · 계속 들고 가시면 /감시 {html.escape(w['symbol'].split('/')[0])} {w['entry_price']:g}"
                send_telegram(msg)
            sets = ", ".join(f"{k}=?" for k in upd)
            with db() as c:
                c.execute(f"UPDATE watch SET {sets} WHERE wid=?", list(upd.values()) + [w["wid"]])
            time.sleep(0.12 if w["venue"] == "upbit" else KIS_SLEEP)
        except Exception as e:
            WATCH_STATS["err"] += 1
            note_error(f"동행 {w['symbol']}", e)
    try:
        _post_track(now)
    except Exception as e:
        note_error("사후 추적", e)
    WATCH_STATS["loops"] += 1
    WATCH_STATS["last"] = datetime.now(KST).strftime("%H:%M:%S")


def watch_loop():
    time.sleep(15)
    while True:
        t0 = time.time()
        if WATCH_ENABLE:
            try:
                watch_tick()
            except Exception as e:
                note_error("동행", e)
        time.sleep(max(5, WATCH_EVERY - (time.time() - t0)))


# ---------- 명령 ----------
def _resolve_symbol(arg: str):
    a = arg.strip().upper()
    if re.fullmatch(r"\d{6}", a):
        return "kr_stock", a
    for (v, code), name in list(SYMBOL_NAMES.items()):
        if v == "kr_stock" and name and name.upper() == a:
            return "kr_stock", code
    if "/" in a:
        return "upbit", a
    up = ADAPTERS["upbit"]
    if up.ex:
        try:
            if up.fetch_live_price(f"{a}/KRW"):
                return "upbit", f"{a}/KRW"
        except Exception:
            pass
    if re.fullmatch(r"[A-Z]{1,5}", a):
        return "us_stock", a
    return None, None


def cmd_watch_add(text: str) -> str:
    parts = text.split()
    if len(parts) < 2:
        return "사용법: /감시 종목 [매수가]\n예) /감시 BTC · /감시 005930 71000 · /감시 삼성전자 · /감시 NVDA 180.5"
    v, sym = _resolve_symbol(parts[1])
    if not v:
        return f"⚠️ 종목을 찾지 못했어요: {html.escape(parts[1])}"
    price = None
    if len(parts) >= 3:
        try:
            price = float(parts[2].replace(",", ""))
        except ValueError:
            return "⚠️ 매수가는 숫자로 적어 주세요."
    price = price or ADAPTERS[v].fetch_live_price(sym)
    if not price:
        return "⚠️ 현재가를 못 가져왔어요. 매수가를 같이 적어 주세요."
    watch_add(v, sym, price, source="manual")
    return (f"👀 <b>동행 시작</b> {VENUE_META[v][0]} {html.escape(fmt_symbol(v, sym))}\n"
            f"• 매수가 {fmt_price(v, price)} · 1분마다 확인, 판단이 바뀔 때만 알림\n"
            f"• 손절선 -{sl_of(v)*100:.1f}% · 1차 +{tp1_of(v)*100:.1f}% · 목표 +{tp_of(v)*100:.1f}% (흐름 강하면 대기 권고)")


def cmd_watch_del(text: str) -> str:
    parts = text.split()
    if len(parts) < 2:
        return "사용법: /감시해제 종목"
    v, sym = _resolve_symbol(parts[1])
    with db() as c:
        n = c.execute("UPDATE watch SET closed=1, exit_why='직접 해제', closed_ts=? WHERE closed=0 AND symbol=?",
                      (time.time(), sym or parts[1].upper())).rowcount
    return f"✅ 동행 해제 {n}건" if n else "해당 종목은 동행 중이 아니에요."


def build_watch_reply() -> str:
    with db() as c:
        rows = c.execute("SELECT venue, symbol, entry_price, peak, half, state, advice, start_ts, source FROM watch WHERE closed=0 ORDER BY start_ts DESC").fetchall()
        done = c.execute("""SELECT w.exit_ret, s.net_ret FROM watch w LEFT JOIN signals s
                            ON w.wid = s.sig_id WHERE w.closed=1 AND w.exit_ret IS NOT NULL AND w.closed_ts>=?""",
                         (time.time() - 30 * 86400,)).fetchall()
    lines = [f"👀 <b>실시간 동행 ({len(rows)}종목)</b> · 1분 확인 {WATCH_STATS['last'] or '-'}"]
    st_ko = {"hold": "🟢 대기", "hold_up": "🟢 대기(더 오를 여지)", "half": "🟡 절반 매도 후 보유", "weak": "🟠 흐름 약함", None: "⚪ 관찰"}
    for v, sym, ep, pk, half, st, adv, ts, src in rows:
        live = None
        try:
            live = ADAPTERS[v].fetch_live_price(sym)
        except Exception:
            pass
        now_txt = f"{(live/ep-1)*100:+.1f}%" if live else "-"
        lines.append(f"{VENUE_META.get(v, ('', v))[0]} <b>{html.escape(fmt_symbol(v, sym))}</b> {now_txt} (고점 {(pk/ep-1)*100:+.1f}%) · {st_ko.get(st, st_ko[None])}"
                     + (" · 직접" if src == "manual" else ""))
    if not rows:
        lines.append("• 지금 따라가는 종목이 없어요. (/감시 종목 으로 추가)")
    if done:
        a = [x for x, _ in done]
        pair = [(x, y) for x, y in done if y is not None]
        lines.append(f"\n📏 최근 30일 동행 결과 {len(a)}건 · 평균 {sum(a)/len(a)*100:+.2f}%")
        if pair:
            lines.append(f"• 같은 신호 비교: 동행 판단 {sum(x for x, _ in pair)/len(pair)*100:+.2f}% vs 고정 규칙 {sum(y for _, y in pair)/len(pair)*100:+.2f}% ({len(pair)}건)")
    return "\n".join(lines)

# ============================================================
# 13. V1.8 종목 물어보기: 텔레그램에 종목을 보내면 "사세요 / 지켜보기 / 사지 마세요 / 자리 아님"
#   - "/분석 삼성전자", "/분석 BTC", 또는 그냥 "삼성전자", "BTC 사?", "005930 살까" 처럼 보내도 됨
#   - 실시간 신호와 똑같은 분석(3가지 전략 조건 → 차단 규칙 → 확률 보정·학습 → 기대값 → 자동 보류)을 그 종목 하나에 적용
#   - 지금 1분 흐름과 가격 이탈(추격 금지)도 같이 봄
#   - 자리가 아니면 "어떻게 되면 매수 자리인지"를 알려 줌
# ============================================================
ASK_KR_BOOT_DAYS = int(os.getenv("ASK_KR_BOOT_DAYS", "18"))
ASK_WORDS = ("사", "사?", "살까", "살까?", "사야", "사야돼", "사도", "사도돼", "어때", "어때?", "매수", "분석", "?", "어떰", "괜찮아")


def _ask_candles(v: str, sym: str) -> list:
    """분석용 1시간봉 확보: 저장분이 부족하면 받아서 저장"""
    ad = ADAPTERS[v]
    rows = load_candles(v, sym, 220)
    try:
        if v == "kr_stock" and len(rows) < 120:
            ad.backfill(sym, ASK_KR_BOOT_DAYS)
        new = ad.fetch_ohlcv(sym)
        if new:
            store_candles(v, sym, new)
    except Exception as e:
        note_error(f"분석 시세 {sym}", e)
    return load_candles(v, sym, 220)


def _venue_cross(v: str, sym: str, rows: list):
    """상대강도: 같은 시장 저장 종목들과 비교 (신호 스캔과 같은 방식)"""
    with db() as c:
        syms = [r[0] for r in c.execute("""SELECT symbol FROM candles WHERE venue=? GROUP BY symbol HAVING COUNT(*)>=30""", (v,)).fetchall()]
    vc = {s: load_candles(v, s, 220) for s in syms if s != sym}
    vc[sym] = rows
    return compute_cross_sectional_rs(vc, BENCH[v]).get(sym, (0.0, 0.0))


def _how_to_buy(f: dict) -> list:
    """자리가 아닐 때: 각 전략이 되려면 무엇이 필요한지"""
    out = []
    need = []
    if f["down_streak"] < MR_STREAK:
        need.append(f"{MR_STREAK - f['down_streak']}봉 더 연속 하락")
    if f["rsi"] > MR_RSI:
        need.append(f"RSI {f['rsi']:.0f}→{MR_RSI:.0f} 이하")
    out.append("• 과매도 반등: " + (" 또는 ".join(need) if need else "조건 근접"))
    hi20 = f.get("hi20")
    b = []
    if not f["is_breakout"]:
        b.append(f"20봉 고점 {hi20} 돌파" if hi20 else "20봉 고점 돌파")
    if f["vol_ratio"] < BO_VOL:
        b.append(f"거래량 {f['vol_ratio']:.1f}→{BO_VOL:.1f}배 이상")
    if f["rs_z"] < BO_RS:
        b.append(f"상대강도 {f['rs_z']:+.2f}→{BO_RS:+.2f} 이상")
    out.append("• 거래량 돌파: " + (", ".join(b) if b else "조건 근접"))
    if f.get("sq_pct") is not None:
        out.append(f"• 수축 돌파: 변동성 수축 하위 {f['sq_pct']*100:.0f}% ({SQ_PCT_MAX*100:.0f}% 이하 + 볼린저 상단 돌파 필요)")
    return out


def analyze_symbol(v: str, sym: str) -> str:
    icon, vname = VENUE_META.get(v, ("", v))
    name = html.escape(fmt_symbol(v, sym))
    rows = _ask_candles(v, sym)
    if len(rows) < 30:
        return f"{icon} <b>{name}</b>\n⚠️ 1시간봉이 {len(rows)}개뿐이라 분석할 수 없어요. (30개 이상 필요)"
    bench_rows = load_candles(v, BENCH[v], 220)
    if len(bench_rows) < 50 and BENCH[v] != sym:
        try:
            store_candles(v, BENCH[v], ADAPTERS[v].fetch_ohlcv(BENCH[v]) or [])
            bench_rows = load_candles(v, BENCH[v], 220)
        except Exception:
            pass
    try:                                                 # V1.9: 장중이면 진행 중인 1시간봉까지 반영
        if watch_market_open(v, datetime.now(KST)):
            _mb = [b for b in _fetch_minutes_deep(v, sym, 70) if b[4] > 0]
            _pb = _partial_bar(v, _mb, time.time()) if _mb and time.time() - _mb[-1][0] <= 600 else None
            if _pb and rows[-1][0] < _pb[0][0]:
                rows = rows + [_pb[0]]
    except Exception as e:
        note_error(f"분석 진행봉 {sym}", e)
    bench_z = market_regime_z(bench_rows if BENCH[v] != sym else rows)
    rs_z, vol_z = _venue_cross(v, sym, rows)
    f = extract_features(rows, rs_z, vol_z, bench_z, v)
    f["hi20"] = fmt_price(v, max(r[2] for r in rows[-21:-1]))
    cands = scan_symbol_candidates(v, sym, f, include_veto=True)
    load_tuner()
    best, verdict, why = None, None, []
    for c in cands:
        if c.get("vetoed"):
            continue
        cal_p, used = calibrate_prob(v, c["setup"], c["side"], c["raw_prob"], f)
        ev = calc_expected_value(v, c["setup"], cal_p)
        c.update({"cal_prob": cal_p, "feat_used": used, "ev": ev})
        if best is None or ev > best["ev"]:
            best = c
    vetoed = [c for c in cands if c.get("vetoed")]
    phase = ADAPTERS[v].market_phase(datetime.now(KST))
    live = None
    try:
        live = ADAPTERS[v].fetch_live_price(sym)
    except Exception:
        pass
    drift = (live / f["close"] - 1) if live else 0.0
    mr, mbars = None, None
    try:
        if watch_market_open(v, datetime.now(KST)):
            mb = [b for b in _fetch_minutes_deep(v, sym, 70) if b[4] > 0]
            if len(mb) >= 16 and time.time() - mb[-1][0] <= 600:
                mr, mbars = minute_read(mb), mb
    except Exception:
        pass

    if best:
        blocked = f"{v}|{best['setup']}|{best['side']}" in TUNER["block"]
        if blocked:
            verdict, why = "🟡 <b>지켜보기</b>", [f"{SETUP_NAME[best['setup']]} 조건은 맞지만, 이 전략은 최근 성적 부진으로 자동 보류 중"]
        elif best["cal_prob"] < MIN_RAW_PROB or best["ev"] < MIN_NET_EV:
            verdict, why = "🟡 <b>지켜보기</b>", [f"{SETUP_NAME[best['setup']]} 조건은 맞지만 기대값 {best['ev']*100:+.2f}% (기준 {MIN_NET_EV*100:+.2f}%) 미달"]
        elif drift > MAX_CHASE_PCT:
            verdict, why = "🟡 <b>지켜보기 (추격 금지)</b>", [f"신호 봉 마감가보다 이미 {drift*100:+.1f}% 올라 있음 → 눌림 기다리기"]
        elif drift < -MAX_DROP_PCT:
            verdict, why = "🟡 <b>지켜보기</b>", [f"신호 봉 마감가보다 {drift*100:+.1f}% 더 빠지는 중 → 바닥 확인 후"]
        elif mr and mr["mom"] == "약" and best["setup"] != "MEAN_REV":
            verdict, why = "🟡 <b>지켜보기</b>", [f"돌파 자리인데 지금 1분 흐름이 약함 (15분 {mr['m15']*100:+.1f}%)"]
        elif mr and mbars and not rt_confirm(best["setup"], f, mbars, mr)[0]:
            verdict, why = "🟡 <b>지켜보기</b>", [f"자리는 맞는데 지금 1분 흐름은 '{rt_confirm(best['setup'], f, mbars, mr)[1]}' → 확인되면 진입"]
        else:
            verdict = "🟢 <b>사세요</b>"
            why = [f"{SETUP_NAME[best['setup']]} · 익절 도달 확률 {best['cal_prob']*100:.0f}% · 건당 기대값 {best['ev']*100:+.2f}%"]
            if phase != "open" and v != "upbit":
                why.append("지금은 장 마감 → 다음 장 시작 때 가격이 허용 범위 안이면 매수")
    elif vetoed:
        verdict = "🔴 <b>사지 마세요</b>"
        c = vetoed[0]
        why = [f"{SETUP_NAME[c['setup']]} 조건은 보이지만 차단 규칙에 걸림"] + c["holistic"]["cons"][:3]
    else:
        bad = []
        if f["trend_slope"] is not None and f["trend_slope"] < -0.03:
            bad.append(f"장기 하락 추세 (100봉 기울기 {f['trend_slope']*100:+.1f}%)")
        if f["rs_z"] <= -RS_VETO_Z:
            bad.append(f"시장 대비 지나친 약세 (RS {f['rs_z']:+.2f})")
        if f["bench_z"] <= -1.2:
            bad.append(f"시장 전체 급락세 (z={f['bench_z']:+.2f})")
        if f["mfi"] >= 85 and f["rsi"] >= 70:
            bad.append(f"과열 (RSI {f['rsi']:.0f}, MFI {f['mfi']:.0f})")
        if bad:
            verdict, why = "🔴 <b>사지 마세요</b>", bad
        else:
            verdict, why = "⚪ <b>지금은 매수 자리 아님</b>", ["3가지 전략(과매도 반등·거래량 돌파·수축 돌파) 조건에 안 맞음"]

    hol = holistic_evaluate_long((best or (vetoed[0] if vetoed else {"setup": "MEAN_REV"}))["setup"], f)
    lines = [f"🔍 {icon} <b>{name}</b> · {vname}", f"👉 {verdict}"]
    lines += [f"• {html.escape(w)}" for w in why]
    px = live or f["close"]
    if verdict.startswith("🟢"):
        lines += [f"• 매수 기준가 {fmt_price(v, px)} (허용 {fmt_price(v, px*(1-MAX_DROP_PCT))} ~ {fmt_price(v, px*(1+MAX_CHASE_PCT))})",
                  f"• 1차 {fmt_price(v, px*(1+tp1_of(v)))} · 목표 {fmt_price(v, px*(1+tp_of(v)))} · 손절 {fmt_price(v, px*(1-sl_of(v)))}",
                  f"• 권장 비중 자금의 {kelly_weight(v, best['setup'], best['cal_prob'])*100:.0f}%",
                  "• 사셨으면 → <b>샀다</b> (또는 '샀다 매수가') 보내 주세요. 1분마다 대기·매도 알려드림"]
        set_last_ctx(v, sym, px, best["setup"])
    if hol["pros"]:
        lines.append("✅ " + html.escape(" / ".join(hol["pros"][:3])))
    if hol["cons"] and not verdict.startswith("🔴"):
        lines.append("⚠️ " + html.escape(" / ".join(hol["cons"][:3])))
    if not best:
        lines.append("\n📌 <b>이렇게 되면 매수 자리</b>")
        lines += _how_to_buy(f)
    trend = f" · 추세 {f['trend_slope']*100:+.1f}%" if f.get("trend_slope") is not None else ""
    lines.append(f"\n📊 현재 {fmt_price(v, px)} · RSI {f['rsi']:.0f} · MFI {f['mfi']:.0f} · 거래량 {f['vol_ratio']:.1f}배 · RS {f['rs_z']:+.2f} · 시장 z {f['bench_z']:+.2f}{trend}")
    if mr:
        lines.append(f"⏱ 1분 흐름: {mr['mom']} (15분 {mr['m15']*100:+.1f}%, RSI {mr['rsi']:.0f})")
    if phase != "open" and v != "upbit":
        lines.append(f"🕐 {PHASE_TXT.get(phase, phase)} — 마지막 1시간봉 기준")
    lines.append("※ 참고용 판단이에요. 매수는 본인 판단으로.")
    return "\n".join(lines)


def _ask_parse(text: str):
    """'/분석 X', 'X', 'X 사?', 'X 살까' → 종목 문자열 (아니면 None)"""
    t = text.strip()
    if t.startswith("/"):
        parts = t.split()
        return parts[1] if len(parts) >= 2 else ""
    toks = t.replace("?", " ").split()
    if not toks or len(toks) > 3:
        return None
    rest = [x for x in toks[1:] if x not in ASK_WORDS and x.rstrip("?") not in ASK_WORDS]
    return toks[0] if not rest else None


def ask_handle(text: str):
    """별도 스레드: 국내 첫 조회는 과거봉 받느라 10~20초 걸릴 수 있음"""
    q = _ask_parse(text)
    if q is None:
        return False
    if not q:
        send_telegram("사용법: /분석 종목 (또는 그냥 종목만 보내기)\n예) 삼성전자 · 005930 · BTC · NVDA 사?")
        return True
    v, sym = _resolve_symbol(q)
    if v == "us_stock" and not text.startswith("/") and not q.isupper():
        return False                                     # 소문자 영어 대화("ok" 등)는 종목으로 보지 않음
    if not v:
        if not text.startswith("/"):
            return False                                 # 그냥 대화로 보고 무시
        send_telegram(f"⚠️ 종목을 못 찾았어요: {html.escape(q)}\n국내는 6자리 코드로 보내 주세요 (예: 005930)")
        return True

    def run():
        try:
            if HOURLY_ENABLE and v == "kr_stock" and len(load_candles(v, sym, 120)) < 120:
                send_telegram(f"🔍 {html.escape(fmt_symbol(v, sym))} 과거 시세 받는 중… (10~20초)")
            if HOURLY_ENABLE:
                send_telegram(analyze_symbol(v, sym))
            send_telegram(analyze_surge(v, sym))
        except Exception as e:
            note_error(f"분석 {q}", e)
            send_telegram(f"⚠️ 분석 중 오류: {html.escape(str(e)[:150])}")
    threading.Thread(target=run, daemon=True, name="ask").start()
    return True


# ---------- V1.8 "샀다" → 동행 시작 ----------
LAST_CTX = {}                                            # 마지막으로 🟢사세요/매수 신호를 보낸 종목
BUY_WORDS = ("샀다", "샀어", "샀음", "샀어요", "샀습니다", "매수했다", "매수함", "매수했어", "매수완료", "삼", "들어감", "탔다", "탐")


def set_last_ctx(v: str, sym: str, price: float, setup: str = "", wid: str = None):
    LAST_CTX.update({"v": v, "sym": sym, "price": float(price), "setup": setup, "wid": wid, "ts": time.time()})


def bought_handle(text: str) -> bool:
    """'샀다' / '샀다 71000' / '삼성전자 샀다 71000' / 'BTC 샀어' → 동행 시작 (가격 없으면 지금 가격)"""
    toks = text.replace(",", "").split()
    if not toks or not any(t in BUY_WORDS for t in toks) or len(toks) > 4:
        return False
    price, q = None, None
    for t in toks:
        if t in BUY_WORDS:
            continue
        num = re.sub(r"^\$|원$|달러$|\$$", "", t)
        if re.fullmatch(r"\d{6}", num) and (q is None) and (num.startswith("0") or any(
                re.fullmatch(r"[\d.]+", re.sub(r"^\$|원$|달러$|\$$", "", x)) for x in toks[toks.index(t) + 1:])):
            q = num                                      # V1.8.1: '005930 샀다 71000' → 6자리는 종목코드
            continue
        try:
            price = float(num)
            continue
        except ValueError:
            q = t
    if q:
        v, sym = _resolve_symbol(q)
        if not v:
            send_telegram(f"⚠️ 종목을 못 찾았어요: {html.escape(q)}")
            return True
        setup, wid = "", None
        if LAST_CTX.get("sym") == sym and time.time() - LAST_CTX["ts"] <= 6 * 3600:
            setup, wid = LAST_CTX.get("setup", ""), LAST_CTX.get("wid")
    elif LAST_CTX and time.time() - LAST_CTX["ts"] <= 6 * 3600:
        v, sym, setup, wid = LAST_CTX["v"], LAST_CTX["sym"], LAST_CTX.get("setup", ""), LAST_CTX.get("wid")
    elif _recent_open_signal():                          # V1.8.1: 재배포로 기억이 지워져도 6시간 안 열린 신호로 이어받기
        v, sym, setup, wid = _recent_open_signal()
    else:
        send_telegram("어떤 종목을 사셨는지 같이 보내 주세요. 예) 삼성전자 샀다 71000 · BTC 샀다")
        return True
    if price is None:
        try:
            price = ADAPTERS[v].fetch_live_price(sym)
        except Exception:
            price = None
        price = price or (LAST_CTX.get("price") if LAST_CTX.get("sym") == sym else None)
    if not price:
        send_telegram("⚠️ 현재가를 못 가져왔어요. 매수가를 같이 보내 주세요. 예) 샀다 71000")
        return True
    try:
        live = ADAPTERS[v].fetch_live_price(sym)
    except Exception:
        live = None
    if live and abs(price / live - 1) > 0.3:             # V1.8.1: 0 하나 빠진 오타 등 → 바로 손절 판단 나는 것 방지
        send_telegram(f"⚠️ 매수가({fmt_price(v, price)})와 현재가({fmt_price(v, live)}) 차이가 30%를 넘어요. 가격 확인 후 다시 보내 주세요.")
        return True
    if SURGE_BOUGHT_SURGE:                               # V2.5: '샀다' → 급등 규칙으로 실시간 모니터링 (선진입 알림 종목이면 그 추적에 연결)
        return _surge_bought(v, sym, price)
    with db() as c:                                      # 이미 따라가는 중이면 매수가만 바로잡기
        row = c.execute("SELECT wid FROM watch WHERE closed=0 AND venue=? AND symbol=? AND source NOT IN ('virtual','shadow') ORDER BY start_ts DESC LIMIT 1", (v, sym)).fetchone()
        if row:
            c.execute("UPDATE watch SET bought=1, entry_price=?, peak=MAX(peak, ?), source=CASE WHEN source IN ('signal','surge') THEN source ELSE 'bought' END WHERE wid=?",
                      (float(price), float(price), row[0]))
    if not row:
        with db() as c:                                  # V1.8.1: 아직 열린 자동 신호면 그 신호에 묶기 (고정 규칙 알림 대신 동행 알림, /동행 비교용)
            if not wid:
                r2 = c.execute("SELECT sig_id, setup FROM signals WHERE status='OPEN' AND venue=? AND symbol=? ORDER BY entry_ts DESC LIMIT 1", (v, sym)).fetchone()
                if r2:
                    wid, setup = r2[0], setup or r2[1]
            if wid and c.execute("SELECT 1 FROM watch WHERE wid=?", (wid,)).fetchone():
                wid = None                               # 같은 신호로 이미 끝난 동행이 있으면 새로 시작
        watch_add(v, sym, price, setup, "signal" if wid else "bought", wid=wid)
    chase = ""
    if wid:
        with db() as c:
            mx = c.execute("SELECT max_entry_price FROM signals WHERE sig_id=?", (wid,)).fetchone()
        if mx and mx[0] and price > mx[0]:
            chase = f"\n• ⚠️ 진입 허용가({fmt_price(v, mx[0])})보다 비싸게 사셨어요 → 손절·목표는 매수가 기준으로 따라가요"
    send_telegram(f"👀 <b>동행 시작</b> {VENUE_META[v][0]} <b>{html.escape(fmt_symbol(v, sym))}</b>\n"
                  f"• 매수가 {fmt_price(v, price)} · 1분마다 확인, 대기·절반 매도·매도 판단이 바뀔 때 알림\n"
                  f"• 손절선 {fmt_price(v, price*(1-sl_of(v)))} · 1차 {fmt_price(v, price*(1+tp1_of(v)))} · 목표 {fmt_price(v, price*(1+tp_of(v)))}\n"
                  f"• 매수가가 다르면 '샀다 가격'으로 다시 보내면 고쳐져요 · 그만 따라가기: /감시해제 {html.escape(sym.split('/')[0])}" + chase)
    return True


SURGE_BOUGHT_SURGE = os.getenv("SURGE_BOUGHT_SURGE", "1") == "1"


def _surge_bought(v: str, sym: str, price: float) -> bool:
    with db() as c:
        row = c.execute("""SELECT wid, setup, stop_pct FROM watch WHERE closed=0 AND venue=? AND symbol=? AND kind='surge'
                           AND source NOT IN ('virtual','shadow') ORDER BY start_ts DESC LIMIT 1""", (v, sym)).fetchone()
    if row:
        wid, setup, stop = row
        with db() as c:
            c.execute("UPDATE watch SET bought=1, entry_price=?, peak=MAX(peak, ?) WHERE wid=?", (float(price), float(price), wid))
    else:                                                # 알림 없이 직접 산 종목도 급등 규칙으로 따라가기
        stop, feat = None, None
        try:
            bars = _fetch_minutes(v, sym, 60)
            m = surge_metrics(bars, v) if bars else None
            if m:
                stop, feat = surge_stop_pct(v, m), surge_feat(v, m, _bench_cached(v), None)
        except Exception as e:
            note_error("샀다 지표", e)
        stop = stop or max(SG_STOP_LO[v] * 1.3, 0.05)
        setup, wid = "SURGE", f"surge|{v}|{sym}|{int(time.time())}"
        watch_add(v, sym, float(price), "SURGE", source="surge", wid=wid, kind="surge", stop_pct=stop, feat=feat)
        with db() as c:
            c.execute("UPDATE watch SET bought=1 WHERE wid=?", (wid,))
    set_last_ctx(v, sym, price, setup, wid)
    tstop = min(stop, SURGE_TRAIL_CAP)
    pre_line = (f"• 🎯 선진입 상태 — 급등이 {SURGE_PRE_MAX_MIN:.0f}분 안에 오면 🚀 보유 유지, 안 오면 정리 알림\n" if setup == "PRE" else "")
    send_telegram(f"👀 <b>모니터링 시작</b> {VENUE_META[v][0]} <b>{html.escape(fmt_symbol(v, sym))}</b>\n"
                  f"• 매수가 {fmt_price(v, price)} · 20초마다 차트를 다시 보며 계속 들고 갈지 판단\n"
                  f"• 손절 <b>{fmt_price(v, price*(1-stop))}</b> (-{stop*100:.1f}%) · +{tstop*SURGE_LOCK_R*100:.1f}% 넘으면 매도선을 본전 위로 올리며 고점 추적\n"
                  + pre_line +
                  f"• 이익 상한·보유 시간 제한 없음 · 매도 타이밍이 오면 알림 · 매수가 다르면 '샀다 가격'으로 다시 보내세요 · 그만: /감시해제 {html.escape(sym.split('/')[0])}")
    return True


def _recent_open_signal():
    with db() as c:
        r = c.execute("SELECT venue, symbol, setup, sig_id, entry_ts FROM signals WHERE status='OPEN' ORDER BY entry_ts DESC LIMIT 1").fetchone()
    if not r:
        return None
    try:
        ts = datetime.fromisoformat(r[4])
        ts = ts if ts.tzinfo else ts.replace(tzinfo=KST)
        if (datetime.now(KST) - ts).total_seconds() > 6 * 3600:
            return None
    except Exception:
        return None
    return r[0], r[1], r[2], r[3]



# ============================================================
# 14. V1.9 실시간 진입: 마감을 기다리지 않고 "진행 중인 1시간봉 + 1분 흐름"으로 즉시 판단
#   1단계(자리): 닫힌 1시간봉 + 지금 진행 중인 봉(1분봉으로 조립, 거래량은 시간 비례 환산)으로 같은 전략 조건 판단
#   2단계(타이밍): 1분 흐름이 지금 진입을 받쳐 주는지 확인
#       · 과매도 반등: 최근 5분 저점이 직전 10분 저점보다 높고(새 저점 멈춤) 1분 평균선 위
#       · 돌파: 1분 흐름 강 + 거래량 붙음 + 과열 아님
#   통과하면 15분 스캔을 기다리지 않고 바로 알림. 기대값·보류·쿨다운·상관·동시 보유 상한은 그대로 적용
# ============================================================
RT_ENABLE = os.getenv("RT_ENABLE", "0") == "1"
RT_EVERY = int(os.getenv("RT_EVERY", "60"))
RT_MAX_PER_CYCLE = int(os.getenv("RT_MAX_PER_CYCLE", "1"))     # 1분 확인마다 시장당 새 신호 최대
RT_MAX_OPEN = int(os.getenv("RT_MAX_OPEN", "8"))               # 시장당 동시 추적 신호 상한
RT_MIN_MINUTES = int(os.getenv("RT_MIN_MINUTES", "3"))         # 진행 중 봉을 쓰려면 최소 이만큼의 분봉
RT_STATS = {"loops": 0, "last": None, "err": 0, "sent": 0, "venues": {}}
RT_REFRESH = {}


def _bar_start_epoch(venue: str, now_ts: float) -> float:
    """지금 진행 중인 1시간봉의 시작 시각(epoch초)"""
    if venue == "upbit":
        return now_ts - now_ts % 3600
    if venue == "kr_stock":
        dt = datetime.fromtimestamp(now_ts, KST)
        return dt.replace(hour=min(dt.hour, 15), minute=0, second=0, microsecond=0).timestamp()
    ny = datetime.fromtimestamp(now_ts, NYT)                   # 미국 1시간봉은 9:30 기준 30분 경계
    st = ny.replace(minute=30, second=0, microsecond=0)
    if ny.minute < 30:
        st -= timedelta(hours=1)
    return st.timestamp()


def _fetch_minutes_deep(venue: str, sym: str, n: int = 70) -> list:
    """[(epoch초, o, h, l, c, v)] — 국내는 한 번에 30개뿐이라 최대 3번 거슬러 받음"""
    if venue != "kr_stock":
        return _fetch_minutes(venue, sym, n)
    ad = ADAPTERS[venue]
    now = datetime.now(KST)
    today = now.strftime("%Y%m%d")
    t = min(now, now.replace(hour=15, minute=30, second=0, microsecond=0))
    mins = {}
    for _ in range(3):
        rows = [r for r in ad._kr_minute_page(sym, t.strftime("%H%M%S")) if r[0] == today]
        if not rows:
            break
        for r in rows:
            mins[r[1]] = r
        et = datetime.strptime(today + min(r[1] for r in rows), "%Y%m%d%H%M%S").replace(tzinfo=KST)
        if len(mins) >= n or et <= now.replace(hour=9, minute=1, second=0, microsecond=0):
            break
        nt = et - timedelta(minutes=1)
        if nt >= t:
            break
        t = nt
    out = []
    for tm in sorted(mins):
        d, t_, o, h, l, c, v = mins[tm]
        try:
            out.append((datetime.strptime(d + t_, "%Y%m%d%H%M%S").replace(tzinfo=KST).timestamp(), o, h, l, c, v))
        except Exception:
            continue
    return out[-n:]


def _partial_bar(venue: str, bars: list, now_ts: float):
    """분봉으로 '지금 진행 중인 1시간봉'을 조립 → ((ts, o, h, l, c, v), 시작epoch) / 분봉이 모자라면 None.
       거래량은 경과 시간으로 1시간 환산 (최대 6배) — 봉 초반에 거래량이 작게 보이는 왜곡 방지"""
    st = _bar_start_epoch(venue, now_ts)
    cur = [b for b in bars if b[0] >= st and b[4] > 0]
    if len(cur) < RT_MIN_MINUTES:
        return None
    el = max(1.0, (now_ts - st) / 60.0)
    vol = sum(b[5] for b in cur) * min(6.0, 60.0 / el)
    ts = datetime.fromtimestamp(st, UTC).isoformat()
    return (ts, cur[0][1], max(b[2] for b in cur), min(b[3] for b in cur), cur[-1][4], vol), st


def rt_confirm(setup: str, f: dict, bars: list, mr: dict):
    """2단계: 1분 흐름이 지금 진입을 받쳐 주는가 → (통과, 설명)"""
    if len(bars) < 16:
        return False, "분봉 부족"
    cl, lo = [b[4] for b in bars], [b[3] for b in bars]
    e9 = _ema(cl[-30:], 9)
    if setup == "MEAN_REV":
        higher_low = min(lo[-5:]) > min(lo[-15:-5])
        if higher_low and cl[-1] >= e9 and not (mr["reversal"] and mr["mom"] == "약"):
            return True, "최근 5분 저점이 올라가고 1분 평균선 위 (바닥 확인, 반등 시작)"
        if not higher_low:
            return False, "아직 새 저점을 낮추는 중"
        return False, "1분 평균선 아래 (반등 힘 부족)"
    if mr["mom"] == "강" and mr["vsurge"] >= 1.3 and f["rsi"] < 78 and not mr["reversal"]:
        return True, f"돌파와 함께 1분 흐름 강함 (최근 거래량 {mr['vsurge']:.1f}배)"
    if mr["mom"] != "강":
        return False, "1분 흐름이 아직 강하지 않음"
    return False, "거래량이 아직 안 붙음" if mr["vsurge"] < 1.3 else "과열·반전 조짐"


def rt_scan_venue(venue: str, now_kst: datetime):
    ad = ADAPTERS[venue]
    if ad.market_phase(now_kst) != "open":
        return
    symbols = RT_SYMS.get(venue) or []
    if not symbols:
        return
    t0 = time.time()
    now_ts = t0
    bench_sym = BENCH[venue]
    hour_id = int(_bar_start_epoch(venue, now_ts))
    el = (now_ts - hour_id) / 60.0
    rows_map, bars_map = {}, {}
    for sym in symbols:
        try:
            if RT_REFRESH.get((venue, sym)) != hour_id:   # 봉이 바뀐 직후 한 번: 방금 마감된 봉 확보
                new = ad.fetch_ohlcv(sym)
                if new:
                    store_candles(venue, sym, new)
                if new or el >= 5:
                    RT_REFRESH[(venue, sym)] = hour_id
            closed = load_candles(venue, sym, 220)
            if len(closed) < 30:
                continue
            bars = [b for b in _fetch_minutes_deep(venue, sym, 70) if b[4] > 0]
            if not bars or now_ts - bars[-1][0] > 600:  # 10분 넘게 새 분봉 없음 → 거래정지·지연
                continue
            pb = _partial_bar(venue, bars, now_ts)
            rows = closed + [pb[0]] if (pb and closed[-1][0] < pb[0][0]) else closed
            rows_map[sym], bars_map[sym] = rows, bars
            time.sleep(0.12 if venue == "upbit" else KIS_SLEEP)
        except Exception as e:
            RT_STATS["err"] += 1
            note_error(f"실시간 {venue} {sym}", e)
    vs = {"time": now_kst.strftime("%H:%M"), "symbols": len(rows_map), "cands": 0, "confirmed": 0, "passed": 0, "sent": 0,
          "secs": 0}
    RT_STATS["venues"][venue] = vs
    if len(rows_map) < 4:
        vs["secs"] = round(time.time() - t0)
        return
    rs_map = compute_cross_sectional_rs(rows_map, bench_sym)
    bench_z = market_regime_z(rows_map.get(bench_sym) or load_candles(venue, bench_sym, 220))
    load_tuner()
    passed = []
    for sym, rows in rows_map.items():
        if sym == bench_sym and venue != "upbit":
            continue
        if has_open_signal(venue, sym) or is_in_sl_cooldown(venue, sym):
            continue
        rs_z, vol_z = rs_map.get(sym, (0.0, 0.0))
        f = extract_features(rows, rs_z, vol_z, bench_z, venue)
        if not f:
            continue
        for c in scan_symbol_candidates(venue, sym, f):
            vs["cands"] += 1
            bars = bars_map[sym]
            mr = minute_read(bars)
            ok, why = rt_confirm(c["setup"], f, bars, mr)
            if not ok:
                continue
            vs["confirmed"] += 1
            cal_p, used = calibrate_prob(venue, c["setup"], c["side"], c["raw_prob"], f)
            ev = calc_expected_value(venue, c["setup"], cal_p)
            last_closed = last_candle_ts(venue, sym) or f["ts"]
            c.update({"cal_prob": cal_p, "feat_used": used, "ev": ev, "rt_why": why, "live_p": float(bars[-1][4]),
                      "entry_ts": last_closed, "sig_id": f"{venue}|{sym}|{c['setup']}|rt|{hour_id}"})
            if not has_open_shadow(venue, sym, c["setup"]):     # 학습 표본: 1분 확인까지 통과한 후보
                with db() as conn:
                    conn.execute("""INSERT OR IGNORE INTO shadow_signals
                                    (sig_id, venue, symbol, side, setup, entry_ts, entry_price, raw_prob, feat_json, status)
                                    VALUES(?,?,?,?,?,?,?,?,?,'OPEN')""",
                                 (c["sig_id"], venue, sym, c["side"], c["setup"], last_closed, c["live_p"], c["raw_prob"],
                                  json.dumps(f)))
            if f"{venue}|{c['setup']}|{c['side']}" in TUNER["block"]:
                continue
            if cal_p < MIN_RAW_PROB or ev < MIN_NET_EV:
                continue
            c["tier"] = "A" if (ev >= 0.020 and c["holistic"]["n_support"] >= 3) else "B"
            passed.append(c)
    vs["passed"] = len(passed)
    passed.sort(key=lambda x: (-x["ev"], -x["cal_prob"]))
    with db() as conn:
        n_open = conn.execute("SELECT COUNT(*) FROM signals WHERE status='OPEN' AND venue=?", (venue,)).fetchone()[0]
    picked = []
    for c in passed:
        if len(picked) >= RT_MAX_PER_CYCLE or n_open + len(picked) >= RT_MAX_OPEN:
            break
        with db() as conn:
            if conn.execute("SELECT 1 FROM signals WHERE sig_id=?", (c["sig_id"],)).fetchone():
                continue
        peers = [p["symbol"] for p in picked] + open_symbols(venue)
        if any(p != c["symbol"] and ret_corr(venue, c["symbol"], p) >= CORR_MAX for p in peers):
            continue
        lp = c["live_p"]
        c.update({"entry_price": lp, "max_entry_price": lp * (1 + MAX_CHASE_PCT), "min_entry_price": lp * (1 - MAX_DROP_PCT),
                  "tp1_price": lp * (1 + tp1_of(venue)), "tp_price": lp * (1 + tp_of(venue)), "sl_price": lp * (1 - sl_of(venue)),
                  "valid_until": (datetime.now(KST) + timedelta(minutes=SIGNAL_VALID_MINS)).strftime("%H:%M"),
                  "kelly": kelly_weight(venue, c["setup"], c["cal_prob"])})
        with db() as conn:
            conn.execute("""INSERT OR IGNORE INTO signals
                            (sig_id, venue, symbol, side, setup, entry_ts, entry_price, max_entry_price, min_entry_price,
                             valid_until, tp1_price, tp_price, sl_price, raw_prob, cal_prob, ev, tier, detail, feat_json, status)
                            VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,'OPEN')""",
                         (c["sig_id"], venue, c["symbol"], c["side"], c["setup"], c["entry_ts"], c["entry_price"],
                          c["max_entry_price"], c["min_entry_price"], c["valid_until"], c["tp1_price"], c["tp_price"],
                          c["sl_price"], c["raw_prob"], c["cal_prob"], c["ev"], c["tier"],
                          " | ".join(c["holistic"]["pros"][:3]), json.dumps(c["feat"])))
        send_telegram(build_signal_message(c))
        set_last_ctx(venue, c["symbol"], c["entry_price"], c["setup"], c["sig_id"])
        picked.append(c)
        RT_STATS["sent"] += 1
    vs["sent"] = len(picked)
    vs["secs"] = round(time.time() - t0)


def rt_loop():
    time.sleep(45)
    while True:
        t0 = time.time()
        if RT_ENABLE and STATE["scan_count"] >= 1:
            now_kst = datetime.now(KST)
            for v in VENUES:
                try:
                    rt_scan_venue(v, now_kst)
                except Exception as e:
                    RT_STATS["err"] += 1
                    note_error(f"실시간 {v}", e)
                    logger.exception("rt scan error")
            RT_STATS["loops"] += 1
            RT_STATS["last"] = datetime.now(KST).strftime("%H:%M:%S")
        time.sleep(max(5, RT_EVERY - (time.time() - t0)))


def build_rt_reply() -> str:
    lines = [f"⚡ <b>실시간 진입 현황</b> ({'켜짐' if RT_ENABLE else '꺼짐'}) · 마지막 {RT_STATS['last'] or '-'} · 누적 발송 {RT_STATS['sent']} · 오류 {RT_STATS['err']}"]
    if not RT_STATS["venues"]:
        lines.append("• 아직 확인 전이에요. (첫 스캔 뒤 1분 간격으로 시작, 장이 닫힌 시장은 건너뜀)")
    for v, r in RT_STATS["venues"].items():
        lines.append(f"{VENUE_META[v][0]} <b>{VENUE_META[v][1]}</b> {r['time']} · 종목 {r['symbols']} → 후보 {r['cands']} → 1분 확인 통과 {r['confirmed']} → 기준 통과 {r['passed']} → 발송 {r['sent']} ({r['secs']}초)")
    lines.append("\n후보 = 진행 중 봉까지 넣은 전략 조건 · 1분 확인 = 바닥/돌파가 지금 보이는가 · 기준 통과 = 기대값·보류·쿨다운")
    return "\n".join(lines)

# ============================================================
# 15. V2.0 급등 단타 엔진 (1시간봉 스윙은 기본 꺼짐 — 급등만 정밀하게)
#   흐름: 종목 풀(순위 API + 업비트 전체 시세) → 1분봉 지표 → 급등 조건 → 방어 장치 → 알림(시장가 진입) → 자동 따라가기(매도 알림)
#   급등 조건(모두 충족): 최근 3분 거래량이 평소(직전 30분 중앙값)의 N배 · 3분 상승폭 · 직전 고점 돌파 · 상승봉 우세·종가 위치
#                         · 분당 거래대금 하한 · 너무 오른 뒤(추격)·긴 윗꼬리·상한가 근처 제외
#   방어: 연속 손절 → 휴식 / 하루 손실 한도 / 시장 급락 시 신규 중단 / 종목 쿨다운 / 동시 보유·시간당 발송 상한
#         차단된 신호는 '가상 추적'해서 차단이 도움이 됐는지 /급등 에서 비교
#   청산: 손절(변동성 기반) → +1R 도달 시 이익 잠금(매도선 본전 위로) → 고점 추적 → 불발·탄력 없음·윗꼬리 폭발·시간·장 마감 정리
#   대기 목록: 곧 급등할 수 있는 종목(돌파 직전·수축 후 거래량 증가·BTC 선행)을 30분간 보관, 실제 적중률을 집계
#   자동 튜닝: 실제 성적이 나쁘면 거래량 기준을 올리고 좋으면 소폭 내림 (표본 12건 이상)
# ============================================================
SURGE_BASE_N = 30
SURGE_ENABLE = os.getenv("SURGE_ENABLE", "1") == "1"
SURGE_EVERY = int(os.getenv("SURGE_EVERY", "20"))
SURGE_BUDGET = float(os.getenv("SURGE_BUDGET", "40"))              # 한 번 훑는 데 쓸 수 있는 최대 시간(초)
SURGE_MIN_BARS = int(os.getenv("SURGE_MIN_BARS", "12"))
SURGE_MAX_PER_CYCLE = int(os.getenv("SURGE_MAX_PER_CYCLE", "3"))
SURGE_MAX_OPEN = int(os.getenv("SURGE_MAX_OPEN", "10"))
SURGE_HOUR_CAP = int(os.getenv("SURGE_HOUR_CAP", "30"))
SURGE_COOLDOWN_MIN = int(os.getenv("SURGE_COOLDOWN_MIN", "30"))
SURGE_MAX_HOLD_MIN = int(os.getenv("SURGE_MAX_HOLD_MIN", "0"))                # 0 = 보유 시간 제한 없음 (사신 종목)
SURGE_TRACK_MAX_MIN = float(os.getenv("SURGE_TRACK_MAX_MIN", "180"))     # 안 사신 추적(학습용)만 이 시간 뒤 종료
SURGE_TRAIL_CAP = float(os.getenv("SURGE_TRAIL_CAP", "0.05"))           # 이익 잠금·추적 계산에 쓰는 손절폭 상한 (손절이 10%여도 추적은 이 폭 기준)
SURGE_STOP_ABS_MAX = float(os.getenv("SURGE_STOP_ABS_MAX", "0.12"))
SURGE_FAILFAST_MIN = float(os.getenv("SURGE_FAILFAST_MIN", "0"))
SURGE_NOPROG_MIN = float(os.getenv("SURGE_NOPROG_MIN", "0"))
SURGE_LOSS_STREAK = int(os.getenv("SURGE_LOSS_STREAK", "3"))
SURGE_PAUSE_MIN = int(os.getenv("SURGE_PAUSE_MIN", "30"))
SURGE_DAY_LOSS = float(os.getenv("SURGE_DAY_LOSS", "0.06"))
SURGE_REGIME_Z = float(os.getenv("SURGE_REGIME_Z", "-2.0"))
SURGE_LOCK_R = float(os.getenv("SURGE_LOCK_R", "0.8"))
SURGE_STOP_K = float(os.getenv("SURGE_STOP_K", "12.0"))             # 손절폭 = 최근 1분 평균 변동폭 × K (아래 상·하한 안에서)
SURGE_VIRTUAL_MAX = int(os.getenv("SURGE_VIRTUAL_MAX", "6"))
SURGE_WL_ENABLE = os.getenv("SURGE_WL_ENABLE", "1") == "1"
SURGE_WL_ALERT = os.getenv("SURGE_WL_ALERT", "0") == "1"           # 👀 대기 목록 알림 — 끔 (선진입 🎯 알림이 대신함)
SURGE_WL_TTL = int(os.getenv("SURGE_WL_TTL", "30"))                # 대기 목록 보관(분)
SURGE_FIRE_ALERT = os.getenv("SURGE_FIRE_ALERT", "0") == "1"          # 0 = 🚀 급등 포착 알림 끔 (선진입 알림만) — 포착은 조용히 기록·학습
SURGE_REQUIRE_WL = os.getenv("SURGE_REQUIRE_WL", "0") == "1"        # 대기 목록(사전 신호)에 먼저 올라온 종목만 급등 알림 → 알림 수↓·초기 진입
SURGE_PRE_ENABLE = os.getenv("SURGE_PRE_ENABLE", "1") == "1"        # 선진입: 대기 목록('돌파 직전')에 오르는 순간 미리 들어가 있게 알림
SURGE_PRE_KINDS = os.getenv("SURGE_PRE_KINDS", "돌파 직전")
SURGE_PRE_MAX_MIN = float(os.getenv("SURGE_PRE_MAX_MIN", "30"))      # 이 시간 안에 급등이 안 오면 정리
SURGE_PRE_STOP_K = float(os.getenv("SURGE_PRE_STOP_K", "1.0"))       # 선진입 손절폭 = 급등 손절폭 × K
SURGE_PRE_MAX_OPEN = int(os.getenv("SURGE_PRE_MAX_OPEN", "6"))       # 시장당 동시 선진입 상한
SURGE_WL_MAX = int(os.getenv("SURGE_WL_MAX", "5"))                # 시장당 동시 보관 수
SURGE_WL_DIGEST_MIN = int(os.getenv("SURGE_WL_DIGEST_MIN", "30"))   # 같은 시장 후보 알림 최소 간격(분)
SURGE_WL_SHOW = int(os.getenv("SURGE_WL_SHOW", "3"))               # 한 번에 보여줄 후보 수
SURGE_WL_KINDS = os.getenv("SURGE_WL_KINDS", "돌파 직전")           # 알림으로 보낼 종류 (쉼표 구분: 돌파 직전,수축 뒤 거래량 증가,BTC 선행). 나머지는 /급등 에서만 보임
SURGE_DAY_MAX = float(os.getenv("SURGE_DAY_MAX", "0.15"))             # 오늘 이미 이만큼 오른 코인은 선진입 제외 (늦은 추격 방지)
SURGE_DAY_MAX_STOCK = float(os.getenv("SURGE_DAY_MAX_STOCK", "0.20"))
SURGE_PRE_BENCH_Z = float(os.getenv("SURGE_PRE_BENCH_Z", "-0.5"))      # 시장(BTC·지수) 흐름이 이보다 약하면 선진입 안 함
SURGE_PRE_VOLK_UPBIT = float(os.getenv("SURGE_PRE_VOLK_UPBIT", "3.5")) # 코인 선진입은 거래량이 더 확실할 때만
SURGE_EARLY_ENABLE = os.getenv("SURGE_EARLY_ENABLE", "1") == "1"       # 코인: 20초 사이에 바로 돌파해 버린 종목도 '초입'이면 선진입으로 알림
SURGE_EARLY_EXT = float(os.getenv("SURGE_EARLY_EXT", "0.008"))         # 직전 고점 위로 이만큼 이내면 초입
SURGE_WL_NEAR = float(os.getenv("SURGE_WL_NEAR", "0.003"))         # 직전 고점까지 남은 거리 상한
SURGE_WL_RET3 = float(os.getenv("SURGE_WL_RET3", "0.003"))
SURGE_WL_VOLK = float(os.getenv("SURGE_WL_VOLK", "2.5"))
SURGE_TUNE_MIN_N = int(os.getenv("SURGE_TUNE_MIN_N", "12"))
SURGE_KR_START = int(os.getenv("SURGE_KR_START", "912"))           # 장 시작 후 기준선(분봉 12개)이 쌓인 뒤부터
SURGE_KR_END = int(os.getenv("SURGE_KR_END", "1510"))
SURGE_US_START = int(os.getenv("SURGE_US_START", "942"))
SURGE_US_END = int(os.getenv("SURGE_US_END", "1545"))
SURGE_LIMITUP = float(os.getenv("SURGE_LIMITUP", "0.27"))          # 국내 당일 +27% 이상은 상한가 근처로 보고 신규 진입 안 함


def _sv(name, up, kr, us):
    return {"upbit": float(os.getenv(f"{name}_UPBIT", up)), "kr_stock": float(os.getenv(f"{name}_KR", kr)),
            "us_stock": float(os.getenv(f"{name}_US", us))}


SG_VOLK = _sv("SURGE_VOLK", 3.5, 4.0, 4.0)           # 최근 3분 거래량 ÷ 평소
SG_MIN3 = _sv("SURGE_MIN3", 0.007, 0.009, 0.009)     # 3분 최소 상승폭
SG_MAX3 = _sv("SURGE_MAX3", 0.05, 0.08, 0.08)        # 3분에 이미 이만큼 올랐으면 늦음
SG_MAX10 = _sv("SURGE_MAX10", 0.08, 0.12, 0.12)      # 10분 기준 추격 한도
SG_TURN = _sv("SURGE_TURN", 3e7, 5e7, 1.5e5)         # 분당 거래대금 하한 (원 / 원 / 달러)
SG_PRICE = _sv("SURGE_PRICE", 300, 2000, 2.0)        # 호가 단위 부담이 큰 저가 종목 제외
SG_STOP_LO = _sv("SURGE_STOP_LO", 0.03, 0.04, 0.04)
SG_STOP_HI = _sv("SURGE_STOP_HI", 0.10, 0.10, 0.10)
SG_FEE = _sv("SURGE_FEE", 0.0030, 0.0040, 0.0030)    # 수수료·세금·슬리피지 합 (왕복)
SG_N = {k: int(x) for k, x in _sv("SURGE_N", 70, 60, 60).items()}   # 한 번에 훑는 종목 수
SG_REGIME_MIN = _sv("SURGE_REGIME_MIN", 0.006, 0.003, 0.003)   # 시장 급락 판정에 필요한 최소 하락폭(30분)
SG_MOVER_MIN3 = float(os.getenv("SURGE_MOVER_MIN3", "0.006"))   # 업비트: 전체 시세 스냅샷으로 잡는 '움직이는 종목' 기준
SG_UP_QV_MIN = float(os.getenv("SURGE_UP_QV_MIN", "1e9"))        # 업비트 24시간 거래대금 하한(10억)

SG = {"v": {v: {} for v in SUPPORTED_VENUES}, "last": None, "err": 0, "sent": 0, "uni": {}, "snap": {}, "bench": {},
      "ep_off": {}, "ep_fail": defaultdict(int), "adj": {v: 0.0 for v in SUPPORTED_VENUES}, "wl_pending": defaultdict(list),
      "wl_sent": defaultdict(float), "tune_log": deque(maxlen=10), "kr_fb": (0.0, [])}
SG_REJ_ORDER = ["데이터 부족", "가격대", "거래대금", "거래량", "상승폭", "고점돌파", "매수우위", "이미 급등", "윗꼬리", "상한가 근처"]


def init_surge_db():
    with db() as c:
        c.execute("""CREATE TABLE IF NOT EXISTS surge_wl(
            venue TEXT, symbol TEXT, ts REAL, kind TEXT, price REAL, note TEXT, fired INTEGER DEFAULT 0, fire_ts REAL, fire_px REAL,
            PRIMARY KEY(venue, symbol, ts))""")
        c.execute("CREATE INDEX IF NOT EXISTS idx_surge_wl ON surge_wl(venue, fired, ts)")
    for v in SUPPORTED_VENUES:
        try:
            SG["adj"][v] = float(state_get(f"surge_adj_{v}", "0") or 0)
        except Exception:
            SG["adj"][v] = 0.0


def _f(x, d=0.0):
    try:
        return float(str(x).replace(",", ""))
    except Exception:
        return d


def volk_thr(venue: str) -> float:
    t = LRN["thr"][venue].get("volk")
    if t:
        return max(2.0, t)
    return max(2.0, SG_VOLK[venue] + SG["adj"].get(venue, 0.0))


def _fmt_money(venue: str, x: float) -> str:
    if venue == "us_stock":
        return f"${x/1e6:.1f}M" if x >= 1e6 else f"${x/1e3:.0f}K"
    return f"{x/1e8:.1f}억원" if x >= 1e8 else (f"{x/1e4:.0f}만원" if x >= 1e4 else f"{x:.0f}원")


def _ep_off(name: str) -> bool:
    return time.time() < SG["ep_off"].get(name, 0.0)


def _ep_fail(name: str, ok: bool):
    """같은 순위 API가 3번 연속 실패하면 30분 쉼 (미검증 API가 계속 오류 알림을 만들지 않게)"""
    if ok:
        SG["ep_fail"][name] = 0
        return
    SG["ep_fail"][name] += 1
    if SG["ep_fail"][name] >= 3:
        SG["ep_off"][name] = time.time() + 1800
        SG["ep_fail"][name] = 0
        note_error("급등 순위", f"{name} 3회 연속 실패 → 30분 쉬고 거래대금 순위로 대체")


# ---------- 종목 풀 ----------
def _kr_rank(ad, blng: str, mkt: str) -> list:
    js = ad._get("/uapi/domestic-stock/v1/quotations/volume-rank", "FHPST01710000", {
        "FID_COND_MRKT_DIV_CODE": "J", "FID_COND_SCR_DIV_CODE": "20171", "FID_INPUT_ISCD": mkt, "FID_DIV_CLS_CODE": "1",
        "FID_BLNG_CLS_CODE": blng, "FID_TRGT_CLS_CODE": "111111111", "FID_TRGT_EXLS_CLS_CODE": "1110011101",
        "FID_INPUT_PRICE_1": "", "FID_INPUT_PRICE_2": "", "FID_VOL_CNT": "", "FID_INPUT_DATE_1": ""})
    out = []
    for it in (js or {}).get("output") or []:
        code = (it.get("mksc_shrn_iscd") or it.get("stck_shrn_iscd") or "").strip()
        name = (it.get("hts_kor_isnm") or "").strip()
        if len(code) == 6 and code.isalnum() and not is_kr_etf(name):
            if name:
                SYMBOL_NAMES[("kr_stock", code)] = name
            out.append((code, _f(it.get("prdy_ctrt")) / 100.0))
    return out


def _kr_fluct(ad) -> list:
    js = ad._get("/uapi/domestic-stock/v1/ranking/fluctuation", "FHPST01700000", {
        "fid_cond_mrkt_div_code": "J", "fid_cond_scr_div_code": "20170", "fid_input_iscd": "0000", "fid_rank_sort_cls_code": "0",
        "fid_input_cnt_1": "0", "fid_prc_cls_code": "0", "fid_input_price_1": "", "fid_input_price_2": "", "fid_vol_cnt": "",
        "fid_trgt_cls_code": "0", "fid_trgt_exls_cls_code": "0", "fid_div_cls_code": "0", "fid_rsfl_rate1": "", "fid_rsfl_rate2": ""})
    out = []
    for it in (js or {}).get("output") or []:
        code = (it.get("stck_shrn_iscd") or it.get("mksc_shrn_iscd") or "").strip()
        name = (it.get("hts_kor_isnm") or "").strip()
        if len(code) == 6 and code.isalnum() and not is_kr_etf(name):
            if name:
                SYMBOL_NAMES[("kr_stock", code)] = name
            out.append((code, _f(it.get("prdy_ctrt")) / 100.0))
    return out


def surge_universe_kr() -> list:
    ad = ADAPTERS["kr_stock"]
    found, srcs = {}, []
    for blng, label in (("3", "거래대금"), ("1", "거래증가율")):
        key = f"kr_rank{blng}"
        if _ep_off(key):
            continue
        got = 0
        for mkt in ("0001", "1001"):
            for code, chg in _kr_rank(ad, blng, mkt):
                if code != KR_BENCHMARK:
                    found.setdefault(code, chg)
                    got += 1
        _ep_fail(key, got > 0)
        if got:
            srcs.append(f"{label}순위")
    if not _ep_off("kr_fluct"):
        rows = _kr_fluct(ad)
        _ep_fail("kr_fluct", bool(rows))
        for code, chg in rows:
            found.setdefault(code, chg)
        if rows:
            srcs.append("등락률순위")
    if len(found) < 10:                                   # 순위 API 전부 실패 → 거래대금 상위 기본 목록
        ts, fb = SG["kr_fb"]
        if time.time() - ts > 600 or not fb:
            try:
                fb = [s for s in ad.get_symbols() if s != KR_BENCHMARK]
            except Exception:
                fb = [c for c, _ in KR_FALLBACK_TOP50]
            SG["kr_fb"] = (time.time(), fb)
        for c in fb:
            found.setdefault(c, None)
        srcs = ["기본 목록(순위 조회 실패)"]
    SG["v"]["kr_stock"]["uni_src"] = " + ".join(srcs)
    ranked = sorted(found.items(), key=lambda kv: -(kv[1] if kv[1] is not None else 0.0))   # 오른 종목 먼저
    return ranked[:SG_N["kr_stock"] + 20]


def _us_rank(ad, path: str, tr: str, params: dict) -> list:
    js = ad._get(path, tr, params)
    out = []
    for it in (js or {}).get("output2") or []:
        sym = (it.get("symb") or "").strip().upper()
        name = it.get("ename") or it.get("name") or ""
        if sym and sym.isalpha() and len(sym) <= 5 and not is_us_etf(sym, name):
            out.append((sym, _f(it.get("rate")) / 100.0 if it.get("rate") not in (None, "") else None))
    return out


def surge_universe_us() -> list:
    ad = ADAPTERS["us_stock"]
    found, srcs = {}, []
    for excd in ("NAS", "NYS"):
        if not _ep_off("us_updown"):
            rows = _us_rank(ad, "/uapi/overseas-stock/v1/ranking/updown-rate", "HHDFS76290000",
                            {"KEYB": "", "AUTH": "", "EXCD": excd, "GUBN": "1", "NDAY": "0", "VOL_RANG": "0"})
            _ep_fail("us_updown", bool(rows))
            for s, chg in rows:
                US_EXCD_CACHE[s] = excd
                found.setdefault(s, chg)
            if rows and "상승률순위" not in srcs:
                srcs.append("상승률순위")
        if not _ep_off("us_vsurge"):
            rows = _us_rank(ad, "/uapi/overseas-stock/v1/ranking/volume-surge", "HHDFS76270000",
                            {"KEYB": "", "AUTH": "", "EXCD": excd, "MIXN": "0", "VOL_RANG": "0"})
            _ep_fail("us_vsurge", bool(rows))
            for s, chg in rows:
                US_EXCD_CACHE[s] = excd
                found.setdefault(s, chg)
            if rows and "거래량급증순위" not in srcs:
                srcs.append("거래량급증순위")
    ts, base = SG.get("us_fb", (0.0, []))
    if time.time() - ts > 600 or not base:                # 거래대금 상위(기존 순위 API)는 10분마다
        try:
            base = [s for s in ad.get_symbols() if s != US_BENCHMARK]
        except Exception:
            base = [s for s, _ in US_FALLBACK_TOP50]
        SG["us_fb"] = (time.time(), base)
    for s in base:
        found.setdefault(s, None)
    srcs.append("거래대금순위")
    SG["v"]["us_stock"]["uni_src"] = " + ".join(srcs)
    ranked = sorted(found.items(), key=lambda kv: -(kv[1] if kv[1] is not None else 0.0))
    return ranked[:SG_N["us_stock"] + 20]


def surge_universe_upbit() -> list:
    ad = ADAPTERS["upbit"]
    if not ad.ex:
        return []
    tickers = ad.ex.fetch_tickers()
    now = time.time()
    rows = []
    for s, t in tickers.items():
        if not s.endswith("/KRW") or s in STABLES:
            continue
        last, qv = _f(t.get("last")), _f(t.get("quoteVolume"))
        if last <= 0:
            continue
        pct = t.get("percentage")
        rows.append((s, last, qv, (_f(pct) / 100.0 if pct is not None else None)))
    movers = []
    for s, last, qv, pct in rows:                          # 1~4분 전 가격과 비교해 '지금 움직이는' 종목 포착
        dq = SG["snap"].setdefault(s, deque(maxlen=30))
        dq.append((now, last))
        ref = None
        for ts, px in dq:
            if 60 <= now - ts <= 240:
                ref = px
                break
        if ref and last / ref - 1 >= SG_MOVER_MIN3 and qv >= SG_UP_QV_MIN:
            movers.append((s, last / ref - 1))
    top = sorted(rows, key=lambda r: -r[2])[:SG_N["upbit"]]
    out = {s: pct for s, _, _, pct in top}
    pct_of = {s: pct for s, _, _, pct in rows}
    for s, mv in sorted(movers, key=lambda x: -x[1])[:25]:
        out.setdefault(s, pct_of.get(s))
    SG["v"]["upbit"]["uni_src"] = f"거래대금 상위 {len(top)} + 움직이는 종목 {len(out) - len(top)}"
    return list(out.items())


def surge_universe(venue: str) -> list:
    ttl = 15 if venue == "upbit" else 45
    c = SG["uni"].get(venue)
    if c and time.time() - c[0] < ttl:
        return c[1]
    try:
        if venue == "upbit":
            res = surge_universe_upbit()
        elif venue == "kr_stock":
            res = surge_universe_kr()
        else:
            res = surge_universe_us()
    except Exception as e:
        note_error(f"급등 종목풀 {venue}", e)
        res = c[1] if c else []
    SG["uni"][venue] = (time.time(), res)
    return res


# ---------- 지표 ----------
def _safe_pat(bars):
    try:
        return chart_patterns(bars)
    except Exception as e:
        note_error("차트 패턴", e)
        return {}


def surge_metrics(bars: list, venue: str):
    """1분봉 [(ts,o,h,l,c,v)] 오래된 순 → 급등 지표. 마지막 봉은 진행 중일 수 있음"""
    n = len(bars)
    if n < SURGE_MIN_BARS:
        return None
    o = [b[1] for b in bars]
    h = [b[2] for b in bars]
    lo = [b[3] for b in bars]
    c = [b[4] for b in bars]
    v = [b[5] for b in bars]
    p = c[-1]
    base_list = v[-(SURGE_BASE_N + 3):-3]
    if len(base_list) < 8:
        return None
    med, mean = float(np.median(base_list)), float(np.mean(base_list))
    base = max(med, 0.5 * mean, 1e-9)                     # 거래가 듬성듬성한 종목에서 중앙값이 0이 되는 왜곡 방지
    v3 = sum(v[-3:]) / 3.0
    hi_prev = max(h[-21:-3]) if n >= 8 else max(h[:-3])
    hi3, lo3 = max(h[-3:]), min(lo[-3:])
    pos = (p - lo3) / (hi3 - lo3) if hi3 > lo3 else 0.5
    ups = sum(1 for i in (-3, -2, -1) if c[i] > o[i])
    rng = h[-1] - lo[-1]
    uw = (h[-1] - max(o[-1], c[-1])) / rng if rng > 0 else 0.0
    k = min(20, n)
    atr = float(np.mean([(h[-i] - lo[-i]) / c[-i] for i in range(1, k + 1)]))
    rng_recent = float(np.mean([(h[-i] - lo[-i]) / c[-i] for i in range(1, 9)]))
    prior = [(h[-i] - lo[-i]) / c[-i] for i in range(9, min(39, n) + 1)]
    sq = rng_recent / (float(np.mean(prior)) or 1e-9) if len(prior) >= 8 else 1.0
    vtr = (sum(v[-5:]) / 5.0) / max(sum(v[-15:-5]) / max(len(v[-15:-5]), 1), 1e-9) if n >= 15 else 1.0
    return {"p": p, "volk": v3 / base, "ret3": p / c[-4] - 1, "ret5": p / c[-6] - 1 if n >= 6 else 0.0,
            "ret10": p / c[-11] - 1 if n >= 11 else p / c[0] - 1, "hi_prev": hi_prev, "breakout": p >= hi_prev * 0.9995,
            "near_hi": hi_prev / p - 1, "pos": pos, "ups": ups, "uw": uw, "rng1": rng / p if p else 0.0, "atr": atr,
            "turn1": p * v3, "sq": sq, "vtr": vtr, "ts": bars[-1][0], "pat": _safe_pat(bars)}


def surge_check(venue: str, m: dict, day_chg=None):
    """→ (통과, 탈락 사유 목록(앞쪽이 가장 중요), 점수)"""
    vt = volk_thr(venue)
    fails = []
    if m["p"] < SG_PRICE[venue]:
        fails.append("가격대")
    if m["turn1"] < SG_TURN[venue]:
        fails.append("거래대금")
    if m["volk"] < vt:
        fails.append("거래량")
    if m["ret3"] < min3_thr(venue):
        fails.append("상승폭")
    if not m["breakout"]:
        fails.append("고점돌파")
    if m["ups"] < 2 or m["pos"] < 0.6:
        fails.append("매수우위")
    if m["ret3"] > SG_MAX3[venue] or m["ret10"] > SG_MAX10[venue]:
        fails.append("이미 급등")
    if m["uw"] > 0.55 and m["rng1"] >= 0.004:
        fails.append("윗꼬리")
    if venue == "kr_stock" and day_chg is not None and day_chg >= SURGE_LIMITUP:
        fails.append("상한가 근처")
    score = min(m["volk"], 20.0) / vt + m["ret3"] / min3_thr(venue) + 0.5 * m["pos"] + 0.3 * m["ups"]
    return (not fails), fails, score


def surge_stop_pct(venue: str, m: dict) -> float:
    return min(SURGE_STOP_ABS_MAX, min(SG_STOP_HI[venue], max(SG_STOP_LO[venue], SURGE_STOP_K * m["atr"])) * LRN["stopm"][venue])


# ---------- 시장 흐름·방어 ----------
def _surge_bench(venue: str) -> dict:
    c = SG["bench"].get(venue)
    if c and time.time() - c[0] < 60:
        return c[1]
    res = {"ok": False, "z": 0.0, "ret30": 0.0, "r5": 0.0}
    try:
        bars = [b for b in _fetch_minutes(venue, BENCH[venue], 45) if b[4] > 0]
        if len(bars) >= 20:
            cl = [b[4] for b in bars]
            s = float(np.std(np.diff(np.log(cl)))) or 1e-6
            n = min(30, len(cl) - 1)
            ret = cl[-1] / cl[-1 - n] - 1
            res = {"ok": True, "z": ret / (s * math.sqrt(n)), "ret30": ret, "r5": cl[-1] / cl[-6] - 1}
    except Exception as e:
        note_error(f"급등 시장흐름 {venue}", e)
    SG["bench"][venue] = (time.time(), res)
    return res


def _day_start_ts() -> float:
    return datetime.now(KST).replace(hour=0, minute=0, second=0, microsecond=0).timestamp()


def surge_pause_reason(venue: str, bench: dict):
    now = time.time()
    with db() as c:
        last = c.execute("""SELECT exit_ret, closed_ts FROM watch WHERE kind='surge' AND source='surge' AND venue=? AND closed=1
                            AND exit_ret IS NOT NULL ORDER BY closed_ts DESC LIMIT ?""", (venue, SURGE_LOSS_STREAK)).fetchall()
        day = c.execute("""SELECT COALESCE(SUM(exit_ret),0) FROM watch WHERE kind='surge' AND source='surge' AND venue=? AND closed=1
                           AND exit_ret IS NOT NULL AND closed_ts>=?""", (venue, _day_start_ts())).fetchone()[0]
    if len(last) >= SURGE_LOSS_STREAK and all(r[0] < 0 for r in last) and now - last[0][1] < SURGE_PAUSE_MIN * 60:
        left = int((SURGE_PAUSE_MIN * 60 - (now - last[0][1])) // 60) + 1
        return f"연속 손절 {SURGE_LOSS_STREAK}회 → {left}분 더 쉬는 중"
    if day <= -SURGE_DAY_LOSS:
        return f"오늘 손실 {day*100:.1f}%p (한도 -{SURGE_DAY_LOSS*100:.0f}%p) → 내일까지 쉼"
    if bench.get("ok") and bench["z"] <= SURGE_REGIME_Z and bench["ret30"] <= -SG_REGIME_MIN[venue]:
        return f"시장 급락 중 (기준 종목 30분 {bench['ret30']*100:+.1f}%) → 신규 진입 중단"
    return None


def _surge_block(venue: str, sym: str):
    """→ (사유, 가상 추적 대상 여부) / 막을 이유 없으면 (None, False)"""
    now = time.time()
    with db() as c:
        dup = c.execute("SELECT 1 FROM watch WHERE kind='surge' AND source='surge' AND venue=? AND symbol=? AND (closed=0 OR start_ts>=?) LIMIT 1",
                        (venue, sym, now - SURGE_COOLDOWN_MIN * 60)).fetchone()
        if dup:
            return "쿨다운(같은 종목 최근 알림)", False
        n_open = c.execute("SELECT COUNT(*) FROM watch WHERE kind='surge' AND source='surge' AND venue=? AND closed=0", (venue,)).fetchone()[0]
        n_hour = c.execute("SELECT COUNT(*) FROM watch WHERE kind='surge' AND source='surge' AND venue=? AND start_ts>=?", (venue, now - 3600)).fetchone()[0]
    if n_open >= SURGE_MAX_OPEN:
        return f"동시 보유 상한 {SURGE_MAX_OPEN}", True
    if n_hour >= SURGE_HOUR_CAP:
        return f"시간당 발송 상한 {SURGE_HOUR_CAP}", True
    return None, False


# ---------- 청산 ----------
def _stock_day_end(venue: str, now_ts: float) -> bool:
    if venue == "kr_stock":
        d = datetime.fromtimestamp(now_ts, KST)
        return d.hour * 100 + d.minute >= 1515
    if venue == "us_stock":
        d = datetime.fromtimestamp(now_ts, NYT)
        return d.hour * 100 + d.minute >= 1550
    return False


def surge_exit(w: dict, r: dict, now: float) -> tuple:
    """급등 단타 청산 판단 → (행동, 이유). 행동: sell_all / hold_up / none"""
    v = w["venue"]
    e, p, peak = w["entry_price"], r["p"], w["peak"]
    stop = w.get("stop_pct") or SG_STOP_LO[v] * 1.3
    tstop = min(stop, SURGE_TRAIL_CAP)                       # 잠금·추적 기준폭 (손절이 넓어도 이익은 이 폭으로 지킴)
    fee = SG_FEE[v]
    ret, pk = p / e - 1, peak / e - 1
    mins_tot = (now - w["start_ts"]) / 60.0
    t_ref = (w.get("advice_ts") or w["start_ts"]) if w.get("setup") == "PRE_UP" else w["start_ts"]
    mins = (now - t_ref) / 60.0                             # 급등이 시작된 뒤 경과(선진입은 시작 시점부터)
    bars = r.get("bars") or []
    cl = [b[4] for b in bars]
    down2 = len(cl) >= 3 and cl[-1] < cl[-2] < cl[-3]
    if ret <= -stop:
        return "sell_all", f"손절선 -{stop*100:.1f}% 이탈"
    if not w.get("bought") and mins_tot >= SURGE_TRACK_MAX_MIN:
        return "sell_all", "학습용 추적 종료 (안 사신 종목)"
    if w.get("setup") == "PRE":                              # 선진입: 급등이 오는지 기다리는 단계
        mm = surge_metrics(bars, v) if bars else None
        if (mm and surge_check(v, mm, None)[0]) or pk >= tstop * SURGE_LOCK_R:
            w["setup"] = "PRE_UP"
            with db() as c:
                c.execute("UPDATE watch SET setup='PRE_UP', advice_ts=? WHERE wid=?", (now, w["wid"]))
                c.execute("UPDATE surge_wl SET fired=1, fire_ts=?, fire_px=? WHERE venue=? AND symbol=? AND fired=0 AND ts>=?",
                          (now, p, v, w["symbol"], w["start_ts"] - SURGE_WL_TTL * 60))
            if w.get("bought"):
              send_telegram(f"🚀 <b>급등 시작 — 선진입 종목 보유 유지</b> {VENUE_META[v][0]} <b>{html.escape(fmt_symbol(v, w['symbol']))}</b>\n"
                            f"• 지금 {fmt_price(v, p)} ({ret*100:+.1f}%) · 미리 들어간 보람이 있는 구간 — 이제부터 이익 잠금·고점 추적, 매도 타이밍은 알림으로")
            return "none", ""
        if mins_tot >= SURGE_PRE_MAX_MIN:
            return "sell_all", f"급등이 {mins_tot:.0f}분 안에 안 왔어요 (선진입 {ret*100:+.1f}%) → 정리"
        return "none", ""
    lock_on = pk >= tstop * SURGE_LOCK_R
    floor = None
    if lock_on:
        mult = 0.45 if pk >= 3 * tstop else (0.55 if pk >= 2 * tstop else 0.7)
        trail = tstop * mult * LRN["trm"][v]
        be = e * (1 + fee)
        floor = max(be, peak * (1 - trail))
        if p <= floor:
            if floor <= be * 1.0005:
                return "sell_all", "이익 잠금선(본전) 이탈 → 정리"
            return "sell_all", f"고점 +{pk*100:.1f}%에서 -{trail*100:.1f}% 밀림 → 이익 확정"
    if len(bars) >= 6 and ret >= 0.8 * tstop:               # 거래량 폭발 + 긴 윗꼬리 = 고점 신호
        o_, h_, l_, c_, v_ = bars[-1][1], bars[-1][2], bars[-1][3], bars[-1][4], bars[-1][5]
        rg = h_ - l_
        prior_v = sorted(b[5] for b in bars[-21:-1])
        med_v = prior_v[len(prior_v) // 2] if prior_v else 0
        if rg > 0 and (h_ - max(o_, c_)) / rg >= 0.5 and med_v > 0 and v_ >= 3 * med_v and c_ < h_ * 0.995:
            return "sell_all", "거래량 폭발 + 긴 윗꼬리 → 고점 신호, 정리"
    if ret > 0 and pk >= 0.5 * tstop and down2 and r["vsurge"] < 1.0 and ret < pk * 0.6:
        return "sell_all", "상승 힘 빠짐 (2분 연속 하락 + 거래량 식음) → 정리"
    if SURGE_FAILFAST_MIN > 0 and mins >= SURGE_FAILFAST_MIN and ret <= -0.45 * stop and down2:
        return "sell_all", f"불발 (진입 후 {mins:.0f}분, {ret*100:+.1f}%에 하락 이어짐) → 손절선 전에 정리"
    if SURGE_NOPROG_MIN > 0 and mins >= SURGE_NOPROG_MIN and pk < 0.3 * tstop:
        return "sell_all", f"탄력 없음 ({mins:.0f}분 동안 최고 {pk*100:+.1f}%) → 정리"
    if SURGE_MAX_HOLD_MIN > 0 and mins_tot >= SURGE_MAX_HOLD_MIN + (SURGE_PRE_MAX_MIN if w.get("setup") == "PRE_UP" else 0):
        return "sell_all", f"최대 보유 시간 → 정리"
    if v != "upbit" and _stock_day_end(v, now):
        return "sell_all", "장 마감 전 정리 (당일 청산 원칙)"
    if lock_on:
        return "hold_up", f"이익 잠금 — 지금 {ret*100:+.1f}% (고점 {pk*100:+.1f}%) · 매도선 {fmt_price(v, floor)} (이 아래로 내려오면 매도 알림, 더 오르면 매도선도 같이 올라가요)"
    return "none", ""


def _surge_watch_msg(w: dict, act: str, why: str, r: dict) -> str:
    v = w["venue"]
    icon = VENUE_META.get(v, ("", v))[0]
    ret = r["p"] / w["entry_price"] - 1
    pk = w["peak"] / w["entry_price"] - 1
    sym = html.escape(fmt_symbol(v, w["symbol"]))
    if act == "hold_up":
        return f"🟢 <b>이익 잠금</b> {icon} <b>{sym}</b>\n• {html.escape(why)}"
    if why.startswith("손절"):
        head = "🛑 <b>손절 매도</b>"
    elif ret > SG_FEE[v]:
        head = "💰 <b>매도 (이익)</b>"
    else:
        head = "🔴 <b>매도</b>"
    return (f"{head} {icon} <b>{sym}</b>\n"
            f"• 지금 {fmt_price(v, r['p'])} ({ret*100:+.1f}%) · 매수 {fmt_price(v, w['entry_price'])} · 고점 {pk*100:+.1f}%\n"
            f"• 이유: {html.escape(why)}")


# ---------- 알림 ----------
def build_surge_message(venue: str, sym: str, m: dict, stop: float, wl, day_chg) -> str:
    icon, vname = VENUE_META[venue]
    p = m["p"]
    sig = []
    sig.append(f"거래량 평소의 <b>{m['volk']:.1f}배</b>")
    sig.append("직전 고점 돌파")
    sig.append(f"상승봉 {m['ups']}/3")
    sig.append(f"분당 거래대금 {_fmt_money(venue, m['turn1'])}")
    day = f" (오늘 {day_chg*100:+.1f}%)" if day_chg is not None else ""
    lines = [f"🚀 <b>급등 포착 · 지금 시장가</b> (사셨으면 '샀다' 보내세요 → 그때부터 매도 알림 · 안 사셔도 기록·학습은 계속)",
             f"{icon} {vname} · <b>{html.escape(fmt_symbol(venue, sym))}</b>",
             f"• 현재가 <b>{fmt_price(venue, p)}</b> · 3분 {m['ret3']*100:+.1f}% · 10분 {m['ret10']*100:+.1f}%{day}",
             "• " + " · ".join(sig),
             f"• 손절 <b>{fmt_price(venue, p*(1-stop))}</b> (-{stop*100:.1f}%) · +{stop*SURGE_LOCK_R*100:.1f}% 넘으면 매도선을 본전 위로 올리며 고점 추적",
             f"• 알림가 {fmt_price(venue, p*(1+0.4*stop))} (+{0.4*stop*100:.1f}%) 넘게 이미 올랐으면 건너뛰세요 (추격 금지)",
             "• 보유 시간·이익 상한 없음 — 20초마다 차트를 다시 보고 계속 들고 갈지 판단" + (" · 장 마감 전 정리" if venue != "upbit" else "")]
    if wl:
        lines.append(f"• 👀 대기 목록에 있던 종목 ({wl[0]}분 전 '{wl[1]}')")
    lines.append(f"• 체결가가 다르면 '샀다 가격' 으로 보내 주세요 (매수가 보정)")
    return "\n".join(lines)


def _wl_mark_fire(venue: str, sym: str, price: float):
    now = time.time()
    with db() as c:
        row = c.execute("SELECT ts, kind FROM surge_wl WHERE venue=? AND symbol=? AND fired=0 AND ts>=? ORDER BY ts DESC LIMIT 1",
                        (venue, sym, now - SURGE_WL_TTL * 60)).fetchone()
        if not row:
            return None
        c.execute("UPDATE surge_wl SET fired=1, fire_ts=?, fire_px=? WHERE venue=? AND symbol=? AND ts=?", (now, price, venue, sym, row[0]))
    return int((now - row[0]) // 60), row[1]


def surge_alert(venue: str, sym: str, m: dict, day_chg, feat: dict = None):
    p = m["p"]
    stop = surge_stop_pct(venue, m)
    wl = _wl_mark_fire(venue, sym, p)
    wid = f"surge|{venue}|{sym}|{int(time.time())}"
    watch_add(venue, sym, p, "SURGE", source="surge", wid=wid, kind="surge", stop_pct=stop, feat=feat)
    set_last_ctx(venue, sym, p, "SURGE", wid)
    send_telegram(build_surge_message(venue, sym, m, stop, wl, day_chg))
    SG["sent"] += 1


def surge_virtual(venue: str, sym: str, m: dict, feat: dict = None):
    """차단된 신호를 가상으로 따라가 '차단이 도움이 됐는지' 비교 (알림 없음)"""
    now = time.time()
    with db() as c:
        n = c.execute("SELECT COUNT(*) FROM watch WHERE source='virtual' AND venue=? AND closed=0", (venue,)).fetchone()[0]
        dup = c.execute("SELECT 1 FROM watch WHERE kind='surge' AND venue=? AND symbol=? AND (closed=0 OR start_ts>=?) LIMIT 1",
                        (venue, sym, now - SURGE_COOLDOWN_MIN * 60)).fetchone()
    if n >= SURGE_VIRTUAL_MAX or dup:
        return
    watch_add(venue, sym, m["p"], "SURGE", source="virtual", wid=f"virt|{venue}|{sym}|{int(now)}", kind="surge", stop_pct=surge_stop_pct(venue, m), feat=feat)


# ---------- 대기 목록 ----------
def _surge_prewatch(venue: str, m: dict, bench: dict, fails: list):
    if "가격대" in fails or "거래대금" in fails or "이미 급등" in fails or "상한가 근처" in fails:
        return None
    if 0 <= m["near_hi"] <= SURGE_WL_NEAR and m["volk"] >= SURGE_WL_VOLK and m["ret3"] >= SURGE_WL_RET3 and m["pos"] >= 0.6:
        return "돌파 직전", f"거래량 {m['volk']:.1f}배 · 직전 고점 {m['near_hi']*100:.1f}% 아래에서 대기"
    if m["sq"] <= 0.5 and m["vtr"] >= 1.8 and m["volk"] >= 1.5 and m["pos"] >= 0.5:
        return "수축 뒤 거래량 증가", f"변동폭 평소의 {m['sq']*100:.0f}%로 조여진 뒤 거래량 {m['vtr']:.1f}배↑"
    if venue == "upbit" and bench.get("ok") and bench["r5"] >= 0.01 and -0.002 <= m["ret5"] <= 0.003 and m["volk"] >= 1.5:
        return "BTC 선행", f"BTC 5분 {bench['r5']*100:+.1f}%인데 아직 {m['ret5']*100:+.1f}% (따라 오를 후보)"
    return None


def _wl_add(venue: str, sym: str, kind: str, price: float, note: str) -> bool:
    now = time.time()
    with db() as c:
        if c.execute("SELECT 1 FROM surge_wl WHERE venue=? AND symbol=? AND fired=0 AND ts>=?", (venue, sym, now - SURGE_WL_TTL * 60)).fetchone():
            return False
        if c.execute("SELECT COUNT(*) FROM surge_wl WHERE venue=? AND fired=0 AND ts>=?", (venue, now - SURGE_WL_TTL * 60)).fetchone()[0] >= SURGE_WL_MAX:
            return False
        c.execute("INSERT OR IGNORE INTO surge_wl(venue, symbol, ts, kind, price, note) VALUES(?,?,?,?,?,?)", (venue, sym, now, kind, price, note))
    return True


def _pre_ok(venue: str, m: dict, dchg, bench: dict, early: bool = False) -> bool:
    """선진입 품질 필터: 이미 많이 오른 종목·약한 시장·거래량 약한 신호는 제외"""
    cap = SURGE_DAY_MAX if venue == "upbit" else SURGE_DAY_MAX_STOCK
    if dchg is not None and dchg >= cap:
        return False
    if bench and bench.get("ok") and bench.get("z", 0.0) <= SURGE_PRE_BENCH_Z:
        return False
    if venue == "upbit" and m["volk"] < SURGE_PRE_VOLK_UPBIT:
        return False
    return m["pos"] >= (0.65 if venue == "upbit" else 0.6)


def surge_pre_entry(venue: str, sym: str, m: dict, note: str, pause) -> bool:
    """대기 목록에 오른 종목에 급등 전 미리 진입 (시간 제한). 성공하면 True"""
    if pause or auto_off(venue):
        return False
    reason, _ = _surge_block(venue, sym)
    if reason:
        return False
    with db() as c:
        n_pre = c.execute("SELECT COUNT(*) FROM watch WHERE setup IN ('PRE','PRE_UP') AND source='surge' AND venue=? AND closed=0", (venue,)).fetchone()[0]
    if n_pre >= SURGE_PRE_MAX_OPEN:
        return False
    stop = max(0.005, surge_stop_pct(venue, m) * SURGE_PRE_STOP_K)
    p = m["p"]
    feat = surge_feat(venue, m, _bench_cached(venue), None, pre=1)
    okm, _pm = surge_model_ok(venue, feat)
    if not okm:
        return False
    try:
        grade, ctext = confidence(venue, feat)
    except Exception as e:
        note_error("확신도", e)
        grade, ctext = "", ""
    feat["conf"] = {"A": 2, "B": 1, "C": 0}.get(grade, -1)
    wid = f"surge|{venue}|{sym}|{int(time.time())}"
    watch_add(venue, sym, p, "PRE", source="surge", wid=wid, kind="surge", stop_pct=stop, feat=feat)
    set_last_ctx(venue, sym, p, "PRE", wid)
    icon, vname = VENUE_META[venue]
    send_telegram(f"🎯 <b>선진입 후보 · 지금 시장가로 미리 들어가기</b> (급등 전)\n"
                  f"{icon} {vname} · <b>{html.escape(fmt_symbol(venue, sym))}</b>\n"
                  f"• 현재가 <b>{fmt_price(venue, p)}</b> · {html.escape(note)}\n"
                  + (pat_line(venue, m) + "\n" if pat_line(venue, m) else "")
                  + (f"• {ctext}\n" if ctext else "") +
                  f"• 손절 <b>{fmt_price(venue, p*(1-stop))}</b> (-{stop*100:.1f}%) · 알림가 {fmt_price(venue, p*(1+0.4*stop))} 넘게 올랐으면 건너뛰세요\n"
                  f"• 사셨으면 '샀다' 보내세요 · 급등이 오면 🚀 <b>보유 유지</b> + 이익 잠금·고점 추적 · {SURGE_PRE_MAX_MIN:.0f}분 안에 안 오면 정리 알림\n"
                  f"• ⚠️ 확인 전 진입이라 불발이 잦을 수 있어요 (/급등 에서 선진입 성적 확인)")
    SG["sent"] += 1
    return True


def _wl_active(venue: str, sym: str) -> bool:
    with db() as c:
        return c.execute("SELECT 1 FROM surge_wl WHERE venue=? AND symbol=? AND fired=0 AND ts>=? LIMIT 1",
                         (venue, sym, time.time() - SURGE_WL_TTL * 60)).fetchone() is not None


def _wl_digest(venue: str):
    kinds = {k.strip() for k in SURGE_WL_KINDS.split(",") if k.strip()}
    pend = [x for x in SG["wl_pending"][venue] if x[1] in kinds]
    if not (SURGE_WL_ALERT and pend) or time.time() - SG["wl_sent"][venue] < SURGE_WL_DIGEST_MIN * 60:
        SG["wl_pending"][venue] = pend[-SURGE_WL_SHOW * 2:]          # 쌓이기만 하고 못 보낸 것은 최근 것만 유지
        return
    icon, vname = VENUE_META[venue]
    lines = [f"👀 <b>곧 움직일 수 있는 후보</b> {icon} {vname} (30분 안에 급등 조건 근접 · 아직 매수 신호 아님)"]
    for sym, kind, note in pend[-SURGE_WL_SHOW:]:
        lines.append(f"• <b>{html.escape(fmt_symbol(venue, sym))}</b> — {kind}: {html.escape(note)}")
    lines.append("조건이 다 맞으면 🚀급등 포착 으로 알려드려요.")
    send_telegram("\n".join(lines))
    SG["wl_sent"][venue] = time.time()
    SG["wl_pending"][venue] = []


def wl_stats(venue=None, hours: int = 24) -> tuple:
    now = time.time()
    q = "SELECT fired, ts FROM surge_wl WHERE ts>=?"
    args = [now - hours * 3600]
    if venue:
        q += " AND venue=?"
        args.append(venue)
    with db() as c:
        rows = c.execute(q, args).fetchall()
    matured = [r for r in rows if r[0] == 1 or r[1] + SURGE_WL_TTL * 60 < now]
    return sum(1 for r in matured if r[0] == 1), len(matured)


# ---------- 훑기 ----------
def surge_session(venue: str, now_kst: datetime):
    if venue == "upbit":
        return True, ""
    if venue == "kr_stock":
        if now_kst.weekday() >= 5:
            return False, "휴장"
        hm = now_kst.hour * 100 + now_kst.minute
        if hm < SURGE_KR_START:
            return False, "장 시작 전·직후 (분봉 기준선 쌓는 중)"
        if hm > SURGE_KR_END:
            return False, "장 마감 임박 (신규 진입 중단)"
        return True, ""
    ny = now_kst.astimezone(NYT)
    if ny.weekday() >= 5:
        return False, "휴장"
    hm = ny.hour * 100 + ny.minute
    if hm < SURGE_US_START:
        return False, "장 시작 전·직후 (분봉 기준선 쌓는 중)"
    if hm > SURGE_US_END:
        return False, "장 마감 임박 (신규 진입 중단)"
    return True, ""


def surge_cycle(venue: str, now_kst: datetime):
    st = SG["v"][venue]
    ok, why = surge_session(venue, now_kst)
    st["time"] = now_kst.strftime("%H:%M:%S")
    st["ts"] = time.time()
    st["session"], st["why"] = ok, why
    st["budget_cut"] = False
    if not ok:
        return
    t0 = time.time()
    uni = surge_universe(venue)
    bench = _surge_bench(venue)
    pause = surge_pause_reason(venue, bench)
    rej, cands, scanned, near = defaultdict(int), [], 0, 0
    stale = 150 if venue == "upbit" else 300
    for sym, dchg in uni:
        if time.time() - t0 > SURGE_BUDGET:
            st["budget_cut"] = True
            break
        try:
            bars = [b for b in _fetch_minutes(venue, sym, 45) if b[4] > 0]
        except Exception as e:
            SG["err"] += 1
            note_error(f"급등 시세 {sym}", e)
            continue
        scanned += 1
        if not bars or time.time() - bars[-1][0] > stale:
            rej["데이터 부족"] += 1
            continue
        m = surge_metrics(bars, venue)
        if not m:
            rej["데이터 부족"] += 1
            continue
        okc, fails, score = surge_check(venue, m, dchg)
        if okc:
            cands.append((score, sym, m, dchg))
            if venue == "upbit" and SURGE_EARLY_ENABLE and not pause and not SURGE_FIRE_ALERT and m.get("hi_prev"):
                ext = m["p"] / m["hi_prev"] - 1
                if 0 <= ext <= SURGE_EARLY_EXT and _pre_ok(venue, m, dchg, bench):
                    try:
                        surge_pre_entry(venue, sym, m, f"돌파 초입: 직전 고점 +{ext*100:.1f}% 위 · 거래량 {m['volk']:.1f}배 (아직 초입)", pause)
                    except Exception as e:
                        note_error("초입 선진입", e)
            continue
        for key in SG_REJ_ORDER:
            if key in fails:
                rej[key] += 1
                break
        if len(fails) <= 1 and fails and fails[0] in ("거래량", "상승폭", "고점돌파"):
            near += 1
        if SURGE_SHADOW_ENABLE and len(fails) == 1 and not pause:
            f0 = fails[0]
            if (f0 == "거래량" and m["volk"] >= 0.6 * volk_thr(venue)) or (f0 == "상승폭" and m["ret3"] >= 0.6 * min3_thr(venue)) or f0 in ("고점돌파", "매수우위"):
                try:
                    _surge_shadow(venue, sym, m, bench, dchg)
                except Exception as e:
                    note_error("그림자 추적", e)
        if SURGE_WL_ENABLE:
            pw = _surge_prewatch(venue, m, bench, fails)
            if pw and _wl_add(venue, sym, pw[0], m["p"], pw[1]):
                kinds_pre = {k.strip() for k in SURGE_PRE_KINDS.split(",") if k.strip()}
                if SURGE_PRE_ENABLE and pw[0] in kinds_pre and _pre_ok(venue, m, dchg, bench) and surge_pre_entry(venue, sym, m, pw[1], pause):
                    continue
                SG["wl_pending"][venue].append((sym, pw[0], pw[1]))
    st.update({"symbols": scanned, "uni": len(uni), "cands": len(cands), "rej": dict(rej), "near": near, "pause": pause,
               "bench": bench, "secs": round(time.time() - t0)})
    sent = 0
    st.setdefault("blocked", defaultdict(int))
    cands.sort(key=lambda x: -x[0])
    for score, sym, m, dchg in cands:
        feat = surge_feat(venue, m, bench, dchg)
        reason, virt = _surge_block(venue, sym)
        if pause and not reason:
            reason, virt = pause, True
        if SURGE_REQUIRE_WL and not reason and not _wl_active(venue, sym):
            reason, virt = "사전 신호 없던 급등(대기 목록 아님)", True
        if not reason:
            okm, pm = surge_model_ok(venue, feat)
            if not okm:
                reason, virt = f"학습 모델 예상 {pm*100:+.2f}%", True
        if reason:
            st["blocked"][reason.split(" ")[0] if reason.startswith(("연속", "오늘", "시장", "학습")) else reason] += 1
            if virt:
                surge_virtual(venue, sym, m, feat)
            continue
        if sent >= SURGE_MAX_PER_CYCLE:
            surge_virtual(venue, sym, m, feat)                # 같은 순간 여러 개면 2등부터는 가상 추적만
            st["blocked"]["동시 후보(2등 이하)"] += 1
            continue
        if not SURGE_FIRE_ALERT:                              # 선진입 전용: 이미 터진 급등은 알리지 않고 기록·학습만
            surge_virtual(venue, sym, m, feat)
            st["blocked"]["급등 포착 알림 꺼짐(선진입만)"] += 1
            continue
        surge_alert(venue, sym, m, dchg, feat)
        sent += 1
    st["sent_total"] = st.get("sent_total", 0) + sent
    st["last_sent_ts"] = time.time() if sent else st.get("last_sent_ts")
    _wl_digest(venue)


def surge_loop(venue: str, delay: float):
    time.sleep(delay)
    if not LRN["restored"] and CHAT_ID:
        try:
            _tg_restore()
        except Exception as e:
            note_error("학습 복원", e)
    while True:
        t0 = time.time()
        if SURGE_ENABLE:
            try:
                surge_cycle(venue, datetime.now(KST))
                SG["last"] = datetime.now(KST).strftime("%H:%M:%S")
            except Exception as e:
                SG["err"] += 1
                note_error(f"급등 {venue}", e)
                logger.exception("surge cycle error")
        time.sleep(max(3, SURGE_EVERY - (time.time() - t0)))


# ============================================================
# 자율 운영 (V2.6): 확신도 등급 · 자기 점검 · 자동 일시정지/재개 · 일일 성적표
# ============================================================
SURGE_GUARD = os.getenv("SURGE_GUARD", "1") == "1"
AUTO_OFF_DAYS = int(os.getenv("AUTO_OFF_DAYS", "14"))
AUTO_OFF_MIN_N = int(os.getenv("AUTO_OFF_MIN_N", "15"))        # 이 건수 이상 쌓인 뒤에만 판단 (표본 적을 땐 우연에 휘둘리므로 건드리지 않음)
AUTO_OFF_AVG = float(os.getenv("AUTO_OFF_AVG", "-0.005"))      # 선진입 평균 -0.5% 이하 이고
AUTO_OFF_WIN = float(os.getenv("AUTO_OFF_WIN", "0.35"))        # 승률 35% 이하이면 일시정지
AUTO_OFF_HOURS = int(os.getenv("AUTO_OFF_HOURS", "72"))
CARD_HHMM = int(os.getenv("CARD_HHMM", "740"))
CONF_MIN_N = int(os.getenv("CONF_MIN_N", "40"))
AUTO = {"off": {v: 0.0 for v in SUPPORTED_VENUES}, "since": {v: 0.0 for v in SUPPORTED_VENUES}, "alerted": {}, "card_day": "",
        "conf_cache": {}, "empty": defaultdict(int), "err0": 0, "err_ts": 0.0, "started": time.time()}


def _auto_save():
    state_set("surge_autooff", json.dumps({"off": AUTO["off"], "since": AUTO["since"], "card_day": AUTO["card_day"]}))


def _auto_load():
    try:
        raw = state_get("surge_autooff")
        if raw:
            d = json.loads(raw)
            for k in ("off", "since"):
                for v, x in (d.get(k) or {}).items():
                    if v in AUTO[k]:
                        AUTO[k][v] = float(x)
            AUTO["card_day"] = d.get("card_day", "")
    except Exception as e:
        note_error("자율 상태 복원", e)


def auto_off(venue: str) -> bool:
    return time.time() < AUTO["off"].get(venue, 0.0)


def _conf_samples(venue: str) -> list:
    c = AUTO["conf_cache"].get(venue)
    if c and time.time() - c[0] < 300:
        return c[1]
    S = _learn_samples(venue)
    AUTO["conf_cache"][venue] = (time.time(), S)
    return S


def confidence(venue: str, feat: dict):
    """확신도 등급: 지금과 비슷했던 과거 기록(가장 가까운 k건)의 실제 승률·평균. → (등급 'A'/'B'/'C'/'', 설명)"""
    S = _conf_samples(venue)
    n = len(S)
    if n < CONF_MIN_N:
        return "", f"확신도 산출 전 (기록 {n}/{CONF_MIN_N}건 쌓는 중)"
    X = np.array([_feat_vec(x["f"]) for x in S], float)
    mu, sd = X.mean(0), X.std(0) + 1e-9
    z = (X - mu) / sd
    q = (np.array(_feat_vec(feat), float) - mu) / sd
    k = max(10, min(30, n // 5))
    idx = np.argsort(((z - q) ** 2).sum(1))[:k]
    ys = np.array([S[j]["y"] for j in idx])
    win, avg = float((ys > 0).mean()), float(ys.mean())
    g = "A" if (win >= 0.60 and avg >= 0.004) else ("B" if (win >= 0.50 and avg > 0) else "C")
    return g, f"확신도 <b>{g}</b> · 비슷했던 과거 {k}건 중 {int((ys > 0).sum())}건 수익 (평균 {avg*100:+.2f}%)"


def _pre_rows(venue: str, since: float):
    with db() as c:
        return c.execute("""SELECT symbol, exit_ret, feat_json, closed_ts FROM watch
                            WHERE kind='surge' AND source='surge' AND setup IN ('PRE','PRE_UP') AND venue=? AND closed=1
                              AND exit_ret IS NOT NULL AND closed_ts>=?""", (venue, since)).fetchall()


def auto_review():
    """선진입 성적이 나쁘면 일시정지, 시간이 지나면 재개 알림. 새 표본(정지 이후)이 충분히 쌓였을 때만 판단"""
    now = time.time()
    for v in VENUES:
        icon, name = VENUE_META[v]
        if AUTO["off"][v] and now >= AUTO["off"][v]:
            AUTO["off"][v] = 0.0
            _auto_save()
            send_telegram(f"▶️ <b>자동 재개</b> {icon} {name} · 정지 기간이 지나 선진입을 다시 켭니다. 이후 새 성적이 나쁘면 다시 멈춰요.")
        if auto_off(v):
            continue
        since = max(now - AUTO_OFF_DAYS * 86400, AUTO["since"][v])
        ys = [r[1] for r in _pre_rows(v, since)]
        if len(ys) < AUTO_OFF_MIN_N:
            continue
        avg, win = sum(ys) / len(ys), sum(1 for y in ys if y > 0) / len(ys)
        if avg <= AUTO_OFF_AVG and win <= AUTO_OFF_WIN:
            AUTO["off"][v] = now + AUTO_OFF_HOURS * 3600
            AUTO["since"][v] = now
            _auto_save()
            send_telegram(f"⏸ <b>자동 일시정지</b> {icon} {name}\n• 최근 선진입 {len(ys)}건 · 승률 {win*100:.0f}% · 평균 {avg*100:+.2f}%\n"
                          f"• 지금 장에서는 이 규칙이 안 맞는 것으로 보고 {AUTO_OFF_HOURS}시간 신규 선진입을 멈춥니다 (조용히 가상 추적·학습은 계속)\n"
                          f"• 보유 중인 종목 감시는 그대로예요")


def _warn(key: str, text: str, cool: int = 7200):
    now = time.time()
    if now - AUTO["alerted"].get(key, 0) < cool:
        return
    AUTO["alerted"][key] = now
    send_telegram(text)


def guard_check():
    """자기 점검: 스캔이 멈췄거나 시세가 0종목이거나 오류가 몰리면 직접 알림"""
    now_kst = datetime.now(KST)
    now = time.time()
    if now - AUTO["started"] < 600:
        return
    for v in VENUES:
        ok, _why = surge_session(v, now_kst)
        if not ok:
            AUTO["empty"][v] = 0
            continue
        icon, name = VENUE_META[v]
        st = SG["v"].get(v) or {}
        ts = st.get("ts", 0)
        if not ts or now - ts > 240:
            _warn(f"stale_{v}", f"🩺 <b>점검 경고</b> {icon} {name} · 장중인데 {int((now-ts)/60) if ts else '?'}분째 스캔 기록이 없어요. 서버가 잠들었거나 스레드가 멈췄을 수 있어요 (Render 로그 확인).")
            continue
        if st.get("symbols", 1) == 0:
            AUTO["empty"][v] += 1
        else:
            AUTO["empty"][v] = 0
        if AUTO["empty"][v] >= 3:
            _warn(f"empty_{v}", f"🩺 <b>점검 경고</b> {icon} {name} · 최근 스캔에서 시세를 받은 종목이 0개예요. KIS 키·토큰 만료나 API 장애를 확인하세요. 이 상태에서는 알림이 안 오는 게 '신호 없음'이 아니라 '고장'이에요.")
    if SG["err"] - AUTO["err0"] >= 25 and now - AUTO["err_ts"] > 600:
        _warn("errs", f"🩺 <b>점검 경고</b> 최근 10분 사이 오류 {SG['err'] - AUTO['err0']}건. /상태 로 최근 오류를 확인하세요.", cool=3600)
    if now - AUTO["err_ts"] > 600:
        AUTO["err0"], AUTO["err_ts"] = SG["err"], now


def scorecard():
    """하루 한 번(기본 07:40) 어제~오늘 성적 요약"""
    now = time.time()
    since = now - 86400
    lines = [f"📒 <b>일일 성적표</b> · {datetime.now(KST).strftime('%m-%d %H:%M')} (최근 24시간)"]
    any_ = False
    for v in VENUES:
        icon, name = VENUE_META[v]
        rows = _pre_rows(v, since)
        ys = [r[1] for r in rows]
        if not ys:
            lines.append(f"{icon} {name}: 청산된 선진입 없음" + (" · ⏸ 자동 정지 중" if auto_off(v) else ""))
            continue
        any_ = True
        w = sum(1 for y in ys if y > 0)
        lines.append(f"{icon} {name}: 선진입 {len(ys)}건 · 승 {w} / 패 {len(ys)-w} · 평균 {sum(ys)/len(ys)*100:+.2f}% · 합 {sum(ys)*100:+.1f}%p" + (" · ⏸ 자동 정지 중" if auto_off(v) else ""))
        by = defaultdict(list)
        for sym, y, fj, _ in rows:
            try:
                g = {2: "A", 1: "B", 0: "C"}.get(int((json.loads(fj) or {}).get("conf", -1)), "")
            except Exception:
                g = ""
            if g:
                by[g].append(y)
        if by:
            lines.append("  확신도별: " + " · ".join(f"{g} {len(by[g])}건 승률 {sum(1 for y in by[g] if y>0)/len(by[g])*100:.0f}%" for g in "ABC" if by.get(g)))
        top = sorted(rows, key=lambda r: -r[1])
        lines.append(f"  최고 {fmt_symbol(v, top[0][0])} {top[0][1]*100:+.1f}% · 최악 {fmt_symbol(v, top[-1][0])} {top[-1][1]*100:+.1f}%")
    sh = []
    for v in VENUES:
        sh += [r for r in _surge_perf(v, source="surge", days=1)]
    lines.append("• 학습: " + " · ".join(f"{VENUE_META[v][1]} {LRN['report'][v].get('state', '대기')}" for v in VENUES))
    if not any_:
        lines.append("• 어제는 청산된 선진입이 없어요. 장이 약했거나 조건에 맞는 종목이 없던 날이에요.")
    lines.append(f"• 오류 누적 {SG['err']} · 학습 백업 {'ON' if SURGE_BACKUP else 'OFF'}")
    send_telegram("\n".join(lines))


def guard_loop():
    time.sleep(90)
    _auto_load()
    last_review = 0.0
    while True:
        try:
            if SURGE_GUARD and SURGE_ENABLE:
                guard_check()
                now = time.time()
                if now - last_review > 1800:
                    last_review = now
                    auto_review()
                n = datetime.now(KST)
                today = n.strftime("%Y-%m-%d")
                if n.hour * 100 + n.minute >= CARD_HHMM and AUTO["card_day"] != today and n.weekday() < 6:
                    AUTO["card_day"] = today
                    _auto_save()
                    scorecard()
        except Exception as e:
            note_error("자율 운영", e)
        time.sleep(120)



# ---------- 성적·자동 튜닝 ----------
def _surge_perf(venue=None, source="surge", days: int = 7, since: float = None) -> list:
    cutoff = since if since is not None else time.time() - days * 86400
    q = "SELECT exit_ret FROM watch WHERE kind='surge' AND source=? AND closed=1 AND exit_ret IS NOT NULL AND closed_ts>=?"
    args = [source, cutoff]
    if venue:
        q += " AND venue=?"
        args.append(venue)
    with db() as c:
        return [r[0] for r in c.execute(q, args).fetchall()]


def surge_tune():
    for v in VENUES:
        if LRN["thr"][v].get("volk"):                        # V2.5: 학습 기준이 있으면 단순 조정은 쉼
            continue
        try:
            since = float(state_get(f"surge_adj_ts_{v}", "0") or 0)
            xs = _surge_perf(v, "surge", 14, since=max(since, time.time() - 14 * 86400))
            if len(xs) < SURGE_TUNE_MIN_N:
                continue
            avg, win = sum(xs) / len(xs), sum(1 for x in xs if x > 0) / len(xs)
            cur = SG["adj"].get(v, 0.0)
            new = cur
            if avg < -0.003:
                new = min(cur + 0.5, 2.0)
            elif avg > 0.004 and win >= 0.4:
                new = max(cur - 0.25, -0.5)
            state_set(f"surge_adj_ts_{v}", str(time.time()))
            if new != cur:
                SG["adj"][v] = new
                state_set(f"surge_adj_{v}", str(new))
                txt = f"{VENUE_META[v][1]} 거래량 기준 {volk_thr(v) - (new - cur):.1f}배 → {volk_thr(v):.1f}배 (최근 {len(xs)}건 평균 {avg*100:+.2f}%, 승률 {win*100:.0f}%)"
                SG["tune_log"].appendleft(f"{datetime.now(KST).strftime('%m-%d %H:%M')} {txt}")
                with db() as c:
                    c.execute("INSERT INTO tuner_log VALUES(?,?,?,?)", (datetime.now(UTC).isoformat(), "surge_tune", v, txt))
                send_telegram(f"🔧 <b>급등 기준 자동 조정</b>\n• {html.escape(txt)}")
        except Exception as e:
            note_error(f"급등 튜닝 {v}", e)


# ============================================================
# 16. V2.5 학습 확장
#   데이터: 실제 알림·선진입·차단된 신호(가상)·'한 가지만 모자란' 근접 후보(그림자) 전부를 같은 청산 규칙으로 끝까지 추적하고,
#           진입 순간 특징(거래량·상승폭·종가 위치·수축도·시장 흐름·시간대 등)과 청산 뒤 20분까지의 가격 경로를 저장
#   학습(시장별, 표본 40건 이상, 과거 70%로 학습 → 최근 30%로 검증, 통과할 때만 반영):
#     1) 진입 모델: 특징 → 예상 순수익 회귀(릿지). 검증 상관 0.10↑ & 상위 절반이 하위 절반보다 좋을 때만 채택, 예상 수익 < 0이면 알림 차단(가상 추적은 계속)
#     2) 거래량·3분 상승폭 기준: 후보 값별 성적(신뢰 하한 기준)으로 최적 기준 탐색 → 최근 구간에서 나빠지지 않을 때 절반만큼 이동
#     3) 손절폭·추적폭 배수: 저장한 가격 경로로 여러 배수를 시뮬레이션 → 최근 구간에서 0.1%p 이상 좋을 때 절반만큼 이동
#   저장: DB + 텔레그램 고정 메시지 백업(재배포 후 복원 시도)
# ============================================================
SURGE_LEARN_MIN_N = int(os.getenv("SURGE_LEARN_MIN_N", "40"))
SURGE_LEARN_NEW_N = int(os.getenv("SURGE_LEARN_NEW_N", "10"))       # 지난 학습 뒤 새로 청산된 표본이 이만큼 있어야 다시 학습
SURGE_LEARN_DAYS = int(os.getenv("SURGE_LEARN_DAYS", "14"))
SURGE_MODEL_GATE = os.getenv("SURGE_MODEL_GATE", "1") == "1"
SURGE_MODEL_MIN = float(os.getenv("SURGE_MODEL_MIN", "0.0"))         # 예상 순수익이 이 값 미만이면 알림 차단
SURGE_SHADOW_ENABLE = os.getenv("SURGE_SHADOW_ENABLE", "1") == "1"
SURGE_SHADOW_MAX = int(os.getenv("SURGE_SHADOW_MAX", "8"))           # 시장당 동시 그림자 추적
SURGE_POST_MIN = float(os.getenv("SURGE_POST_MIN", "20"))
SURGE_POST_WIN_MIN = float(os.getenv("SURGE_POST_WIN_MIN", "40"))   # 이익 청산은 더 오래 따라가 "너무 일찍 팔았나"를 학습            # 청산 뒤에도 이만큼 가격 경로 기록 (손절이 너무 좁았는지 학습)
SURGE_BACKUP = os.getenv("SURGE_BACKUP", "1") == "1"
SG_FEATS = ["volk_log", "ret3", "ret10", "pos", "ups", "uw", "turn_log", "sq", "vtr", "near_hi", "atr", "bench_z", "dchg", "pre", "hr_s", "hr_c"]
SG_FEAT_KO = {"volk_log": "거래량 배수", "ret3": "3분 상승", "ret10": "10분 상승", "pos": "종가 위치", "ups": "상승봉 수", "uw": "윗꼬리",
              "turn_log": "거래대금", "sq": "변동 수축도", "vtr": "거래량 증가 추세", "near_hi": "고점까지 거리", "atr": "1분 변동폭",
              "bench_z": "시장 흐름", "dchg": "당일 등락", "pre": "선진입 여부", "hr_s": "시간대(sin)", "hr_c": "시간대(cos)"}
PATHS = {}
LRN = {"thr": {v: {} for v in SUPPORTED_VENUES}, "stopm": {v: 1.0 for v in SUPPORTED_VENUES}, "trm": {v: 1.0 for v in SUPPORTED_VENUES},
       "model": {v: None for v in SUPPORTED_VENUES}, "report": {v: {} for v in SUPPORTED_VENUES}, "last_n": {v: 0 for v in SUPPORTED_VENUES},
       "log": deque(maxlen=15), "restored": False, "backup": "", "last": None, "pat": {v: [] for v in SUPPORTED_VENUES}}


# ---------- 차트 지식 라이브러리 (1분봉 패턴 29개 · 학습이 돈 되는 것만 골라 씀) ----------
PAT_KO = {
    "pt_align": "단기 정배열(5>10>20)", "pt_above20": "20선 위", "pt_ma_up": "10선 상승중", "pt_brk20": "20봉 신고가 돌파",
    "pt_brk40": "40봉 신고가 돌파", "pt_box": "박스권 돌파", "pt_vol15": "거래량 급증 1.5배", "pt_vol3": "거래량 폭증 3배",
    "pt_vol_dry": "거래량 마름 뒤", "pt_rsi3_low": "RSI3 과매도", "pt_rsi_mid": "RSI 강세구간", "pt_rsi_hot": "RSI 과열",
    "pt_macd_x": "MACD 골든크로스", "pt_macd_pos": "MACD 0선 위", "pt_bb_sq": "볼린저 수축", "pt_bb_up": "볼린저 상단 돌파",
    "pt_bb_rev": "볼린저 하단 복귀", "pt_atr_sq": "변동성 수축", "pt_bigbull": "장대양봉", "pt_hammer": "망치형",
    "pt_engulf": "상승 장악형", "pt_gapup": "갭 상승 양봉", "pt_3down_bull": "3연속 하락 뒤 양봉", "pt_inside_brk": "인사이드바 돌파",
    "pt_pull20": "20선 지지 반등", "pt_dev20": "20선 아래 이격", "pt_dump_prev": "직전 급락 뒤", "pt_str3": "5선 위 3연속",
    "pt_hh_hl": "고점·저점 동시 상승"}
PAT_KEYS = list(PAT_KO)


def _sma_arr(x, n):
    o = np.full(len(x), np.nan)
    if len(x) >= n:
        cs = np.cumsum(np.insert(x, 0, 0.0))
        o[n - 1:] = (cs[n:] - cs[:-n]) / n
    return o


def _ema_arr(x, n):
    k, o = 2 / (n + 1), np.empty(len(x))
    o[0] = x[0]
    for i in range(1, len(x)):
        o[i] = x[i] * k + o[i - 1] * (1 - k)
    return o


def _rsi_arr(c, n):
    dl = np.diff(c, prepend=c[0])
    au, ad = _sma_arr(np.where(dl > 0, dl, 0.0), n), _sma_arr(np.where(dl < 0, -dl, 0.0), n)
    with np.errstate(all="ignore"):
        return 100 - 100 / (1 + au / ad)


def chart_patterns(bars: list) -> dict:
    """1분봉 [(ts,o,h,l,c,v)] → {패턴키: 0/1}. 마지막 봉(현재) 기준, 과거 정보만 사용. 계산 불가 항목은 0"""
    out = {k: 0 for k in PAT_KEYS}
    n = len(bars)
    if n < 22:
        return out
    o = np.array([b[1] for b in bars], float); h = np.array([b[2] for b in bars], float)
    l = np.array([b[3] for b in bars], float); c = np.array([b[4] for b in bars], float); v = np.array([b[5] for b in bars], float)
    i = n - 1
    with np.errstate(all="ignore"):
        s5, s10, s20 = _sma_arr(c, 5), _sma_arr(c, 10), _sma_arr(c, 20)
        pc = np.roll(c, 1); pc[0] = c[0]
        tr = np.maximum(h - l, np.maximum(abs(h - pc), abs(l - pc)))
        a5, a20 = _sma_arr(tr, 5)[i], _sma_arr(tr, 20)[i]
        r3, r14 = _rsi_arr(c, 3)[i], _rsi_arr(c, 14)[i] if n >= 15 else np.nan
        macd = _ema_arr(c, 12) - _ema_arr(c, 26)
        sig = _ema_arr(macd, 9)
        sd = np.array([c[j - 19:j + 1].std() for j in range(19, n)])
        bw = np.concatenate([np.full(19, np.nan), 4 * sd / s20[19:]])
        up, lo_b = s20 + 2 * np.concatenate([np.full(19, np.nan), sd]), s20 - 2 * np.concatenate([np.full(19, np.nan), sd])
        vavg = float(np.mean(v[-21:-1])) or 1e-9
        body, rng = abs(c[i] - o[i]), max(h[i] - l[i], 1e-12)
        lw, uw_ = min(o[i], c[i]) - l[i], h[i] - max(o[i], c[i])
        f = {
            "pt_align": s5[i] > s10[i] > s20[i],
            "pt_above20": c[i] > s20[i],
            "pt_ma_up": s10[i] > s10[i - 5],
            "pt_brk20": c[i] > h[i - 20:i].max(),
            "pt_brk40": n >= 42 and c[i] > h[i - 40:i].max(),
            "pt_box": (h[i - 20:i].max() - l[i - 20:i].min()) / c[i] < 0.03 and c[i] > h[i - 20:i].max(),
            "pt_vol15": v[i] > 1.5 * vavg, "pt_vol3": v[i] > 3 * vavg,
            "pt_vol_dry": np.mean(v[i - 8:i - 3]) < 0.7 * vavg,
            "pt_rsi3_low": r3 < 15, "pt_rsi_mid": 50 <= r14 <= 70, "pt_rsi_hot": r14 > 70,
            "pt_macd_x": n >= 35 and macd[i] > sig[i] and macd[i - 1] <= sig[i - 1],
            "pt_macd_pos": n >= 35 and macd[i] > 0,
            "pt_bb_sq": n >= 40 and bw[i] <= 1.1 * np.nanmin(bw[i - 20:i + 1]),
            "pt_bb_up": c[i] > up[i], "pt_bb_rev": c[i - 1] < lo_b[i - 1] and c[i] > lo_b[i],
            "pt_atr_sq": a5 < 0.8 * a20,
            "pt_bigbull": (c[i] - o[i]) > 1.5 * a20 and c[i] >= h[i] - 0.2 * rng,
            "pt_hammer": lw > 2 * body and uw_ < body + 0.1 * rng and c[i] < s20[i],
            "pt_engulf": c[i] > o[i] and o[i - 1] > c[i - 1] and c[i] > o[i - 1] and o[i] < c[i - 1],
            "pt_gapup": o[i] > h[i - 1] * 1.002 and c[i] > o[i],
            "pt_3down_bull": c[i - 1] < c[i - 2] < c[i - 3] and c[i] > o[i],
            "pt_inside_brk": h[i - 1] < h[i - 2] and l[i - 1] > l[i - 2] and c[i] > h[i - 1],
            "pt_pull20": l[i] <= 1.001 * s20[i] and c[i] > s20[i] and s20[i] > s20[i - 5],
            "pt_dev20": c[i] < 0.985 * s20[i],
            "pt_dump_prev": c[i - 1] / c[i - 2] - 1 < -0.01,
            "pt_str3": bool((c[i - 2:i + 1] > s5[i - 2:i + 1]).all()),
            "pt_hh_hl": h[i] > h[i - 3] and l[i] > l[i - 3] and h[i - 1] > h[i - 4] and l[i - 1] > l[i - 4],
        }
    for k, val in f.items():
        try:
            out[k] = 1 if bool(val) else 0
        except Exception:
            out[k] = 0
    return out


def pat_line(venue: str, m: dict, maxn: int = 4) -> str:
    """알림용: 지금 켜진 패턴. 학습에서 돈 되는 것으로 검증된 패턴은 ⭐"""
    on = [k for k in PAT_KEYS if (m.get("pat") or {}).get(k)]
    good = {x["key"] for x in LRN["pat"].get(venue, [])}
    on.sort(key=lambda k: (k not in good, PAT_KEYS.index(k)))
    if not on:
        return ""
    return "• 차트: " + " · ".join(("⭐" if k in good else "") + PAT_KO[k] for k in on[:maxn]) + (f" 외 {len(on)-maxn}개" if len(on) > maxn else "")



def min3_thr(venue: str) -> float:
    t = LRN["thr"][venue].get("min3")
    return t if t else SG_MIN3[venue]


def surge_feat(venue: str, m: dict, bench: dict, dchg, pre: int = 0) -> dict:
    hr = datetime.fromtimestamp(time.time(), KST).hour
    pt = {k: int((m.get("pat") or {}).get(k, 0)) for k in PAT_KEYS}
    return {**pt, "volk_log": math.log(max(m["volk"], 0.1)), "ret3": m["ret3"] * 100, "ret10": m["ret10"] * 100, "pos": m["pos"], "ups": m["ups"],
            "uw": m["uw"], "turn_log": math.log10(max(m["turn1"], 1.0) / SG_TURN[venue]), "sq": min(m["sq"], 3.0), "vtr": min(m["vtr"], 6.0),
            "near_hi": max(-5.0, min(5.0, m["near_hi"] * 100)), "atr": m["atr"] * 100,
            "bench_z": max(-3.0, min(3.0, (bench or {}).get("z", 0.0))), "dchg": max(-3.0, min(3.0, (dchg or 0.0) * 10)), "pre": pre,
            "hr_s": math.sin(2 * math.pi * hr / 24), "hr_c": math.cos(2 * math.pi * hr / 24),
            "stopm": LRN["stopm"][venue], "trm": LRN["trm"][venue]}


def _bench_cached(venue: str) -> dict:
    return (SG["bench"].get(venue) or (0, {}))[1]


def _feat_vec(f: dict, keys=None) -> list:
    return [float(f.get(k, 0.0) or 0.0) for k in (keys or SG_FEATS)]


def _ridge_fit(X, y, lam: float = 10.0) -> dict:
    X, y = np.asarray(X, float), np.asarray(y, float)
    mu, sd = X.mean(0), X.std(0) + 1e-9
    Z = (X - mu) / sd
    ym = float(y.mean())
    w = np.linalg.solve(Z.T @ Z + lam * np.eye(Z.shape[1]), Z.T @ (y - ym))
    return {"mu": mu.tolist(), "sd": sd.tolist(), "w": w.tolist(), "b": ym}


def _ridge_pred(mod: dict, x) -> float:
    z = (np.asarray(x, float) - np.asarray(mod["mu"])) / np.asarray(mod["sd"])
    return float(mod["b"] + z @ np.asarray(mod["w"]))


def surge_model_ok(venue: str, f: dict):
    mod = LRN["model"].get(venue)
    if not (SURGE_MODEL_GATE and mod):
        return True, None
    p = _ridge_pred(mod, _feat_vec(f, mod.get("keys")))
    return p >= SURGE_MODEL_MIN, p


# ---------- 기록: 경로·그림자·사후 추적 ----------
def _path_add(wid: str, mins: float, ret: float):
    pth = PATHS.setdefault(wid, [])
    if len(pth) < 900:
        pth.append([round(mins, 2), round(ret, 5)])


def _post_track(now: float):
    """청산된 급등 추적을 SURGE_POST_MIN분 더 따라가 경로를 완성 (손절·추적폭 학습용)"""
    with db() as c:
        rows = c.execute("""SELECT wid, venue, symbol, entry_price, start_ts, closed_ts, exit_ret, path_json FROM watch
                            WHERE kind='surge' AND closed=1 AND COALESCE(post_done,0)=0""").fetchall()
    now_kst = datetime.fromtimestamp(now, KST)
    for wid, v, sym, ep, st_ts, cl_ts, xr, pj in rows:
        win_ = SURGE_POST_WIN_MIN if (xr or 0) > 0 else SURGE_POST_MIN
        done = xr is None or not cl_ts or now - cl_ts >= win_ * 60 or not watch_market_open(v, now_kst)
        if not done:
            try:
                px = ADAPTERS[v].fetch_live_price(sym)
                if px:
                    _path_add(wid, (now - st_ts) / 60.0, px / ep - 1)
            except Exception:
                pass
            continue
        pth = PATHS.pop(wid, None)
        if pth is None:
            try:
                pth = json.loads(pj) if pj else []
            except Exception:
                pth = []
        rs = [x[1] for x in pth]
        with db() as c:
            c.execute("UPDATE watch SET path_json=?, mae=?, mfe=?, post_done=1 WHERE wid=?",
                      (json.dumps(pth) if pth else None, min(rs) if rs else None, max(rs) if rs else None, wid))


def _surge_shadow(venue: str, sym: str, m: dict, bench: dict, dchg):
    """기준에 한 가지만 모자란 후보를 같은 규칙으로 가상 추적 (기준을 낮추면 어떻게 됐을지 학습)"""
    now = time.time()
    with db() as c:
        n = c.execute("SELECT COUNT(*) FROM watch WHERE source='shadow' AND venue=? AND closed=0", (venue,)).fetchone()[0]
        dup = c.execute("SELECT 1 FROM watch WHERE kind='surge' AND venue=? AND symbol=? AND (closed=0 OR start_ts>=?) LIMIT 1",
                        (venue, sym, now - SURGE_COOLDOWN_MIN * 60)).fetchone()
    if n >= SURGE_SHADOW_MAX or dup:
        return
    watch_add(venue, sym, m["p"], "SHADOW", source="shadow", wid=f"shadow|{venue}|{sym}|{int(now)}", kind="surge",
              stop_pct=surge_stop_pct(venue, m), feat=surge_feat(venue, m, bench, dchg))


# ---------- 학습 ----------
def _learn_samples(venue: str) -> list:
    cutoff = time.time() - SURGE_LEARN_DAYS * 86400
    with db() as c:
        rows = c.execute("""SELECT feat_json, exit_ret, closed_ts, source, setup, path_json, stop_pct FROM watch
                            WHERE kind='surge' AND venue=? AND closed=1 AND exit_ret IS NOT NULL AND feat_json IS NOT NULL AND closed_ts>=?
                            ORDER BY closed_ts""", (venue, cutoff)).fetchall()
    out = []
    for fj, xr, cts, src, setup, pj, sp in rows:
        try:
            out.append({"f": json.loads(fj), "y": float(xr), "ts": cts, "src": src, "setup": setup,
                        "path": json.loads(pj) if pj else None, "stop": sp})
        except Exception:
            continue
    return out


def _sim_exit(path: list, stop: float, tm: float, fee: float, max_min: float) -> float:
    """저장된 가격 경로에 (손절 → 이익 잠금 → 고점 추적 → 시간) 규칙을 적용해 청산 수익률(비용 전)을 구함"""
    pk = 0.0
    ts_ = min(stop, SURGE_TRAIL_CAP)
    for t, r in path:
        if r > pk:
            pk = r
        if r <= -stop:
            return r
        if pk >= ts_ * SURGE_LOCK_R:
            mult = 0.45 if pk >= 3 * ts_ else (0.55 if pk >= 2 * ts_ else 0.7)
            floor = max(fee, (1 + pk) * (1 - ts_ * mult * tm) - 1)
            if r <= floor:
                return r
        if t >= max_min:
            return r
    return path[-1][1]


def _pick_patterns(tr: list, te: list) -> list:
    """차트 패턴 중 '켜졌을 때 평균 수익이 전체보다 확실히 높고, 최근 구간에서도 유지'되는 것만 (우연 걸러내기: t≥2.5)"""
    if len(tr) < 30:
        return []
    ytr = np.clip([s["y"] for s in tr], -0.08, 0.15); yte = np.clip([s["y"] for s in te], -0.08, 0.15)
    base, base_te, out = float(ytr.mean()), (float(yte.mean()) if len(yte) else 0.0), []
    for k in PAT_KEYS:
        idx = [j for j, s in enumerate(tr) if s["f"].get(k)]
        if len(idx) < 12:
            continue
        y = ytr[idx]
        se = float(y.std(ddof=1)) / math.sqrt(len(y)) if len(y) > 1 else 9.9
        t = (float(y.mean()) - base) / se if se > 0 else 0.0
        ti = [j for j, s in enumerate(te) if s["f"].get(k)]
        ok_te = len(ti) >= 4 and float(yte[ti].mean()) >= base_te
        if t >= 2.5 and float(y.mean()) - base >= 0.002 and ok_te:
            out.append({"key": k, "n": len(y), "mean": float(y.mean()), "base": base, "t": round(t, 1)})
    out.sort(key=lambda x: -x["t"])
    return out[:8]


def _learn_model(v: str, S: list, tr: list, te: list, rep: dict) -> list:
    if len(te) < 12:
        rep["model"] = "검증 표본 부족"
        return []
    pats = _pick_patterns(tr, te)
    keys = SG_FEATS + [x["key"] for x in pats]
    rep["pat"] = (", ".join(f"{PAT_KO[x['key']]}({x['mean']*100:+.2f}% vs 평균 {x['base']*100:+.2f}%, n={x['n']})" for x in pats)
                  if pats else "돈 되는 것으로 확인된 패턴 아직 없음")
    LRN["pat"][v] = pats
    mod = _ridge_fit([_feat_vec(s["f"], keys) for s in tr], np.clip([s["y"] for s in tr], -0.08, 0.15))
    pt = np.array([_ridge_pred(mod, _feat_vec(s["f"], keys)) for s in te])
    yt = np.clip([s["y"] for s in te], -0.08, 0.15)
    corr = float(np.corrcoef(pt, yt)[0, 1]) if pt.std() > 0 and yt.std() > 0 else 0.0
    order = np.argsort(pt)
    half = len(pt) // 2
    bot, top = float(yt[order[:half]].mean()), float(yt[order[half:]].mean())
    ok = corr >= 0.10 and top > bot
    rep["model"] = f"검증 상관 {corr:+.2f} · 상위절반 {top*100:+.2f}% vs 하위절반 {bot*100:+.2f}% → {'채택' if ok else '기각 (기존 유지)'}"
    if not ok:
        return []
    full = _ridge_fit([_feat_vec(s["f"], keys) for s in S], np.clip([s["y"] for s in S], -0.08, 0.15))
    full.update({"n": len(S), "corr": round(corr, 3), "keys": keys})
    LRN["model"][v] = full
    return [f"진입 모델 채택 (검증 상관 {corr:+.2f}, 상위 {top*100:+.2f}% vs 하위 {bot*100:+.2f}%)"]


def _learn_thresholds(v: str, tr: list, te: list, rep: dict) -> list:
    out = []
    spec = (("volk", SG_VOLK[v], 2.0), ("min3", SG_MIN3[v], 0.003))
    cur = {"volk": volk_thr(v), "min3": min3_thr(v)}
    val = {"volk": lambda s: math.exp(s["f"].get("volk_log", 0.0)), "min3": lambda s: s["f"].get("ret3", 0.0) / 100.0}
    for key, dflt, floor in spec:
        other = "min3" if key == "volk" else "volk"

        def sub(S, t, key=key, other=other):
            return [s["y"] for s in S if val[key](s) >= t and val[other](s) >= cur[other]]
        best = None
        for mult in (0.7, 0.8, 0.9, 1.0, 1.15, 1.3, 1.5, 1.8):
            t = dflt * mult
            ys = sub(tr, t)
            if len(ys) < 12:
                continue
            lcb = float(np.mean(ys) - np.std(ys) / math.sqrt(len(ys)))
            if best is None or lcb > best[0]:
                best = (lcb, t, len(ys))
        if not best:
            rep[f"thr_{key}"] = "표본 부족"
            continue
        t = best[1]
        yc_tr = sub(tr, cur[key])
        lcb_cur = float(np.mean(yc_tr) - np.std(yc_tr) / math.sqrt(len(yc_tr))) if len(yc_tr) >= 12 else -1.0
        yn, yc = sub(te, t), sub(te, cur[key])
        ok = (len(yn) >= 6 and best[0] > lcb_cur + 0.0015
              and float(np.mean(yn)) >= (float(np.mean(yc)) if yc else -1.0))
        rep[f"thr_{key}"] = f"최적 {t:.4g} (현재 {cur[key]:.4g}) · 최근 구간 {len(yn)}건 평균 {np.mean(yn)*100:+.2f}%" + ("" if ok else " → 기각") if yn else f"최적 {t:.4g} · 최근 구간 표본 부족"
        if ok and abs(t - cur[key]) / cur[key] > 0.05:
            new = min(1.8 * dflt, max(0.7 * dflt, cur[key] + 0.5 * (t - cur[key])))
            new = max(new, floor)
            LRN["thr"][v][key] = new
            nm = "거래량 기준" if key == "volk" else "3분 상승 기준"
            out.append(f"{nm} {cur[key]:.4g} → {new:.4g}" + ("배" if key == "volk" else ""))
    return out


def _open_live(v: str) -> list:
    """아직 진행 중인 급등 추적(수익 중 포함)의 지금까지 경로 → 청산 전에도 실시간으로 학습에 반영"""
    with db() as c:
        rows = c.execute("""SELECT wid, stop_pct, feat_json FROM watch WHERE kind='surge' AND venue=? AND closed=0
                            AND setup IN ('SURGE','SHADOW')""", (v,)).fetchall()
    out = []
    for wid, sp, fj in rows:
        pth = PATHS.get(wid)
        if not (pth and len(pth) >= 8 and sp and fj):
            continue
        try:
            sm = max(json.loads(fj).get("stopm", 1.0), 0.1)
        except Exception:
            sm = 1.0
        out.append((list(pth), sp / sm))
    return out


def exit_quality(v: str) -> dict:
    """청산 뒤 경로로 본 청산 품질: 이익 청산 뒤 더 올랐나(너무 일찍), 손절 뒤 되돌아왔나(너무 좁았나)"""
    with db() as c:
        rows = c.execute("""SELECT start_ts, closed_ts, exit_ret, path_json, stop_pct FROM watch WHERE kind='surge' AND venue=? AND closed=1
                            AND post_done=1 AND path_json IS NOT NULL AND exit_ret IS NOT NULL AND closed_ts>=?""",
                         (v, time.time() - SURGE_LEARN_DAYS * 86400)).fetchall()
    w_n = w_early = l_n = l_back = 0
    w_extra = []
    for st, ct, xr, pj, sp in rows:
        try:
            pth = json.loads(pj)
        except Exception:
            continue
        em = (ct - st) / 60.0
        after = [r for t, r in pth if t >= em]
        if len(after) < 3:
            continue
        if xr > 0:
            w_n += 1
            extra = max(after) - (xr + SG_FEE[v])
            w_extra.append(extra)
            if extra >= 0.5 * (sp or 0.02):
                w_early += 1
        else:
            l_n += 1
            if max(after) >= 0:
                l_back += 1
    return {"w_n": w_n, "w_early": w_early, "w_extra": float(np.mean(w_extra)) if w_extra else 0.0, "l_n": l_n, "l_back": l_back}


def _learn_stops(v: str, S_tr: list, S_te: list, rep: dict) -> list:
    def usable(S):
        return [(s["path"], (s["stop"] or 0) / max(s["f"].get("stopm", 1.0), 0.1)) for s in S
                if s["path"] and len(s["path"]) >= 4 and s["stop"] and s["setup"] in ("SURGE", "SHADOW")]
    tr, te = usable(S_tr), usable(S_te) + _open_live(v)
    if len(tr) < 20 or len(te) < 8:
        rep["stops"] = f"경로 표본 부족 ({len(tr)}+{len(te)})"
        return []
    fee, mx = SG_FEE[v], SURGE_TRACK_MAX_MIN

    def mean_net(rows, sm, tm):
        return float(np.mean([_sim_exit(p, b * sm, tm, fee, mx) - fee for p, b in rows]))
    cur = (LRN["stopm"][v], LRN["trm"][v])
    best = max(((sm, tm) for sm in (0.8, 1.0, 1.25, 1.5, 1.8) for tm in (0.7, 1.0, 1.3)), key=lambda g: mean_net(tr, *g))
    mc, mb = mean_net(te, *cur), mean_net(te, *best)
    ok = mb >= mc + 0.001
    rep["stops"] = f"최적 손절×{best[0]} 추적×{best[1]} (시뮬 최근 구간 {mb*100:+.2f}% vs 현재 {mc*100:+.2f}%) → {'반영' if ok else '기각'}"
    if not ok or best == cur:
        return []
    ns_ = min(1.8, max(0.7, cur[0] + 0.5 * (best[0] - cur[0])))
    nt_ = min(1.6, max(0.6, cur[1] + 0.5 * (best[1] - cur[1])))
    LRN["stopm"][v], LRN["trm"][v] = round(ns_, 3), round(nt_, 3)
    return [f"손절폭 배수 {cur[0]:.2f} → {ns_:.2f} · 추적폭 배수 {cur[1]:.2f} → {nt_:.2f}"]


def _learn_venue(v: str, force: bool = False) -> list:
    S = _learn_samples(v)
    n = len(S)
    rep = LRN["report"][v] = {"n": n, "time": datetime.now(KST).strftime("%m-%d %H:%M")}
    if n < SURGE_LEARN_MIN_N:
        rep["state"] = f"표본 {n}/{SURGE_LEARN_MIN_N} (쌓는 중)"
        return []
    if not force and LRN["last_n"][v] and n - LRN["last_n"][v] < SURGE_LEARN_NEW_N:
        rep["state"] = f"새 표본 {n - LRN['last_n'][v]}/{SURGE_LEARN_NEW_N} (다음 학습 대기)"
        return []
    LRN["last_n"][v] = n
    split = int(n * 0.7)
    tr, te = S[:split], S[split:]
    rep["state"] = f"학습 완료 (학습 {len(tr)} · 검증 {len(te)})"
    ch = []
    for fn in (lambda: _learn_model(v, S, tr, te, rep), lambda: _learn_thresholds(v, tr, te, rep), lambda: _learn_stops(v, tr, te, rep)):
        try:
            ch += fn()
        except Exception as e:
            note_error(f"급등 학습 {v}", e)
    return ch


def _learn_export() -> dict:
    def r(x):
        return [float(f"{a:.5g}") for a in x]
    return {"v": 1, "thr": LRN["thr"], "stopm": LRN["stopm"], "trm": LRN["trm"], "adj": SG["adj"],
            "model": {v: ({"mu": r(m["mu"]), "sd": r(m["sd"]), "w": r(m["w"]), "b": float(f"{m['b']:.5g}"), "n": m.get("n"), "corr": m.get("corr"),
                             "keys": m.get("keys")} if m else None) for v, m in LRN["model"].items()},
            "pat": LRN["pat"]}


def _learn_apply(d: dict):
    for v in SUPPORTED_VENUES:
        LRN["thr"][v] = dict((d.get("thr") or {}).get(v) or {})
        LRN["stopm"][v] = float((d.get("stopm") or {}).get(v, 1.0))
        LRN["trm"][v] = float((d.get("trm") or {}).get(v, 1.0))
        m = (d.get("model") or {}).get(v)
        LRN["model"][v] = m if m and len(m.get("w", [])) == len(m.get("keys") or SG_FEATS) else None
        LRN["pat"][v] = list((d.get("pat") or {}).get(v) or [])
        SG["adj"][v] = float((d.get("adj") or {}).get(v, SG["adj"].get(v, 0.0)))


def _learn_save():
    state_set("surge_learn_json", json.dumps(_learn_export(), ensure_ascii=False))


def _learn_load():
    try:
        raw = state_get("surge_learn_json")
        if raw:
            _learn_apply(json.loads(raw))
            LRN["restored"] = True
    except Exception as e:
        note_error("학습 상태 불러오기", e)


def _tg_backup(force: bool = False) -> bool:
    """학습 상태를 텔레그램에 보내 고정(핀). 재배포로 DB가 지워져도 getChat 으로 복원 가능 (미검증 경로 — 실패해도 동작엔 영향 없음)"""
    if not (SURGE_BACKUP and TELEGRAM_TOKEN and CHAT_ID):
        return False
    body = json.dumps(_learn_export(), ensure_ascii=False, separators=(",", ":"))
    if body == LRN["backup"] and not force:
        return False
    try:
        r = requests.post(f"https://api.telegram.org/bot{TELEGRAM_TOKEN}/sendMessage",
                          json={"chat_id": CHAT_ID, "text": "🧠 급등 학습 상태 백업 (자동 복원용 · 지우지 마세요)\nSURGE_STATE\n" + body,
                                "disable_notification": True}, timeout=20)
        mid = (r.json().get("result") or {}).get("message_id") if r.ok else None
        if mid:
            requests.post(f"https://api.telegram.org/bot{TELEGRAM_TOKEN}/pinChatMessage",
                          json={"chat_id": CHAT_ID, "message_id": mid, "disable_notification": True}, timeout=20)
            LRN["backup"] = body
            return True
    except Exception as e:
        note_error("학습 백업", e)
    return False


def _tg_restore() -> bool:
    if LRN["restored"] or not (SURGE_BACKUP and TELEGRAM_TOKEN and CHAT_ID):
        return False
    LRN["restored"] = True                                   # 한 번만 시도
    try:
        r = requests.get(f"https://api.telegram.org/bot{TELEGRAM_TOKEN}/getChat", params={"chat_id": CHAT_ID}, timeout=15)
        txt = (((r.json().get("result") or {}).get("pinned_message") or {}).get("text") or "") if r.ok else ""
        if "SURGE_STATE\n" in txt:
            _learn_apply(json.loads(txt.split("SURGE_STATE\n", 1)[1]))
            _learn_save()
            LRN["backup"] = txt.split("SURGE_STATE\n", 1)[1]
            send_telegram("🧠 고정 메시지에서 학습 상태를 복원했어요 (기준·모델·손절 배수). 표본은 새로 쌓입니다.")
            return True
    except Exception as e:
        note_error("학습 복원", e)
    return False


def surge_learn(force: bool = False):
    changed = []
    for v in VENUES:
        try:
            for c in _learn_venue(v, force):
                changed.append(f"{VENUE_META[v][1]}: {c}")
        except Exception as e:
            note_error(f"급등 학습 {v}", e)
    LRN["last"] = datetime.now(KST).strftime("%m-%d %H:%M")
    _learn_save()
    if changed:
        for c in changed:
            LRN["log"].appendleft(f"{LRN['last']} {c}")
        send_telegram("🧠 <b>학습 갱신</b> (과거 70% 학습 → 최근 30% 검증 통과분만 반영)\n" + "\n".join(f"• {html.escape(c)}" for c in changed))
        _tg_backup()
    return changed


def build_learn_reply() -> str:
    lines = [f"🧠 <b>급등 학습 현황</b> · 마지막 {LRN['last'] or '-'} · 최소 표본 {SURGE_LEARN_MIN_N}건 · 검증 통과분만 반영"]
    for v in VENUES:
        icon, name = VENUE_META[v]
        rep = LRN["report"][v]
        with db() as c:
            cnt = dict(c.execute("""SELECT source, COUNT(*) FROM watch WHERE kind='surge' AND venue=? AND closed=1 AND exit_ret IS NOT NULL
                                    AND feat_json IS NOT NULL AND closed_ts>=? GROUP BY source""", (v, time.time() - SURGE_LEARN_DAYS * 86400)).fetchall())
        lines.append(f"\n{icon} <b>{name}</b> · 표본 {sum(cnt.values())}건 (실제·선진입 {cnt.get('surge', 0)} · 차단 가상 {cnt.get('virtual', 0)} · 근접 그림자 {cnt.get('shadow', 0)})")
        lines.append(f"• 상태: {rep.get('state', '학습 전')}")
        try:
            with db() as c:
                op = c.execute("SELECT wid, entry_price FROM watch WHERE kind='surge' AND venue=? AND closed=0 AND source='surge'", (v,)).fetchall()
            win = sum(1 for wid, _e in op if PATHS.get(wid) and PATHS[wid][-1][1] > 0)
            q = exit_quality(v)
            lines.append(f"• 진행 중 {len(op)}건 (수익 중 {win}건) — 청산 전에도 경로를 계속 학습에 반영")
            if q["w_n"]:
                lines.append(f"• 이익 청산 {q['w_n']}건 중 {q['w_early']}건은 판 뒤에도 더 올랐어요 (평균 추가 {q['w_extra']*100:+.2f}%)")
            if q["l_n"]:
                lines.append(f"• 손절 {q['l_n']}건 중 {q['l_back']}건은 이후 본전 위로 되돌아왔어요 (손절폭 학습에 반영)")
        except Exception as e:
            note_error("청산 품질", e)
        lines.append(f"• 적용 중: 거래량 ≥{volk_thr(v):.2f}배 · 3분 ≥+{min3_thr(v)*100:.2f}% · 손절폭 ×{LRN['stopm'][v]:.2f} · 추적폭 ×{LRN['trm'][v]:.2f}")
        mod = LRN["model"][v]
        if mod:
            top = sorted(zip(mod.get("keys") or SG_FEATS, mod["w"]), key=lambda kv: -abs(kv[1]))[:3]
            lines.append(f"• 진입 모델: 사용 중 (표본 {mod.get('n')}, 검증 상관 {mod.get('corr')}) · 영향 큰 항목: " + ", ".join(f"{SG_FEAT_KO.get(k) or PAT_KO.get(k, k)}{'↑' if w > 0 else '↓'}" for k, w in top))
        else:
            lines.append("• 진입 모델: 아직 채택 안 됨 (검증 통과 필요)")
        pl = LRN["pat"].get(v) or []
        lines.append("• ⭐ 돈 되는 차트 패턴: " + (", ".join(PAT_KO[x["key"]] for x in pl) if pl else "아직 검증 통과한 패턴 없음 (표본이 쌓이면 29개 중 골라냄)"))
        for k in ("model", "thr_volk", "thr_min3", "stops"):
            if rep.get(k):
                lines.append(f"  - {k.replace('thr_volk', '거래량 기준').replace('thr_min3', '상승폭 기준').replace('model', '모델').replace('stops', '손절·추적')}: {html.escape(str(rep[k]))}")
    if LRN["log"]:
        lines.append("\n📝 최근 변경\n" + "\n".join(f"• {html.escape(x)}" for x in list(LRN["log"])[:5]))
    lines.append(f"\n💾 백업: {'텔레그램 고정 메시지(자동)' if SURGE_BACKUP else '꺼짐'} · {'복원 완료/DB 보유' if LRN['restored'] else '새로 시작'}")
    return "\n".join(lines)


# ---------- 응답 ----------
def _perf_line(xs: list) -> str:
    if not xs:
        return "표본 없음"
    return f"{len(xs)}건 · 승률 {sum(1 for x in xs if x > 0)/len(xs)*100:.0f}% · 평균 {sum(xs)/len(xs)*100:+.2f}% · 합계 {sum(xs)*100:+.1f}%p"


def build_surge_reply() -> str:
    lines = [f"🚀 <b>급등 단타 현황</b> ({VERSION}) · {'켜짐' if SURGE_ENABLE else '꺼짐'} · 마지막 확인 {SG['last'] or '-'} · 오류 {SG['err']}"]
    for v in VENUES:
        st = SG["v"][v]
        icon, name = VENUE_META[v]
        if not st:
            lines.append(f"\n{icon} <b>{name}</b> · 아직 확인 전")
            continue
        if not st.get("session"):
            lines.append(f"\n{icon} <b>{name}</b> · 쉬는 중: {st.get('why') or '-'}")
        else:
            lines.append(f"\n{icon} <b>{name}</b> · {st.get('time', '-')} · 종목 {st.get('symbols', 0)}/{st.get('uni', 0)} ({st.get('uni_src', '-')}) · {st.get('secs', 0)}초")
            lines.append(f"• 조건 통과 {st.get('cands', 0)} → 알림 {st.get('sent_total', 0)}건(누적) · 기준 근접(1개만 부족) {st.get('near', 0)}")
            rej = st.get("rej") or {}
            if rej:
                lines.append("• 탈락 사유: " + " · ".join(f"{k} {n}" for k, n in sorted(rej.items(), key=lambda kv: -kv[1])[:5]))
            if st.get("pause"):
                lines.append(f"• ⏸ <b>{html.escape(st['pause'])}</b>")
            bl = st.get("blocked") or {}
            if bl:
                lines.append("• 차단 누적: " + " · ".join(f"{html.escape(k)} {n}" for k, n in bl.items()))
            b = st.get("bench") or {}
            if b.get("ok"):
                lines.append(f"• 시장 흐름({BENCH[v].split('/')[0]}) 30분 {b['ret30']*100:+.2f}% (z {b['z']:+.1f})")
            if st.get("budget_cut"):
                lines.append("• ⚠️ 시간 제한으로 일부 종목은 이번 회차에서 건너뜀")
        lines.append(f"• 기준: 거래량 ≥{volk_thr(v):.1f}배(조정 {SG['adj'].get(v, 0):+.2f}) · 3분 ≥+{min3_thr(v)*100:.1f}% · 분당 거래대금 ≥{_fmt_money(v, SG_TURN[v])} · 직전 고점 돌파")
        real, virt = _surge_perf(v, "surge"), _surge_perf(v, "virtual")
        with db() as c:
            pre = [x[0] for x in c.execute("""SELECT exit_ret FROM watch WHERE setup IN ('PRE','PRE_UP') AND source='surge' AND venue=? AND closed=1
                                              AND exit_ret IS NOT NULL AND closed_ts>=?""", (v, time.time() - 7 * 86400)).fetchall()]
            n_up = c.execute("""SELECT COUNT(*) FROM watch WHERE setup='PRE_UP' AND source='surge' AND venue=? AND start_ts>=?""", (v, time.time() - 7 * 86400)).fetchone()[0]
            n_all = c.execute("""SELECT COUNT(*) FROM watch WHERE setup IN ('PRE','PRE_UP') AND source='surge' AND venue=? AND start_ts>=?""", (v, time.time() - 7 * 86400)).fetchone()[0]
        if n_all:
            lines.append(f"• 🎯 선진입 7일: {n_all}건 중 급등으로 이어짐 {n_up}건 ({n_up/n_all*100:.0f}%) · 청산 {_perf_line(pre)}")
        lines.append(f"• 최근 7일 실제: {_perf_line(real)}")
        if virt:
            verdict = ""
            if real:
                verdict = " → 차단이 도움됨" if sum(virt) / len(virt) < sum(real) / len(real) else " → 차단이 손해일 수 있음"
            lines.append(f"• 차단돼 가상 추적: {_perf_line(virt)}{verdict}")
    with db() as c:
        opn = c.execute("SELECT venue, symbol, entry_price, peak, start_ts, state FROM watch WHERE kind='surge' AND source='surge' AND closed=0 ORDER BY start_ts").fetchall()
        wl = c.execute("SELECT venue, symbol, kind, ts FROM surge_wl WHERE fired=0 AND ts>=? ORDER BY ts DESC", (time.time() - SURGE_WL_TTL * 60,)).fetchall()
    if opn:
        lines.append("\n📍 <b>따라가는 중</b>")
        for v, sym, ep, pk, ts, state in opn:
            px = None
            try:
                px = ADAPTERS[v].fetch_live_price(sym)
            except Exception:
                pass
            lines.append(f"• {VENUE_META[v][0]} {html.escape(fmt_symbol(v, sym))} {((px/ep-1)*100 if px else 0):+.1f}% (고점 {(pk/ep-1)*100:+.1f}%) · {int((time.time()-ts)//60)}분째" + (" · 🟢이익 잠금" if state == "hold_up" else ""))
    if wl:
        lines.append("\n👀 <b>대기 목록</b> (곧 움직일 후보)")
        for v, sym, kind, ts in wl[:6]:
            lines.append(f"• {VENUE_META[v][0]} {html.escape(fmt_symbol(v, sym))} — {kind} ({int((time.time()-ts)//60)}분 전)")
    hit, tot = wl_stats()
    if tot:
        lines.append(f"• 대기 목록 적중(24시간): {hit}/{tot} ({hit/tot*100:.0f}%) — 실제 급등 알림으로 이어진 비율")
    if SG["tune_log"]:
        lines.append("\n🔧 최근 자동 조정: " + html.escape(SG["tune_log"][0]))
    return "\n".join(lines)


def surge_status_json() -> dict:
    return {"last": SG["last"], "errors": SG["err"], "sent": SG["sent"], "adj": SG["adj"],
            "venues": {v: {k: (dict(x) if isinstance(x, defaultdict) else x) for k, x in st.items() if k != "bench"} for v, st in SG["v"].items()}}


def analyze_surge(v: str, sym: str) -> str:
    bars = [b for b in _fetch_minutes(v, sym, 45) if b[4] > 0]
    nm = html.escape(fmt_symbol(v, sym))
    if len(bars) < SURGE_MIN_BARS or time.time() - bars[-1][0] > 600:
        return f"⚠️ {nm}: 분봉이 부족하거나 지금 거래가 거의 없어요 (장 시작 직후·휴장·거래정지 가능)."
    m = surge_metrics(bars, v)
    if not m:
        return f"⚠️ {nm}: 평소 거래량 기준선을 만들 분봉이 아직 부족해요."
    okc, fails, score = surge_check(v, m, None)
    vt = volk_thr(v)
    stop = surge_stop_pct(v, m)
    if okc:
        head = f"🟢 <b>급등 조건 충족 — 지금이 자리</b> (시장가)\n• 손절 {fmt_price(v, m['p']*(1-stop))} (-{stop*100:.1f}%) · +{stop*100:.1f}% 넘으면 매도선 상향"
    elif len(fails) <= 2 and not ({"가격대", "거래대금", "이미 급등", "윗꼬리"} & set(fails)):
        head = "🟡 <b>지켜보기</b> — 거의 다 왔어요. 부족: " + ", ".join(fails)
    elif "이미 급등" in fails:
        head = "🔴 <b>이미 많이 오른 뒤</b> — 추격 금지 (눌림 뒤 다시 거래량 붙을 때만)"
    else:
        head = "⚪ <b>급등 자리 아님</b> — 부족: " + ", ".join(fails)
    chk = lambda b: "✅" if b else "❌"
    brk = "돌파" if m["breakout"] else ("까지 %.1f%% 남음" % (m["near_hi"] * 100))
    return (f"🔎 <b>급등 단타 점검</b> {VENUE_META[v][0]} <b>{nm}</b>\n{head}\n"
            f"• 현재 {fmt_price(v, m['p'])} · 3분 {m['ret3']*100:+.1f}% · 10분 {m['ret10']*100:+.1f}%\n"
            f"• {chk(m['volk'] >= vt)} 거래량 평소의 {m['volk']:.1f}배 (기준 {vt:.1f}배)\n"
            f"• {chk(m['ret3'] >= min3_thr(v))} 3분 상승 {m['ret3']*100:+.1f}% (기준 +{min3_thr(v)*100:.1f}%)\n"
            f"• {chk(m['breakout'])} 직전 고점 {brk}\n"
            f"• {chk(m['ups'] >= 2 and m['pos'] >= 0.6)} 상승봉 {m['ups']}/3 · 종가 위치 {m['pos']*100:.0f}%\n"
            f"• {chk(m['turn1'] >= SG_TURN[v])} 분당 거래대금 {_fmt_money(v, m['turn1'])} (기준 {_fmt_money(v, SG_TURN[v])})")


def startup_message() -> str:
    tok = "미사용"
    if any(v in VENUES for v in ("kr_stock", "us_stock")):
        tok = "정상" if ADAPTERS["kr_stock"]._get_token() else f"⚠️ 실패 ({STATE['kis_token_err']})"
    return (f"🟢 <b>급등 단타 봇 가동 ({VERSION})</b>\n"
            f"• 대상: 업비트 · 국내 · 미국 — 1분봉 {SURGE_EVERY}초마다 훑기 (순위 API + 업비트 전체 시세)\n"
            f"• 포착: 거래량 급증({SG_VOLK['upbit']:.1f}/{SG_VOLK['kr_stock']:.0f}/{SG_VOLK['us_stock']:.0f}배↑) + 3분 상승 + 직전 고점 돌파 + 매수 우위\n"
            f"• 알림: <b>🎯 선진입만</b> (👀 후보 목록·🚀 급등 포착 알림은 끔 — 기록·학습만) · '종목 샀다 가격' 보내면 그때부터 실시간 모니터링 (알림 없이 직접 산 종목도 가능)\n"
            f"• 진입: 시장가 · 손절은 변동성 기준 -3~10% (넉넉하게) · 보유 시간·이익 상한 없음\n"
            f"• 청산: 20초마다 차트를 다시 보고 판단 — 이익 잠금 → 고점 추적, 윗꼬리 폭발·상승 힘 빠짐·장 마감 전 정리 (<b>'샀다' 보내신 종목만 알림</b>, 안 사신 종목도 조용히 추적해 학습)\n"
            f"• 방어: 연속 손절 {SURGE_LOSS_STREAK}회 {SURGE_PAUSE_MIN}분 휴식 · 하루 -{SURGE_DAY_LOSS*100:.0f}%p 한도 · 시장 급락 시 중단 · 쿨다운 {SURGE_COOLDOWN_MIN}분 · 동시 {SURGE_MAX_OPEN}종목\n"
            f"• 대기 목록: 곧 움직일 후보(돌파 직전·수축 뒤 거래량 증가·BTC 선행)를 {SURGE_WL_TTL}분간 보관하고 적중률 집계"
            + (" · <b>대기 목록에 먼저 올라온 종목만 급등 알림</b> (SURGE_REQUIRE_WL=0 으로 해제)\n" if SURGE_REQUIRE_WL else "\n") +
            f"• 🎯 선진입: 대기 목록 '돌파 직전'에 오르는 순간 미리 들어가도록 알림 (같은 손절폭, {SURGE_PRE_MAX_MIN:.0f}분 안에 급등 안 오면 정리, 오면 보유 유지) — SURGE_PRE_ENABLE=0 으로 해제\n"
            f"• 🧠 학습: 알림·차단·근접 후보를 전부 끝까지 기록 → 표본 {SURGE_LEARN_MIN_N}건부터 진입 모델·거래량/상승폭 기준·손절/추적 폭을 학습 (과거 70%로 학습, 최근 30% 검증 통과분만 반영, /학습)\n"
            f"• 국내는 09:12부터, 미국은 개장 12분 뒤부터 신호가 나와요 (평소 거래량 기준선 확보)\n"
            f"• 한국투자 API: {tok}\n"
            f"• 명령어: /급등 /동행 /분석 종목 /감시 /상태 /도움")


HELP_TXT = ("🧭 <b>명령어</b>\n"
            "• /급등 — 지금 훑는 현황·탈락 사유·성적·대기 목록·차단 효과\n"
            "• /분석 종목 — 급등 단타 기준으로 점검 (그냥 '삼성전자', 'BTC'처럼 보내도 됨)\n"
            "• 샀다 [가격] — 방금 알림 종목의 매수가 보정 (예: 샀다 · 샀다 71000 · BTC 샀다)\n"
            "• /동행 — 따라가는 종목의 지금 상태\n"
            "• /학습 — 학습 표본·적용 중인 기준·모델·손절 배수\n"
            "• /감시 종목 [매수가] — 직접 산 종목도 따라가기 · /감시해제 종목\n"
            "• /상태 — 봇 가동·API·텔레그램 상태\n"
            "• /테스트 — 알림 수신 테스트")

_old_status_reply = build_status_reply


def build_status_reply() -> str:
    head = [f"🤖 <b>봇 상태 ({VERSION})</b>",
            f"• 가동: {STATE['started_at'].strftime('%m-%d %H:%M')}부터",
            f"• 텔레그램: 발송 {TG_STATS['sent']} · 실패 {TG_STATS['failed']} · 대기 {TG_Q.qsize()} · 명령 수신 {TG_STATS['poll_ok'] or '-'}",
            f"• 한국투자 API 토큰: " + ("정상" if STATE["kis_token_ok"] else ("미확인" if STATE["kis_token_ok"] is None else f"⚠️ 실패 ({STATE['kis_token_err']})"))
            + f" (조회 {KIS_STATS['ok']}건, 한도 대기 {KIS_STATS['rate_limited']}회)",
            f"• 알림 채팅방: {CHAT_ID or '⚠️ 미등록 (아무 명령이나 보내면 자동 등록)'}",
            f"• 실시간 동행: {'켜짐' if WATCH_ENABLE else '꺼짐'} · {WATCH_EVERY}초 간격 · 마지막 {WATCH_STATS['last'] or '-'} · 오류 {WATCH_STATS['err']}"]
    if STATE["errors"]:
        head.append("⚠️ 최근 오류")
        head += [f"  {html.escape(e)}" for e in list(STATE["errors"])[:3]]
    if TG_STATS["last_err"]:
        head.append(f"  텔레그램: {html.escape(TG_STATS['last_err'])}")
    if HOURLY_ENABLE:
        return _old_status_reply() + "\n\n" + build_surge_reply()
    return "\n".join(head) + "\n\n" + build_surge_reply()


@app.route("/surge")
def surge_route():
    return jsonify(surge_status_json())


init_db()
init_watch_db()
init_surge_db()
_learn_load()
load_chat_id()
load_feat_model()
start_background()

if __name__ == "__main__":
    app.run(host="0.0.0.0", port=PORT)
