"""
TRDB — Tungsten Recycling Daily Brief
BRDB(배터리 재활용) 파이프라인을 텅스텐 리사이클링용으로 이식한 버전.

BRDB와 달라진 핵심
  1) 최종 제품 = WO3(산화텅스텐). 선물이 없어 콘탱고/백워데이션 대신
     '목표 가공비'를 매일 산출한다.
       목표 가공비 = WO3 판매가 + 코발트 판매 − 원료 매입가 − 요구 마진
       원료 매입가    = 원료 시세 × (WO3 1kg에 필요한 원료 kg)
                      = 원료 시세 ÷ (원료 WO3 환산 함량 × 회수율)
     시장별로 따로 계산한다 — 그 시장의 원료를 사서 그 시장에 판다.
       중국 내수 : 중국 원료가(KOMIS 등) → KOMIS 중국 WO3
       서방      : 유럽 스크랩 시세 / 로테르담 APT × 정광 지불률
                   → 로테르담 APT 환산 WO3
     (중국 원료를 사서 서방에 파는 조합은 수출통제로 성립하지 않아 넣지 않는다)
     → 남는 금액이 CAPEX+OPEX 허용 한도(kg-WO3당)
  ※ 예전 버전의 '지불률(폐 인서트 ÷ 신품 WC 분말)'은 지불률 정의에 맞지
     않아 폐기했다. 지불률의 분모는 원료 내 함유 금속가치여야 한다.
  2) 3일 윈도우 : 텅스텐은 기사가 적어 3일치를 본다. 대신 실행 간
     중복 제거(seen.json)가 필수다 — 없으면 같은 기사가 사흘 실린다.
  3) 단위 혼재 : USD/kg · USD/t · USD/mtu · USD/standard tonne 가 섞인다.
     고시가를 그대로 보여주고, W 금속 환산 열을 따로 병기한다.
"""

import os
import re
import json
import glob
import time
import html as html_lib
import asyncio
import smtplib
import hashlib
import requests
import urllib.parse
import xml.etree.ElementTree as ET
from email.mime.text import MIMEText
from email.mime.multipart import MIMEMultipart
from datetime import datetime, timedelta, timezone

from playwright.async_api import async_playwright
from google import genai
from google.genai import types as genai_types


# ============================================================
# 환경
# ============================================================
GEMINI_API_KEY = os.environ['GEMINI_API_KEY']
GMAIL_USER     = os.environ['GMAIL_USER']
GMAIL_APP_PASS = os.environ['GMAIL_APP_PASSWORD']
TO_EMAIL       = os.environ['TO_EMAIL']
BCC_EMAIL      = os.environ.get('BCC_EMAIL', '')


# TODO: repo 만든 뒤 REPO_NAME 확정
GITHUB_USER = "benseo57-netizen"
REPO_NAME   = "trdb-proxy"
WEB_BASE    = f"https://{GITHUB_USER}.github.io/{REPO_NAME}"

PRICE_JSON = "docs/data/prices.json"
MANUAL_JSON = "manual_prices.json"   # 자동 수집이 안 되는 시세 — 주 1회 손으로 갱신
MANUAL_STALE_DAYS = 10               # 이보다 오래되면 노란 배지
EU_CACHE = "docs/data/eu_scrap.json" # 뉴스에서 자동으로 찾은 유럽 인서트 시세 (커밋됨)
SEEN_JSON  = "docs/data/seen.json"
OPML_FILE  = "feeds.opml"

VAT_RATE   = 1.13          # 중국 증치세
MTU_PER_T  = 88.5          # 1 t APT = 88.5 mtu WO3 (APT 88.5% WO3 기준)
CHART_DAYS = 92               # 웹 추이 그래프 기간 (약 3개월)
SEEN_KEEP_DAYS = 21        # 중복판정 보관기간

# 날씨 (Open-Meteo, 키 불필요) — BRDB와 동일
WEATHER_SPOTS = [
    {"name": "새만금", "lat": 35.9494, "lon": 126.6083},
    {"name": "전주시", "lat": 35.7983, "lon": 127.1150},
    {"name": "서울",   "lat": 37.5665, "lon": 126.9780},
]


def now_kst() -> datetime:
    return datetime.now(timezone.utc).replace(tzinfo=None) + timedelta(hours=9)


def utcnow() -> datetime:
    return datetime.now(timezone.utc).replace(tzinfo=None)


# ============================================================
# 시세 대상
# ============================================================
# 헤드라인 9종 — 개별 상세 페이지에서 수집한다.
#   상세 페이지만 증치세 포함/제외를 둘 다 주기 때문에 목록 페이지로
#   대체할 수 없다. 목록 페이지는 아래 LIST_EXTRA_GROUPS 롱테일용.
#
#   w   : W 금속 함량 (순수 함량 기준, 회수율 미반영)
#         WO3   183.84/231.84           = 0.7930
#         APT   0.885 x 0.7930          = 0.7017
#         WC    183.84/195.85           = 0.9387
#         정광  0.65  x 0.7930          = 0.5154
#         초경 인서트 스크랩            = 0.80    ← Sumitomo 기술논문 'W 80% 이상'
#                                           (SMM 규격 WC≥80%. 실거래는 분석치 정산)
#         볼치                          = 0.845   ← 가정치 (표시용)
#         연삭 슬러지는 함량 편차가 커서 아래 TARGET_COST 에서 따로 관리
#   lo/hi: 파싱 오류 방지용 허용 범위
W_IN_WO3 = 183.84 / 231.84          # 0.7930
# "wo3" = 함유 WO3 비율. 시장 관행대로 WO3 기준으로 계산한다.
# 초경 스크랩·WC 분말은 실제로는 WO3가 아니라 WC라서, 함유 W를 WO3로 바꾼 '환산' 함량이다.
# WC는 산소가 없어 같은 무게에 W가 더 많으므로 환산 함량이 100%를 넘을 수 있다.
SPOT_TARGETS = [
    # ── 판매 제품 ──
    # 2026-12-31 SMM 옛 사이트(www-old) 폐기로 출처 교체 (SMM 새 사이트는 로그인해야 가격이 보임).
    #   komis : 한국광해광업공단 KOMIS 희소금속 가격 (로그인 없음, 일간) — 품목명은 KOMIS 품목 선택값
    #   eu_apt: SMM 무료 유럽 주간 기사 본문의 로테르담 APT
    #   nosrc : 무료 공개 출처를 찾지 못한 품목 — 잘못된 값 대신 빈칸으로 둔다
    {"key": "wo3",        "name": "WO3 산화텅스텐",    "name_en": "KOMIS · Tungsten Oxide 99.95% EXW China",
     "komis": "Tungsten Oxide", "unit": "USD/t",     "wo3": 1.0, "wo3_note": "WO3 99.95%", "lo": 5_000, "hi": 500_000, "grp": "판매 제품"},
    # ── 벤치마크 ──
    {"key": "apt_cn",     "name": "APT (중국)",        "name_en": "KOMIS · APT 88.5% EXW China",
     "komis": "Tungsten APT", "unit": "USD/t",     "wo3": 0.885, "wo3_note": "WO3 88.5%", "lo": 5_000, "hi": 500_000, "grp": "벤치마크"},
    # 로테르담 APT: SMM 무료 유럽 주간 기사 본문('APT CIF Rotterdam offers … $2,800-3,000/mtu')의 범위 중간값.
    #   주간 기사라 못 찾는 날은 마지막으로 찾은 값(docs/data/eu_scrap.json)을 기준일 배지와 함께 쓴다.
    #   CME 텅스텐 선물 정산가 페이지는 자동 접속을 막아(HTTP2 오류) 쓰지 않는다.
    {"key": "apt_rott",   "name": "APT (CIF 로테르담)", "name_en": "SMM 무료 주간 기사 · APT 88.5% CIF Rotterdam",
     "eu_apt": True, "unit": "USD/mtu",   "wo3": 0.885, "wo3_note": "WO3 88.5%", "lo": 100,   "hi": 20_000,  "grp": "벤치마크",
     "novat": True},
    # ── 원료 ──
    {"key": "scrap_sludge","name": "연삭 슬러지",      "name_en": "Tungsten Steel Scrap from Grinding Process",
     "nosrc": True, "unit": "USD/kg",    "wo3": None, "wo3_note": "WO3 80% 이상 (SMM 규격)",   "lo": 0.05,  "hi": 200,     "grp": "원료"},
    {"key": "scrap_cnc",  "name": "폐 CNC 인서트",     "name_en": "Waste CNC Blades",
     "nosrc": True, "unit": "USD/kg",    "wo3": 0.80 / W_IN_WO3, "wo3_note": "WO3 환산 100.9% (W 80% 가정)",   "lo": 2,     "hi": 1_000,   "grp": "원료"},
    {"key": "scrap_ins_eu","name": "폐 인서트 (유럽)", "name_en": "Tungsten Carbide Inserts Scrap, in-whs Europe",
     "pid": "202602030003", "unit": "USD/kg",    "wo3": 0.80 / W_IN_WO3, "wo3_note": "WO3 환산 100.9% (W 80% 가정)",   "lo": 2,     "hi": 1_000,   "grp": "원료",
     "novat": True, "eur": True, "manual": True,
     # 신규 품목이라 옛 사이트(www-old)에 없고 새 사이트는 로그인/500 오류.
     # 고시 페이지는 건너뛰고 아래 순서로 구한다.
     #   ① SMM 무료 유럽 주간 기사 본문에서 유럽 폐 인서트 가격 추출
     #      (기사 찾기: SMM 검색·목록 페이지 + RSS + 구글뉴스)
     #   ② ①에서 마지막으로 찾은 값 (docs/data/eu_scrap.json)
     #   ③ manual_prices.json 수동값          — ②·③ 중 날짜가 최신인 것
     "skip_page": True,
     "url": "https://www.metal.com/tungsten/202602030003"},
    {"key": "scrap_slg_eu","name": "연삭 슬러지 (독일 매입상)", "name_en": "Hartmetallschlamm, vhm-hartmetall.de",
     "pid": "", "unit": "USD/kg",    "wo3": 0.80, "wo3_note": "WO3 80% 가정", "lo": 2,     "hi": 1_000,   "grp": "원료",
     # 서방 슬러지는 공식 고시가 없어 독일 매입상 공개 매입가(범위 중간값)를 참고로 쓴다.
     # 소량 매입가라 톤 단위 조달가와 다르다. 함량은 SMM 슬러지 규격 WO3 80% 가정.
     "novat": True, "eur": True, "manual": True, "skip_page": True, "dealer": True,
     "ref": "소량 매입가 · WO3 80% 가정", "src_name": "독일 vhm-hartmetall",
     "url": "https://www.vhm-hartmetall.de/aktueller-hartmetall-preis"},
    {"key": "scrap_ball", "name": "폐 볼치",           "name_en": "Waste Ball Teeth",
     "nosrc": True, "unit": "USD/kg",    "wo3": 0.845 / W_IN_WO3, "wo3_note": "WO3 환산 106.6% (W 84.5% 가정)",  "lo": 2,     "hi": 1_000,   "grp": "원료"},
    {"key": "conc65",     "name": "텅스텐 정광 65%",   "name_en": "KOMIS · Tungsten Ore",
     "komis": "Tungsten Ore", "unit": "USD/std t", "wo3": 0.65, "wo3_note": "WO3 65%", "lo": 2_000, "hi": 400_000, "grp": "원료"},
    # ── 참고 (경쟁 제품) ──
    {"key": "wc_new",     "name": "WC 분말 (신품)",    "name_en": "KOMIS · Tungsten Carbide 99.8% 2.5-7.0μm FOB China",
     "komis": "Tungsten Carbide", "unit": "USD/kg",    "wo3": 0.9387 / W_IN_WO3, "wo3_note": "WO3 환산 118.4% (WC 순도 100% 기준)", "lo": 5,     "hi": 1_000,   "grp": "참고"},
    {"key": "wc_regen",   "name": "WC 분말 (재생)",    "name_en": "Regenerated Tungsten Carbide Powder",
     "nosrc": True, "unit": "USD/kg",    "wo3": 0.9387 / W_IN_WO3, "wo3_note": "WO3 환산 118.4% (WC 순도 100% 기준)", "lo": 5,     "hi": 1_000,   "grp": "참고"},
]

# ------------------------------------------------------------
# 목표 가공비 — 전제값 (잠정)
# ------------------------------------------------------------
# ※ repo 가 public 이다. 여기에는 '문헌·가정치'만 둔다.
#    사내 실측 회수율·가공비·마진 기준이 확정되면 public repo 에 올리지 말고
#    private repo 로 옮기거나 Secrets 로 주입할 것.
TARGET_COST = {
    "margin":   0.05,   # 요구 마진율 (잠정 — 재무팀 확인 필요)
    "recovery": 0.95,   # 회수율 (문헌: Sumitomo 화학공정 약 97%, 초기 목표 95%)
    # 서방 정광 지불률 — 서방 제련소 장기계약은 로테르담 APT의 75~85% (SMM). 중간값.
    "west_conc_payable": 0.80,
    # 코발트 부산물: 중국 원료 key → (원료 중 Co 함량, Co 회수율, WO3 환산 함량). 문헌 단순평균 (2026-12-08 조사)
    #   폐 인서트 Co 8.5% = 절삭공구 스크랩 8.76 · 초경 스크랩 8.14 · WC-8Co 8 · 폐공구 6~12(중간 9)
    #             회수 91% = HNO3 침출+침전 94.9 · 침출 91.5×침전 97=88.8 · 전기화학 90 · 국내 하드스크랩 과제 90 이상
    #   슬러지    Co 6.6% = Co/W 비(5.99/60.9, 9.59/75, SMM 규격 3~8% 중간값)를 WO3 80%(W 63.4%) 기준으로 환산
    #             회수 86% = 왕수 특허 실시예 평균 96.7 · 습식 볼밀 특허 90 이상 · 열분해+HNO3 71
    #   대부분 실험실 값이다. 실제 공장 회수율과 다를 수 있다.
    "cobalt": {
        "scrap_cnc":    (0.085, 0.91, 0.80 / W_IN_WO3),
        "scrap_sludge": (0.066, 0.86, 0.80),
    },
    # 원료별 시장 매핑: (표시명, 중국 원료 key, 서방 원료 key, 비고)
    #   서방 정광은 시세 페이지가 없어 'conc_west' = 로테르담 APT × 지불률로 만든다.
    #   서방 슬러지는 고시 시세가 없어 독일 매입상 공개가(참고용)를 쓴다.
    "feeds": [
        ("연삭 슬러지",     "scrap_sludge", "scrap_slg_eu", "중국은 WO3 1%당 단가 고시(규격 WO3 80% 이상) · 서방은 매입상 공개가, WO3 80% 가정"),
        ("폐 인서트",       "scrap_cnc",    "scrap_ins_eu", "WO3 환산 100.9% (W 80% 가정, 실거래는 분석치 정산)"),
        ("텅스텐 정광 65%", "conc65",       "conc_west",    "WO3 65%"),
    ],
}

SPOT_URL = "https://www-old.metal.com/Tungsten/{pid}"   # 2026-12-31 폐기됨 (410) — 참고용으로만 남김

KOMIS_URL = "https://www.komis.or.kr/Komis/RsrcPrice/MinorMetals"
# 출처 교체일. 이전 이력(SMM 기준)은 품목 기준이 달라 그래프·등락 계산에서 뗀다 (_load_hist 참고).
SRC_TAG = "komis1"
SRC_SWITCHED_KEYS = ("wo3", "apt_cn", "conc65", "wc_new",            # 로테르담 APT는 같은 SMM 평가라 이어 씀
                     "cn_west_x", "regen_ratio",
                     "tc_sludge_cn", "tc_insert_cn", "tc_conc_cn",
                     "tc_sludge_west", "tc_insert_west", "tc_conc_west")

# 동반금속 — 초경 바인더 코발트 (BRDB 스크래퍼 그대로)
COBALT_TARGET = {
    "key": "co_sulph", "name": "황산코발트",
    # SMM 새 사이트 코발트 페이지 상단의 공개 가격(증치세 포함) ÷ 1.13. BRDB와 같은 방식.
    "url": "https://www.metal.com/cobalt", "price_label": "China Cobalt Sulfate",
    "name_en": "SMM 공개가 · China Cobalt Sulfate",
    "unit": "USD/t", "wo3": None, "lo": 500, "hi": 200_000, "grp": "동반금속",
    "metal_content": 0.205, "metal_label": "Co",
}

# 롱테일 — 목록 페이지 1회 로드로 긁어 웹 페이지 '펼쳐보기'에만 노출
LIST_URL = "https://www-old.metal.com/price/Minor-Metals/Tungsten"
LIST_EXTRAS = [
    ("스크랩", "Tungsten Drill Bit Scrap",                "폐 드릴비트"),
    ("스크랩", "Tungsten Rod Scrap",                      "폐 로드"),
    ("스크랩", "Tungsten Alloy Blade Scrap (Domestic)",   "폐 합금 블레이드"),
    ("스크랩", "Waste Anvils",                            "폐 앤빌"),
    ("스크랩", "Waste Roller Rings",                      "폐 롤러링"),
    ("스크랩", "Waste Tungsten Chips, Wires",             "폐 칩·와이어"),
    ("스크랩", "Waste Tungsten Blocks, Sheets",           "폐 블록·시트"),
    ("분말",   "Tungsten Powder",                         "W 분말"),
    ("분말",   "Medium-Grain Tungsten Carbide Powder FOB", "WC 분말 FOB"),
    ("화합물", "Ammonium Metatungstate (AMT)",            "AMT"),
    ("화합물", "Ferrotungsten ≥70%",                      "페로텅스텐 70%+"),
    ("화합물", "Rotterdam 75% Ferro-tungsten",            "FeW 로테르담"),
    ("화합물", "Sodium Tungstate",                        "텅스텐산나트륨"),
    ("화합물", "Ferrotungsten 75-85%",                    "페로텅스텐 75-85%"),
    ("화합물", "Tungsten Oxide FOB",                      "WO3 FOB (수출, 2025-10 이후 고시 정지)"),
    ("화합물", "APT FOB",                                 "APT FOB (수출, 2025-10 이후 고시 정지)"),
    ("원광",   "Scheelite Concentrate 65%",               "회중석 정광 65%"),
    ("원광",   "Wolframite Concentrate 55%",              "흑중석 정광 55%"),
    ("원광",   "Scheelite Concentrate (30%-40% WO₃)",     "회중석 정광 30-40%"),
    ("금속",   "1# Tungsten bar",                         "텅스텐 봉 1#"),
    ("금속",   "Tungsten Ingot FOB Price",                "텅스텐 잉곳 FOB"),
]


# ============================================================
# 피드
# ============================================================
# OPML 에 없는 것만 코드에 남긴다. SMM 은 <metal> 태그 필터가 필요해
# _fetch_smm_rss() 가 전담하므로 OPML 로더에서 제외한다.
SMM_RSS_URL = "https://rss.metal.com/news/the_latest.xml"


def load_opml(path: str = OPML_FILE) -> list:
    """Inoreader OPML → 피드 목록. 폴더명이 '_전문지'로 끝나면 화이트리스트 면제."""
    if not os.path.exists(path):
        print(f"  ! {path} 없음 — 피드 0개")
        return []

    out = []

    def walk(node, folder=None):
        for o in node.findall("outline"):
            url = (o.get("xmlUrl") or "").strip()
            if not url:                                   # 폴더
                walk(o, (o.get("title") or o.get("text") or "").strip())
                continue
            if "rss.metal.com" in url:                    # SMM 은 전담 함수가 처리
                continue
            out.append({
                "url":     url,
                "source":  (o.get("title") or o.get("text") or "").strip(),
                "folder":  folder,
                "google":  "news.google.com" in url,
                # 폴더명으로 화이트리스트를 면제하던 방식은 버렸다.
                # 철강금속신문·mining.com 은 종합 매체라 면제하면 철스크랩·
                # 전기강판 기사가 통째로 흘러들어온다. 텅스텐 게이트는
                # 어차피 모든 피드에 적용되므로 면제 개념 자체가 불필요하다.
                "special": False,
            })

    try:
        body = ET.parse(path).getroot().find("body")
        if body is not None:
            walk(body)
    except ET.ParseError as e:
        print(f"  ! OPML 파싱 실패: {e}")
        return []

    print(f"  OPML: {len(out)}개 피드 "
          f"(구글 {sum(1 for f in out if f['google'])} / "
          f"전문지 {sum(1 for f in out if f['special'])})")
    return out


def normalize_google_feed(url: str, window_days: int = 4) -> str | None:
    """OPML 의 구글뉴스 URL 재작성.
       꼬리 AND "" 제거 · 언어별 로케일 교정 · when:Nd · num=50"""
    try:
        q = urllib.parse.parse_qs(urllib.parse.urlparse(url).query)
    except Exception:
        return None

    term = (q.get("q", [""])[0]).strip()
    # Inoreader 에서 넘어온 깨진 쿼리 정리.
    #   따옴표 개수가 홀수면 마지막 하나를 버린다
    #   ("tungsten" AND "Sumitomo" "Mitsubishi" AND "  ← 실제로 이렇게 온다)
    if term.count('"') % 2 == 1:
        term = term[:term.rfind('"')] + term[term.rfind('"') + 1:]
    term = re.sub(r'\s+(?:AND|OR)\s+""\s*$', "", term).strip()
    term = re.sub(r'\s+(?:AND|OR)\s*$', "", term).strip()
    term = re.sub(r'\s{2,}', " ", term).strip()
    if not term:
        return None

    if re.search(r"[\uac00-\ud7a3]", term):
        hl, gl, ceid, lang = "ko", "KR", "KR:ko", "ko"
    elif re.search(r"[\u3040-\u30ff]", term):          # 가나가 있으면 일본어 (한자보다 먼저 판정)
        hl, gl, ceid, lang = "ja", "JP", "JP:ja", "ja"
    elif re.search(r"[\u4e00-\u9fff]", term):
        hl, gl, ceid, lang = "zh-CN", "CN", "CN:zh-Hans", "zh"   # 본토 매체 (2026-12-07: 대만판→본토판)
    elif re.search(r"\b(vonfram|v\u00f4nfram)\b", term, re.I):
        hl, gl, ceid, lang = "vi", "VN", "VN:vi", "vi"
    elif re.search(r"\b(wolfram|hartmetall)\b", term, re.I) and "tungsten" not in term.lower():
        hl, gl, ceid, lang = "de", "DE", "DE:de", "de"
    else:
        hl, gl, ceid, lang = "en-US", "US", "US:en", "en"

    if "when:" not in term:
        term = f"{term} when:{window_days}d"

    built = (f"https://news.google.com/rss/search?q={urllib.parse.quote(term)}"
             f"&hl={hl}&gl={gl}&ceid={ceid}&num=50"
             f"&cb={int(time.time())}")
    return built, lang


# ============================================================
# 노이즈
# ============================================================
# 텅스텐 구글뉴스는 절반이 소비재다. 반지·다트·낚시추·밈큐브가 핵심 차단 대상.
NOISE_KEYWORDS = [
    # 소비재 — 텅스텐 최대 오탐원
    "tungsten ring", "tungsten rings", "wedding band", "wedding ring",
    "engagement ring", "jewelry", "jewellery", "텅스텐 반지", "반지 추천",
    "darts", "dart barrel", "fishing weight", "fishing sinker", "tungsten jig",
    "golf weight", "putter", "club fitting", "낚시추", "다트",
    "tungsten cube", "heaviest metal you can buy", "desk toy",
    "filament", "light bulb", "백열전구", "전구",
    "watch case", "tungsten watch",
    # 게임·밀덕
    "war thunder", "world of tanks", "wargaming", "armor penetration guide",
    "playstation", "nintendo", "xbox", "gaming",
    # 주식·IR (BRDB 사전 유지)
    "stock tip", "stocks:", "is it too late", "stock surges", "stock falls",
    "shares surge", "shares fall", "etf",
    "주가 상승", "주가 하락", "주가 급등", "주가 급락", "특징주",
    "목표가 상향", "목표가 하향", "목표 주가", "투자의견", "유증", "유상증자",
    "[ir]", "ir공시", "전환사채", "브랜드 평판",
    "dividend", "share price", "fundamentals",
    # 일반 소비 전자·완성차
    "smartphone", "iphone", "galaxy", "ipad", "foldable",
    "시승기", "신차 출시", "사전계약", "주행거리", "제로백",
    # 무관 산업
    "crypto", "bitcoin", "ethereum", "nft",
    "green hydrogen", "수소차", "태양광", "solar panel", "photovoltaic",
    "dow jones", "s&p 500", "nasdaq",
    "eurekaalert", "whale watching",
]

NOISE_SOURCES = [
    "openpr", "prnewswire", "businesswire", "globenewswire", "einpresswire",
    "accesswire", "prnews", "prlog", "marketwired", "newswire", "pr.com", "prweb",
    "discoveryalert", "bravenewcoin", "eurekaalert", "cryptoslate", "coindesk",
    "benzinga", "seekingalpha", "motleyfool", "investopedia", "indexbox",
    "msn", "msn.com", "aol.com", "simplywall.st", "futunn.com", "judal.co.kr",
    "investingnews.com", "thebull.com.au", "marketsmojo.com", "stocktitan",
    "switzer.com.au", "nai500.com", "kalkinemedia.com", "kalkine", "chartmill",
    "ad-hoc-news", "tradebrains.in", "marketindex.com.au",
    # 텅스텐 특유 — 반지·공구 쇼핑몰
    "etsy", "amazon.com", "ebay", "alibaba", "made-in-china.com",
]

NOISE_URL_PATHS = ["/stock/", "/en/stock/", "/stocks/", "/share-price/",
                   "/equity/", "/product/", "/shop/", "/collections/"]

NOISE_PAIRS = [
    ("plastic", "recycl"), ("alumin", "recycl"), ("paper", "recycl"),
    ("packaging", "recycl"), ("e-waste", "phone"), ("battery", "recycl"),
    ("ring", "carbide"), ("ring", "tungsten"),
]

_NOISE_RE_KO = re.compile(
    r'(목표\s*주가|목표가)\s*(상향|하향|제시|유지|\d+만원|\d+달러|\d+억)'
    r'|\d+만원\s*(목표|하향|상향)'
    r'|(kb|nh투자|ibk투자|하나|미래에셋|키움|신한투자|대신|삼성|한국투자)증권\s*(전망|상향|하향|제시|목표|리포트|보고서)'
    r'|주가\s*(상승|하락|급등|급락|전망|목표)'
    r'|52주\s*(신고가|신저가)'
    r'|(상한가|하한가|거래정지)'
    r'|(유증|유상증자|전환사채|CB\s*발행)'
    r'|(코스닥|코스피)\s*(거래량|상위|순위)'
    r'|(애널리스트|analyst).{0,15}(전망|목표|제시|rating|target)'
    r'|\[IR\]|\[ir\]|IR공시'
    # 중국 주식 시황 (2026-12-07 '샤먼텅스텐 주력 자금' 기사 유입)
    r'|主力资金|资金流向|涨停|跌停|股价|个股|龙虎榜|融资融券|大宗交易|盘中|收盘价',
    re.IGNORECASE)

_NOISE_RE_EN = re.compile(
    r'(raises?|cuts?|lifts?|lowers?|maintains?|reiterates?)\s*(price\s*)?target'
    r'|price\s*target\s*(raised|cut|lifted|lowered|increased|decreased)'
    r'|(upgrades?|downgrades?)\s*(to\s*)?(buy|hold|sell|overweight|underweight|neutral)'
    r'|analyst\s*(rating|note|report|target)'
    r'|stock\s*(surges?|soars?|falls?|drops?|rises?|climbs?)\s*\d+\s*%'
    r'|shares\s*(up|down)\s*\d+\s*%'
    r'|earnings\s*call\s*transcript'
    r'|share\s*price\s*and\s*fundamentals'
    r'|\d+\.?\d*%\s*(return|gain|rise)\s'
    # 쇼핑성 기사
    r'|best\s+(tungsten|carbide)\s+\w+\s+(of|for)\s+\d{4}'
    r'|buying\s+guide|gift\s+guide|deals?\s+of\s+the\s+day',
    re.IGNORECASE)


def is_stock_noise(title: str) -> bool:
    return bool(_NOISE_RE_KO.search(title) or _NOISE_RE_EN.search(title))


# ------------------------------------------------------------
# 텅스텐 게이트 — 화이트리스트보다 앞서는 통과 조건
# ------------------------------------------------------------
# 첫 실행에서 '핵심광물'·'공급망'·'스크랩' 같은 일반어만으로 고려아연,
# 한-아세안 FTA, 철스크랩 시황, 광해광업공단 지역행사까지 들어왔다.
# 텅스텐 계열 단어가 제목이나 요약에 최소 하나는 있어야 통과시킨다.
# 예외 없음 — 전문지도 이 게이트를 통과해야 한다.
_GATE_RE = re.compile(
    r"tungsten|텅스텐|钨|タングステン|wolfram"
    r"|scheelite|wolframite|회중석|흑중석"
    r"|carbide|초경|硬质合金|hardmetal|hard\s*metal|hartmetall|超硬|vonfram|volfr[aâ]mio"
    r"|\bapt\b|paratungstate|파라텅스텐|仲钨酸铵"
    r"|ferrotungsten|페로텅스텐|tungstate|텅스텐산|탄화텅스텐"
    r"|\bwo3\b|wo₃|tungsten\s*trioxide|blue\s*oxide|삼산화텅스텐",
    re.IGNORECASE)


def passes_gate(title: str, snippet: str = "") -> bool:
    """텅스텐 단어가 있거나, 추적 기업이 언급되면 통과.

    기업 통로가 필요한 이유: Ceratizit·Kennametal 같은 초경공구사는
    제목에 텅스텐을 안 쓰고도 우리 사업에 직결되는 기사를 낸다.
    통과만 시키고 중요도 판정은 relevance_score() 에 맡긴다."""
    text = f"{title} {snippet}"
    if _GATE_RE.search(text):
        return True
    return any(c in text.lower() for c in _GATE_COMPANIES)


WHITELIST = [
    # 소재
    "tungsten", "텅스텐", "钨", "タングステン",
    "carbide", "초경", "硬质合金", "cemented carbide", "hardmetal", "hard metal",
    "apt", "ammonium paratungstate", "파라텅스텐산암모늄", "仲钨酸铵",
    "ferrotungsten", "페로텅스텐", "wolfram", "scheelite", "wolframite",
    "회중석", "흑중석", "정광", "concentrate",
    "tungsten oxide", "산화텅스텐", "tungstate", "amt",
    "wc powder", "tungsten powder", "텅스텐 분말", "탄화텅스텐",
    # 공정
    "recycl", "재활용", "순환이용", "리사이클",
    "zinc reclaim", "아연 재생", "습식제련", "hydrometallurg", "hydromet",
    "건식제련", "pyrometallurg", "leaching", "침출", "소다용융",
    "산화환원", "oxidation", "reduction", "제련", "refining", "정제",
    "회수율", "recovery rate", "지불률", "payable",
    # 수요·전방
    "cutting tool", "절삭공구", "insert", "인서트", "drill bit", "드릴비트",
    "milling", "machining", "기계가공", "mining equipment", "굴착",
    "분말야금", "powder metallurgy", "방산", "defense", "penetrator",
    "semiconductor tungsten", "w plug", "sputtering target",
    # 정책·시장
    "critical mineral", "핵심광물", "export control", "수출통제", "수출 규제",
    "stockpile", "비축", "crma", "critical raw materials",
    "supply chain", "공급망", "basel", "바젤", "관세", "tariff",
    "scrap", "스크랩", "폐기물", "circular economy",
    # 가격·기관
    "fastmarkets", "asian metal", "argus", "smm", "shanghai metals",
    "itia", "usgs",
]

# ---- 경쟁사·거래처 (초안: 글로벌 포함. 불필요한 건 지우세요) ----
_SCORE_COMPANY = [
    # 글로벌 리사이클러·분말사
    ("global tungsten", 12), ("plansee", 11), ("gtp ", 8),
    ("h.c. starck", 12), ("hc starck", 12), ("starck tungsten", 12),
    ("kennametal", 11), ("ceratizit", 11), ("sandvik", 9), ("hyperion", 9),
    ("wolfram bergbau", 10), ("buffalo tungsten", 10), ("cronimet", 9),
    ("tungsten parts wyoming", 9), ("global advanced metals", 8),
    # 일본
    ("mitsubishi materials", 11), ("sumitomo electric hardmetal", 11),
    ("nippon tungsten", 11), ("jx advanced metals", 9), ("a.l.m.t", 9),
    ("fujilloy", 9), ("allied material", 8),
    # 중국
    ("xiamen tungsten", 12), ("厦门钨业", 12),
    ("chongyi zhangyuan", 11), ("章源钨业", 11),
    ("xiamen golden egret", 10), ("china molybdenum", 9), ("cmoc", 8),
    ("china minmetals", 8), ("ganzhou", 8),
    # 광산·원료
    ("almonty", 13), ("sangdong", 13), ("상동광산", 13), ("알몬티", 13),
    ("masan high-tech", 11), ("nui phao", 11),
    ("eq resources", 9), ("tungsten west", 9), ("wolf minerals", 8),
    # 국내
    ("대구텍", 11), ("taegutec", 11), ("한국야금", 11), ("korloy", 11),
    ("와이지원", 8), ("yg-1", 8), ("베스트알", 10),
]

_SCORE_CORE = [
    ("텅스텐 재활용", 13), ("tungsten recycl", 13),
    ("초경 재활용", 13), ("carbide recycl", 13), ("hard metal recycl", 12),
    ("폐초경", 12), ("초경 스크랩", 12), ("carbide scrap", 12),
    ("tungsten scrap", 12), ("스크랩", 6), ("scrap", 5),
    ("아연 재생", 12), ("zinc reclaim", 12),
    ("습식제련", 10), ("hydrometallurg", 10), ("leaching", 7), ("침출", 7),
    ("산화환원", 9), ("oxidation reduction", 9),
    ("재생 분말", 11), ("regenerated", 9), ("recycled tungsten", 12),
    ("회수율", 7), ("recovery rate", 7), ("지불률", 10), ("payable", 8),
    ("재활용", 6), ("recycl", 5), ("순환이용", 6), ("circular economy", 5),
]

_SCORE_METAL = [
    ("apt", 7), ("ammonium paratungstate", 10), ("파라텅스텐산암모늄", 10),
    ("仲钨酸铵", 10), ("tungsten carbide", 8), ("초경합금", 8), ("硬质合金", 8),
    ("ferrotungsten", 8), ("페로텅스텐", 8),
    ("tungsten oxide", 10), ("산화텅스텐", 10), ("wo3", 10), ("tungsten trioxide", 10),
    ("blue oxide", 8), ("tungstate", 6), ("amt", 5),
    ("tungsten powder", 8), ("텅스텐 분말", 8), ("wc 분말", 9),
    ("scheelite", 8), ("wolframite", 8), ("회중석", 8), ("흑중석", 8),
    ("정광", 6), ("concentrate", 4),
    ("텅스텐", 5), ("tungsten", 4), ("钨", 5),
    ("코발트", 4), ("cobalt", 4),   # 초경 바인더 — 동반금속
]

_SCORE_POLICY = [
    ("수출통제", 12), ("export control", 12), ("수출 규제", 10), ("export ban", 10),
    ("수출 허가", 9), ("export licen", 9), ("수출 쿼터", 9), ("export quota", 9),
    ("핵심광물", 9), ("critical mineral", 9), ("critical raw material", 9),
    ("crma", 9), ("전략비축", 11), ("stockpile", 10), ("비축", 8),
    ("section 232", 9), ("반덤핑", 8), ("anti-dumping", 8),
    ("관세", 6), ("tariff", 6), ("바젤", 9), ("basel convention", 9),
    ("폐기물관리법", 9), ("환경부", 5), ("산업부", 5), ("조달청", 7),
    ("공급망", 6), ("supply chain", 6), ("de-risking", 8), ("탈중국", 9),
]

_SCORE_MARKET = [
    ("증설", 7), ("착공", 6), ("신설", 6), ("공장 신설", 8),
    ("합작", 7), ("joint venture", 7), ("mou", 4),
    ("인수", 6), ("acquisition", 6), ("지분 인수", 7),
    ("offtake", 9), ("장기 공급", 8), ("long-term supply", 8), ("장기계약", 8),
    ("가동 중단", 9), ("가동중단", 9), ("감산", 8), ("증산", 6),
    ("생산 차질", 9), ("halted", 7), ("shutdown", 8), ("suspend", 6),
    ("가동률", 7), ("재고", 6), ("inventory", 5),
    ("원료 확보", 9), ("원재료 확보", 9), ("내재화", 8), ("수직계열화", 8),
    ("사상 최고", 8), ("record high", 8), ("급등", 5), ("가격 인상", 7),
]

_SCORE_PENALTY = [
    # 배터리 — 대량 유입되므로 감점 (단 코발트는 동반금속이라 제외)
    ("리튬", -10), ("lithium", -10), ("니켈", -8), ("nickel", -8),
    ("양극재", -10), ("cathode", -9), ("전구체", -9), ("precursor", -8),
    ("블랙매스", -12), ("black mass", -12), ("폐배터리", -10),
    ("이차전지", -9), ("전기차 배터리", -9), ("ess", -8),
    # 소비재
    ("반지", -15), ("ring", -10), ("rings", -10), ("jewel", -15), ("다트", -15), ("darts", -15),
    ("낚시", -15), ("fishing", -12), ("golf", -12), ("watch", -8),
    ("전구", -12), ("filament", -10),
    # 주식·완성차
    ("주가", -15), ("특징주", -15), ("목표주가", -15), ("etf", -12),
    ("신차", -10), ("시승", -12), ("판매량", -6),
    # 무관 산업
    ("수소", -10), ("hydrogen", -10), ("태양광", -10), ("solar", -9),
    ("희토류", -6), ("rare earth", -6),   # 정책 기사엔 같이 나와 약하게만
    ("발전소", -9), ("epc", -8), ("충전", -8),
]

_ALL_SCORES = (_SCORE_CORE + _SCORE_METAL + _SCORE_POLICY +
               _SCORE_MARKET + _SCORE_COMPANY + _SCORE_PENALTY)

# 게이트 통로로 쓸 기업명 — 배점 9점 이상(=텅스텐 전업에 가까운 곳)만.
# catl 처럼 배점 낮은 주변 기업까지 열어주면 게이트가 헐거워진다.
_GATE_COMPANIES = tuple(sorted(
    {kw for kw, pt in _SCORE_COMPANY
     if pt >= 9 and (len(kw) >= 4 or re.search(r"[가-힣一-鿿]", kw))}))

MIN_SCORE    = 5      # 텅스텐 게이트를 통과한 기사만 오므로 문턱은 낮게 (10/24 실행: 8점 이상 2건뿐)
TARGET_TOTAL = 60


# 2026-12-07: 짧은 영문 키워드를 부분 문자열로 세던 버그 수정.
#   'ess'(-8)가 process·business·press에, 'ring'(-10)이 manufacturing·during에,
#   'apt'·'amt'가 adapt·capture 등에 걸려 정상 텅스텐 기사가 감점돼 대부분 탈락했다.
#   5글자 이하 영문 키워드는 단어 단위로만 센다.
def _kw_matcher(kw: str):
    k = kw.strip()
    if re.fullmatch(r"[a-z0-9.\- ]+", k) and len(k) <= 5:
        rx = re.compile(r"(?<![a-z0-9])" + re.escape(k) + r"(?![a-z0-9])")
        return lambda text: bool(rx.search(text))
    return lambda text: kw in text


_ALL_SCORE_MATCHERS = [(_kw_matcher(kw), pt) for kw, pt in _ALL_SCORES]


def relevance_score(article: dict) -> int:
    text  = (article.get("title", "") + " " + article.get("snippet", "")).lower()
    score = sum(pt for m, pt in _ALL_SCORE_MATCHERS if m(text))

    src = (article.get("source") or "").lower()
    if "smm" in src:
        score += 6
    elif article.get("priority"):
        score += 3

    title = article.get("title", "").lower()
    if any(kw in title for kw, _ in _SCORE_CORE[:10]):
        score += 5
    return score


_STOPWORDS = {
    "the", "a", "an", "to", "in", "of", "on", "for", "and", "or", "as", "at", "by",
    "is", "are", "be", "was", "were", "it", "its", "with", "from", "that", "this",
    "has", "have", "will", "not", "new", "up", "down", "over", "out", "after",
    "안", "및", "등", "것", "수", "위", "더", "이", "그", "저", "중", "해", "때", "약",
}


# ============================================================
# 유틸
# ============================================================
def decode_entities(t):
    return html_lib.unescape(t or "")


def esc(t):
    return (str(t or "").replace("&", "&amp;").replace("<", "&lt;")
            .replace(">", "&gt;").replace('"', "&quot;"))


def _to_naive_utc(dt):
    if dt is None:
        return None
    if dt.tzinfo is not None:
        dt = dt.astimezone(timezone.utc)
    return dt.replace(tzinfo=None)


def parse_date(s):
    if not s:
        return None
    try:
        from email.utils import parsedate_to_datetime
        return _to_naive_utc(parsedate_to_datetime(s))
    except Exception:
        pass
    try:
        return _to_naive_utc(datetime.fromisoformat(s.replace('Z', '+00:00')))
    except Exception:
        return None


def extract_real_url(url):
    if "google.com/url" in url:
        m = re.search(r'[?&]url=([^&]+)', url)
        if m:
            return urllib.parse.unquote(m.group(1))
    return url


def _sig_words(title: str) -> set:
    ws = re.sub(r'[^\w\s]', ' ', title.lower()).split()
    return {w for w in ws if len(w) >= 2 and w not in _STOPWORDS}


WINDOW_DAYS = 3          # §11 선택: 3일 윈도우


def get_cutoff_utc() -> datetime:
    base_kst = (now_kst().replace(hour=0, minute=0, second=0, microsecond=0)
                - timedelta(days=WINDOW_DAYS))
    return base_kst - timedelta(hours=9)


def _usd(v: float) -> str:
    """음수를 $-1.50 이 아니라 -$1.50 으로."""
    return ("-$" if v < 0 else "$") + f"{abs(v):,.2f}"


def _fmt(val, prefix="", nd=0) -> str:
    if val is None:
        return "—"
    return f"{prefix}{val:,.{nd}f}"


def _pct_color(pct: str) -> str:
    if not pct or pct == "N/A":
        return "#888888"
    return "#c0392b" if "+" in pct else "#2471a3"


_MON3 = {"jan": 1, "feb": 2, "mar": 3, "apr": 4, "may": 5, "jun": 6,
         "jul": 7, "aug": 8, "sep": 9, "oct": 10, "nov": 11, "dec": 12}


def parse_quote_date(s: str):
    if not s:
        return None
    m = re.match(r"([A-Za-z]{3,})\s+(\d{1,2}),\s*(\d{4})", s.strip())
    if not m:
        return None
    mi = _MON3.get(m.group(1)[:3].lower())
    if not mi:
        return None
    try:
        return datetime(int(m.group(3)), mi, int(m.group(2)))
    except ValueError:
        return None


def make_basis(date_str: str = None, suffix: str = "고시") -> tuple:
    d = parse_quote_date(date_str)
    if d is None:
        return ("기준일 불명", True)
    lag = (now_kst().date() - d.date()).days
    return (f"{d.month:02d}.{d.day:02d} {suffix}", lag >= 4)


_MSO_SP = "<!--[if mso]>&nbsp;<![endif]-->"      # 아웃룩은 span 여백을 무시해서 공백으로 띄운다


def _basis_badge(text: str, stale: bool = False) -> str:
    if not text:
        return ""
    bg, fg = ("#fef3c7", "#92400e") if stale else ("#e0f2fe", "#075985")
    return (f'{_MSO_SP}<span style="display:inline-block;background:{bg};color:{fg};'
            f'font-size:9px;font-weight:700;padding:1px 5px;border-radius:3px;'
            f'margin-left:4px;vertical-align:middle;white-space:nowrap;">'
            f'{_MSO_SP}{esc(text)}{_MSO_SP}</span>')


def get_usd_cny_rate() -> float:
    try:
        r = requests.get("https://api.frankfurter.app/latest?from=USD&to=CNY", timeout=10)
        rate = r.json()["rates"]["CNY"]
        print(f"  환율: 1 USD = {rate:.4f} CNY")
        return rate
    except Exception as e:
        print(f"  환율 조회 실패({e}) — 기본값 7.15")
        return 7.15


_EUR_USD = None


def get_eur_usd_rate() -> float:
    """유럽 스크랩(EUR/kg) 환산용. 한 번만 조회한다."""
    global _EUR_USD
    if _EUR_USD:
        return _EUR_USD
    try:
        r = requests.get("https://api.frankfurter.app/latest?from=EUR&to=USD", timeout=10)
        _EUR_USD = r.json()["rates"]["USD"]
        print(f"  환율: 1 EUR = {_EUR_USD:.4f} USD", end=" ")
    except Exception as e:
        print(f"  EUR 환율 조회 실패({e}) — 기본값 1.10", end=" ")
        _EUR_USD = 1.10
    return _EUR_USD


# ============================================================
# 시세 — 상세 페이지
# ============================================================
_MON_RE = r"(?:Jan|Feb|Mar|Apr|May|Jun|Jul|Aug|Sep|Oct|Nov|Dec)"

# 값 + 단위 쌍. 텅스텐은 USD/kg · USD/tonne · USD/mtu · USD/standard tonne
# · USD/tonne-degree · USD/kg tungsten 이 섞여 나온다.
_UNIT_ALT = (r"kg\s*tungsten|standard\s*tonne|tonne-degree|tonne|mtu|kg|km|t\b")
_NUM = r"[\d]{1,3}(?:,\d{3})*(?:\.\d+)?"

# SMM 은 품목에 따라 단일값과 '저가~고가 범위'를 섞어 쓴다.
#   단일값 : "112.00 \n USD/kg"          (WC 분말, APT 등)
#   범위   : "80.40-89.33 \n USD/kg"     (스크랩, 해외 CIF)
# 줄바꿈이 없을 수도 있어 \s* 로 둔다. 범위면 중간값을 쓴다.
_USD_PAIR_RE = re.compile(
    rf"({_NUM})(?:\s*[-–~]\s*({_NUM}))?\s*USD\s*/\s*(?:{_UNIT_ALT})", re.IGNORECASE)
_EUR_PAIR_RE = re.compile(
    rf"(?<![\w\-.])({_NUM})(?:\s*[-–~]\s*({_NUM}))?\s*EUR\s*/\s*(?:{_UNIT_ALT})", re.IGNORECASE)
_CNY_PAIR_RE = re.compile(
    rf"({_NUM})(?:\s*[-–~]\s*({_NUM}))?\s*yuan\s*/\s*(?:{_UNIT_ALT})", re.IGNORECASE)


def _mid(m) -> float:
    """정규식 매치 → 단일값이면 그대로, 범위면 중간값."""
    lo = float(m.group(1).replace(",", ""))
    if m.group(2):
        return (lo + float(m.group(2).replace(",", ""))) / 2
    return lo


def _peek(text: str, n: int = 900) -> str:
    """파싱 실패 시 페이지가 실제로 어떻게 생겼는지 로그에 남긴다."""
    t = re.sub(r"[ \t]+", " ", (text or "")[:n])
    return t.replace("\n", " ⏎ ")


async def _scrape_detail(page, t: dict) -> dict:
    """SMM 상세 페이지 1건. 증치세 포함/제외를 둘 다 확보한다.

    포함/제외 표기 순서가 품목마다 다를 수 있어 라벨에 의존하지 않고
    두 값 중 작은 쪽을 제외가로 본다 (증치세 포함 > 제외는 항상 성립)."""
    base = {"key": t["key"], "name": t["name"], "name_en": t["name_en"],
            "unit": t["unit"], "grp": t["grp"], "wo3": t.get("wo3"), "wo3_note": t.get("wo3_note")}
    url = t.get("url") or SPOT_URL.format(pid=t["pid"])
    try:
        await page.goto(url, wait_until="domcontentloaded", timeout=30000)
        await page.wait_for_timeout(3000)
        text = await page.inner_text("body")

        usd_vals = [_mid(m) for m in _USD_PAIR_RE.finditer(text)]
        cny_vals = [_mid(m) for m in _CNY_PAIR_RE.finditer(text)]
        per_wo3 = False
        eur_orig = None

        # 유럽 스크랩 — EUR/kg 고시. 페이지 다른 곳의 USD 값을 잡지 않도록
        # EUR 값을 먼저 찾는다.
        eur_vals = [_mid(m) for m in _EUR_PAIR_RE.finditer(text)] if t.get("eur") else []
        if t.get("eur") and not eur_vals:
            mu = re.search(r"Price,\s*EUR\s*/[^\n]+", text)
            ma = re.search(r"Avg\.?\s*:\s*([\d,]+(?:\.\d+)?)", text)
            if mu and ma:
                eur_vals = [float(ma.group(1).replace(",", ""))]
        if t.get("eur"):
            if not eur_vals:
                print(f"\n      [진단] {t['key']} 페이지 앞부분: {_peek(text)}")
                return {**base, "status": "ERROR: EUR 파싱 실패"}
            eur_orig = eur_vals[0]
            usd_vals = [eur_orig * get_eur_usd_rate()]
            cny_vals = []

        if usd_vals:
            # 형식 A — "112.00 ⏎ USD/kg" 처럼 값+단위, 증치세 포함/제외 2개 병기
            if t.get("novat") or len(usd_vals) < 2:
                usd_excl = usd_vals[0]
            else:
                usd_excl = min(usd_vals[0], usd_vals[1])
            cny_incl = cny_vals[0] if cny_vals else None
            cny_excl = round(cny_incl / VAT_RATE) if cny_incl else None
            if t.get("novat"):
                cny_excl = cny_incl
        else:
            # 형식 B — 스크랩·해외가 페이지.
            #   "Waste CNC Blades Price, USD/kg ⏎ … Exclusive of VAT ⏎ … Avg.:65.75"
            #   단위는 제목에, 값은 'Avg.:' 뒤에 있다. 증치세는 한 값만 고시.
            mu = re.search(r"Price,\s*(USD\s*/\s*[^\n]+)", text)
            ma = re.search(r"Avg\.?\s*:\s*([\d,]+(?:\.\d+)?)", text)
            if not (mu and ma):
                print(f"\n      [진단] {t['key']} 페이지 앞부분: {_peek(text)}")
                return {**base, "status": "ERROR: USD 파싱 실패"}
            unit_txt = mu.group(1).strip()
            usd_excl = float(ma.group(1).replace(",", ""))
            if re.search(r"Inclusive of VAT", text, re.I):
                usd_excl /= VAT_RATE
            # 연삭 슬러지는 'USD/kg·%wo₃' — WO3 1%당 kg 단가다 (함량 비례 가격)
            per_wo3 = bool(re.search(r"%\s*wo", unit_txt, re.I))
            if per_wo3:
                base["unit"] = "USD/kg·%WO3"
            cny_incl = cny_excl = None

        if not (t["lo"] < usd_excl < t["hi"]):
            return {**base, "status": f"ERROR: 범위 이탈 ({usd_excl})"}

        # 첫 표기가 해당 품목 (예전엔 첫 '0%가 아닌' 값을 골라 다른 품목 등락을 가져올 수 있었음).
        # 최종 등락은 recalc_spot_change()가 전일 TRDB 기록 대비로 다시 계산한다.
        pcts = re.findall(r"[+\-\u2212]?[\d,]+\.?\d*\s*\(([+\-\u2212]?\d+\.?\d*%)\)", text)
        change = pcts[0].replace("\u2212", "-") if pcts else "N/A"
        if re.fullmatch(r"[+\-]?0(\.0+)?%", change):
            change = "0.00%"

        today  = now_kst().date()
        cands  = [d for d in (parse_quote_date(s)
                              for s in re.findall(rf"({_MON_RE}\s+\d{{1,2}},\s+\d{{4}})", text))
                  if d and d.date() <= today]
        picked = max(cands) if cands else None
        date_txt = picked.strftime("%b %d, %Y") if picked else "N/A"
        basis, stale = make_basis(date_txt)

        # WO3 환산 (USD/kg-WO3). 함유 WO3 1kg 가격, 회수율 미반영.
        usd_kg_wo3 = None
        g = t.get("wo3")
        if per_wo3:
            usd_kg_wo3 = usd_excl * 100                 # WO3 1%당 단가 × 100
        elif g:
            u = t["unit"]
            if u == "USD/kg":
                usd_kg_wo3 = usd_excl / g
            elif u in ("USD/t", "USD/std t"):
                usd_kg_wo3 = usd_excl / 1000.0 / g
            elif u == "USD/mtu":
                usd_kg_wo3 = usd_excl / 10.0            # 1 mtu = WO3 10kg

        out = {
            **base, "url": url,
            "date": date_txt, "usd_excl": usd_excl,
            "cny_incl": cny_incl, "cny_excl": cny_excl,
            "usd_kg_wo3": usd_kg_wo3, "change_pct": change, "per_wo3": per_wo3,
            "eur_orig": eur_orig,
            "basis": basis, "delayed": stale, "status": "OK",
        }
        # 코발트는 금속 환산 라벨이 별도
        if t.get("metal_content"):
            out["usd_metal"]     = round(usd_excl / t["metal_content"])
            out["metal_label"]   = t.get("metal_label")
            out["metal_content"] = t["metal_content"]
        return out

    except Exception as e:
        return {**base, "status": f"ERROR: {e}"}


# ============================================================
# 시세 — 목록 페이지(롱테일)
# ============================================================
_RANGE_RE = re.compile(r"([\d]{1,3}(?:,\d{3})*(?:\.\d+)?)\s*[-–~]\s*"
                       r"([\d]{1,3}(?:,\d{3})*(?:\.\d+)?)")
_LIST_UNIT_RE = re.compile(rf"USD\s*/\s*({_UNIT_ALT})", re.IGNORECASE)


def _norm_line(s: str) -> str:
    """품목명 비교용 정규화. 아래첨자·부등호·공백 표기 흔들림을 흡수한다."""
    s = (s.replace("₃", "3").replace("₂", "2").replace("≥", ">=")
          .replace("–", "-").replace("—", "-").replace(" ", " "))
    return re.sub(r"\s+", " ", s).strip().lower()


def _parse_list_page(text: str) -> dict:
    """목록 페이지 inner_text → {영문품목명: {low, high, unit, date}}

    주의 — 같은 문자열이 섹션 헤더와 품목명으로 두 번 나온다.
    실제 페이지에 'Tungsten Powder' 섹션 헤더와 'Tungsten Powder' 품목이
    모두 있어서, 첫 줄만 잡으면 바로 아래 'Tungsten Carbide Powder' 의
    가격을 가져가 버린다. 그래서 같은 이름의 모든 줄을 후보로 두고,
    '가격범위가 바로 뒤(3줄 이내)에 오는' 줄만 진짜 데이터 행으로 본다.
    """
    lines = [l.strip() for l in text.split("\n")]
    # 실제 페이지: "1# Tungsten bar (USD/kg)" — 품목명 끝의 (단위)를 떼고 비교한다
    unit_of = {}
    stripped = []
    for i, l in enumerate(lines):
        m = re.match(r"^(.*?)\s*\((USD\s*/\s*[^()]+)\)\s*$", l)
        if m:
            unit_of[i] = m.group(2).strip()
            stripped.append(m.group(1))
        else:
            stripped.append(l)
    norm  = [_norm_line(l) for l in stripped]

    cand = {}
    for i, nl in enumerate(norm):
        if nl:
            cand.setdefault(nl, []).append(i)

    out = {}
    for _, en, _ in LIST_EXTRAS:
        key = _norm_line(en)
        best = None
        for i in cand.get(key, []):
            # 바로 뒤의 비어있지 않은 줄들만 본다
            nxt = [(j, lines[j]) for j in range(i + 1, min(i + 9, len(lines)))
                   if lines[j]]
            if not nxt:
                continue
            dist = None
            mr = None
            for rank, (j, ln) in enumerate(nxt[:3]):      # 범위는 3줄 이내
                m = _RANGE_RE.fullmatch(ln) or _RANGE_RE.match(ln)
                if m:
                    mr, dist = m, rank
                    break
            if mr is None:
                continue                                   # 섹션 헤더 → 탈락
            win = "\n".join(ln for _, ln in nxt[:6])
            mu  = _LIST_UNIT_RE.search(win)
            unit = unit_of.get(i) or (f"USD/{mu.group(1)}" if mu else None)
            if unit is None:
                continue                                   # 단위 없으면 데이터 행 아님
            md = re.search(rf"({_MON_RE}\s+\d{{1,2}},\s*\d{{4}})", win)
            try:
                low  = float(mr.group(1).replace(",", ""))
                high = float(mr.group(2).replace(",", ""))
            except ValueError:
                continue
            row = {"low": low, "high": high,
                   "unit": unit, "date": md.group(1) if md else ""}
            if best is None or dist < best[0]:
                best = (dist, row)
        if best:
            out[en] = best[1]
    return out


async def _scrape_list(page) -> dict:
    try:
        await page.goto(LIST_URL, wait_until="domcontentloaded", timeout=40000)
        await page.wait_for_timeout(5000)
        text = await page.inner_text("body")
        got = _parse_list_page(text)
        print(f"  목록페이지: 롱테일 {len(got)}/{len(LIST_EXTRAS)}건")
        if not got:
            print(f"      [진단] 목록페이지 앞부분: {_peek(text, 1200)}")
        return got
    except Exception as e:
        print(f"  목록페이지 오류: {e}")
        return {}


CHROMIUM_ARGS = ["--no-sandbox", "--disable-dev-shm-usage", "--disable-gpu"]
BROWSER_UA    = ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
                 "(KHTML, like Gecko) Chrome/124.0.0.0 Safari/537.36")


def _eur_row(t: dict, eur: float, date_str: str, how: str, src: str) -> dict:
    """EUR/kg 값 하나로 시세 행을 만든다 (뉴스·캐시·수동 공용)."""
    dt = datetime.strptime(date_str, "%Y-%m-%d")
    lag = (now_kst().date() - dt.date()).days
    usd = eur * get_eur_usd_rate()
    return {"key": t["key"], "name": t["name"], "name_en": t["name_en"],
            "unit": t["unit"], "grp": t["grp"], "wo3": t.get("wo3"), "wo3_note": t.get("wo3_note"),
            "url": t.get("url"), "date": dt.strftime("%b %d, %Y"),
            "usd_excl": usd, "cny_incl": None, "cny_excl": None,
            "usd_kg_wo3": usd / t["wo3"] if t.get("wo3") else None,
            "change_pct": "N/A", "per_wo3": False, "eur_orig": eur,
            "basis": f"{dt.month:02d}.{dt.day:02d} {how}", "delayed": lag >= MANUAL_STALE_DAYS,
            "manual": how != "고시", "manual_src": src, "status": "OK",
            "ref": t.get("ref"), "src_name": t.get("src_name")}


def _load_json(path: str) -> dict:
    try:
        with open(path, encoding="utf-8") as f:
            return json.load(f)
    except Exception:
        return {}


def _manual_price(t: dict) -> dict | None:
    """캐시(뉴스 자동)와 수동값 중 날짜가 최신인 쪽."""
    cands = []
    c = _load_json(EU_CACHE).get(t["key"])
    if c and c.get("eur"):
        cands.append((c["date"], c["eur"], c.get("how", "뉴스"), c.get("source", "")))
    mn = _load_json(MANUAL_JSON).get(t["key"])
    if mn and mn.get("eur"):
        cands.append((mn["date"], mn["eur"], "수동", mn.get("source", "")))
    if not cands:
        return None
    d, eur, how, src = max(cands)
    return _eur_row(t, eur, d, how, src)


def _save_eu_cache(key: str, eur: float, d: str, how: str, src: str, url: str) -> bool:
    """더 최신 값이 이미 있으면 덮어쓰지 않는다 (검색이 옛 기사만 줄 때 역행 방지)."""
    cache = _load_json(EU_CACHE)
    if (cache.get(key) or {}).get("date", "") > d:
        return False
    cache[key] = {"eur": eur, "date": d, "how": how, "source": src, "url": url}
    os.makedirs(os.path.dirname(EU_CACHE), exist_ok=True)
    with open(EU_CACHE, "w", encoding="utf-8") as f:
        json.dump(cache, f, ensure_ascii=False, indent=1)
    return True


# 'European scrap carbide blades at €97.5/kg', 'inserts in Europe … €65-85/kg',
# 'scrap tungsten alloy inserts were quoted lower at €50-80/kg, averaging €65/kg' 등.
# 인도는 $, 중국은 위안으로 고시해서 인서트·블레이드 뒤의 €/kg 는 유럽 가격이다.
_EU_PRICE = r"€\s*(\d+(?:\.\d+)?)(?:\s*[-–~]\s*€?\s*(\d+(?:\.\d+)?))?\s*/\s*kg"
_EU_NEWS_RE = [
    re.compile(r"(?:insert|blade)s?\b[^.€$;]{0,90}?" + _EU_PRICE, re.I),
    re.compile(r"Europe\w*[^.€$;]{0,120}?(?:insert|blade)s?\b[^.€$;]{0,80}?" + _EU_PRICE, re.I),
]
_EU_AVG_RE = re.compile(r"[^€$;.]{0,40}?averag\w*[^€$;.]{0,30}?€\s*(\d+(?:\.\d+)?)", re.I)
_EU_WEEKLY = ("european tungsten market weekly", "tungsten express")
_EU_SEARCH = ("https://www.metal.com/search?keyword=European%20Tungsten%20Market%20Weekly%20Review"
              "&type=news")


def _parse_eu_insert(text: str) -> float | None:
    """기사 본문 → 유럽 폐 인서트 €/kg. 평균을 밝혔으면 평균, 아니면 범위 중간값."""
    for rx in _EU_NEWS_RE:
        for m in rx.finditer(text):
            lo = float(m.group(1)); hi = float(m.group(2)) if m.group(2) else lo
            eur = (lo + hi) / 2
            av = _EU_AVG_RE.match(text, m.end())
            if av and lo <= float(av.group(1)) <= hi:
                eur = float(av.group(1))
            if 20 < eur < 500:
                return eur
    return None


def _article_only(text: str, title: str) -> str:
    """관련 기사 목록에 다른 주 가격이 섞여 있어 본문만 남긴다."""
    i = max(text.find(title[:40]), 0) if title else 0
    body = text[i:]
    ends = [k for k in (body.find(x, 300) for x in ("Related News", "Read More", "You may be interested")) if k > 0]
    return body[:min(ends)] if ends else body


_EU_TEXTS: list = []      # 이번 실행에서 읽은 SMM 유럽 기사 (pub, link, title, 본문, 주간기사 여부)

# 'APT CIF Rotterdam offers held steady at $2,800-3,000/mtu', 'APT CIF Rotterdam offer range moved up to $2,600-3,000/mtu'
_EU_APT_RE = re.compile(r"APT\s+CIF\s*\(?\s*Rotterdam[^$€\n]{0,80}?(?:US\$|USD\s?|\$)\s?(\d{1,2},?\d{3})"
                        r"(?:\s*[-–~]\s*(?:US\$|USD\s?|\$)?\s?(\d{1,2},?\d{3}))?\s*(?:/|per\s+)(?:mtu|metric ton unit)", re.I)


def _parse_eu_apt(text: str) -> tuple | None:
    """기사 본문 → (중간값, 하한, 상한) $/mtu. 첫 번째 'APT CIF Rotterdam … $/mtu' 문장."""
    m = _EU_APT_RE.search(text)
    if not m:
        return None
    lo = float(m.group(1).replace(",", ""))
    hi = float(m.group(2).replace(",", "")) if m.group(2) else lo
    if not (300 < lo <= hi < 10_000):
        return None
    return ((lo + hi) / 2, lo, hi)


def _apt_rott_from_news(t: dict) -> dict:
    """이번 실행에서 읽은 유럽 주간 기사 → 로테르담 APT. 없으면 마지막 저장값."""
    for pub, link, title, text, weekly in sorted(_EU_TEXTS, key=lambda x: x[0], reverse=True):
        if not weekly:                       # 연간 리뷰 등은 과거 가격이 섞여 있어 쓰지 않는다
            continue
        got = _parse_eu_apt(text)
        print(f"\n      [{pub:%m.%d}] {title[:60]} → {f'${got[1]:,.0f}-{got[2]:,.0f}/mtu' if got else '가격 없음'}", end=" ")
        if got:
            d = pub.strftime("%Y-%m-%d")
            src = f"SMM 뉴스: {title[:80]} (${got[1]:,.0f}-{got[2]:,.0f}/mtu)"
            cache = _load_json(EU_CACHE)
            if (cache.get(t["key"]) or {}).get("date", "") <= d:
                cache[t["key"]] = {"usd": got[0], "lo": got[1], "hi": got[2], "date": d,
                                   "how": "뉴스", "source": src, "url": link}
                with open(EU_CACHE, "w", encoding="utf-8") as f:
                    json.dump(cache, f, ensure_ascii=False, indent=1)
            break
    c = _load_json(EU_CACHE).get(t["key"])
    if not c or not c.get("usd"):
        return {**_base_row(t), "status": "ERROR: 유럽 주간 기사에서 APT 가격 못 찾음"}
    dt = datetime.strptime(c["date"], "%Y-%m-%d")
    lag = (now_kst().date() - dt.date()).days
    return {**_base_row(t), "url": c.get("url"), "date": dt.strftime("%b %d, %Y"),
            "usd_excl": c["usd"], "cny_incl": None, "cny_excl": None,
            "usd_kg_wo3": _wo3_conv(c["usd"], t["unit"], t.get("wo3")),
            "change_pct": "N/A", "per_wo3": False, "eur_orig": None,
            "basis": f"{dt.month:02d}.{dt.day:02d} 뉴스", "delayed": lag >= MANUAL_STALE_DAYS,
            "manual": True, "manual_src": c.get("source"),
            "src_name": f"SMM 유럽 주간 기사 ${c.get('lo', c['usd']):,.0f}-{c.get('hi', c['usd']):,.0f}/mtu 중간값",
            "status": "OK"}


async def _scrape_eu_news(page, t: dict) -> dict | None:
    """SMM 유럽 주간 기사 본문에서 유럽 인서트 가격을 찾는다.
    기사 찾기: SMM 검색·목록 페이지 + RSS(2026-12-03부터 빈 목록) + 구글뉴스.
    찾으면 EU_CACHE 에 저장해 다음 실행에도 쓴다."""
    cands = {}                                   # 제목 앞부분 → (주간기사 여부, 날짜, 링크, 제목)

    def add(pub, link, title, blob=""):
        low = (title + " " + blob).lower()
        if "tungsten" not in low or not ("europe" in low or "scrap" in low):
            return
        if not link or (now_kst().replace(tzinfo=None) - pub).days > 21:
            return
        k = re.sub(r"\W+", "", title.lower())[:50]
        if k not in cands or "news.google.com" in cands[k][2]:
            cands[k] = (any(w in low for w in _EU_WEEKLY), pub, link, title)

    n0 = []
    for url in (_EU_SEARCH, SMM_WEB_PAGES[0]):
        try:
            await page.goto(url, wait_until="domcontentloaded", timeout=30000)
            await page.wait_for_selector('a[href*="/newscontent/"]', timeout=12000)
            await page.wait_for_timeout(1500)
            for it in await page.evaluate(_SMM_WEB_JS):
                pub = _parse_smm_web_date(it["date"], datetime.utcnow())
                if pub:
                    add(pub, it["href"], it["title"], it["text"])
        except Exception as e:
            print(f"(목록 실패 {type(e).__name__})", end=" ")
        n0.append(len(cands))

    try:
        r = requests.get(SMM_RSS_URL, timeout=15, headers={"User-Agent": BROWSER_UA})
        for item in ET.fromstring(r.content).findall(".//item"):
            try:
                pub = datetime.strptime((item.findtext("pubDate") or "").strip(),
                                        "%H:%M:%S %b %d, %Y")
            except Exception:
                continue
            add(pub, (item.findtext("link") or "").strip(), item.findtext("title") or "",
                (item.findtext("description") or "")[:600])
    except Exception as e:
        print(f"(RSS 실패 {type(e).__name__})", end=" ")
    n0.append(len(cands))

    try:
        gq = urllib.parse.quote('("European Tungsten Market Weekly Review" OR "Tungsten Express") '
                                'site:news.metal.com when:21d')
        g = requests.get(f"https://news.google.com/rss/search?q={gq}&hl=en-US&gl=US&ceid=US:en",
                         timeout=15, headers={"User-Agent": BROWSER_UA})
        for item in ET.fromstring(g.content).findall(".//item")[:15]:
            try:
                pub = datetime.strptime((item.findtext("pubDate") or "")[:25].strip(),
                                        "%a, %d %b %Y %H:%M:%S")
            except Exception:
                continue
            add(pub, (item.findtext("link") or "").strip(), item.findtext("title") or "", "scrap")
    except Exception as e:
        print(f"(구글뉴스 실패 {type(e).__name__})", end=" ")
    n0.append(len(cands))

    print(f"후보 누적(검색/목록/RSS/구글) {'/'.join(map(str, n0))}건", end=" ", flush=True)
    for _, pub, link, title in sorted(cands.values(), key=lambda x: x[:2], reverse=True)[:6]:
        try:
            if "news.google.com" in link:
                link = await get_real_url(page, link)
                if not link or "metal.com" not in link:
                    continue
            await page.goto(link, wait_until="domcontentloaded", timeout=30000)
            await page.wait_for_timeout(2000)
            text = _article_only(await page.inner_text("body"), title)
        except Exception:
            continue
        _EU_TEXTS.append((pub, link, title, text, any(w in title.lower() for w in _EU_WEEKLY + ("european tungsten",))))
        eur = _parse_eu_insert(text)
        print(f"\n      [{pub:%m.%d}] {title[:60]} → {f'€{eur:g}' if eur else '가격 없음'}", end=" ")
        if eur:
            d, src = pub.strftime("%Y-%m-%d"), f"SMM 뉴스: {title[:80]}"
            return _eur_row(t, eur, d, "뉴스", src) if _save_eu_cache(
                t["key"], eur, d, "뉴스", src, link) else None
    return None


_SLG_RE = re.compile(r"(\d{1,3},\d{2})\s*(?:€\s*)?[-–—]\s*(\d{1,3},\d{2})\s*€\s*/\s*kg", re.I)


_SLG_OTHER = re.compile(r"fräser|bohrer|wendeschneid|widia|gemischt|hartmetallstück|analyse", re.I)


def _parse_dealer_sludge(text: str) -> tuple | None:
    """vhm-hartmetall 가격 페이지 → (하한, 상한, 기준일).
    'schlamm' 바로 뒤의 범위만 인정한다. 사이에 다른 품목명이나 'Nach Analyse'(가격 비공개)가
    끼면 버린다 (2026-12-09 슬러지 가격이 내려가자 옆 품목 가격을 읽은 적이 있음)."""
    ds = re.search(r"Stand:\s*(\d{2})\.(\d{2})\.(\d{4})", text)
    if not ds:
        return None
    for m in _SLG_RE.finditer(text):
        k = text.lower().rfind("schlamm", max(0, m.start() - 160), m.start())
        if k < 0 or _SLG_OTHER.search(text[k:m.start()]):
            continue
        lo, hi = (float(x.replace(",", ".")) for x in m.groups())
        if 2 < lo <= hi < 500:
            return lo, hi, f"{ds.group(3)}-{ds.group(2)}-{ds.group(1)}"
    return None


async def _scrape_dealer(page, t: dict) -> dict | None:
    """독일 매입상 공개 매입가 (슬러지)."""
    try:
        await page.goto(t["url"], wait_until="domcontentloaded", timeout=30000)
        await page.wait_for_timeout(2000)
        text = await page.evaluate("document.body.textContent")      # 접힌 영역 포함
    except Exception as e:
        print(f"(접속 실패 {type(e).__name__})", end=" ")
        return None
    got = _parse_dealer_sludge(re.sub(r"\s+", " ", text))
    if not got:
        print("(슬러지 가격 비공개 또는 파싱 실패)", end=" ")
        return None
    lo, hi, d = got
    src = f"vhm-hartmetall.de €{lo:g}~{hi:g}/kg"
    _save_eu_cache(t["key"], (lo + hi) / 2, d, "매입상", src, t["url"])
    return _eur_row(t, (lo + hi) / 2, d, "매입상", src)


# ============================================================
# 시세 — 2026-12-31 출처 교체 (KOMIS · SMM 공개가·기사)
# ============================================================
_KOMIS_JS = r"""() => {
  const out = {crtr: '', cap: '', row: null};
  const p = [...document.querySelectorAll('p')].find(p => p.innerText.trim().startsWith('가격기준'));
  out.crtr = p ? p.innerText.trim() : '';
  const cap = [...document.querySelectorAll('table caption')].find(c => c.innerText.includes('최신일 기준'));
  if (cap) {
    out.cap = cap.innerText.trim();
    const tr = cap.closest('table').querySelector('tbody tr');
    if (tr) out.row = [...tr.cells].map(c => c.innerText.trim());
  }
  // 일별 이력 (그래프 초기값 채우기용) — '기준가격 및 등락률 현황' 표의 기준일·기준가격
  const cap2 = [...document.querySelectorAll('table caption')].find(c => c.innerText.includes('기준가격 및 등락률'));
  out.hist = cap2 ? [...cap2.closest('table').querySelectorAll('tbody tr')].slice(0, 130)
                      .map(r => [r.cells[0] && r.cells[0].innerText.trim(), r.cells[1] && r.cells[1].innerText.trim()]) : [];
  return out;
}"""

_KOMIS_WAIT_JS = r"""(a) => {
  const p = [...document.querySelectorAll('p')].find(p => p.innerText.trim().startsWith('가격기준'));
  const cap = [...document.querySelectorAll('table caption')].find(c => c.innerText.includes('최신일 기준'));
  if (!p || !cap || !cap.innerText.includes('텅스텐')) return false;
  const tr = cap.closest('table').querySelector('tbody tr');
  if (!tr || tr.cells.length < 4) return false;
  return p.innerText.trim() !== a.prev && tr.cells[1].innerText.trim() !== a.prevPrice;
}"""

_KOMIS_CHG_RE = re.compile(r"(상승|하락|변동없음)\s*:\s*(-?[\d,]+(?:\.\d+)?)")


async def _komis_fetch(page, labels: list) -> dict:
    """KOMIS 희소금속 가격 화면에서 텅스텐 품목별 최신 고시를 읽는다.
    화면 그대로: 광종 '텅스텐' 선택 → 품목 선택 → 검색 → '가격 등락률 현황 (최신일 기준)' 첫 행."""
    out = {}
    await page.goto(KOMIS_URL, wait_until="domcontentloaded", timeout=40000)
    await page.wait_for_selector("#srchPrcCrtr", timeout=20000)
    radio = page.get_by_role("radio", name="텅스텐", exact=True)
    try:
        await radio.locator("xpath=..").click(timeout=8000)
    except Exception:
        await radio.check(force=True)
    await page.wait_for_function(
        "() => [...document.querySelectorAll('#srchPrcCrtr option')]"
        ".some(o => o.textContent.trim() === 'Tungsten APT')", timeout=15000)
    prev, prev_price = "", ""
    for label in labels:
        try:
            await page.select_option("#srchPrcCrtr", label=label)
            await page.wait_for_timeout(1500)
            await page.get_by_role("button", name="검색", exact=True).click()
            await page.wait_for_function(_KOMIS_WAIT_JS, arg={"prev": prev, "prevPrice": prev_price},
                                         timeout=25000)
            await page.wait_for_timeout(800)
            d = await page.evaluate(_KOMIS_JS)
            out[label] = d
            prev, prev_price = d.get("crtr", ""), (d.get("row") or ["", ""])[1]
            print(f"\n      [KOMIS] {label}: {d.get('crtr')} | {(d.get('row') or [])[:4]}", end=" ", flush=True)
        except Exception as e:
            out[label] = {"error": f"{type(e).__name__}: {str(e)[:150]}"}
            print(f"\n      [KOMIS] {label}: 실패 {out[label]['error']}", end=" ", flush=True)
    return out


def _wo3_conv(usd: float, unit: str, g: float | None) -> float | None:
    """함유 WO3 1kg 가격 (회수율 미반영)."""
    if not g:
        return None
    if unit == "USD/kg":
        return usd / g
    if unit in ("USD/t", "USD/std t"):
        return usd / 1000.0 / g
    if unit == "USD/mtu":
        return usd / 10.0                       # 1 mtu = WO3 10kg
    return None


def _base_row(t: dict) -> dict:
    return {"key": t["key"], "name": t["name"], "name_en": t.get("name_en", ""),
            "unit": t["unit"], "grp": t["grp"], "wo3": t.get("wo3"), "wo3_note": t.get("wo3_note")}


def _komis_row(t: dict, d: dict | None) -> dict:
    base = _base_row(t)
    if not d or d.get("error"):
        return {**base, "status": f"ERROR: KOMIS {(d or {}).get('error', '응답 없음')}"}
    row, crtr = d.get("row") or [], (d.get("crtr") or "").replace("가격기준", "").lstrip(" :").strip()
    try:
        if len(row) < 4 or not re.fullmatch(r"\d{4}-\d{2}-\d{2}", row[0]):
            raise ValueError(f"표 형식 다름 {row[:4]}")
        price = float(row[1].replace(",", ""))
        mu = re.search(r"\|\s*([A-Z]{3})\s*/\s*([A-Za-z]+)", crtr)
        if not mu or mu.group(1) != "USD":
            raise ValueError(f"단위 확인 불가 ({crtr})")
        src_u = mu.group(2).lower()
        grade = None
        mb = re.search(r"(\d+(?:\.\d+)?)\s*-?\s*basis", crtr, re.I)   # 'USD/mt 65-basis' = WO3 65% 환산 톤당
        mg = mb or re.search(r"(\d+(?:\.\d+)?)\s*%", crtr)
        if mg:
            grade = float(mg.group(1)) / 100

        unit, g = t["unit"], t.get("wo3")
        if unit == "USD/std t" and grade and 0.3 <= grade <= 0.8:
            g = grade                                   # 정광은 고시 품위를 그대로 쓴다
            base["wo3"], base["wo3_note"] = g, f"WO3 {grade*100:g}%"
            base["name"] = f"텅스텐 정광 {grade*100:g}%"
        if src_u in ("mt", "t", "tonne"):
            usd = price if unit in ("USD/t", "USD/std t") else price / 1000.0
        elif src_u == "kg":
            usd = price if unit == "USD/kg" else price * 1000.0
        elif src_u == "mtu":
            if unit != "USD/std t" or not g:
                raise ValueError(f"mtu 단위 변환 불가 ({crtr})")
            usd = price * g * 100                       # 정광 1t = WO3 (품위×100) mtu
        else:
            raise ValueError(f"모르는 단위 {src_u} ({crtr})")
        if not (t["lo"] < usd < t["hi"]):
            return {**base, "status": f"ERROR: 범위 이탈 ({usd:,.2f}, {crtr})"}

        mc = _KOMIS_CHG_RE.search(row[3])
        if mc:
            v = float(mc.group(2).replace(",", ""))
            v = -abs(v) if mc.group(1) == "하락" else (abs(v) if mc.group(1) == "상승" else 0.0)
            change = "0.00%" if abs(v) < 0.005 else f"{v:+.2f}%"
        else:
            change = "N/A"
        dt = datetime.strptime(row[0], "%Y-%m-%d")
        date_txt = dt.strftime("%b %d, %Y")
        basis, stale = make_basis(date_txt)
        fx = usd / price                                 # 이력도 같은 단위로
        khist = []
        for dd, pp in d.get("hist") or []:
            try:
                if re.fullmatch(r"\d{4}-\d{2}-\d{2}", dd or ""):
                    khist.append((dd, round(float(pp.replace(",", "")) * fx, 2)))
            except Exception:
                pass
        return {**base, "name_en": f"KOMIS · {crtr}", "url": KOMIS_URL, "komis_hist": khist,
                "date": date_txt, "usd_excl": usd, "cny_incl": None, "cny_excl": None,
                "usd_kg_wo3": _wo3_conv(usd, unit, g), "change_pct": change, "change_src": "komis",
                "per_wo3": False, "eur_orig": None, "src_name": f"KOMIS {t['name']}",
                "basis": basis, "delayed": stale, "status": "OK"}
    except Exception as e:
        return {**base, "status": f"ERROR: KOMIS 파싱 실패 ({str(e)[:120]})"}


async def _scrape_smm_public(page, t: dict) -> dict:
    """SMM 새 사이트에서 로그인 없이 보이는 공개 가격(증치세 포함) ÷ 1.13. BRDB와 같은 방식."""
    base = _base_row(t)
    try:
        try:
            await page.goto(t["url"], wait_until="domcontentloaded", timeout=60000)
        except Exception as e:                          # 느린 날이 있다 — 그래도 그려진 만큼 읽어 본다
            print(f"(로딩 지연 {type(e).__name__})", end=" ")
        await page.wait_for_timeout(4000)
        text = await page.inner_text("body")
        m = re.search(re.escape(t["price_label"]) + r"\s+(?:SMM-[\w-]+\s+)?(" + _NUM + r")\s+USD/t", text)
        if not m:
            print(f"\n      [진단] {t['key']} 페이지 앞부분: {_peek(text)}")
            return {**base, "status": "ERROR: 공개 가격 없음 (페이지 구조 변경 의심)"}
        usd_incl = float(m.group(1).replace(",", ""))
        usd = round(usd_incl / VAT_RATE, 2)
        if not (t["lo"] < usd < t["hi"]):
            return {**base, "status": f"ERROR: 범위 이탈 ({usd})"}
        ma = re.search(r"As of ([A-Z][a-z]+ \d{1,2}, \d{4})", text)
        date_txt = "N/A"
        if ma and parse_quote_date(ma.group(1)):
            date_txt = parse_quote_date(ma.group(1)).strftime("%b %d, %Y")
        basis, stale = make_basis(date_txt)
        out = {**base, "url": t["url"], "date": date_txt, "usd_excl": usd,
               "cny_incl": None, "cny_excl": None, "usd_kg_wo3": None,
               "change_pct": "N/A", "per_wo3": False, "eur_orig": None,
               "basis": basis, "delayed": stale, "status": "OK"}
        if t.get("metal_content"):
            out["usd_metal"]     = round(usd / t["metal_content"])
            out["metal_label"]   = t.get("metal_label")
            out["metal_content"] = t["metal_content"]
        print(f"USD {usd_incl:,.2f}(VAT포함) → {usd:,.2f}", end=" ")
        return out
    except Exception as e:
        return {**base, "status": f"ERROR: {type(e).__name__}: {str(e)[:120]}"}


def _load_hist() -> list:
    """시세 이력. 출처를 바꾼 품목은 교체 전 값(SMM 기준)을 '<key>_smm' 으로 옮겨
    그래프·등락 계산이 서로 다른 기준을 잇지 않게 한다 (값은 CSV에 남는다)."""
    try:
        with open(PRICE_JSON, encoding="utf-8") as f:
            hist = json.load(f)
    except Exception:
        return []
    for h in hist:
        if h.get("src") == SRC_TAG or h.get("smm_moved"):
            continue
        h["smm_moved"] = True
        for k in SRC_SWITCHED_KEYS:
            if k in h:
                v = h.pop(k)
                if v is not None:
                    h[f"{k}_smm"] = v
        # 2026-12-31 수집분: SMM 품목코드 끝자리를 가격으로 읽은 잘못된 값
        if h.get("date") == "2026-12-31":
            for k in ("scrap_sludge", "scrap_cnc", "scrap_ball"):
                h.pop(k, None)
    return hist


async def scrape_prices() -> dict:
    print("\n[텅스텐 시세 수집 — KOMIS · SMM 공개가 · 유럽 기사/매입상]")
    spot, extras = [], {}

    async with async_playwright() as p:
        browser = await p.chromium.launch(headless=True, args=CHROMIUM_ARGS)
        ctx     = await browser.new_context(user_agent=BROWSER_UA, locale="ko-KR")
        page    = await ctx.new_page()

        # KOMIS는 한 화면에서 품목만 바꿔 가며 읽는다
        labels = [t["komis"] for t in SPOT_TARGETS if t.get("komis")]
        print(f"  KOMIS {len(labels)}개 품목 ...", end=" ", flush=True)
        try:
            komis = await asyncio.wait_for(_komis_fetch(page, labels), timeout=240)
        except Exception as e:
            print(f"(KOMIS 실패 {type(e).__name__}: {str(e)[:100]})", end=" ")
            komis = {}
        print("", flush=True)

        for t in SPOT_TARGETS + [COBALT_TARGET]:
            print(f"  {t['name']} ...", end=" ", flush=True)
            try:
                if t.get("komis"):
                    r = _komis_row(t, komis.get(t["komis"]))
                elif t.get("eu_apt"):
                    r = {**_base_row(t), "status": "ERROR: 기사 탐색 전"}   # 아래에서 유럽 기사로 채운다
                elif t.get("nosrc"):
                    r = {**_base_row(t), "status": "ERROR: 무료 공개 시세 없음"}
                elif t.get("skip_page"):
                    r = {**_base_row(t), "status": "ERROR: 고시 페이지 없음"}
                elif t.get("price_label"):
                    r = await asyncio.wait_for(_scrape_smm_public(page, t), timeout=100)
                else:
                    r = {**_base_row(t), "status": "ERROR: 수집 방법 없음"}
            except asyncio.TimeoutError:
                r = {**_base_row(t), "status": "ERROR: 타임아웃"}
            if r["status"] != "OK" and t.get("manual"):
                fn = _scrape_dealer if t.get("dealer") else _scrape_eu_news
                print("매입상 페이지" if t.get("dealer") else "뉴스 탐색", end=" ", flush=True)
                try:
                    mr = await asyncio.wait_for(fn(page, t), timeout=180)
                except Exception as e:                  # 실패하면 마지막 저장값으로
                    print(f"(실패 {type(e).__name__})", end=" ")
                    mr = None
                if not mr:
                    mr = _manual_price(t)
                if mr:
                    print(f"→ €{mr['eur_orig']:,.2f} ({mr['basis']})", end=" ", flush=True)
                    r = mr
            spot.append(r)
            print("OK" if r["status"] == "OK" else f"! {r['status']}", flush=True)
            await asyncio.sleep(1)

        # 로테르담 APT — 유럽 인서트 단계에서 읽은 SMM 유럽 주간 기사 본문을 다시 쓴다
        for i, r in enumerate(spot):
            t = next((x for x in SPOT_TARGETS if x["key"] == r["key"]), {})
            if t.get("eu_apt"):
                print(f"  {t['name']} (유럽 주간 기사 {len(_EU_TEXTS)}건 확인) ...", end=" ", flush=True)
                spot[i] = _apt_rott_from_news(t)
                print("OK " + spot[i].get("basis", "") if spot[i]["status"] == "OK"
                      else f"! {spot[i]['status']}", flush=True)

        # 롱테일(목록 페이지)은 SMM 옛 사이트 폐기로 중단 — 무료 공개 대체 출처 없음
        await browser.close()

    ok = sum(1 for r in spot if r["status"] == "OK")
    print(f"  헤드라인 {ok}/{len(spot)}건 수집")
    return {"spot": spot, "extras": extras}


# ============================================================
# 스프레드 · 목표 가공비 — 선물이 없으니 이걸로 대체
# ============================================================
def compute_target_cost(m: dict) -> dict | None:
    """목표 가공비 ($/kg-WO3) = 매출 − 원료 매입가 − 매출×마진
    매출 = WO3 판매가 + 코발트 판매(스크랩만, 황산코발트 시세의 Co 환산가).
    코발트를 넣었으므로 목표 가공비에는 코발트 회수·황산코발트 제조 비용도 들어간다.

    시장별로 따로 계산한다 — 그 시장에서 원료를 사서 그 시장에 판다.
      중국 내수 : 원료 = 중국 시세(KOMIS 등)  / 판매 = KOMIS 중국 WO3
      서방      : 원료 = 유럽 스크랩 시세,
                         정광은 로테르담 APT × 지불률(75~85%, 중간값 80%)
                  판매 = 로테르담 APT를 함유 WO3 기준으로 바꾼 뒤
                         중국 시장의 WO3 − APT 가격 차이($/kg-WO3)를 더한다.
                         (서방 WO3 고시가 없음. 이 차이는 APT→WO3 가공비 성격이라
                          비율로 곱하면 서방 고가에 비례해 부풀려진다)

    원료 매입가 (제품 WO3 1kg당)
      kg 단가 원료   : 단가 ÷ (WO3 환산 함량 × 회수율)
      WO3 함유 기준  : 함유 WO3 1kg 가격 ÷ 회수율
                       (슬러지 = 1%당 단가 × 100, 서방 정광 = APT $/mtu ÷ 10 × 지불률)
    """
    v = lambda k: (m.get(k) or {}).get("usd_excl")
    wo3_t, apt_cn_t, rott_mtu = v("wo3"), v("apt_cn"), v("apt_rott")
    if not wo3_t:
        return None

    rec, mg = TARGET_COST["recovery"], TARGET_COST["margin"]
    payable = TARGET_COST["west_conc_payable"]

    cn_sale = wo3_t / 1000.0
    co_px = v("co_sulph")                               # 황산코발트 $/t → Co $/kg
    co_px = co_px / 1000.0 / COBALT_TARGET["metal_content"] if co_px else None
    # 함유 WO3 1kg 기준: APT 1t = 885kg-WO3, 1 mtu = 10kg-WO3
    west_sale, prem = None, None
    if rott_mtu:
        prem = cn_sale - apt_cn_t / 885.0 if apt_cn_t else 0.0
        west_sale = rott_mtu / 10.0 + prem

    markets = [
        {"id": "cn",   "label": "중국 내수", "sale": cn_sale,
         "sale_note": "KOMIS 중국 WO3"},
        {"id": "west", "label": "서방",      "sale": west_sale,
         "sale_note": "로테르담 APT 환산" + (f" {prem:+.2f}" if prem else "")},
    ]

    def cell(key, sale, co_spec):
        """원료 1종 × 시장 1곳."""
        ref = False                                     # 참고용 원료가 (배지에서 제외)
        if sale is None:
            return {"ok": False, "why": "판매가 없음"}
        if key is None:
            return {"ok": False, "why": "서방 고시 시세 없음"}
        if key == "conc_west":
            if not rott_mtu:
                return {"ok": False, "why": "로테르담 APT 수집실패"}
            px = rott_mtu / 10.0 * payable              # 함유 WO3 1kg 가격
            feed = px / rec
            src = f"로테르담 APT ${rott_mtu:,.0f}/mtu × {payable*100:.0f}%"
            stale = ""                                  # 판매가와 같은 시세라 시점 차이가 없다
            desc = f"WO3 {1/rec:.2f}kg × ${px:,.2f}"
        else:
            r = m.get(key)
            if not r:
                return {"ok": False, "why": "원료 시세 수집실패"}
            if r.get("per_wo3"):
                px = r["usd_excl"] * 100               # 함유 WO3 1kg 가격
                feed = px / rec
                desc = f"WO3 {1/rec:.2f}kg × ${px:,.2f}"
            else:
                px = r["usd_excl"] / 1000.0 if r["unit"] in ("USD/t", "USD/std t") else r["usd_excl"]
                need = 1 / (r["wo3"] * rec)
                feed = need * px
                desc = f"WO3 {r['wo3']*100:.1f}% · {need:.2f}kg × ${px:,.2f}"
            src = r.get("src_name") or r["name"]
            stale = f"원료가 {r.get('basis') or '기준일 불명'}" if r.get("delayed") else ""
            if r.get("ref"):
                ref = True
                stale = " · ".join(x for x in (r["ref"], stale) if x)
            if r.get("eur_orig"):
                src += f" (€{r['eur_orig']:,.2f}/kg"
                src += f", {r['basis']})" if r.get("manual") else ")"
        # 제품 WO3 1kg당 투입 원료(kg) × Co 함량 × Co 회수율
        co, co_kg = 0.0, 0.0
        if co_spec:
            grade, co_rec, g = co_spec
            co_kg = 1 / (g * rec) * grade * co_rec
            if co_px:
                co = co_kg * co_px
            else:
                stale = " · ".join(x for x in ("코발트 미반영", stale) if x)
        rev = sale + co
        cap = rev - feed - rev * mg
        return {"ok": True, "feed_cost": feed, "margin_amt": rev * mg, "rev": rev,
                "co": co, "co_desc": f"Co {co_kg:.3f}kg × ${co_px:,.2f}" if co else "",
                "cap_wo_co": sale - feed - sale * mg,
                "desc": desc, "src": src, "cap": cap, "stale": stale, "ref": ref}

    rows = []
    for label, cn_key, west_key, note in TARGET_COST["feeds"]:
        co_spec = TARGET_COST["cobalt"].get(cn_key)
        rows.append({
            "label": label, "note": note,
            "slug": {"scrap_sludge": "sludge", "scrap_cnc": "insert", "conc65": "conc"}[cn_key],
            "cells": {"cn":   cell(cn_key,   cn_sale,   co_spec),
                      "west": cell(west_key, west_sale, co_spec)},
        })
    return {"markets": markets, "rows": rows, "prem": prem,
            "margin": mg, "recovery": rec, "payable": payable,
            "co_note": "코발트 판매 = 투입 원료 × Co 함량 × Co 회수율 × 황산코발트(SMM 중국) Co 환산가 · " + ", ".join(
                f"{r['label']} Co {x[0]*100:.1f}%·회수 {x[1]*100:.0f}%" for r, x in
                ((r, TARGET_COST["cobalt"].get({"sludge": "scrap_sludge", "insert": "scrap_cnc"}.get(r["slug"])))
                 for r in rows) if x) + " (문헌 평균, 대부분 실험실 값)"}


def compute_spreads(price_data: dict) -> dict:
    m = {r["key"]: r for r in price_data.get("spot", []) if r.get("status") == "OK"}
    out = {}

    def v(k):
        return (m.get(k) or {}).get("usd_excl")

    # ① 중국-서방 배수 — 사업 성립을 가르는 단일 지표 (헤드라인)
    rott, cn = v("apt_rott"), v("apt_cn")
    if rott and cn:
        rott_t = rott * MTU_PER_T
        out["중서괴리"] = {
            "label": "중국-서방", "x": rott_t / cn,
            "desc": "CIF 로테르담 APT ÷ 중국 내수 APT",
            "note": f"로테르담 ${rott:,.0f}/mtu × {MTU_PER_T} = ${rott_t:,.0f}/t",
        }

    # ② 재생품 가격비 — 같은 물질의 재생/신품 비교 (참고용, 지불률 아님)
    regen, wc = v("wc_regen"), v("wc_new")
    if regen and wc:
        out["재생가격비"] = {
            "label": "재생품 가격비", "pct": regen / wc * 100,
            "desc": "재생 WC 분말 ÷ 신품 WC 분말 (참고)",
        }

    # ③ 목표 가공비
    tc = compute_target_cost(m)
    if tc:
        out["목표원가"] = tc
    return out


def format_price_for_prompt(price_data: dict, usd_cny: float, spreads: dict) -> str:
    L = [f"수집 {now_kst():%H:%M} KST | USD/CNY {usd_cny:.2f} | 출처: KOMIS(한국광해광업공단) 중국 수출가 USD, "
         f"로테르담 APT·유럽 인서트는 SMM 무료 주간 기사, 황산코발트는 SMM 공개가, 독일 매입상 (2026-12-31 SMM 고시에서 교체, 이전 값과 기준 다름)"]

    L.append("\n[헤드라인 시세]")
    for r in price_data.get("spot", []):
        if r.get("status") != "OK":
            L.append(f"  {r['name']}: 수집실패")
            continue
        s = f"  {r['name']} ({r.get('name_en', '')}): {r['usd_excl']:,.2f} {r['unit']} | {r['change_pct']}"
        if r.get("usd_kg_wo3"):
            s += f" | WO3환산 ${r['usd_kg_wo3']:,.2f}/kg-WO3"
        if r.get("usd_metal"):
            s += f" | {r['metal_label']}환산 ${r['usd_metal']:,.0f}/t"
        s += f" | 기준 {r.get('basis', 'N/A')}"
        L.append(s)

    L.append("\n[핵심 지표]")
    if "중서괴리" in spreads:
        x = spreads["중서괴리"]
        L.append(f"  중국-서방 배수: {x['x']:.2f}배  ({x['desc']}, {x['note']})")
    if "재생가격비" in spreads:
        x = spreads["재생가격비"]
        L.append(f"  재생품 가격비: {x['pct']:.1f}%  ({x['desc']})")

    tc = spreads.get("목표원가")
    if tc:
        L.append(f"\n[목표 가공비 $/kg-WO3]  시장별(그 시장 원료 → 그 시장 판매) · "
                 f"회수율 {tc['recovery']*100:.0f}% · 마진 {tc['margin']*100:.0f}% (잠정)")
        for mk in tc["markets"]:
            sale = f"${mk['sale']:,.2f}/kg-WO3" if mk["sale"] else "없음"
            L.append(f"  [{mk['label']}] 판매가 {sale} ({mk['sale_note']})")
            for r in tc["rows"]:
                c = r["cells"][mk["id"]]
                if c.get("ref"):                        # 소량 매입가 참고값은 AI 요약에 넘기지 않는다
                    continue
                if not c["ok"]:
                    L.append(f"    {r['label']}: {c['why']}")
                else:
                    L.append(f"    {r['label']}: 목표 가공비 {_usd(c['cap'])}/kg-WO3 "
                             f"(원료비 ${c['feed_cost']:,.2f}, {c['src']})"
                             + (f" · 코발트 판매 ${c['co']:,.2f} 포함, 제외 시 {_usd(c['cap_wo_co'])}" if c["co"] else "")
                             + (f" ※ 참고용({c['stale']})" if c["stale"] else ""))

    ex = price_data.get("extras") or {}
    if ex:
        L.append("\n[참고 — 롱테일]")
        for _, en, ko in LIST_EXTRAS:
            d = ex.get(en)
            if d:
                L.append(f"  {ko}: {d['low']:,.2f}~{d['high']:,.2f} {d['unit']}")
    return "\n".join(L)


# ============================================================
# 시세 이력
# ============================================================
# SMM 상세 페이지 등락 표기가 0(0%)로 굳어 있는 경우가 있어(2026-12 확인),
# SMM 고시 품목은 전일 TRDB 기록(USD, VAT 제외)과 비교해 직접 계산한다.
# SMM 로그인 이력의 Change 열과 같은 기준이라 환율 변동도 포함된다.
# 수동·유럽 매입상 품목은 계산하지 않는다.
def recalc_spot_change(price_data: dict) -> None:
    if not price_data:
        return
    hist = _load_hist()
    if not hist:
        print("  ! 등락 계산용 이력 없음 - 출처 표기 유지")
        return
    today = now_kst().strftime("%Y-%m-%d")
    prev  = next((h for h in reversed(hist) if h.get("date", "") < today), None)
    if not prev:
        return
    manual = {t["key"] for t in SPOT_TARGETS if t.get("manual")}
    for r in price_data.get("spot", []):
        k = r.get("key")
        cur, old = r.get("usd_excl"), prev.get(k)
        # KOMIS는 출처가 밝힌 전일 대비 등락을 그대로 쓴다
        # (고시일이 TRDB 실행일과 어긋나 TRDB 이력과 비교하면 0%나 이틀치가 잡힌다)
        if k in manual or r.get("status") != "OK" or not cur or not old \
                or r.get("change_src") == "komis":
            continue
        diff = cur - old
        pct  = diff / old * 100
        txt  = "0.00%" if abs(pct) < 0.005 else f"{pct:+.2f}%"
        print(f"  [등락 재계산] {r.get('name')}: {old:,.2f} -> {cur:,.2f} {txt} "
              f"(출처 표기 {r.get('change_pct')}, 전일 기록 {prev['date']})")
        r["change_pct"], r["change_src"] = txt, "trdb_hist"


def append_price_history(price_data: dict, usd_cny: float, spreads: dict) -> list:
    os.makedirs(os.path.dirname(PRICE_JSON), exist_ok=True)
    hist = _load_hist()

    m = {r["key"]: r for r in price_data.get("spot", []) if r.get("status") == "OK"}

    def g(k, field="usd_excl"):
        return (m.get(k) or {}).get(field)

    row = {
        "date":       now_kst().strftime("%Y-%m-%d"),
        "src":        SRC_TAG,
        "usd_cny":    round(usd_cny, 4),
        "wo3":          g("wo3"),
        "apt_cn":       g("apt_cn"),
        "apt_rott":     g("apt_rott"),
        "scrap_sludge": g("scrap_sludge"),
        "scrap_cnc":    g("scrap_cnc"),
        "scrap_ball":   g("scrap_ball"),
        "conc65":       g("conc65"),
        "wc_new":       g("wc_new"),
        "wc_regen":     g("wc_regen"),
        "co_sulph":     g("co_sulph"),
        "cn_west_x":    round(spreads["중서괴리"]["x"], 3) if "중서괴리" in spreads else None,
        "regen_ratio":  round(spreads["재생가격비"]["pct"], 2) if "재생가격비" in spreads else None,
    }
    # 위안화 원가(VAT 포함) - 환율 효과와 실제 가격 변동을 나눠 보기 위해 저장
    for k, r in m.items():
        if r.get("cny_incl"):
            row[f"{k}_cny"] = r["cny_incl"]
    row["scrap_ins_eu"] = g("scrap_ins_eu")
    row["scrap_slg_eu"] = g("scrap_slg_eu")
    # 목표 가공비 — 원료별 × 시장별 (tc_<sludge|insert|conc>_<cn|west>)
    tc = spreads.get("목표원가")
    if tc:
        for r in tc["rows"]:
            for mid, c in r["cells"].items():
                if c["ok"]:
                    row[f"tc_{r['slug']}_{mid}"] = round(c["cap"], 2)
    hist = [h for h in hist if h.get("date") != row["date"]]
    # 출처를 바꾼 날 그래프가 비지 않도록 KOMIS 일별 이력으로 지난 날짜를 채운다.
    # TRDB가 그날 아침 실행했다면 봤을 값 = 그 날짜보다 앞선 가장 최근 KOMIS 고시.
    from bisect import bisect_left
    for r in price_data.get("spot", []):
        kh = sorted(r.get("komis_hist") or [])
        if r.get("status") != "OK" or not kh:
            continue
        ds = [d for d, _ in kh]
        n = 0
        for h in hist:
            if h.get(r["key"]) is not None:
                continue
            i = bisect_left(ds, h["date"]) - 1
            if i >= 0 and (datetime.strptime(h["date"], "%Y-%m-%d") - datetime.strptime(ds[i], "%Y-%m-%d")).days <= 5:
                h[r["key"]] = kh[i][1]
                n += 1
        if n:
            print(f"  [이력 채움] {r['name']}: KOMIS 일별 고시로 {n}일치")
    hist.append(row)
    hist.sort(key=lambda x: x["date"])

    with open(PRICE_JSON, "w", encoding="utf-8") as f:
        json.dump(hist, f, ensure_ascii=False, indent=1)
    print(f"  시세 이력 저장: {len(hist)}일치")
    return hist


# ============================================================
# 실행 간 중복 제거 — 3일 윈도우라 필수
# ============================================================
def _link_key(link: str, title: str) -> str:
    # 2026-12: 쿼리를 통째로 지우면 '?idxno=123' 식 한국 매체 기사들이 모두 같은 키가 되어
    #          서로 다른 기사가 '이미 본 기사'로 빠졌다. 추적용 파라미터만 지운다.
    base = re.sub(r"#.*$", "", (link or "").strip().lower())
    base = re.sub(r"[?&](utm_[^=&]+|fbclid|gclid|ref)=[^&]*", "", base).rstrip("?&/")
    if not base:
        base = (title or "").strip().lower()
    return hashlib.sha1(base.encode("utf-8")).hexdigest()[:16]


def load_seen() -> dict:
    if not os.path.exists(SEEN_JSON):
        return {}
    try:
        with open(SEEN_JSON, encoding="utf-8") as f:
            seen = json.load(f)
    except Exception:
        return {}
    cut = (now_kst() - timedelta(days=SEEN_KEEP_DAYS)).strftime("%Y-%m-%d")
    return {k: v for k, v in seen.items() if v >= cut}


def save_seen(seen: dict, articles: list):
    today = now_kst().strftime("%Y-%m-%d")
    for a in articles:
        seen[_link_key(a.get("link", ""), a.get("title", ""))] = today
    os.makedirs(os.path.dirname(SEEN_JSON), exist_ok=True)
    with open(SEEN_JSON, "w", encoding="utf-8") as f:
        json.dump(seen, f, ensure_ascii=False, indent=0, sort_keys=True)
    print(f"  중복사전 저장: {len(seen)}건 (보관 {SEEN_KEEP_DAYS}일)")


# ============================================================
# 기사 수집
# ============================================================
_CROSS_LANG_COMPANIES = [
    "almonty", "sangdong", "kennametal", "ceratizit", "sandvik", "plansee",
    "starck", "xiamen tungsten", "masan", "nui phao", "mitsubishi",
    "sumitomo", "대구텍", "taegutec", "korloy",
]


def _pre_cluster_articles(articles: list) -> list:
    kept = []

    def nums(t):
        return set(re.findall(r'\d+\.?\d*%|\$[\d,]+[BMK]?|\d{2,}', t))

    for a in articles:
        wa, na = _sig_words(a["title"]), nums(a["title"])
        la = a["title"].lower()
        len_a = len(a.get("body", "") or a.get("snippet", ""))
        merged = False
        for i, b in enumerate(kept):
            lb = b["title"].lower()
            len_b = len(b.get("body", "") or b.get("snippet", ""))
            if b.get("lang") == a.get("lang") and len(wa & _sig_words(b["title"])) >= 5:
                if len_a > len_b:
                    kept[i] = a
                merged = True
                break
            nb = nums(b["title"])
            if na and nb and len(na & nb) >= 2:
                if any(c in la and c in lb for c in _CROSS_LANG_COMPANIES):
                    if len_a > len_b:
                        kept[i] = a
                    merged = True
                    break
        if not merged:
            kept.append(a)

    if len(articles) - len(kept) > 0:
        print(f"  pre-clustering: {len(articles) - len(kept)}건 통합 → {len(kept)}건")
    return kept


def _parse_feed(url, source_fixed=None, lang="en", is_special=False,
                cutoff=None, seen_links=None, max_items=50) -> list:
    out = []
    try:
        resp = requests.get(url, timeout=20, headers={"User-Agent": BROWSER_UA})
        if resp.status_code == 429:   # 구글 요청 과다 → 잠시 쉬고 한 번 더 (검색어 52개로 늘며 발생)
            time.sleep(8)
            resp = requests.get(url, timeout=20, headers={"User-Agent": BROWSER_UA})
        if resp.status_code != 200:
            print(f"  [{source_fixed or url[:40]}] HTTP {resp.status_code}")
            return out

        try:
            root = ET.fromstring(resp.content)
        except ET.ParseError as pe:
            raw   = resp.content.decode("utf-8", errors="ignore")
            items = re.findall(r"<item[\s>].*?</item>", raw, re.DOTALL)
            if not items:
                print(f"  [{source_fixed or url[:40]}] XML 파싱 실패: {pe}")
                return out
            try:
                root = ET.fromstring(("<rss><channel>" + "".join(items)
                                      + "</channel></rss>").encode("utf-8"))
                print(f"  [{source_fixed or url[:40]}] XML 복구 ({len(items)}개)")
            except ET.ParseError:
                return out

        for entry in root.findall(".//item")[:max_items]:
            title = decode_entities((entry.findtext("title") or "").strip())
            link  = extract_real_url((entry.findtext("link") or "").strip())
            if not title or not link or (seen_links is not None and link in seen_links):
                continue

            pub = parse_date((entry.findtext("pubDate") or "").strip())
            if not pub or (cutoff and pub < cutoff):
                continue

            snippet = decode_entities(
                re.sub(r'<[^>]+>', '', entry.findtext("description") or ""))[:400]

            if source_fixed:
                source = source_fixed
            else:
                el = entry.find("source")
                source = el.text.strip() if el is not None and el.text else ""

            lt, ls, ll = title.lower(), source.lower(), link.lower()
            combined = (title + " " + snippet).lower()

            if any(k in lt for k in NOISE_KEYWORDS):             continue
            if any(x in lt and y in lt for x, y in NOISE_PAIRS): continue
            if is_stock_noise(title):                            continue
            if not is_special:
                if any(s in ls or s in ll for s in NOISE_SOURCES): continue
                if any(p in ll for p in NOISE_URL_PATHS):          continue
            # 텅스텐 게이트는 전문지도 예외 없다
            if not passes_gate(title, snippet):                    continue
            if not any(w in combined for w in WHITELIST):          continue

            if seen_links is not None:
                seen_links.add(link)

            out.append({
                "title": title, "link": link, "source": source,
                "pub": (entry.findtext("pubDate") or "").strip(),
                "pub_date": pub, "lang": lang, "snippet": snippet,
                "priority": is_special,
            })
    except Exception as e:
        print(f"  [{source_fixed or url[:40]}] 오류: {e}")
    return out


# ------------------------------------------------------------
# SMM 뉴스 목록 페이지 (RSS 대체) - BRDB와 같은 방식
# ------------------------------------------------------------
# 2026-12-03부터 SMM RSS가 기사 0건인 빈 목록을 준다(사이트 개편 영향 추정).
# RSS가 비면 소수금속·기타 목록 페이지를 Playwright로 읽고,
# 아래 _filter_smm_web 에서 RSS와 같은 텅스텐 기준(게이트·키워드)으로 거른다.
SMM_WEB_PAGES = [
    "https://news.metal.com/minor-metals",
    "https://news.metal.com/others",
]
SMM_WEB_KW = {"tungsten", "apt", "paratungstate", "carbide", "ferrotungsten",
              "scheelite", "wolframite", "tungstate", "hard metal", "cemented",
              "cobalt", "wolfram"}
_SMM_WEB_JS = r"""() => {
  const DATE=/([A-Z][a-z]{2} \d{2}, \d{4} \d{2}:\d{2}) \(GMT\+8\)|(\d+)\s*(mins?|minutes?|hrs?|hours?|days?)\s+ago/;
  const seen=new Set(), out=[];
  for (const a of document.querySelectorAll('a[href*="/newscontent/"]')) {
    const href=new URL(a.getAttribute('href'), location.href).href.split('?')[0];
    if (seen.has(href)) continue;
    let el=a, txt='', m=null;
    for (let i=0;i<6 && el;i++){
      // 다른 기사 링크까지 품는 상위 요소로는 올라가지 않는다 (옆 기사 시각 오인 방지)
      const hs=new Set([...el.querySelectorAll('a[href*="/newscontent/"]')].map(x=>x.getAttribute('href').split('?')[0]));
      if (hs.size>1) break;
      txt=el.innerText||''; m=txt.match(DATE); if (m) break; el=el.parentElement;
    }
    if (!m) continue;                       // 시각 없는 사이드바(인기기사) 제외
    const title=(a.innerText||a.getAttribute('title')||'').trim().split('\n')[0].trim();
    if (!title) continue;
    seen.add(href);
    out.push({href, title, date:m[0], text:txt.slice(0,600)});
  }
  return out;
}"""


def _parse_smm_web_date(s: str, now_utc: datetime):
    """'Dec 01, 2026 16:17 (GMT+8)' 또는 '21 hours ago' → naive UTC."""
    m = re.match(r"([A-Z][a-z]{2} \d{2}, \d{4} \d{2}:\d{2}) \(GMT\+8\)", s)
    if m:
        return datetime.strptime(m.group(1), "%b %d, %Y %H:%M") - timedelta(hours=8)
    m = re.match(r"(\d+)\s*(min|minute|hr|hour|day)s?\s+ago", s)
    if m:
        n, unit = int(m.group(1)), m.group(2)
        return now_utc - {"min": timedelta(minutes=n), "minute": timedelta(minutes=n),
                          "hr": timedelta(hours=n), "hour": timedelta(hours=n),
                          "day": timedelta(days=n)}[unit]
    return None


async def fetch_smm_web(cutoff: datetime) -> list:
    """SMM 품목별 목록 페이지에서 기사 후보(필터 전)를 모은다. 실패해도 [] 반환."""
    now = datetime.utcnow()
    found, seen = [], set()
    try:
        async with async_playwright() as p:
            browser = await p.chromium.launch(
                headless=True, args=["--no-sandbox", "--disable-dev-shm-usage", "--disable-gpu"])
            try:
                page = await browser.new_page(user_agent=(
                    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
                    "(KHTML, like Gecko) Chrome/131.0 Safari/537.36"))
                for url in SMM_WEB_PAGES:
                    try:
                        await page.goto(url, wait_until="domcontentloaded", timeout=40000)
                        await page.wait_for_selector('a[href*="/newscontent/"]', timeout=20000)
                        await page.wait_for_timeout(2500)
                        items = await page.evaluate(_SMM_WEB_JS)
                    except Exception as e:
                        print(f"  SMM 목록 {url.rsplit('/', 1)[-1]}: 실패({str(e)[:80]})")
                        continue
                    n = 0
                    for it in items:
                        if it["href"] in seen:
                            continue
                        seen.add(it["href"])
                        pub = _parse_smm_web_date(it["date"], now)
                        if pub is None:
                            continue
                        snippet = it["text"].replace(it["title"], "").replace(it["date"], "")
                        snippet = re.sub(r"\s+", " ", snippet).strip()[:400]
                        found.append({"title": it["title"], "link": it["href"],
                                      "snippet": snippet, "pub_date": pub})
                        n += 1
                    print(f"  SMM 목록 {url.rsplit('/', 1)[-1]}: {n}건")
            finally:
                await browser.close()
    except Exception as e:
        print(f"  SMM 목록 오류: {e}")
    return found


def _filter_smm_web(cands: list, cutoff, existing_titles: list, max_fetch: int = 8) -> list:
    """RSS와 같은 기준: 날짜 → 텅스텐 게이트·키워드 → 제목 중복 → 최신순 상위."""
    out, sk_kw, sk_date, sk_dup = [], 0, 0, 0
    titles = list(existing_titles)
    smm_cutoff = (cutoff - timedelta(hours=8)) if cutoff else None
    for c in sorted(cands, key=lambda x: x["pub_date"], reverse=True):
        if smm_cutoff and c["pub_date"] < smm_cutoff:
            sk_date += 1; continue
        text = (c["title"] + " " + c["snippet"]).lower()
        if not passes_gate(c["title"], c["snippet"]) or not any(k in text for k in SMM_WEB_KW):
            sk_kw += 1; continue
        wn = _sig_words(c["title"])
        if any(len(wn & _sig_words(x)) >= 4 for x in titles):
            sk_dup += 1; continue
        out.append({"title": c["title"], "link": c["link"], "snippet": c["snippet"],
                    "source": "SMM Metal", "priority": True,
                    "pub_date": c["pub_date"], "pub": c["pub_date"].strftime("%Y-%m-%d"),
                    "lang": "en"})
        titles.append(c["title"])
        if len(out) >= max_fetch:
            break
    print(f"  SMM 목록 선별: {len(out)}건 (제외 텅스텐무관{sk_kw}/날짜{sk_date}/중복{sk_dup})")
    return out


def _fetch_smm_rss(cutoff=None, existing_titles=None, max_fetch=8) -> list:
    """SMM RSS. <metal> 태그로 텅스텐 관련만 고른다."""
    RELEVANT = {"tungsten", "minor metals", "others"}
    KW = {"tungsten", "apt", "paratungstate", "carbide", "ferrotungsten",
          "scheelite", "wolframite", "tungstate", "hard metal", "cemented",
          "cobalt", "wolfram"}
    existing_titles = existing_titles or []

    def pd(s):
        try:
            return datetime.strptime(s.strip(), "%H:%M:%S %b %d, %Y")
        except Exception:
            return None

    def dup(t):
        wn = _sig_words(t)
        return any(len(wn & _sig_words(x)) >= 4 for x in existing_titles)

    try:
        r = requests.get(SMM_RSS_URL, timeout=15, headers={"User-Agent": BROWSER_UA})
        if r.status_code != 200:
            print(f"  SMM RSS: HTTP {r.status_code}")
            return []
        root = ET.fromstring(r.content)
        arts, sk_m, sk_d, sk_u = [], 0, 0, 0

        for item in root.findall(".//item"):
            title = (item.findtext("title") or "").strip()
            link  = (item.findtext("link") or "").strip()
            if not title or not link:
                continue

            el = item.find("metal")
            metals = {m.strip().lower()
                      for m in ((el.text or "") if el is not None else "").split(",")}
            desc_pre = (item.findtext("description") or "").strip()[:400]
            # 태그가 비거나 분류가 어긋나도 제목·본문이 텅스텐이면 살린다
            # (첫 실행에서 100건이 전부 태그로만 걸러져 0건이 됐다)
            if not (metals & RELEVANT) and not passes_gate(title, desc_pre):
                sk_m += 1
                continue

            pub = pd(item.findtext("pubDate") or "")
            if pub is None:
                sk_d += 1
                continue
            if cutoff and pub < (cutoff - timedelta(hours=8)):
                sk_d += 1
                continue

            snippet = (item.findtext("description") or "").strip()[:400]
            if not any(k in (title + " " + snippet).lower() for k in KW):
                sk_m += 1
                continue
            if dup(title):
                sk_u += 1
                continue

            arts.append({"title": title, "link": link, "snippet": snippet,
                         "source": "SMM Metal", "priority": True,
                         "pub_date": pub, "pub": pub.strftime("%Y-%m-%d"),
                         "lang": "en"})
            existing_titles.append(title)
            if len(arts) >= max_fetch:
                break

        print(f"  SMM RSS: {len(arts)}건 (제외 태그{sk_m}/날짜{sk_d}/중복{sk_u})")
        return arts
    except Exception as e:
        print(f"  SMM RSS 오류: {e}")
        return []


def collect_rss(seen: dict, smm_web: list = None) -> list:
    cutoff = get_cutoff_utc()
    print(f"  [날짜 필터] {(cutoff + timedelta(hours=9)):%Y-%m-%d %H:%M} KST 이후 "
          f"({WINDOW_DAYS}일 윈도우)")

    feeds = load_opml()
    raw, seen_links = [], set()

    pubs = [f for f in feeds if not f["google"]]
    goos = [f for f in feeds if f["google"]]

    print("\n[매체 피드]")
    for f in pubs:
        got = _parse_feed(f["url"], f["source"], "ko" if re.search(r"[\uac00-\ud7a3]", f["source"]) else "en",
                          is_special=f["special"], cutoff=cutoff, seen_links=seen_links)
        print(f"  {f['source']}: {len(got)}건")
        raw += got
        time.sleep(0.2)

    print("\n[구글 뉴스]")
    total = 0
    for f in goos:
        norm = normalize_google_feed(f["url"], window_days=WINDOW_DAYS + 1)
        if not norm:
            print(f"  ! 스킵(쿼리 비어있음): {f['source']}")
            continue
        url, lang = norm
        got = _parse_feed(url, None, lang, is_special=False,
                          cutoff=cutoff, seen_links=seen_links, max_items=50)
        total += len(got)
        raw += got
        if len(got) == 0:
            print(f"    0건: {f['source'][:40]}")
        time.sleep(0.6)
    print(f"  구글 합계: {total}건")

    raw.sort(key=lambda x: x.get("pub_date") or datetime.min, reverse=True)

    # 제목 유사 중복
    deduped = []
    for a in raw:
        w = _sig_words(a["title"])
        if any(len(w & _sig_words(b["title"])) >= 5 for b in deduped):
            continue
        deduped.append(a)

    smm = _fetch_smm_rss(cutoff, [x["title"] for x in deduped])
    if not smm and smm_web:
        print("  SMM RSS가 비어 목록 페이지로 대체")
        smm = _filter_smm_web(smm_web, cutoff, [x["title"] for x in deduped])
    deduped += [a for a in smm
                if not any(a["link"] == x.get("link") for x in deduped)]
    deduped = _pre_cluster_articles(deduped)

    # 지난 실행에서 이미 내보낸 기사 제거 (3일 윈도우 필수)
    before = len(deduped)
    deduped = [a for a in deduped
               if _link_key(a.get("link", ""), a.get("title", "")) not in seen]
    print(f"\n  기발송 제외: {before - len(deduped)}건 → 신규 {len(deduped)}건")

    dts = [a["pub_date"] for a in deduped if a.get("pub_date")]
    rng = (f"{(min(dts) + timedelta(hours=9)):%m-%d %H:%M} ~ "
           f"{(max(dts) + timedelta(hours=9)):%m-%d %H:%M} KST") if dts else "날짜 없음"
    print(f"  수집 {len(raw)}건 → 최종 {len(deduped)}건 | 범위 {rng}")
    return deduped


# ============================================================
# 본문 추출
# ============================================================
def fetch_body(url):
    try:
        r = requests.get(f"https://r.jina.ai/{url}", timeout=(10, 45),
                         headers={"User-Agent": "Mozilla/5.0"})
        if r.status_code == 200:
            return r.text[:3000]
    except Exception as e:
        print(f"    Jina 오류: {e}")
    return ""


def _decode_gnews(link: str) -> str | None:
    """구글 뉴스 링크에 담긴 실제 기사 주소를 구글에 물어 풀어낸다 (브라우저 리다이렉트 2회 실패 시 보조).
    googlenewsdecoder 라이브러리 사용. 구글이 방식을 바꾸면 실패할 수 있어 보조로만 쓴다."""
    try:
        from googlenewsdecoder import gnewsdecoder
        r = gnewsdecoder(link, timeout=10)
        u = r.get("decoded_url") if isinstance(r, dict) and r.get("success") else None
        if u and not re.fullmatch(r"https?://[^/]+/?(index\.\w+)?/?", u):
            return u
    except Exception as e:
        print(f"  구글 주소 풀기 실패: {str(e)[:60]}")
    return None


async def get_real_url(page, cbm_url, wait_ms: int = 10000):
    try:
        await page.goto(cbm_url, wait_until="commit", timeout=15000)
    except Exception:
        pass
    try:
        await page.wait_for_url(lambda url: "news.google.com" not in url, timeout=wait_ms)
    except Exception:
        pass
    final_url = page.url
    if "news.google.com" in final_url:
        return None
    # 기사 대신 언론사 첫 화면으로 끝난 경우(12/7 edaily.co.kr/)는 실패로 본다
    if re.fullmatch(r"https?://[^/]+/?(index\.\w+)?/?", final_url):
        return None
    return final_url


_PAGE_JS = r"""() => {
    // 게시일 후보: 메타 태그 → JSON-LD datePublished → <time datetime> 순
    const sel = ['meta[property="article:published_time"]','meta[name="article:published_time"]',
                 'meta[itemprop="datePublished"]','meta[property="og:article:published_time"]',
                 'meta[name="pubdate"]','meta[name="publishdate"]','meta[name="date"]',
                 'meta[name="DC.date.issued"]','meta[name="parsely-pub-date"]','meta[name="sailthru.date"]'];
    let d = '';
    for (const q of sel) { const m = document.querySelector(q); if (m && m.content) { d = m.content; break; } }
    if (!d) {
        for (const s of document.querySelectorAll('script[type="application/ld+json"]')) {
            const mm = (s.textContent || '').match(/"datePublished"\s*:\s*"([^"]+)"/);
            if (mm) { d = mm[1]; break; }
        }
    }
    if (!d) { const t = document.querySelector('article time[datetime], time[datetime]'); if (t) d = t.getAttribute('datetime'); }
    const el = document.querySelector('article') || document.querySelector('main') || document.body;
    return {date: d || '', text: el.innerText || '', full: (document.body.innerText || '').slice(0, 6000)};
}"""


async def _page_read(page, url: str, goto: bool = True) -> dict:
    """브라우저로 기사 페이지를 열어 본문과 게시일을 읽는다.
    2026-12-07: Jina(본문 추출 서비스)가 GitHub 서버 IP를 'IP 평판 불량'으로 익명 차단(401)해
    본문을 못 읽는 날이 생겼다. 직접 읽기를 기본으로 하고 Jina는 보조로만 쓴다."""
    try:
        if goto:
            await page.goto(url, wait_until="domcontentloaded", timeout=40000)
        else:
            try:
                await page.wait_for_load_state("domcontentloaded", timeout=20000)
            except Exception:
                pass
        await page.wait_for_timeout(1500)
        r = await page.evaluate(_PAGE_JS)
        txt = re.split(r"\n(?:Related News|Register to Continue Reading)\n", r.get("text") or "")[0].strip()
        date = (r.get("date") or "").strip()
        if not date:   # 메타 정보가 없으면 화면 글자에서 "입력 2026.11.05" 같은 표기를 찾는다
            m = _KO_STAMP.search(r.get("full") or "")
            if m:
                date = f"{m.group(1)}-{int(m.group(2)):02d}-{int(m.group(3)):02d}"
        body = txt[:3000] if len(txt) > 100 else ""
        if body and date:
            body = f"Published Time: {date}\n\n" + body
        return {"body": body, "date": date}
    except Exception as e:
        print(f"  페이지 직접 읽기 실패: {str(e)[:80]}")
        return {"body": "", "date": ""}


async def _page_body(page, url: str) -> str:
    return (await _page_read(page, url))["body"]


async def enrich_articles(articles):
    for a in articles:
        a["score"] = relevance_score(a)

    smm = sorted([a for a in articles
                  if "SMM" in (a.get("source") or "") and a["score"] >= MIN_SCORE + 4],
                 key=lambda x: -x["score"])[:8]
    smm_ids = {id(x) for x in smm}

    pool = [a for a in articles if id(a) not in smm_ids and a["score"] >= MIN_SCORE]
    pool.sort(key=lambda x: (-x["score"],
                             -(x.get("pub_date") or datetime.min).timestamp()))
    general = pool[:max(0, TARGET_TOTAL - len(smm))]
    targets = smm + general

    print(f"\n본문추출: SMM{len(smm)} + 선별{len(general)} = {len(targets)}건 "
          f"({MIN_SCORE}점 이상 {len(pool)}건)")
    if general:
        print(f"  점수 범위: {general[0]['score']} ~ {general[-1]['score']}")

    browser = None
    async with async_playwright() as p:
        try:
            browser = await p.chromium.launch(headless=True, args=CHROMIUM_ARGS)
            page = await browser.new_page()
            await page.set_extra_http_headers({"User-Agent": BROWSER_UA})

            ok = sn = 0
            for i, a in enumerate(targets):
                print(f"[{i+1}/{len(targets)}] ({a.get('score', 0):>3}점) {a['title'][:52]}")
                link = a["link"]
                if "news.google.com" not in link:
                    pr   = await _page_read(page, link)
                    body = pr["body"] or fetch_body(link)        # 직접 읽기 실패 시 Jina
                    if pr["date"]:
                        a["page_date"] = pr["date"]
                    if body:
                        a["body"] = body; ok += 1; print(f"    OK ({len(body)}자)")
                    else:
                        sn += 1; print("    ~ 스니펫")
                    continue
                real = await get_real_url(page, link)
                if not real:   # 구글 리다이렉트가 늦는 경우 → 더 길게 한 번 더
                    real = await get_real_url(page, link, wait_ms=20000)
                goto = False
                if not real:   # 그래도 안 되면 구글 주소를 직접 풀어 본다
                    real = _decode_gnews(link); goto = bool(real)
                if real:
                    a["real_url"] = real
                    pr = await _page_read(page, real, goto=goto)
                    if not pr["body"]:
                        pr = await _page_read(page, real)
                    if pr["date"]:
                        a["page_date"] = pr["date"]
                    a["body"] = pr["body"] or fetch_body(real)   # 직접 읽기 실패 시 Jina
                    if a["body"]:
                        ok += 1; print(f"    OK {real[:55]}")
                    else:
                        sn += 1; print("    ~ 본문없음")
                else:
                    sn += 1; print("    ~ 리다이렉트 실패")
            print(f"\n본문결과: 성공{ok} / 스니펫{sn}")
        finally:
            if browser:
                await browser.close()
    return targets


# ============================================================
# Gemini
# ============================================================
TAG_ORDER = ["원재료 및 시황", "공급망 및 파트너십", "투자 및 M&A",
             "정책 및 규제", "기술 및 공정"]


# ============================================================
# Gemini 호출 (google-genai SDK)
# ============================================================
# 2026-12 변경: google-generativeai(구 SDK) + gemini-2.5-flash
#   → google-genai + gemini-3.8-flash. 이유:
#   · 2.5 계열은 '기존 사용자 한정·추후 공지 시까지' 제공되는 구형 모델
#   · 응답 형식을 스키마로 강제(2026-12-03 trends 형식 오류 재발 방지)
# 새 모델이 실패(404·권한·한도 초과 등)하면 2.5-flash로 자동 전환한다.
# 무료 등급 한도(AI Studio Rate Limit 화면, 2026-12-03 확인):
#   3.8 Flash 5 RPM·250K TPM·20 RPD / 3.5 Flash-Lite 15 RPM·250K TPM·500 RPD
#   한도는 프로젝트 단위 - BRDB·TRDB가 같이 쓴다(하루 2~4회).
# 2026-12-03 결정: 3.8 Flash는 무료 등급에서 503(서버 혼잡)이 잦아(당일 4회 중 3회)
# 3.5 Flash-Lite를 기본으로 쓴다. 실패 시 3.8 → 2.5 순으로 전환.
GEMINI_MODELS = ["gemini-3.5-flash-lite", "gemini-3.8-flash", "gemini-2.5-flash"]

_TAGS = ["원재료 및 시황", "투자 및 M&A", "정책 및 규제",
         "공급망 및 파트너십", "기술 및 공정"]
BRIEF_SCHEMA = {
    "type": "object",
    "properties": {
        "articles": {"type": "array", "items": {
            "type": "object",
            "properties": {
                "title":   {"type": "string"},
                "source":  {"type": "string"},
                "date":    {"type": "string"},
                "link":    {"type": "string"},
                "summary": {"type": "string"},
                "tag":     {"type": "string", "enum": _TAGS},
                "region":  {"type": "string"},
            },
            "required": ["title", "source", "date", "link", "summary", "tag", "region"],
        }},
        "trends": {"type": "array", "items": {
            "type": "object",
            "properties": {"title": {"type": "string"}, "body": {"type": "string"}},
            "required": ["title", "body"],
        }},
        "insights": {"type": "array", "items": {"type": "string"}},
    },
    "required": ["articles", "trends", "insights"],
}

_GENAI_CLIENT = None
GEMINI_MODEL_USED = ""


def _gemini_cfg(model: str, schema: dict = None):
    kw = dict(response_mime_type="application/json",
              response_json_schema=schema or BRIEF_SCHEMA)
    if model.startswith("gemini-2."):
        kw["temperature"] = 0.2     # 2.5는 기존 설정 유지
    # Gemini 3 계열은 temperature 기본값(1.0) 유지가 공식 권장
    return genai_types.GenerateContentConfig(**kw)


def _gemini_json(prompt: str, schema: dict = None) -> dict:
    global _GENAI_CLIENT, GEMINI_MODEL_USED
    if _GENAI_CLIENT is None:
        _GENAI_CLIENT = genai.Client(api_key=GEMINI_API_KEY)
    last_err = None
    for model in GEMINI_MODELS:
        for attempt in range(2):
            try:
                if attempt:
                    print("  30초 대기 후 재시도...")
                    time.sleep(30)
                resp = _GENAI_CLIENT.models.generate_content(
                    model=model, contents=prompt, config=_gemini_cfg(model, schema))
                text = (resp.text or "").strip()
                try:
                    data = json.loads(text)
                except json.JSONDecodeError:
                    data = json.loads(re.sub(r"^```json\s*|\s*```$", "", text))
                served = getattr(resp, "model_version", "") or ""
                GEMINI_MODEL_USED = served or model
                print(f"  Gemini 응답: 요청 {model} / 실제 {served or '미표기'}")
                return data
            except Exception as ex:
                last_err = ex
                msg = str(ex)
                print(f"  Gemini 오류 [{model}] ({attempt+1}/2): {msg[:200]}")
                # 모델 없음·권한 없음은 재시도해도 같음 → 바로 다음 모델
                if any(k in msg for k in ("404", "NOT_FOUND", "403", "PERMISSION_DENIED",
                                          "not found", "not supported")):
                    break
        print(f"  → {model} 포기, 다음 모델로")
    raise Exception(f"Gemini 전 모델 실패: {last_err}")


def _audit(*args, **kw):
    """BRDB와 같은 코드를 쓰기 위한 자리. TRDB는 수집 점검 기록을 아직 남기지 않는다."""
    return


def _recent_titles() -> list:
    """직전 브리프(docs/index.html)에 실린 기사 제목. 같은 사건 재보도 판단용."""
    try:
        h = open("docs/index.html", encoding="utf-8").read()
        return [{"title": html_lib.unescape(t).strip()}
                for t in re.findall(r'class="ttl"[^>]*>(.*?)</a>', h, re.S)]
    except Exception:
        return []


# ------------------------------------------------------------
# 기사 선별 (2단계)
#   1단계: 후보 전부를 배치로 나눠 Gemini가 한 건씩 판정·요약한다.
#          (점수 0~5, 태그, 서플라이체인 단계, 지역, 한국어 제목, 요약)
#          코드는 점수 1 이하만 버리고 나머지는 모두 웹에 싣는다.
#          웹은 주제별 상위 3건을 펼치고 나머지는 '나머지 N건 보기'에 넣는다.
#   2단계: 점수 높은 기사 요약만 모아 트렌드·시사점을 쓴다.
#   링크·출처·날짜는 Gemini 출력이 아니라 입력 기사에서 가져온다.
# ------------------------------------------------------------
TRIAGE_BATCH = 18      # 1회 호출당 기사 수
TRIAGE_KEEP  = 2       # 이 점수 이상만 싣는다 (0~1은 무관 기사)
SYNTH_MIN    = 3       # 트렌드·시사점 재료로 쓰는 최소 점수

_STAGES = ["광산·정광", "제련·중간재(APT·WO3)", "분말·탄화물(W·WC)", "초경·텅스텐 제품",
           "수요 산업", "스크랩·회수", "재활용", "정책·거시"]

TRIAGE_SCHEMA = {
    "type": "object",
    "properties": {"items": {"type": "array", "items": {
        "type": "object",
        "properties": {
            "id":       {"type": "integer"},
            "score":    {"type": "integer", "minimum": 0, "maximum": 5},
            "tag":      {"type": "string", "enum": _TAGS},
            "stage":    {"type": "string", "enum": _STAGES},
            "region":   {"type": "string"},
            "title_ko": {"type": "string"},
            "summary":  {"type": "string"},
            "why":      {"type": "string"},
        },
        "required": ["id", "score", "tag", "stage", "region", "title_ko", "summary", "why"],
    }}},
    "required": ["items"],
}

SYNTH_SCHEMA = {
    "type": "object",
    "properties": {
        "trends": {"type": "array", "items": {
            "type": "object",
            "properties": {"title": {"type": "string"}, "body": {"type": "string"}},
            "required": ["title", "body"],
        }},
        "insights": {"type": "array", "items": {"type": "string"}},
    },
    "required": ["trends", "insights"],
}

_INDUSTRY_LENS = """[이 브리프의 독자]
텅스텐·초경 리사이클링 신규 사업을 준비하는 국내 사업자의 전략·영업·원료 담당자.
최종 판매 제품은 WO3(산화텅스텐). 공법은 아연 재생법·소다용융/알칼리 침출 후 습식 APT·
산화-환원을 모두 검토 중이고, 초경 바인더인 코발트를 공동 회수한다.
투입물은 폐 CNC 인서트·블레이드, 광산/굴착용 드릴비트·볼치, 연삭 슬러지·분진, 롤러링·금형 등 초경재.
판매처는 초경공구 제조사, 분말야금·소재 업체, 상사·트레이더, 중국·일본·유럽 수출.
거점이 미정이라 진입장벽·설비 투자·인허가·원료 확보 경쟁 뉴스를 특히 무겁게 본다.

[서플라이체인 지도 - 기사를 이 중 어디에 놓을지 먼저 판단]
1 광산·정광: 중국(장시·후난), 베트남 Masan(누이파오), 한국 알몬티 상동광산, 오스트리아·포르투갈·
  스페인·영국·르완다·호주·카자흐스탄 등. 신규 생산은 1차 원료로서 재생 원료와 경쟁.
2 제련·중간재: APT·WO3·텅스텐 블루·페로텅스텐. 중국 제련사, 서방 APT 생산.
3 분말·탄화물: W 분말·WC 분말(신품·재생), 코발트 바인더.
4 초경·텅스텐 제품: 절삭공구(Sandvik·Kennametal·Iscar·Ceratizit·대구텍·한국야금 등), 마모부품,
  특수강·고속도강, 방산(관통자 등), 반도체·촉매·조명 외 소재.
5 수요 산업: 기계가공·자동차·항공·방산·광산/건설 굴착·반도체. 가동률·증설·감산은 스크랩 발생량과
  제품 수요를 함께 바꾼다.
6 스크랩·회수: 초경 스크랩 매입가, 공구 재연마·회수 프로그램, 스크랩 딜러·트레이더, 수출입 규제.
7 재활용: 경쟁 리사이클러(중국 업체, H.C. Starck·GTP·Plansee·Sandvik 등 서방 업체, 국내 업체)의
  증설·M&A·신공법·회수율.
8 정책·거시: 中 텅스텐 수출통제·허가제·채굴 총량 쿼터·환경 점검, EU CRMA·전략 프로젝트,
  美 DFARS(국방조달 중국산 텅스텐 금지)·국방 비축·관세, 한국 핵심광물 비축, 환율.

[시장을 움직이는 신호 - 이런 기사는 짧아도 중요]
- 중국 대형 텅스텐사(장시텅스텐·章源·厦门钨业 등)의 월간 장기계약 가격 발표, 정광·APT 가격 급변.
- 중국 수출 허가 발급·통제 품목 변경, 채굴 총량 쿼터 발표.
- 로테르담 APT 가격, 중국-서방 가격 괴리.
- 서방 신규 광산·APT 공장 가동, 방산 수요·비축 발표.
- 코발트(바인더) 가격과 공급(DRC 수출 정책).

[현지어 기사] 중국어 등 현지 매체 기사가 영어권보다 먼저 나오는 경우가 많다.
언어 때문에 점수를 깎지 말 것."""

_TRIAGE_RULES = """[점수 기준 0~5 - 독자가 오늘 이걸 몰랐다면 손해인가]
5 = 시장·원료·규제를 바로 움직이는 사건. 예: 중국 수출통제·쿼터 변경, 대형사 장기계약 가격 발표,
    주요 광산·APT·재활용 공장 가동/폐쇄, 대형 M&A, 가격 급변과 그 원인.
4 = 서플라이체인 주요 플레이어의 구체적 움직임(금액·물량·일정이 있음), 법령 시행·개정 확정.
3 = 의미 있는 업계 동향. 수치가 있는 시장 통계, 중견 업체의 증설·계약, 제도 논의 진행.
2 = 배경 정보. 맥락은 있으나 새 사실이 적음. 계획·검토 단계, 인터뷰, 전망 기사.
1 = 텅스텐·초경 밸류체인과 연결이 약함. 주가·증권 리포트·IR·ETF·홍보성 배포·쇼핑 가이드.
0 = 무관(텅스텐 반지·다트·낚시추·밈 상품·백열전구, 배터리(리튬·니켈·양극재·폐배터리),
    다른 금속만 다룸) 또는 본문 기준 발표일이 14일 이상 지난 재탕 기사.
    단 코발트가 초경 바인더·공급 맥락으로 나오면 무관이 아님.
- "같은 이슈 보도 N건"이 붙은 기사는 여러 매체가 다룬 이슈라는 뜻. 판단에 참고.
- 본문이 없거나 깨져 있으면(접속 차단·광고·로그인 화면) 제목과 출처만으로 판정할 것.
  본문을 못 읽었다는 이유로 0~1점을 주지 말 것. 이때 summary는 제목에서 확인되는 사실만 한 문장.
- 이 목록 안에서 같은 사건을 다룬 기사가 여러 건이면, 정보가 가장 풍부한 1건만 제 점수를 주고
  나머지는 2점으로 낮출 것(접힌 목록으로 간다). why에 "id=N과 같은 사건"이라고 적을 것.
  한국어판과 영어판이 관점·수치가 다르면 둘 다 제 점수 가능.
- '재활용'이라는 단어가 없어도 위 지도 1~8단계의 실제 움직임이면 3점 이상이 될 수 있음.

[태그 - 반드시 하나]
- 원재료 및 시황: 가격·수급·재고·생산량이 기사의 핵심
- 정책 및 규제: 법령·행정조치·수출입 제한·인허가가 핵심 (가격이 나와도 제도가 주제면 여기)
- 공급망 및 파트너십: 계약·MOU·JV·공급 개시·수주
- 투자 및 M&A: 지분 인수·자금 조달·증설 투자 결정
- 기술 및 공정: 신공법·수율·설비·소재 개발
  ※ 수주·계약은 공급망. 자금 조달은 투자. 시장 통계는 정책이 아님.

[title_ko] 원문 제목을 자연스러운 한국어 헤드라인으로. 한국어 기사는 원제목 그대로.

[용어·단위 - 틀리기 쉬움]
- APT = 파라텅스텐산암모늄(Ammonium Paratungstate). 산화텅스텐이 아님.
- WO3 = 산화텅스텐(삼산화텅스텐). WC = 탄화텅스텐. FeW = 페로텅스텐.
- APT·정광 가격 단위는 보통 USD/mtu(WO3 10kg 기준), 중국은 위안/톤(정광은 위안/표준톤).
  단위는 본문에 적힌 그대로 쓰고, 본문에 단위가 없으면 단위를 붙이지 말 것. 다른 단위로 환산하지 말 것.
- 큰 금액(조·억 동, 백만 달러 등)은 본문 표기를 그대로 옮기고 자릿수를 바꾸지 말 것.
- 위 용어·단위 규칙은 title_ko에도 똑같이 적용. 제목과 요약의 단위가 서로 다르면 안 됨.

[summary - 가장 신경 쓸 부분]
- 2~3문장. 누가·무엇을·얼마나·언제를 본문에서 찾아 넣을 것. 기관명·기업명·금액·물량·%·날짜.
- 본문에 없는 숫자를 만들지 말 것. 본문이 짧으면 있는 만큼만 쓰고 추측하지 말 것.
- 계획≠실행, MOU≠계약, 검토≠확정을 구분해서 쓸 것.
- 마지막 문장은 가능하면 텅스텐 리사이클링 관점의 의미(원료 확보·WO3 판매·진입 여건 중 무엇에 영향인지) 한 줄.
  억지 연결이 되면 쓰지 말 것. 업계 약어(APT, WC 등)는 처음 나올 때 한 번 풀어쓸 것.

[why] 점수를 그렇게 준 이유 한 줄 (내부 점검용).

[region] 한국|중국|미국|EU|일본|베트남|호주|아프리카|남미|러시아·CIS|글로벌 중 하나.

모든 id에 대해 빠짐없이 한 건씩 판정할 것. 텍스트는 모두 한국어."""


def _fmt_triage(i, a):
    ic   = a.get("issue_count", 1)
    line = (f"[id={i}] [{a.get('lang','').upper()}] {a['title']}\n"
            f"   출처:{a.get('source','불명')} | 날짜:{a.get('pub','')}"
            + (f" | 같은 이슈 보도 {ic}건" if ic > 1 else ""))
    body = a.get("body", "") or a.get("snippet", "")
    if body:
        line += f"\n   [본문]: {body[:1300]}"
    return line


def _art_date(a) -> str:
    pd = a.get("pub_date")
    if pd:
        return (pd + timedelta(hours=9)).strftime("%Y-%m-%d")
    return str(a.get("pub", ""))[:10]


def _triage(articles: list) -> list:
    """후보 전부를 배치로 판정. 반환: 입력 기사에 판정 결과를 붙인 목록."""
    out = []
    batches = [articles[k:k + TRIAGE_BATCH] for k in range(0, len(articles), TRIAGE_BATCH)]
    for bi, batch in enumerate(batches):
        if bi:
            time.sleep(4)          # 분당 요청 한도 여유
        listing = "\n\n".join(_fmt_triage(i, a) for i, a in enumerate(batch))
        prompt  = (f"당신은 텅스텐·초경 리사이클링 산업 전문 시니어 애널리스트입니다. JSON만 출력하세요.\n\n"
                   f"{_INDUSTRY_LENS}\n\n{_TRIAGE_RULES}\n\n"
                   f"[판정할 기사 {len(batch)}건]\n{listing}")
        print(f"  판정 배치 {bi+1}/{len(batches)} ({len(batch)}건)")
        try:
            res = _gemini_json(prompt, TRIAGE_SCHEMA)
        except Exception as ex:
            print(f"  W 배치 {bi+1} 판정 실패: {ex} - 이 배치 기사는 원문 제목으로 싣는다")
            res = {"items": []}
        got = {}
        for it in (res.get("items") or []) if isinstance(res, dict) else []:
            if isinstance(it, dict) and isinstance(it.get("id"), int):
                got.setdefault(it["id"], it)
        for i, a in enumerate(batch):
            it = got.get(i)
            if it is None:
                # 판정이 빠진 기사도 버리지 않는다 (놓치는 기사 없게). 맨 뒤로 간다.
                a["_t"] = {"score": TRIAGE_KEEP, "tag": "원재료 및 시황", "stage": "정책·거시",
                           "region": "", "title_ko": a["title"],
                           "summary": (a.get("snippet") or "")[:300], "why": "판정 누락",
                           "missing": True}
                _audit("triage", "missing", a)
            else:
                a["_t"] = it
            out.append(a)
    return out


def _synthesize(kept: list, price_data, usd_cny) -> dict:
    today = now_kst().strftime("%Y년 %m월 %d일")
    mat   = [a for a in kept if a["_t"]["score"] >= SYNTH_MIN] or kept[:15]
    mat   = sorted(mat, key=lambda a: -a["_t"]["score"])[:30]
    lines = "\n".join(
        f"- ({a['_t']['score']}점|{a['_t']['tag']}|{a['_t']['stage']}|{a['_t'].get('region','')}) "
        f"{a['_t']['title_ko']} [{a.get('source','')}]\n  {a['_t']['summary']}"
        for a in mat)

    if price_data:
        spreads   = compute_spreads(price_data)
        price_sec = f"[당일 텅스텐 시세]\n{format_price_for_prompt(price_data, usd_cny, spreads)}\n"
        guide = """[시사점 5~7개 - 경영진이 읽는다는 전제로 작성]
① 시세 종합 (1개, 필수): '목표 가공비'와 '중국-서방 배수'를 묶어 WO3 사업성 관점. 수치 인용.
   목표 가공비는 잠정 전제(회수율·마진·원료 WO3 함량)에 기반한 값임을 전제로, 수준보다
   전일·추세 대비 변화에 집중. 목표 가공비는 시장별(중국 원료→중국 판매 / 서방 원료→서방 판매)이며, 스크랩은 코발트 판매를 포함한 값이다.
   '※ 참고용' 표시가 있는 값은 원료가 기준일이 늦거나 소량 매입가라 핵심 근거로 쓰지 말고, 인용하면 괄호 안 사유를 밝힐 것.
   중국 원료를 사서 서방에 파는 조합은 수출통제로 성립하지 않으니 그런 해석을 하지 말 것.
② 기사 기반 (3~4개, 필수): 오늘 기사에서 직접 도출. 서플라이체인 어느 단계의 변화인지 밝힐 것.
③ 신규 진입 관점 (1개, 가능할 때): 진입 타이밍·설비 투자·원료 확보에 갖는 의미. 억지로 쓰지 말 것.
④ 단기 모멘텀 (1개, 필수, 마지막): 향후 1~2주 전망 한 문장.
[톤] 각 시사점은 '사실 → 그래서 우리에게 무엇'. [금지] 시세 시사점 2개 이상, 근거 없는 추측, 일반론."""
    else:
        price_sec, guide = "", "[시사점 3~5개] 오늘 기사에서 직접 도출. 근거 없는 추측·일반론 금지."

    prompt = f"""당신은 텅스텐·초경 리사이클링 산업 전문 시니어 애널리스트입니다. JSON만 출력하세요.

오늘: {today}
{_INDUSTRY_LENS}

{price_sec}
[오늘 판정된 주요 기사 요약]
{lines}

[트렌드 2~3개] 여러 기사에 걸쳐 실제로 흐름이 보인 것만. 억지로 3개 채우지 말 것.
기사 수치·정책명을 직접 인용. 서플라이체인의 서로 다른 단계가 함께 움직이면 그 연결을 짚을 것.
텅스텐·초경 밸류체인과 무관한 주제는 트렌드로 쓰지 말 것.
{guide}
모든 텍스트 한국어. 위 요약에 없는 사실·숫자를 만들지 말 것.
기사끼리의 인과관계("이 여파로", "이에 따라")는 요약에 그 연결이 적혀 있을 때만 쓸 것.
서로 다른 기사를 나란히 놓을 때는 "한편", "같은 기간" 등으로 병렬로만 연결할 것."""
    try:
        return _gemini_json(prompt, SYNTH_SCHEMA)
    except Exception as ex:
        print(f"  W 트렌드·시사점 생성 실패: {ex}")
        return {"trends": [], "insights": []}


DEDUP_SCHEMA = {
    "type": "object",
    "properties": {
        "groups":  {"type": "array", "items": {
            "type": "object",
            "properties": {"ids": {"type": "array", "items": {"type": "integer"}}},
            "required": ["ids"]}},
        "repeats": {"type": "array", "items": {
            "type": "object",
            "properties": {"id": {"type": "integer"}, "reason": {"type": "string"}},
            "required": ["id", "reason"]}},
    },
    "required": ["groups", "repeats"],
}


_ROUNDUP_RE = re.compile(
    r"午评|早评|收评|晨报|日报|周报|周评|daily review|weekly review|morning (comment|brief)|"
    r"market (summary|wrap|review)|metals? (show|mixed|market)|시황 (종합|정리)|주간 (시황|리뷰)",
    re.I)


def _region_ok(a: str, b: str) -> bool:
    a, b = (a or "").strip(), (b or "").strip()
    return not a or not b or a == b or "글로벌" in (a, b)


def _dedup(kept: list, recent: list) -> list:
    """배치를 넘나드는 같은 사건 묶기 + 이전 브리프와 같은 사건 표시.

    배치별 판정은 다른 배치의 기사를 못 보므로, 언어가 다른 같은 사건
    (예: 코솔러스 한국어·영어 기사)이 둘 다 실렸다. 판정이 끝난 뒤
    한국어 제목·요약만 모아 한 번 더 묻는다.
      groups : 같은 사건 → 대표 1건만 카드로, 나머지는 '관련 보도' 링크로 붙인다.
      repeats: 이전 브리프에 실린 사건과 같고 새 사실이 없음 → 점수 2로 낮춰 접힌 목록으로.
    """
    if len(kept) < 2:
        return kept
    listing = "\n".join(f"[id={i}] {a['_t']['title_ko']} ({a.get('source','')}) - "
                        f"{a['_t']['summary'][:160]}" for i, a in enumerate(kept))
    prev = "\n".join(f"- {r['title']}" for r in recent[-60:]) or "없음"
    prompt = f"""텅스텐 산업 뉴스 편집자입니다. JSON만 출력하세요.

[오늘 기사]
{listing}

[최근 며칠 브리프에 이미 실린 기사 제목]
{prev}

1) groups: 오늘 기사 중 같은 사건(같은 회사의 같은 발표, 같은 정책 결정, 같은 보고서)을 다룬
   기사끼리 id를 묶을 것. 언어·매체가 달라도 같은 사건이면 묶음. 2건 이상인 묶음만.
   같은 주제라도 사건이 다르면(예: 니켈 쿼터 발표 vs 니켈 기준가 발표) 묶지 말 것.
   여러 금속·여러 품목을 함께 다루는 시황 종합 기사(일일·주간 리뷰, 午评·早评·收评,
   Daily/Weekly Review, 금속 시황 정리)는 어떤 묶음에도 넣지 말 것.
2) repeats: 이미 실린 기사와 같은 사건이고 오늘 기사에 새 사실(새 수치·결정·진행)이 없는 id.
   새 진행이 있으면 넣지 말 것."""
    try:
        res = _gemini_json(prompt, DEDUP_SCHEMA)
    except Exception as ex:
        print(f"  W 중복 정리 실패: {ex} - 건너뜀")
        return kept
    # 시황 종합 기사는 묶지 않는다 (프롬프트 지시를 어겨도 코드에서 한 번 더 막음)
    roundup = {i for i, a in enumerate(kept) if _ROUNDUP_RE.search(a["title"])}
    drop = set()
    for g in (res.get("groups") or []):
        ids = sorted({i for i in (g.get("ids") or []) if isinstance(i, int) and 0 <= i < len(kept)}
                     - drop - roundup)
        if len(ids) < 2:
            continue
        # 대표: 점수 → 같은 이슈 보도 수 → 요약 길이
        ids.sort(key=lambda i: (-kept[i]["_t"]["score"], -kept[i].get("issue_count", 1),
                                -len(kept[i]["_t"].get("summary", ""))))
        lead = kept[ids[0]]
        # 오묶음 방지: 지역이 다르면 같은 사건으로 보지 않는다
        # (2026-12-03 테스트에서 한국 코솔러스 기사가 인도 Nupur 기사에 묶인 사례)
        lr = lead["_t"].get("region", "")
        ids = [ids[0]] + [i for i in ids[1:]
                          if _region_ok(lr, kept[i]["_t"].get("region", ""))]
        if len(ids) < 2:
            continue
        lead.setdefault("_also", [])
        for i in ids[1:]:
            o = kept[i]
            lead["_also"].append({"source": o.get("source", ""),
                                  "link": o.get("real_url") or o.get("link", "")})
            lead["_also"] += o.get("_also", [])
            lead["_t"]["score"] = max(lead["_t"]["score"], o["_t"]["score"])
            drop.add(i)
            _audit("dedup2", "merged_into", o, lead=lead["title"])
    for r in (res.get("repeats") or []):
        i = r.get("id")
        if isinstance(i, int) and 0 <= i < len(kept) and i not in drop:
            kept[i]["_t"]["score"] = min(kept[i]["_t"]["score"], TRIAGE_KEEP)
            kept[i]["_t"]["repeat"] = True
            _audit("dedup2", "repeat", kept[i], why=r.get("reason", ""))
    out = [a for i, a in enumerate(kept) if i not in drop]
    n_rep = sum(1 for a in out if a["_t"].get("repeat"))
    print(f"  중복 정리: 같은 사건 {len(drop)}건 통합, 이전 보도 반복 {n_rep}건 접기")
    return out


STALE_DAYS = 5   # 기사 작성일이 실행 시점보다 이만큼 이전이면 싣지 않는다

# 기사가 아닌 사진·영상 페이지. 언론사마다 주소 형태가 달라 넓게 잡는다
# (전자신문 tools/image_popup, 이투데이 view_photo.php 등 - 2026-12 실제 유입 사례)
_NON_ARTICLE_URL = re.compile(
    r"image_?popup|view_?photo|photo_?view|photo_?news|photonews|/photos?/|photo\.(php|html?)|"
    r"/gallery/|gallery\.(php|html?)|/slideshow/|/video/|/vod/|/tools/|"
    # 리다이렉트가 오류 페이지나 엉뚱한 사이트로 끝난 경우 (12/7 netfu.co.kr/error/403.html, imdb.com)
    r"/error/|/40[34](\.html?)?$|imdb\.com", re.I)
_JINA_PUB = re.compile(r"^Published Time:\s*(\S+)", re.M)
# 한국 언론사 본문의 입력·등록일 표기 (예: "입력 2026.11.05 10:21", "기사입력 2026-11-05", "등록 2026년 11월 5일")
_KO_STAMP = re.compile(r"(?:기사)?(?:입력|등록|승인|작성|게재|발행)(?:일|시간)?\s*[:：]?\s*"
                       r"(20\d{2})\s*[.\-/년]\s*(\d{1,2})\s*[.\-/월]\s*(\d{1,2})")
_URL_DATE = [re.compile(r"/(20\d{2})[/-](0[1-9]|1[0-2])[/-](0[1-9]|[12]\d|3[01])(?:/|$)"),
             re.compile(r"/(20\d{2})(0[1-9]|1[0-2])(0[1-9]|[12]\d|3[01])\d{0,9}(?:[/?.]|$)")]


def _written_date(a) -> datetime | None:
    """기사 실제 작성일 추정. 구글 뉴스 날짜는 '구글이 다시 잡은 날'이라 오래된 기사가 새것처럼 들어온다.
    1) 본문 추출(Jina)의 Published Time  2) 기사 주소에 든 날짜. 못 찾으면 None."""
    pdte = a.get("page_date") or ""
    if pdte:
        mm = re.search(r"(20\d{2})[-./](\d{1,2})[-./](\d{1,2})", pdte)
        if mm:
            try:
                return datetime(int(mm.group(1)), int(mm.group(2)), int(mm.group(3)))
            except ValueError:
                pass
    m = _JINA_PUB.search(a.get("body") or "")
    if m:
        try:
            return datetime.fromisoformat(m.group(1).replace("Z", "+00:00")).replace(tzinfo=None)
        except Exception:
            pass
    m = _KO_STAMP.search(a.get("body") or "")
    if m:
        try:
            return datetime(int(m.group(1)), int(m.group(2)), int(m.group(3)))
        except ValueError:
            pass
    url = a.get("real_url") or a.get("link") or ""
    if "news.google.com" not in url:
        for rx in _URL_DATE:
            m = rx.search(url)
            if m:
                try:
                    return datetime(int(m.group(1)), int(m.group(2)), int(m.group(3)))
                except ValueError:
                    pass
    return None


def drop_stale(articles: list) -> list:
    """작성일이 오래된 기사, 기사가 아닌 페이지(사진 팝업 등)를 판정 전에 뺀다. 성일 언급은 예외."""
    lim = RUN_STARTED_UTC - timedelta(days=STALE_DAYS)
    out, n_old, n_page = [], 0, 0
    for a in articles:
        if any(k in a["title"].lower() for k in ("성일하이텍", "sungeel")) and not \
           _NON_ARTICLE_URL.search(a.get("real_url") or a.get("link") or ""):
            out.append(a); continue
        u = a.get("real_url") or a.get("link") or ""
        m = re.search(r"etoday\.co\.kr/view_photo\.php\?idxno=(\d+)", u)
        if m:   # 이투데이 사진 페이지는 같은 번호의 기사 주소로 바꿔 살린다
            a["real_url"] = f"https://www.etoday.co.kr/news/view/{m.group(1)}"
        elif _NON_ARTICLE_URL.search(u):
            n_page += 1; _audit("stale", "not_article", a); continue
        wd = _written_date(a)
        if wd and wd < lim:
            n_old += 1; _audit("stale", "old", a, written=wd.strftime("%Y-%m-%d")); continue
        out.append(a)
    if n_old or n_page:
        print(f"  오래된 기사 {n_old}건, 기사 아닌 페이지 {n_page}건 제외 (작성일 {STALE_DAYS}일 초과)")
    return out


def drop_no_body(articles: list) -> list:
    """본문을 못 읽은 기사는 싣지 않는다 (2026-12-07 결정).
    구글 뉴스 요약 칸에는 제목·매체명만 있어, 본문 없이는 제목만 보고 판정·요약하게 되고
    작성일도 확인할 수 없다. 성일 언급 기사는 예외. 빠진 제목은 점검 기록에 남긴다."""
    out, n = [], 0
    for a in articles:
        if (a.get("body") or "").strip() or any(k in a["title"].lower() for k in ("성일하이텍", "sungeel")):
            out.append(a)
        else:
            n += 1; _audit("stale", "no_body", a)
    if n:
        print(f"  본문을 못 읽은 기사 {n}건 제외")
    return out


def _flag_repeats_by_title(kept: list, recent: list):
    """직전 브리프 제목과 한국어 제목 글자가 많이 겹치면 이전 보도 반복으로 표시 (Gemini 판정 보완).
    시황 기사는 매일 비슷한 제목이라 제외."""
    def _bg(x):
        x = re.sub(r"[^가-힣a-z0-9%]", "", (x or "").lower())
        return {x[i:i + 2] for i in range(len(x) - 1)}
    prev = [(_bg(r.get("title", "")), r.get("title", "")) for r in (recent or [])]
    n = 0
    for a in kept:
        t = a["_t"]
        if t.get("repeat") or t.get("tag") == "원재료 및 시황":
            continue
        mb = _bg(t.get("title_ko") or "")
        for pb, ptitle in prev:
            if mb and len(mb & pb) / max(1, len(mb | pb)) >= 0.35:
                t["repeat"] = True; n += 1
                break
    if n:
        print(f"  제목 비교로 이전 보도 반복 {n}건 추가 확인")


def analyze(articles, price_data: dict = None, usd_cny: float = 7.15, recent: list = None):
    # 실행 간 중복은 seen.json(수집 단계)이 막는다. recent는 직전 브리프 제목 (같은 사건 재보도 판단용)
    articles = drop_no_body(drop_stale(list(articles)))
    print(f"\n[Gemini 판정] 후보 {len(articles)}건")
    judged = _triage(articles)

    kept = []
    for a in judged:
        t = a["_t"]
        _audit("triage", f"score{t['score']}", a, tag=t.get("tag"), chain=t.get("stage"),
               why=t.get("why", ""))
        if t["score"] >= TRIAGE_KEEP:
            kept.append(a)

    time.sleep(4)
    kept = _dedup(kept, recent or [])
    _flag_repeats_by_title(kept, recent or [])

    tag_rank = {t: i for i, t in enumerate(TAG_ORDER)}
    kept.sort(key=lambda a: (tag_rank.get(a["_t"]["tag"], 99),
                             a["_t"].get("missing", False),
                             -a["_t"]["score"],
                             -a.get("issue_count", 1),
                             -(a.get("pub_date") or datetime.min).timestamp()))
    print(f"  판정 결과: {len(judged)}건 중 {len(kept)}건 게재 (점수 {TRIAGE_KEEP} 미만 제외)")

    syn = _synthesize(kept, price_data, usd_cny) if kept else {"trends": [], "insights": []}

    arts = [{
        "title":   a["_t"].get("title_ko") or a["title"],
        "source":  a.get("source", ""),
        "date":    _art_date(a),
        "link":    a.get("real_url") or a.get("link", ""),
        "summary": a["_t"].get("summary", ""),
        "tag":     a["_t"].get("tag", "원재료 및 시황"),
        "region":  a["_t"].get("region", ""),
        "stage":   a["_t"].get("stage", ""),
        "score":   a["_t"].get("score", 0),
        "orig_title": a["title"],
        "repeat":  bool(a["_t"].get("repeat")),
        "also":    a.get("_also", []),
    } for a in kept]
    return {"articles": arts,
            "trends":   (syn or {}).get("trends", []) if isinstance(syn, dict) else [],
            "insights": (syn or {}).get("insights", []) if isinstance(syn, dict) else []}


# ============================================================
# 시세 표 (웹·메일 공용 조각)
# ============================================================
def _spread_badges(spreads: dict) -> str:
    """헤드라인 배지 — 중국-서방 배수가 맨 앞 (사업 성립을 가르는 지표)."""
    out = []

    def badge(txt, clr):
        return (f'<td bgcolor="{clr}" style="background-color:{clr};color:#ffffff;font-size:11px;'
                f'font-weight:700;line-height:16px;padding:4px 10px;border-radius:4px;{_EF}">{esc(txt)}</td>')

    x = spreads.get("중서괴리")
    if x:
        out.append(badge(f"중국-서방 {x['x']:.2f}배", "#b91c1c"))
    tc = spreads.get("목표원가")
    if tc:
        for mk in tc["markets"]:
            ok = [(r, r["cells"][mk["id"]]) for r in tc["rows"]
                  if r["cells"][mk["id"]]["ok"] and not r["cells"][mk["id"]]["ref"]]
            if not ok:
                continue
            r, c = max(ok, key=lambda x: x[1]["cap"])
            out.append(badge(f"목표 가공비 {mk['label']}·{r['label']} {_usd(c['cap'])}/kg-WO3"
                         + (f" ({c['stale']})" if c["stale"] else ""),
                         "#78716c" if c["stale"] else "#047857" if c["cap"] > 0 else "#b91c1c"))
    r = spreads.get("재생가격비")
    if r:
        out.append(badge(f"재생품 가격비 {r['pct']:.1f}%", "#475569"))
    # 한 줄에 2개씩, 빈 칸·빈 줄로 띄운다 (아웃룩은 margin 을 무시)
    html = ""
    for k in range(0, len(out), 2):
        html += ('<table cellpadding="0" cellspacing="0" border="0"><tr>'
                 + '<td width="6" style="width:6px;font-size:1px;">&nbsp;</td>'.join(out[k:k + 2])
                 + '</tr><tr><td height="5" style="height:5px;font-size:1px;line-height:5px;">&nbsp;</td></tr></table>')
    return html


FAIL_TAG = (_MSO_SP + '<span style="display:inline-block;background:#fee2e2;color:#b91c1c;'
            'font-size:9px;font-weight:700;padding:1px 5px;border-radius:3px;'
            'margin-left:3px;vertical-align:middle;">수집실패</span>')


# 웹에서는 접은 상태로 시작하고, 메일에서는 빼는 시세 그룹 (메일은 접기가 안 된다)
_W_FOLD_GRPS = ("원료", "참고", "동반금속")


def _price_rows(price_data: dict) -> str:
    rows, cur = "", None
    for r in price_data.get("spot", []):
        if r.get("grp") in _W_FOLD_GRPS:
            continue
        if r.get("grp") != cur:
            cur = r.get("grp")
            rows += (f'<tr><td colspan="4" style="padding:7px 14px;background:#f1f5f9;'
                     f'font-size:11px;font-weight:700;color:#64748b;">{esc(cur)}</td></tr>')

        ok  = r.get("status") == "OK"
        tag = _basis_badge(r.get("basis"), r.get("delayed")) if ok else FAIL_TAG
        pct = r.get("change_pct", "N/A") if ok else "N/A"

        if ok:
            nd    = 2 if (r["unit"].startswith("USD/kg") or r["unit"] == "USD/mtu") else 0
            unit_txt = ("USD/kg · WO3 1%당" if r.get("per_wo3") else r["unit"]) + (f' · €{r["eur_orig"]:,.2f}' if r.get("eur_orig") else "")
            price = (f'<b style="font-size:13px;">{_fmt(r["usd_excl"], "$", nd)}</b>'
                     f'<br><span style="color:#94a3b8;font-size:10px;">{esc(unit_txt)}</span>')
            if r.get("usd_kg_wo3"):
                conv = (f'<b style="font-size:12px;">${r["usd_kg_wo3"]:,.2f}</b>'
                        f'<br><span style="color:#94a3b8;font-size:10px;">/kg-WO3</span>')
            elif r.get("usd_metal"):
                conv = (f'<b style="font-size:12px;">{_fmt(r["usd_metal"], "$")}</b>'
                        f'<br><span style="color:#94a3b8;font-size:10px;">'
                        f'{esc(r.get("metal_label"))} 환산</span>')
            else:
                conv = '<span style="color:#d1d5db;">—</span>'
        else:
            price = '<span style="color:#aaaaaa;">—</span>'
            conv  = '<span style="color:#d1d5db;">—</span>'

        rows += f"""
        <tr>
          <td style="padding:11px 14px;border-bottom:1px solid #e8edf2;">
            <b style="font-size:13px;color:#0f2744;">{esc(r.get('name'))}</b>{tag}<br>
            <span style="font-size:11px;color:#8f9ba8;">{esc(r.get('name_en', ''))}{" · " + esc(r["wo3_note"]) if r.get("wo3_note") else ""}</span></td>
          <td style="padding:11px 14px;border-bottom:1px solid #e8edf2;text-align:right;">{price}</td>
          <td style="padding:11px 14px;border-bottom:1px solid #e8edf2;text-align:right;">{conv}</td>
          <td style="padding:11px 14px;border-bottom:1px solid #e8edf2;text-align:center;
                     font-weight:700;font-size:13px;color:{_pct_color(pct)};">{pct or '—'}</td>
        </tr>"""
    return rows


# ============================================================
# 웹 페이지
# ============================================================
_WEB_CSS = """
  :root{
    --font:'Pretendard Variable',Pretendard,-apple-system,BlinkMacSystemFont,'Apple SD Gothic Neo','Malgun Gothic','Noto Sans KR',sans-serif;
    --ink:#0e1b2e; --ink-2:#3d4c61; --ink-3:#6b7a8f;
    --bg:#e9eff6;
    --glass:rgba(255,255,255,.28); --glass-strong:rgba(255,255,255,.50);
    --edge:rgba(255,255,255,.85); --line:rgba(15,39,68,.08);
    --shadow:0 1px 0 rgba(255,255,255,.95) inset,0 -1px 0 rgba(255,255,255,.4) inset,0 0 0 1px rgba(255,255,255,.22) inset,0 0 28px rgba(255,255,255,.28) inset,0 18px 44px -16px rgba(16,42,84,.34);
    --sheen:rgba(255,255,255,.55);
    --accent:#1f5fe0; --accent-ink:#fff; --accent-soft:rgba(31,95,224,.11);
    --up:#cf322a; --up-soft:rgba(207,50,42,.11);
    --down:#2260d8; --down-soft:rgba(34,96,216,.11);
    --ok:#0c7a5c; --ok-soft:rgba(12,122,92,.12);
    --warn:#9a5a00; --warn-soft:rgba(217,150,20,.17);
    --chip-bg:rgba(110,125,150,.10); --sticky:rgba(255,255,255,.02);
    --field-a:rgba(40,110,255,.72); --field-b:rgba(30,208,184,.62); --field-c:rgba(255,160,100,.58); --field-d:rgba(120,170,255,.55);
    --r-lg:22px; --r-md:16px;
  }
  @media (prefers-color-scheme:dark){
    :root{
      --ink:#e8eef7; --ink-2:#b4c1d3; --ink-3:#8494a9;
      --bg:#070d18;
      --glass:rgba(255,255,255,.08); --glass-strong:rgba(20,30,50,.50);
      --edge:rgba(255,255,255,.22); --line:rgba(255,255,255,.08);
      --shadow:0 1px 0 rgba(255,255,255,.22) inset,0 0 0 1px rgba(255,255,255,.05) inset,0 0 28px rgba(255,255,255,.05) inset,0 20px 50px -18px rgba(0,0,0,.75);
      --sheen:rgba(255,255,255,.14);
      --accent:#6ea0ff; --accent-ink:#071226; --accent-soft:rgba(110,160,255,.17);
      --up:#ff8279; --up-soft:rgba(255,130,121,.16);
      --down:#80b2ff; --down-soft:rgba(128,178,255,.16);
      --ok:#4fd1a5; --ok-soft:rgba(79,209,165,.15);
      --warn:#f0b34a; --warn-soft:rgba(240,179,74,.16);
      --chip-bg:rgba(255,255,255,.06); --sticky:rgba(255,255,255,.02);
      --field-a:rgba(50,100,255,.62); --field-b:rgba(20,190,170,.46); --field-c:rgba(230,120,70,.36); --field-d:rgba(70,120,255,.40);
    }
  }
  *{box-sizing:border-box}
  html{-webkit-text-size-adjust:100%;scroll-behavior:smooth}
  body{margin:0;min-height:100vh;background:var(--bg);color:var(--ink);
       font-family:var(--font);font-size:15px;line-height:1.6;letter-spacing:-.01em;
       -webkit-font-smoothing:antialiased;overflow-x:hidden;
       word-break:keep-all;overflow-wrap:break-word;text-wrap:pretty}
  body::before{content:"";position:fixed;inset:0;z-index:-1;pointer-events:none;
       background:radial-gradient(30vmax 30vmax at 10% 14%,var(--field-a),transparent 68%),
                  radial-gradient(28vmax 28vmax at 90% 34%,var(--field-b),transparent 68%),
                  radial-gradient(30vmax 30vmax at 22% 88%,var(--field-c),transparent 68%),
                  radial-gradient(24vmax 24vmax at 74% 82%,var(--field-d),transparent 68%)}
  a{color:inherit;text-decoration:none}
  :focus-visible{outline:2px solid var(--accent);outline-offset:3px;border-radius:8px}
  .wrap{max-width:880px;margin:0 auto;padding:0 20px 72px}
  .wrap.narrow{max-width:560px}

  /* ---- 유리 표면 ---- */
  .glass{position:relative;background:var(--glass);
         -webkit-backdrop-filter:blur(34px) saturate(220%) brightness(1.06);backdrop-filter:blur(34px) saturate(220%) brightness(1.06);
         border:1px solid var(--edge);box-shadow:var(--shadow)}
  .glass::before,.panel::before{content:"";position:absolute;inset:0;z-index:-1;border-radius:inherit;pointer-events:none;
         background:linear-gradient(152deg,var(--sheen),transparent 34%,transparent 70%,var(--sheen))}
  .panel{position:relative;background:var(--glass-strong);
         -webkit-backdrop-filter:blur(28px) saturate(200%) brightness(1.05);backdrop-filter:blur(28px) saturate(200%) brightness(1.05);
         border:1px solid var(--edge);box-shadow:var(--shadow);border-radius:var(--r-lg)}
  @supports not ((backdrop-filter:blur(1px)) or (-webkit-backdrop-filter:blur(1px))){
    .glass{background:var(--glass-strong)}
  }
  @media (prefers-reduced-transparency:reduce){
    .glass,.panel{-webkit-backdrop-filter:none;backdrop-filter:none;background:var(--glass-strong)}
    .glass::before,.panel::before{display:none}
  }

  /* ---- 상단 바 ---- */
  .top{position:sticky;top:12px;z-index:20;max-width:880px;width:calc(100% - 24px);
       margin:12px auto 0;display:flex;align-items:center;gap:10px;
       padding:7px 8px 7px 20px;border-radius:999px}
  .brand{font-weight:800;font-size:15px;letter-spacing:.03em;flex:none}
  .jump{display:flex;flex:1;min-width:0;justify-content:flex-end;gap:2px;
        overflow-x:auto;scrollbar-width:none}
  .jump::-webkit-scrollbar{display:none}
  .jump a,.arch{padding:8px 14px;border-radius:999px;font-size:13px;font-weight:650;
        color:var(--ink-2);white-space:nowrap;transition:background .2s,color .2s}
  .jump a:hover{background:var(--accent-soft);color:var(--accent)}
  .arch{flex:none;background:var(--accent);color:var(--accent-ink)}
  .arch:hover{filter:brightness(1.1)}

  /* ---- 머리말 ---- */
  .hero{max-width:880px;margin:0 auto;padding:52px 20px 4px}
  .hero h1{margin:0;font-size:clamp(34px,7.4vw,60px);line-height:1.04;
           font-weight:800;letter-spacing:-.045em}
  .hero .date{margin:16px 0 0;color:var(--ink-3);font-size:14px;font-weight:500}
  .wx{display:flex;flex-wrap:wrap;gap:8px;margin-top:22px}
  .chip{display:inline-flex;align-items:baseline;gap:8px;padding:8px 15px;
        border-radius:999px;font-size:13px;color:var(--ink-2)}
  .chip b{color:var(--ink);font-weight:700}
  .chip i{font-style:normal;color:var(--ink-3)}
  .chip .t{font-weight:650;color:var(--ink);font-variant-numeric:tabular-nums}

  /* ---- 섹션 ---- */
  .sec{margin:60px 0 0;scroll-margin-top:84px}
  .sec-h{margin:0;font-size:24px;font-weight:750;letter-spacing:-.03em;line-height:1.25}
  .sec-h.bare{margin-bottom:18px}
  .sec-s{margin:6px 0 18px;color:var(--ink-3);font-size:13px;line-height:1.55}
  .sub-h{margin:34px 0 2px;font-size:17px;font-weight:700;letter-spacing:-.02em}
  .row{display:flex;justify-content:space-between;align-items:flex-start;gap:12px;
       flex-wrap:wrap;margin-bottom:14px}
  .btn{font:inherit;font-size:13px;font-weight:650;padding:9px 18px;border-radius:999px;
       color:var(--ink);cursor:pointer;transition:transform .15s,background .2s}
  .btn:hover{background:var(--glass-strong)}
  .btn:active{transform:scale(.97)}

  .pill{display:inline-flex;align-items:center;padding:6px 13px;border-radius:999px;
        font-size:12.5px;font-weight:700;margin:0 6px 6px 0;line-height:1.35}
  .pill.up{background:var(--up-soft);color:var(--up)}
  .pill.down{background:var(--down-soft);color:var(--down)}
  .pill.ok{background:var(--ok-soft);color:var(--ok)}
  .pill.flat{background:var(--chip-bg);color:var(--ink-2)}

  /* ---- 시세표 ---- */
  .tbl{overflow-x:auto;-webkit-overflow-scrolling:touch}
  table.px{width:100%;border-collapse:separate;border-spacing:0;font-variant-numeric:tabular-nums}
  table.px.wide{min-width:560px}
  table.px th{padding:13px 18px;font-size:12px;font-weight:650;color:var(--ink-3);
              text-align:left;white-space:nowrap;vertical-align:bottom}
  table.px td{padding:14px 18px;border-top:1px solid var(--line);vertical-align:middle}
  table.px .r{text-align:right}
  table.px th.r{text-align:right}
  table.px tr.grp td{background:var(--chip-bg);color:var(--ink-3);font-size:12px;
                     font-weight:700;padding:9px 18px}
  .nm{display:flex;flex-wrap:wrap;align-items:center;gap:6px;font-weight:650;font-size:14px}
  .sub{margin-top:2px;font-size:12px;color:var(--ink-3);font-weight:400}
  .sub.grade{color:var(--ink-2);font-weight:650}
  .num{font-size:15px;font-weight:700}
  .tag{font-size:10.5px;font-weight:650;padding:2px 8px;border-radius:999px;
       background:var(--accent-soft);color:var(--accent);white-space:nowrap}
  .tag.stale{background:var(--warn-soft);color:var(--warn)}
  .tag.fail{background:var(--up-soft);color:var(--up)}
  .chg{font-size:13.5px;font-weight:700;white-space:nowrap}
  .chg.up{color:var(--up)} .chg.down{color:var(--down)} .chg.flat{color:var(--ink-3)}
  .good{color:var(--ok)} .bad{color:var(--up)}
  .note{margin:10px 4px 0;font-size:11.5px;color:var(--ink-3);line-height:1.7;max-width:78ch}
  .note b{color:var(--ink-2)}
  .stack{margin-top:16px}
  .mx-title{padding:14px 18px 4px;font-size:14px;font-weight:700}
  .mx-title span{display:block;margin-top:2px;font-size:12px;color:var(--ink-3);font-weight:400}
  .kv td{padding:15px 18px}
  .kv .big{font-size:22px;font-weight:750;letter-spacing:-.03em;text-align:right;white-space:nowrap}

  /* ---- 접기 ---- */
  details summary{list-style:none;cursor:pointer}
  details summary::-webkit-details-marker{display:none}
  .more{display:inline-flex;align-items:center;gap:8px;padding:9px 18px;margin-top:2px;
        border-radius:999px;font-size:13px;font-weight:650;color:var(--accent);
        transition:background .2s}
  .more:hover{background:var(--accent-soft)}
  .more::after{content:"";width:7px;height:7px;border-right:2px solid currentColor;
        border-bottom:2px solid currentColor;transform:rotate(45deg) translateY(-2px);
        transition:transform .25s}
  details[open]>.more::after{transform:rotate(-135deg) translate(-2px,0)}
  details[open]>.more{color:var(--ink-3)}
  .fold{margin-top:12px}

  /* ---- 목표 가공비 워터폴 ---- */
  :root{--wf-feed:#c2570c;--wf-marg:#4a6fd0;--wf-cap:#0c7a5c}
  @media (prefers-color-scheme:dark){:root{--wf-feed:#d9752e;--wf-marg:#6f8fe8;--wf-cap:#199e70}}
  .wf{padding-bottom:16px}
  .wf-h{display:flex;justify-content:space-between;align-items:flex-start;gap:8px}
  .wf-re{font:inherit;font-size:13px;font-weight:650;background:none;border:0;cursor:pointer;
         flex:none;margin:8px 8px 0 0;padding:9px 12px}
  .wf-re::after{display:none}
  .wf-tabs{display:flex;flex-wrap:wrap;gap:6px;padding:10px 18px 14px}
  .wf-tabs button{font:inherit;font-size:12.5px;font-weight:650;padding:7px 13px;border:0;border-radius:999px;
         background:var(--chip-bg);color:var(--ink-2);cursor:pointer}
  .wf-tabs button[aria-pressed=true]{background:var(--accent);color:var(--accent-ink)}
  .wf-r{display:grid;grid-template-columns:150px 1fr 84px;gap:14px;align-items:center;padding:0 18px;height:54px}
  .wf-l b{display:block;font-size:13.5px;line-height:1.35}
  .wf-l span{display:block;font-size:11px;line-height:1.35;color:var(--ink-3)}
  .wf-t{position:relative;height:100%}
  .wf-t i{position:absolute;top:15px;height:24px;min-width:2px;border-radius:3px;background:var(--ink-3)}
  .wf-t u{position:absolute;top:39px;height:30px;border-left:1px dashed var(--ink-3);opacity:.6}
  .wf-v{text-align:right;font-size:15px;font-weight:700;font-variant-numeric:tabular-nums;white-space:nowrap}
  .wf-r.feed i{background:var(--wf-feed);transform-origin:right}
  .wf-r.marg i{background:var(--wf-marg);transform-origin:right}
  .wf-r.cap i{background:var(--wf-cap)} .wf-r.loss i{background:var(--up);transform-origin:right}
  .wf-r.sale i,.wf-r.cap i{transform-origin:left}
  .wf-r.cap .wf-v,.wf-r.loss .wf-v{font-size:20px;letter-spacing:-.03em}
  .wf-r.cap .wf-v{color:var(--ok)} .wf-r.loss .wf-v{color:var(--up)}
  .wf-plot.stale .wf-t i{filter:opacity(.35)} .wf-plot.stale .wf-v{color:var(--ink-3)}
  .wf-f{margin:8px 18px 0;font-size:13px;color:var(--ink-2)}
  .wf-plot.stale+.wf-f{color:var(--accent);font-weight:650}
  @media (max-width:600px){
    .wf-r{grid-template-columns:96px 1fr 66px;gap:8px;padding:0 14px;height:62px}
    .wf-t i{top:19px} .wf-t u{top:43px;height:38px}
    .wf-v{font-size:13.5px} .wf-r.cap .wf-v,.wf-r.loss .wf-v{font-size:17px}
  }
  @media (prefers-reduced-motion:no-preference){
    .wf-plot.play .wf-t i{animation:wf-x .6s cubic-bezier(.3,.7,.2,1) calc(var(--i)*.6s) both}
    .wf-plot.play .wf-t u,.wf-plot.play .wf-v{animation:wf-o .25s calc(var(--i)*.6s + .4s) both}
    .wf-plot.play .wf-t u{animation-name:wf-u}
  }
  @keyframes wf-x{from{transform:scaleX(0)}}
  @keyframes wf-o{from{opacity:0}}
  @keyframes wf-u{from{opacity:0}}

  /* ---- 차트 ---- */
  .chart{padding:20px 22px 14px;margin-bottom:14px}
  .chart h3{margin:0;font-size:15px;font-weight:700;letter-spacing:-.02em}
  .chart .sec-s{margin:3px 0 12px;font-size:12px}
  .cv{position:relative;height:240px}
  .cv-t{font-size:12px;font-weight:700;color:var(--ink-2)}
  .cv-t+.cv.half{height:130px} .cv.half+.cv-t{margin-top:8px}
  .fold-sec{margin-top:12px}


  /* ---- 그래프 가로 배치: 넓은 화면은 3열(본문보다 넓게), 좁은 화면은 1열 ---- */
  .charts{display:grid;grid-template-columns:1fr;gap:14px}
  .charts>*{min-width:0}
  .charts .chart{margin-bottom:0}
  @media (min-width:900px){
    .charts{grid-template-columns:repeat(3,minmax(0,1fr));
            width:min(1240px,calc(100vw - 48px));
            margin-left:calc(50% - min(620px,50vw - 24px))}
    .charts .chart{padding:18px 18px 12px}
    .charts .cv{height:306px}
  }

  /* ---- 기사 ---- */
  .grp-h{display:flex;align-items:center;gap:10px;margin:36px 0 14px;
         font-size:17px;font-weight:700;letter-spacing:-.02em}
  .grp-h:first-of-type{margin-top:4px}
  .grp-h em{font-style:normal;font-size:12px;font-weight:650;color:var(--ink-3);
            background:var(--chip-bg);padding:2px 10px;border-radius:999px}
  .card{display:block;padding:20px 22px;margin-bottom:12px;border-radius:var(--r-lg);
        transition:transform .2s,background .2s}
  .card:hover{transform:translateY(-2px);background:var(--glass-strong)}
  .card.compact{padding:17px 20px}
  .meta{display:flex;flex-wrap:wrap;align-items:center;gap:8px;margin-bottom:9px;
        font-size:12px;color:var(--ink-3)}
  .region{padding:2px 10px;border-radius:999px;background:var(--accent-soft);
          color:var(--accent);font-weight:700}
  .ttl{font-size:16.5px;font-weight:700;line-height:1.45;letter-spacing:-.02em;color:var(--ink)}
  .card.compact .ttl{font-size:15.5px}
  .ttl:hover{color:var(--accent)}
  .sum{margin:9px 0 0;font-size:14.5px;line-height:1.72;color:var(--ink-2)}
  .also{margin:6px 0 0;font-size:12.5px;color:var(--ink-3)}
  .also a{color:var(--ink-3);text-decoration:underline}
  .region.rep{background:rgba(28,25,23,.07);color:var(--ink-3);margin-right:6px}
  .empty{color:var(--ink-3);font-size:14px}

  /* ---- 흐름 · 시사점 ---- */
  .trend{padding:22px 24px;margin-bottom:12px}
  .trend h3{margin:0 0 8px;font-size:16.5px;font-weight:700;line-height:1.45;letter-spacing:-.02em}
  .trend p{margin:0;font-size:14.5px;line-height:1.75;color:var(--ink-2)}
  .insights{padding:10px 26px;background:linear-gradient(180deg,var(--accent-soft),transparent 140%),var(--glass-strong)}
  .insights ul{margin:0;padding:0;list-style:none}
  .insights li{position:relative;padding:16px 0 16px 22px;font-size:15px;line-height:1.75;
               color:var(--ink)}
  .insights li+li{border-top:1px solid var(--line)}
  .insights li::before{content:"";position:absolute;left:2px;top:27px;width:7px;height:7px;
               border-radius:50%;background:var(--accent)}
  .foot{margin-top:64px;font-size:12px;color:var(--ink-3);line-height:1.75}

  @media (max-width:600px){
    .wrap{padding:0 16px 56px}
    .hero{padding:38px 16px 0}
    .top{padding-left:16px}
    .jump a{padding:8px 10px}
    .chip{padding:7px 12px;font-size:12.5px}
    .sec{margin-top:48px}
    .sec-h{font-size:21px}
    .card,.trend{padding:17px 18px}
    .chart{padding:16px 16px 10px}
    .cv{height:210px}
    .insights{padding:6px 18px}
    /* 좁은 화면: 표가 화면 폭 안에 들어가게 (좌우 스크롤 없음).
       글자 크기는 PC와 같게 두고, 행 배치를 바꾼다:
       품목명 줄(전체 폭) 아래에 숫자 칸들을 나란히 놓는다. */
    .tbl{overflow-x:visible}
    table.px.wide{min-width:0}
    table.px.wide thead tr,table.px.wide tbody tr{display:grid;grid-template-columns:repeat(var(--nc,3),1fr)}
    table.px.wide.c3 thead tr,table.px.wide.c3 tbody tr{--nc:3}
    table.px.wide.c2 thead tr,table.px.wide.c2 tbody tr{--nc:2}
    table.px.wide th,table.px.wide td{display:block;padding:10px 12px}
    table.px.wide th:first-child,table.px.wide td:first-child{grid-column:1/-1}
    table.px.wide tbody td:first-child{padding-bottom:2px;border-top:1px solid var(--line)}
    table.px.wide tbody td:not(:first-child){border-top:0;padding-top:4px;padding-bottom:14px}
    table.px.wide thead th:first-child{padding-bottom:0}
    table.px.wide tr.grp td{grid-column:1/-1;padding:9px 12px}
    table.px.wide .sub{overflow-wrap:anywhere}
  }
  @media (prefers-reduced-motion:reduce){
    html{scroll-behavior:auto}
    *{transition:none !important}
  }

  /* TRDB 테마: 스톤 + 앰버 */
  :root{
    --ink:#1e1813; --ink-2:#4b4037; --ink-3:#7b6e62;
    --bg:#efe9e1;
    --edge:rgba(255,255,255,.8); --line:rgba(60,40,20,.09);
    --shadow:0 1px 0 rgba(255,255,255,.95) inset,0 -1px 0 rgba(255,255,255,.4) inset,0 0 0 1px rgba(255,255,255,.22) inset,0 0 28px rgba(255,255,255,.28) inset,0 18px 44px -16px rgba(90,52,16,.36);
    --accent:#b0500a; --accent-ink:#fff; --accent-soft:rgba(176,80,10,.11);
    --warn:#8f5200; --sticky:rgba(255,255,255,.02);
    --field-a:rgba(255,150,10,.72); --field-b:rgba(230,90,70,.52); --field-c:rgba(150,190,90,.50); --field-d:rgba(255,200,90,.55);
  }
  @media (prefers-color-scheme:dark){
    :root{
      --ink:#f3ece4; --ink-2:#c9bbad; --ink-3:#978a7d;
      --bg:#110d09;
      --edge:rgba(255,255,255,.13); --line:rgba(255,255,255,.08);
      --glass-strong:rgba(40,30,22,.52);
      --accent:#f5a524; --accent-ink:#1c1206; --accent-soft:rgba(245,165,36,.17);
      --sticky:rgba(255,255,255,.02);
      --field-a:rgba(240,140,20,.55); --field-b:rgba(200,80,60,.40); --field-c:rgba(130,150,60,.30); --field-d:rgba(240,170,60,.36);
    }
  }
"""

_HEAD_FONTS = ('<meta name="color-scheme" content="light dark">'
               '<link rel="preconnect" href="https://cdn.jsdelivr.net" crossorigin>'
               '<link rel="stylesheet" href="https://cdn.jsdelivr.net/gh/orioncactus/'
               'pretendard@v1.3.9/dist/web/variable/pretendardvariable-dynamic-subset.min.css">')


# ---- 웹 전용 조각 (메일은 인라인 style이 필요해서 위의 _spread_badges 등을 그대로 쓴다) ----
def _w_dir(pct):
    """등락 문자열 → (방향 클래스, 기호, 절대값 문구). 한국식: 상승 빨강 / 하락 파랑."""
    if not pct or pct == "N/A":
        return "flat", "", "—"
    p = str(pct).strip()
    if p.startswith("+"):
        return "up", "▲ ", p.lstrip("+")
    if p.startswith("-") or p.startswith("−"):
        return "down", "▼ ", p.lstrip("-−")
    return "flat", "", p


def _w_chg(pct) -> str:
    cls, sym, txt = _w_dir(pct)
    return f'<span class="chg {cls}">{sym}{esc(txt)}</span>'


def _w_tag(text: str, stale: bool = False) -> str:
    if not text:
        return ""
    return f'<span class="tag{" stale" if stale else ""}">{esc(text)}</span>'


def _w_spread_badges(spreads: dict) -> str:
    """헤드라인 배지 — 중국-서방 배수가 맨 앞 (사업 성립을 가르는 지표)."""
    out = ""

    def pill(txt, cls):
        return f'<span class="pill {cls}">{esc(txt)}</span>'

    x = spreads.get("중서괴리")
    if x:
        out += pill(f"중국-서방 {x['x']:.2f}배", "up")
    tc = spreads.get("목표원가")
    if tc:
        for mk in tc["markets"]:
            ok = [(r, r["cells"][mk["id"]]) for r in tc["rows"]
                  if r["cells"][mk["id"]]["ok"] and not r["cells"][mk["id"]]["ref"]]
            if not ok:
                continue
            r, c = max(ok, key=lambda x: x[1]["cap"])
            out += pill(f"목표 가공비 {mk['label']}·{r['label']} {_usd(c['cap'])}/kg-WO3"
                        + (f" ({c['stale']})" if c["stale"] else ""),
                        "flat" if c["stale"] else "ok" if c["cap"] > 0 else "up")
    r = spreads.get("재생가격비")
    if r:
        out += pill(f"재생품 가격비 {r['pct']:.1f}%", "flat")
    return out


def _w_price_rows(price_data: dict, folded: bool = False) -> str:
    rows, cur = "", None
    dash = '<span class="sub">—</span>'
    for r in price_data.get("spot", []):
        if (r.get("grp") in _W_FOLD_GRPS) != folded:
            continue
        if r.get("grp") != cur:
            cur = r.get("grp")
            rows += f'<tr class="grp"><td colspan="4">{esc(cur)}</td></tr>'

        ok  = r.get("status") == "OK"
        tag = _w_tag(r.get("basis"), r.get("delayed")) if ok else '<span class="tag fail">수집실패</span>'
        pct = r.get("change_pct", "N/A") if ok else "N/A"

        if ok:
            nd       = 2 if (r["unit"].startswith("USD/kg") or r["unit"] == "USD/mtu") else 0
            unit_txt = ("USD/kg · WO3 1%당" if r.get("per_wo3") else r["unit"]) + (f' · €{r["eur_orig"]:,.2f}' if r.get("eur_orig") else "")
            price = (f'<div class="num">{_fmt(r["usd_excl"], "$", nd)}</div>'
                     f'<div class="sub">{esc(unit_txt)}</div>')
            if r.get("usd_kg_wo3"):
                conv = (f'<div class="num">${r["usd_kg_wo3"]:,.2f}</div>'
                        f'<div class="sub">/kg-WO3</div>')
            elif r.get("usd_metal"):
                conv = (f'<div class="num">{_fmt(r["usd_metal"], "$")}</div>'
                        f'<div class="sub">{esc(r.get("metal_label"))} 환산</div>')
            else:
                conv = dash
        else:
            price, conv = dash, dash

        grade = f'<div class="sub grade">{esc(r["wo3_note"])}</div>' if r.get("wo3_note") else ""
        rows += f"""
        <tr>
          <td><div class="nm">{esc(r.get('name'))}{tag}</div>
              <div class="sub">{esc(r.get('name_en', ''))}</div>{grade}</td>
          <td class="r">{price}</td>
          <td class="r">{conv}</td>
          <td class="r">{_w_chg(pct)}</td>
        </tr>"""
    return rows


def _w_waterfall(tc: dict) -> str:
    """판매가에서 원료비·마진을 차례로 깎아 목표 가공비가 남는 과정 (모션). 값은 아래 표와 같다."""
    items = []
    for mk in tc["markets"]:
        for r in tc["rows"]:
            c = r["cells"][mk["id"]]
            if c["ok"]:
                items.append({"id": f"{r['slug']}_{mk['id']}", "name": f"{mk['label']} · {r['label']}",
                              "sale": mk["sale"], "saleNote": mk["sale_note"],
                              "co": c["co"], "coNote": c["co_desc"], "capWo": c["cap_wo_co"],
                              "feed": c["feed_cost"], "feedNote": c["desc"],
                              "margin": c["margin_amt"], "cap": c["cap"], "stale": c["stale"], "ref": c["ref"]})
    if not items:
        return ""
    first = next((i for i, x in enumerate(items) if x["id"] == "insert_cn"), 0)
    btns = "".join(f'<button type="button" aria-pressed="{"true" if i == first else "false"}">'
                   f'{esc(x["name"])}</button>' for i, x in enumerate(items))
    js = (_WF_JS.replace("__FIRST__", str(first))
          .replace("__ITEMS__", json.dumps(items, ensure_ascii=False).replace("<", "\\u003c")))
    return f"""
    <div class="stack panel wf" id="wf">
      <div class="wf-h"><div class="mx-title">목표 가공비
        <span>$/kg-WO3 · 이 금액 안에서 가공하면 마진 {tc['margin']*100:.0f}% 확보 · 잠정 전제</span></div>
        <button type="button" class="more wf-re">다시 재생</button></div>
      <div class="wf-tabs" role="group" aria-label="시장과 원료 선택">{btns}</div>
      <div class="wf-plot" aria-live="polite"></div>
      <p class="wf-f"></p>
    </div>
    <script>{js}</script>"""


def _w_spread_table(spreads: dict) -> str:
    """목표 가공비 매트릭스 (원료 × 판매 시나리오) + 핵심 지표.
    전제값을 표 바로 아래에 매번 찍는다 — 숫자만 떼어가지 못하게."""
    tc  = spreads.get("목표원가")
    out = ""

    if tc:
        mks = tc["markets"]
        heads = "".join(
            f'<th class="r">{esc(mk["label"])}<div class="sub">판매 '
            f'{("$" + format(mk["sale"], ",.2f")) if mk["sale"] else "—"}</div></th>'
            for mk in mks)
        body = ""
        for r in tc["rows"]:
            cells = ""
            for mk in mks:
                c = r["cells"][mk["id"]]
                if not c["ok"]:
                    cells += f'<td class="r"><span class="sub">{esc(c["why"])}</span></td>'
                    continue
                clr = "" if c["stale"] else "good" if c["cap"] > 0 else "bad"
                tag = _w_tag(c["stale"], True) if c["stale"] else ""
                cells += (f'<td class="r"><div class="num {clr}">{tag} {_usd(c["cap"])}</div>'
                          f'<div class="sub">원료비 ${c["feed_cost"]:,.2f} = {esc(c["desc"])}</div>'
                          f'<div class="sub">{esc(c["src"])}</div>'
                          + (f'<div class="sub">코발트 판매 ${c["co"]:,.2f} 포함 · 제외 시 {_usd(c["cap_wo_co"])}</div>'
                             if c["co"] else "") + "</td>")
            body += f"""
        <tr>
          <td><div class="nm">{esc(r['label'])}</div>
              <div class="sub">{esc(r['note'])}</div></td>
          {cells}
        </tr>"""
        prem = (f" · 서방 판매가 = 로테르담 APT(함유 WO3 1kg) {tc['prem']:+.2f}(중국 WO3와 APT 가격 차이)"
                if tc.get("prem") else "")
        out += f"""
    <div class="tbl panel">
      <div class="mx-title">목표 가공비 상세
        <span>$/kg-WO3 · CAPEX+OPEX 포함</span></div>
      <table class="px wide {'c2' if len(mks) == 2 else 'c3'}">
        <thead><tr><th>원료</th>{heads}</tr></thead>
        <tbody>{body}</tbody>
      </table>
    </div>
    <p class="note">
      목표 가공비 = 매출 − 원료 매입가 − 매출×마진 (코발트 회수까지 포함한 CAPEX+OPEX) · 시장별 계산(그 시장 원료를 사서 그 시장에 판매.
      중국 원료→서방 판매는 수출통제로 제외)<br>
      원료 매입가 = 원료 단가 ÷ (WO3 환산 함량 × 회수율) · 함유 WO3 기준 원료는 WO3 1kg 가격 ÷ 회수율<br>
      {esc(tc['co_note'])}<br>
      WO3 환산 함량 = 함유 W ÷ 0.793. 초경은 WO3가 아닌 WC라서 환산하면 100%를 넘을 수 있음<br>
      <b>잠정 전제</b> — 회수율 {tc['recovery']*100:.0f}%(문헌: 화학공정 약 97%) ·
      마진 {tc['margin']*100:.0f}%(재무팀 확인 전) · 인서트 WO3 환산 100.9%(W 80% ÷ 0.793, 문헌 W '80% 이상', 실거래는 분석치 정산) ·
      서방 정광 지불률 {tc['payable']*100:.0f}%(서방 장기계약 75~85%){prem}</p>"""

    rows = ""
    x = spreads.get("중서괴리")
    if x:
        rows += f"""
        <tr><td><div class="nm">중국-서방 배수</div>
          <div class="sub">{esc(x['desc'])}</div>
          <div class="sub">{esc(x['note'])}</div></td>
          <td class="big bad">{x['x']:.2f}배</td></tr>"""
    r = spreads.get("재생가격비")
    if r:
        rows += f"""
        <tr><td><div class="nm">재생품 가격비</div>
          <div class="sub">{esc(r['desc'])}</div></td>
          <td class="big">{r['pct']:.1f}%</td></tr>"""
    if rows:
        out += f"""
    <div class="stack tbl panel">
      <table class="px kv"><tbody>{rows}</tbody></table>
    </div>"""
    return out


_WEATHER_JS = """
const spots = __SPOTS__;
// 날씨 코드 -> [심각도, 문구]. 시간 구간 안에서 가장 심한 날씨를 대표로 쓴다.
const KIND = c => c === 0 ? [0, "맑음"]
  : c <= 2 ? [1, "구름 조금"]
  : c === 3 ? [2, "흐림"]
  : (c === 45 || c === 48) ? [3, "안개"]
  : ((c >= 71 && c <= 77) || c === 85 || c === 86) ? [6, "눈"]
  : c >= 95 ? [7, "뇌우"]
  : [5, "비"];
const pick = (codes, a, b) => {
  let best = [-1, "—"];
  for (let h = a; h < b; h++) {
    if (codes[h] == null) continue;
    const k = KIND(codes[h]);
    if (k[0] > best[0]) best = k;
  }
  return best[1];
};

Promise.all(spots.map(s =>
  fetch("https://api.open-meteo.com/v1/forecast?latitude=" + s.lat
      + "&longitude=" + s.lon
      + "&hourly=weather_code"
      + "&daily=temperature_2m_max,temperature_2m_min"
      + "&timezone=Asia%2FSeoul&forecast_days=1")
    .then(r => r.json())
    .then(d => {
      const w = d.hourly.weather_code, dy = d.daily;
      const am = pick(w, 6, 12), pm = pick(w, 12, 18);
      const sky = am === pm ? "종일 " + am : "오전 " + am + " · 오후 " + pm;
      return '<span class="chip glass"><b>' + s.name + '</b><span class="t">'
           + Math.round(dy.temperature_2m_min[0]) + "\\u00B0 / "
           + Math.round(dy.temperature_2m_max[0]) + "\\u00B0</span><i>"
           + sky + "</i></span>";
    })
    .catch(() => '<span class="chip glass"><b>' + s.name + '</b><i>—</i></span>')
)).then(h => { document.getElementById('wx').innerHTML = h.join(''); });
"""

_WF_JS = """
(function() {
  const X = __ITEMS__, box = document.getElementById('wf');
  const plot = box.querySelector('.wf-plot'), foot = box.querySelector('.wf-f');
  const tabs = [...box.querySelectorAll('.wf-tabs button')];
  const usd = v => (v < 0 ? '-$' : '$') + Math.abs(v).toFixed(2);
  let cur = __FIRST__;
  function draw(play) {
    const d = X[cur], T = d.sale + d.co, a = T - d.feed, lo = Math.min(0, a, d.cap), span = T - lo;
    const pos = v => (v - lo) / span * 100;
    const pct = v => (v / T * 100).toFixed(1) + '%';
    // [종류, 이름, 설명, 시작, 끝, 표시값, 다음 막대로 잇는 위치]
    const rows = [
      ['sale', 'WO3 판매', d.saleNote, 0, d.sale, usd(d.sale), d.sale],
      ...(d.co ? [['sale', '코발트 판매', d.coNote, d.sale, T, '+' + usd(d.co), T]] : []),
      ['feed', '원료비', d.feedNote, a, T, '−' + usd(d.feed), a],
      ['marg', '요구 마진', '매출의 ' + pct(d.margin), d.cap, a, '−' + usd(d.margin), d.cap],
      [d.cap < 0 ? 'loss' : 'cap', '목표 가공비', d.cap < 0 ? '매출 초과' : '매출의 ' + pct(d.cap),
       Math.min(0, d.cap), Math.max(0, d.cap), usd(d.cap), null]
    ];
    plot.className = 'wf-plot' + (d.stale ? ' stale' : '') + (play ? ' play' : '');
    plot.innerHTML = rows.map((r, i) =>
      '<div class="wf-r ' + r[0] + '" style="--i:' + i + '"><div class="wf-l"><b>' + r[1] + '</b><span>' + r[2]
      + '</span></div><div class="wf-t"><i style="left:' + pos(r[3]) + '%;width:' + (pos(r[4]) - pos(r[3])) + '%"></i>'
      + (r[6] === null ? '' : '<u style="left:' + pos(r[6]) + '%"></u>')
      + '</div><div class="wf-v">' + r[5] + '</div></div>').join('');
    foot.textContent = d.stale
      ? '참고용: ' + d.stale + (d.ref ? '. 톤 단위 조달가와 다를 수 있습니다.' : d.stale.startsWith('원료가')
          ? ' 기준이라 오늘 판매가와 시점이 다릅니다.' : '.')
      : d.cap < 0 ? '원료비와 마진만으로 매출을 넘어 가공비로 쓸 금액이 없습니다.'
      : '가공비를 kg당 ' + usd(d.cap) + ' 이하로 맞추면 요구 마진이 남습니다.';
    if (d.co) foot.textContent += ' 코발트를 팔지 않으면 ' + usd(d.capWo) + '입니다.';
    tabs.forEach((b, i) => b.setAttribute('aria-pressed', i === cur));
  }
  tabs.forEach((b, i) => b.onclick = () => { cur = i; draw(true); });
  box.querySelector('.wf-re').onclick = () => { draw(false); void plot.offsetWidth; draw(true); };
  draw(false);
  if ('IntersectionObserver' in window) {
    const io = new IntersectionObserver(e => {
      if (e.some(x => x.isIntersecting)) { io.disconnect(); draw(true); }
    }, { threshold: .4 });
    io.observe(plot);
  }
})();
"""

_CHART_JS = """
(function() {
  const D = __CD__;
  const css = getComputedStyle(document.documentElement);
  const INK = css.getPropertyValue('--ink').trim() || '#1c1917';
  Chart.defaults.font.family = css.getPropertyValue('--font').trim();
  Chart.defaults.color = css.getPropertyValue('--ink-3').trim();
  const solid = D.labels.length > 20 ? 0 : 3;
  const ds = (label, data, color) => ({
    label, data, borderColor: color, backgroundColor: color,
    tension: .3,
    borderWidth: 2.25, pointRadius: solid, pointHoverRadius: 5, spanGaps: false
  });
  // 선 오른쪽 끝에 최신 수치를 적는다 (겹치면 위아래로 벌림)
  const endLabels = (full, named) => ({ id: 'endLabels', afterDatasetsDraw(ch) {
    const g = ch.ctx, A = ch.chartArea, L = [];
    ch.data.datasets.forEach((d, i) => {
      let k = d.data.length - 1;
      while (k >= 0 && d.data[k] == null) k--;
      if (k < 0) return;
      const p = ch.getDatasetMeta(i).data[k];
      L.push({ x: p.x, y0: p.y, y: p.y, c: d.borderColor,
               t: (named ? d.label + ' ' : '') + full(d.data[k]) });
    });
    L.sort((a, b) => a.y - b.y);
    const H = 15, lo = A.top + 4, hi = A.bottom - 2;
    L.forEach((l, i) => { l.y = Math.max(l.y, i ? L[i-1].y + H : lo); });
    for (let i = L.length - 1; i >= 0; i--)
      L[i].y = Math.min(L[i].y, i === L.length - 1 ? hi : L[i+1].y - H);
    g.save();
    g.font = '700 12px ' + Chart.defaults.font.family; g.textBaseline = 'middle';
    L.forEach(l => {
      g.fillStyle = g.strokeStyle = l.c;
      g.beginPath(); g.arc(l.x, l.y0, 3.5, 0, 7); g.fill();
      g.beginPath(); g.moveTo(l.x + 4, l.y0); g.lineTo(A.right + 9, l.y); g.stroke();
      g.fillStyle = INK; g.fillText(l.t, A.right + 12, l.y);
    });
    g.restore();
  }});
  const opts = (fmt, pad) => ({
    responsive: true, maintainAspectRatio: false, layout: { padding: { right: pad, top: 6 } },
    interaction: { mode: 'index', intersect: false },
    plugins: {
      legend: { display: false },          // 선 끝에 이름과 수치가 있다
      tooltip: { padding: 10, cornerRadius: 10,
        callbacks: { label: c => c.dataset.label + ': '
        + (c.parsed.y == null ? '—' : fmt(c.parsed.y)) } }
    },
    scales: {
      y: { grid: { color: 'rgba(128,140,160,.16)' }, border: { display: false },
           ticks: { maxTicksLimit: 5, font: { size: 11 }, callback: v => fmt(v) } },
      x: { grid: { display: false },
           ticks: { maxRotation: 0, autoSkipPadding: 28, maxTicksLimit: 7, font: { size: 11 } } }
    }
  });
  const money = v => '$' + (v >= 1000 ? (v/1000).toFixed(1).replace(/\\.0$/, '') + 'k' : v.toFixed(0));
  const full = v => '$' + Math.round(v).toLocaleString('en-US');
  const usd  = v => (v < 0 ? '-$' : '$') + Math.abs(v).toFixed(Math.abs(v) < 10 && v % 1 ? 1 : 0);
  const usd2 = v => (v < 0 ? '-$' : '$') + Math.abs(v).toFixed(2);
  const draw = (id, sets, fmt, lab, named) => {
    const el = document.getElementById(id);
    if (!el) return;
    const g = el.getContext('2d');
    g.font = '700 12px ' + Chart.defaults.font.family;
    const w = Math.max(0, ...sets.map(d => {
      const v = d.data.filter(x => x != null).pop();
      return v == null ? 0 : g.measureText((named ? d.label + ' ' : '') + lab(v)).width;
    }));
    const o = opts(fmt, w + 20);
    o.plugins.tooltip.callbacks.label = c => c.dataset.label + ': ' + (c.parsed.y == null ? '-' : lab(c.parsed.y));
    new Chart(el, { type:'line', data:{ labels: D.labels, datasets: sets },
                    options: o, plugins: [endLabels(lab, named)] });
  };
  draw('ch_wo3', [ds('WO3', D.wo3, '#c2570c')], money, full, false);
  draw('ch_apt', [
    ds('로테르담', D.apt_rott_t, '#2f6bff'),
    ds('중국',     D.apt_cn,     '#c2570c')
  ], money, full, true);
  const tc = m => [
    ds('슬러지', D['tc_sludge_' + m], '#0f9d76'),
    ds('인서트', D['tc_insert_' + m], '#f59e0b'),
    ds('정광',   D['tc_conc_' + m],   '#2f6bff')
  ];
  draw('ch_tc_cn',   tc('cn'),   usd, usd2, true);
  draw('ch_tc_west', tc('west'), usd, usd2, true);
})();
"""

_CSV_JS = """
function dlCsv() {
  const H = ['날짜','WO3_USDt','중국APT_USDt','로테르담APT_USDmtu',
             '연삭슬러지_USDkg','폐CNC_USDkg','폐볼치_USDkg','정광65_USDt',
             '신품WC_USDkg','재생WC_USDkg','황산코발트_USDt',
             '중국서방_배수','재생품가격비_%',
             '유럽인서트_USDkg','독일슬러지_USDkg',
             '목표가공비_중국_슬러지','목표가공비_중국_인서트','목표가공비_중국_정광',
             '목표가공비_서방_슬러지','목표가공비_서방_인서트','목표가공비_서방_정광','USD/CNY'];
  const K = ['date','wo3','apt_cn','apt_rott','scrap_sludge','scrap_cnc','scrap_ball','conc65',
             'wc_new','wc_regen','co_sulph','cn_west_x','regen_ratio',
             'scrap_ins_eu','scrap_slg_eu',
             'tc_sludge_cn','tc_insert_cn','tc_conc_cn',
             'tc_sludge_west','tc_insert_west','tc_conc_west','usd_cny'];
  fetch('__DATA__').then(r => r.json()).then(rows => {
    const csv = '\\uFEFF' + [H.join(',')]
      .concat(rows.map(r => K.map(k => (r[k] == null ? '' : r[k])).join(','))).join('\\n');
    const a = document.createElement('a');
    a.href = URL.createObjectURL(new Blob([csv], {type:'text/csv;charset=utf-8'}));
    a.download = 'trdb_prices.csv';
    a.click();
  }).catch(() => alert('시세 데이터를 불러오지 못했습니다.'));
}
"""


def build_price_web(price_data, usd_cny, hist, data_path="data/prices.json") -> str:
    if not price_data:
        return ""
    today   = now_kst().strftime("%Y.%m.%d")
    spreads = compute_spreads(price_data)

    extras = price_data.get("extras") or {}
    ex_rows = ""
    cur = None
    for grp, en, ko in LIST_EXTRAS:
        d = extras.get(en)
        if not d:
            continue
        if grp != cur:
            cur = grp
            ex_rows += f'<tr class="grp"><td colspan="3">{esc(grp)}</td></tr>'
        ex_rows += f"""
        <tr>
          <td><div class="nm">{esc(ko)}</div><div class="sub">{esc(en)}</div></td>
          <td class="r"><div class="num">{d['low']:,.2f} ~ {d['high']:,.2f}</div></td>
          <td class="r"><span class="sub">{esc(d['unit'])}</span></td>
        </tr>"""

    n_extra = sum(1 for _, en, _ in LIST_EXTRAS if en in extras)
    extras_block = f"""
      <details class="fold-sec">
        <summary class="more">나머지 품목 {n_extra}건 보기</summary>
        <div class="fold tbl panel"><table class="px wide c2"><tbody>{ex_rows}</tbody></table></div>
      </details>""" if ex_rows else ""

    # 추이 그래프 기간: 최근 3개월 (날짜 기준, 결측일이 있어도 기간이 줄지 않게)
    cut = (now_kst().date() - timedelta(days=CHART_DAYS)).isoformat()
    recent = [h for h in (hist or []) if h.get("date", "") >= cut]
    n = len(recent)
    CD = {"labels": [h["date"][5:] for h in recent]}
    for k in ("wo3", "apt_cn"):
        CD[k] = [h.get(k) for h in recent]
    # 로테르담 APT 는 $/mtu 고시 → 중국 내수와 같은 축에 놓으려고 USD/t 로 환산
    CD["apt_rott_t"] = [round(h["apt_rott"] * MTU_PER_T) if h.get("apt_rott") else None for h in recent]
    for k in ("tc_sludge_cn", "tc_insert_cn", "tc_conc_cn", "tc_sludge_west", "tc_insert_west", "tc_conc_west"):
        CD[k] = [h.get(k) for h in recent]

    def canvas(title, sub, *parts):
        """parts: (canvas id, 소제목). 2개면 카드 안에서 위아래로 나눈다."""
        cvs = "".join((f'<div class="cv-t">{t}</div>' if t else "")
                      + f'<div class="cv{" half" if len(parts) > 1 else ""}"><canvas id="{cid}"></canvas></div>'
                      for cid, t in parts)
        return f"""
      <div class="chart panel">
        <h3>{title}</h3>
        <p class="sec-s">{sub}</p>
        {cvs}
      </div>"""

    note = ("데이터가 하루치입니다. 며칠 누적되면 추세가 보입니다."
            if n < 3 else f"최근 3개월({n}일) · 2026-12-31부터 KOMIS 기준")

    charts = f"""
      <h3 class="sub-h">추이</h3>
      <p class="sec-s">{note}</p>
      <div class="charts">
      {canvas("WO3 산화텅스텐", "USD/t · 중국 내수", ("ch_wo3", ""))}
      {canvas("APT", f"USD/t · 로테르담은 $/mtu × {MTU_PER_T} 환산", ("ch_apt", ""))}
      {canvas("목표 가공비 · 시장별", "$/kg-WO3 · 스크랩은 코발트 판매 포함 · 잠정 전제",
              ("ch_tc_cn", "중국 내수"), ("ch_tc_west", "서방"))}
      </div>
      <script src="https://cdn.jsdelivr.net/npm/chart.js@4.4.1/dist/chart.umd.min.js"></script>
      <script>{_CHART_JS.replace("__CD__", json.dumps(CD, ensure_ascii=False))}</script>"""

    thead = ('<thead><tr><th>품목</th><th class="r">고시가</th>'
             '<th class="r">WO3 환산</th><th class="r">등락</th></tr></thead>')
    n_fail = sum(1 for r in price_data.get("spot", [])
                 if r.get("grp") in _W_FOLD_GRPS and r.get("status") != "OK")
    fail_txt = f' <span class="tag fail">수집실패 {n_fail}건</span>' if n_fail else ""
    tc, detail = spreads.get("목표원가"), _w_spread_table(spreads)
    if detail:
        detail = f"""<details class="fold-sec">
      <summary class="more">목표 가공비 상세 · 중국-서방 배수 · 재생품 가격비 보기</summary>
      <div class="fold">{detail}</div>
    </details>"""

    return f"""
  <section class="sec" id="price">
    <h2 class="sec-h">텅스텐 시세</h2>
    <p class="sec-s">{today} · 출처: 한국광해광업공단 KOMIS(중국 수출가 USD) · SMM 공개가·무료 기사 · 품목 옆 태그가 시세 기준일 · WO3 환산은 회수율 미반영 이론치</p>
    <div class="row">
      <div>{_w_spread_badges(spreads) or '&nbsp;'}</div>
      <button class="btn glass" onclick="dlCsv()">CSV 받기</button>
    </div>
    <div class="tbl panel">
      <table class="px wide c3">
        {thead}
        <tbody>{_w_price_rows(price_data)}</tbody>
      </table>
    </div>
    <details class="fold-sec">
      <summary class="more">원료 · 참고 · 동반금속 시세 보기{fail_txt}</summary>
      <div class="fold">
        <div class="tbl panel"><table class="px wide c3">{thead}
          <tbody>{_w_price_rows(price_data, True)}</tbody></table></div>
        {extras_block}
      </div>
    </details>
    {charts}
    {_w_waterfall(tc) if tc else ""}
    {detail}
  </section>
  <script>{_CSV_JS.replace("__DATA__", data_path)}</script>"""


def build_web(data, price_data=None, usd_cny=7.15, hist=None, in_archive=False):
    today        = now_kst().strftime("%Y년 %m월 %d일")
    archive_href = "index.html" if in_archive else "archive/index.html"
    data_path    = "../data/prices.json" if in_archive else "data/prices.json"
    price_web    = build_price_web(price_data, usd_cny, hist or [], data_path)

    by_tag = {}
    for a in data.get("articles", []):
        by_tag.setdefault(a.get("tag", "기타"), []).append(a)

    def card(a, compact=False):
        url    = esc(a.get("real_url") or a.get("link", ""))
        region = (f'<span class="region">{esc(a.get("region", ""))}</span>'
                  if a.get("region") else "")
        summ   = (f'<p class="sum">{esc(a.get("summary", ""))}</p>'
                  if a.get("summary") else "")
        also   = a.get("also") or []
        if also:
            links = ", ".join(f'<a href="{esc(x.get("link", ""))}" target="_blank" rel="noopener">'
                              f'{esc(x.get("source", "") or "링크")}</a>' for x in also[:6])
            summ += f'<p class="also">같은 소식: {links}</p>'
        if a.get("repeat"):
            region = '<span class="region rep">이전 보도 후속</span>' + region
        return f"""
        <article class="card glass{' compact' if compact else ''}">
          <div class="meta">{region}<span>{esc(a.get('source', ''))} · {esc(a.get('date', ''))}</span></div>
          <a class="ttl" href="{url}" target="_blank" rel="noopener">{esc(a.get('title', ''))}</a>
          {summ}
        </article>"""

    sections = ""
    for tag in TAG_ORDER:
        arts = by_tag.get(tag)
        if not arts:
            continue
        head, rest = arts[:3], arts[3:]
        rest_html = ""
        if rest:
            rest_html = f"""
            <details>
              <summary class="more">나머지 {len(rest)}건 보기</summary>
              <div class="fold">{''.join(card(a, True) for a in rest)}</div>
            </details>"""
        sections += f"""
        <h3 class="grp-h">{esc(tag)}<em>{len(arts)}</em></h3>
        {''.join(card(a) for a in head)}{rest_html}"""

    trends = ""
    for t in data.get("trends", []):
        trends += f"""
        <div class="trend panel">
          <h3>{esc(t.get('title', ''))}</h3>
          <p>{esc(t.get('body', ''))}</p>
        </div>"""

    insights = "".join(f"<li>{esc(ins)}</li>" for ins in data.get("insights", []))

    weather_js = _WEATHER_JS.replace("__SPOTS__", json.dumps(WEATHER_SPOTS, ensure_ascii=False))
    jump = ('<a href="#price">시세</a>' if price_web else "") + \
           '<a href="#news">기사</a><a href="#trends">흐름</a><a href="#insights">시사점</a>'

    return f"""<!DOCTYPE html>
<html lang="ko"><head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width,initial-scale=1,viewport-fit=cover">
<meta name="robots" content="noindex,nofollow">
{_HEAD_FONTS}
<title>Tungsten Recycling Daily Brief — {today}</title>
<style>{_WEB_CSS}</style></head><body>

<header class="top glass">
  <a class="brand" href="#top">TRDB</a>
  <nav class="jump" aria-label="섹션 이동">{jump}</nav>
  <a class="arch" href="{archive_href}">아카이브</a>
</header>

<div class="hero" id="top">
  <h1>Tungsten Recycling<br>Daily Brief</h1>
  <p class="date">{today}</p>
  <div id="wx" class="wx"><span class="chip glass">날씨 불러오는 중…</span></div>
</div>

<main class="wrap">
  {price_web}

  <section class="sec" id="news">
    <h2 class="sec-h">분야별 기사</h2>
    <p class="sec-s">분야별 상위 3건 표시 · 4번째부터는 펼쳐서 확인</p>
    {sections or '<p class="empty">오늘은 선별된 기사가 없습니다.</p>'}
  </section>

  <section class="sec" id="trends">
    <h2 class="sec-h bare">오늘의 산업 흐름</h2>
    {trends}
  </section>

  <section class="sec" id="insights">
    <h2 class="sec-h bare">리사이클링 사업자 관점 시사점</h2>
    <div class="insights panel"><ul>{insights}</ul></div>
  </section>

  <footer class="foot">
    Tungsten Recycling Daily Brief · {today}<br>
    시세 출처: 한국광해광업공단 KOMIS(komis.or.kr) · SMM(metal.com) 공개가·무료 기사 · vhm-hartmetall.de · WO3 환산은 회수율 미반영<br>
    &copy; Ben Seo · SungEel HiTech
  </footer>
</main>

<script>{weather_js}</script>
</body></html>"""


# ============================================================
# 아카이브
# ============================================================
_ARCHIVE_JS = """
const DATES = __DATES__;
const SET   = new Set(DATES);
let cur;
const pad = n => String(n).padStart(2, '0');
const ym  = d => d.getFullYear() + '-' + pad(d.getMonth() + 1);
function render() {
  const y = cur.getFullYear(), m = cur.getMonth();
  const first = new Date(y, m, 1).getDay();
  const days  = new Date(y, m + 1, 0).getDate();
  let cells = '';
  for (let i = 0; i < first; i++) cells += '<span></span>';
  for (let d = 1; d <= days; d++) {
    const key = y + '-' + pad(m + 1) + '-' + pad(d);
    cells += SET.has(key)
      ? '<a class="on" href="' + key + '.html">' + d + '</a>'
      : '<span class="off">' + d + '</span>';
  }
  document.getElementById('cal').innerHTML = cells;
  document.getElementById('label').textContent = y + '년 ' + (m + 1) + '월';
  document.getElementById('prev').disabled = ym(cur) <= DATES[DATES.length-1].slice(0,7);
  document.getElementById('next').disabled = ym(cur) >= DATES[0].slice(0,7);
}
function move(n) { cur = new Date(cur.getFullYear(), cur.getMonth() + n, 1); render(); }
(function () {
  const latest = DATES[0] || new Date().toISOString().slice(0, 10);
  cur = new Date(+latest.slice(0,4), +latest.slice(5,7) - 1, 1);
  render();
})();
"""

_ARCHIVE_CSS = _WEB_CSS + """
  .top.slim,.hero.slim{max-width:560px}
  .hero.slim{padding-top:40px}
  .hero.slim h1{font-size:clamp(30px,6vw,44px)}
  .cal-card{padding:22px;border-radius:var(--r-lg);margin-top:26px}
  .cal-nav{display:flex;align-items:center;justify-content:space-between;margin-bottom:18px}
  .cal-nav b{font-size:17px;font-weight:700;letter-spacing:-.02em}
  .cal-nav button{width:38px;height:38px;border-radius:50%;border:1px solid var(--edge);
        background:var(--glass-strong);color:var(--ink);font-size:19px;line-height:1;
        cursor:pointer;transition:transform .15s}
  .cal-nav button:active{transform:scale(.94)}
  .cal-nav button:disabled{opacity:.3;cursor:default}
  .wd,#cal{display:grid;grid-template-columns:repeat(7,1fr);gap:6px}
  .wd span{text-align:center;font-size:12px;color:var(--ink-3);font-weight:650;padding-bottom:6px}
  #cal a,#cal span{display:flex;align-items:center;justify-content:center;height:42px;
        border-radius:12px;font-size:14px;font-variant-numeric:tabular-nums}
  #cal a.on{background:var(--accent);color:var(--accent-ink);font-weight:700;
        transition:transform .15s,filter .2s}
  #cal a.on:hover{transform:translateY(-1px);filter:brightness(1.1)}
  #cal span.off{color:var(--ink-3);opacity:.4}
  .all{margin-top:22px}
  .dates{margin-top:12px}
  .dates a{display:inline-block;padding:7px 13px;margin:0 6px 7px 0;border-radius:999px;
        font-size:12.5px;font-weight:600;color:var(--ink-2);font-variant-numeric:tabular-nums}
  .dates a:hover{color:var(--accent)}
  .back{display:inline-block;margin-top:22px;font-size:13px;font-weight:650;color:var(--accent)}
"""


def build_archive_index():
    files = sorted(glob.glob("docs/archive/*.html"), reverse=True)
    dates = [os.path.basename(f)[:-5] for f in files
             if os.path.basename(f) != "index.html"]
    dates = sorted([d for d in dates if re.match(r"\d{4}-\d{2}-\d{2}$", d)],
                   reverse=True)

    if dates:
        links = "".join(f'<a class="glass" href="{d}.html">{d}</a>' for d in dates)
        cal_block = f"""
  <div class="cal-card glass">
    <div class="cal-nav">
      <button id="prev" onclick="move(-1)" aria-label="이전 달">&lsaquo;</button>
      <b id="label"></b>
      <button id="next" onclick="move(1)" aria-label="다음 달">&rsaquo;</button>
    </div>
    <div class="wd"><span>일</span><span>월</span><span>화</span><span>수</span>
      <span>목</span><span>금</span><span>토</span></div>
    <div id="cal"></div>
  </div>
  <details class="all">
    <summary class="more">전체 목록 {len(dates)}건</summary>
    <div class="dates">{links}</div>
  </details>
  <script>{_ARCHIVE_JS.replace("__DATES__", json.dumps(dates))}</script>"""
    else:
        cal_block = '<p class="empty">아직 없습니다.</p>'

    html = f"""<!DOCTYPE html><html lang="ko"><head>
<meta charset="UTF-8"><meta name="viewport" content="width=device-width,initial-scale=1,viewport-fit=cover">
<meta name="robots" content="noindex,nofollow">
{_HEAD_FONTS}
<title>TRDB 아카이브</title>
<style>{_ARCHIVE_CSS}</style></head><body>
<header class="top slim glass">
  <a class="brand" href="../index.html">TRDB</a>
  <nav class="jump"></nav>
  <a class="arch" href="../index.html">오늘 브리핑</a>
</header>
<div class="hero slim">
  <h1>TRDB<br>아카이브</h1>
  <p class="date">총 {len(dates)}건</p>
</div>
<main class="wrap narrow">
  {cal_block}
</main></body></html>"""

    with open("docs/archive/index.html", "w", encoding="utf-8") as f:
        f.write(html)
    print(f"  아카이브 인덱스: {len(dates)}건")


# ============================================================
# 이메일
# ============================================================
_EF = "font-family:'Pretendard','Malgun Gothic','Apple SD Gothic Neo',Arial,sans-serif;"
_E_INK, _E_INK2, _E_INK3, _E_ACC, _E_LINE = "#1c1917", "#44403c", "#78716c", "#b45309", "#e7e5e4"


def _email_sec(title: str, sub: str = "") -> str:
    """메일 섹션 제목 (왼쪽 막대 + 제목). 표 기반이라 Outlook에서도 같게 보인다."""
    sub_html = (f'<span style="font-size:12px;font-weight:400;color:{_E_INK3};">'
                f'&nbsp;&nbsp;{esc(sub)}</span>' if sub else "")
    return f"""
  <tr><td style="padding:30px 30px 12px;">
    <table cellpadding="0" cellspacing="0" border="0"><tr>
      <td width="4" bgcolor="{_E_ACC}" style="background-color:{_E_ACC};width:4px;font-size:1px;">&nbsp;</td>
      <td style="padding-left:10px;font-size:16px;font-weight:700;color:{_E_INK};{_EF}">{esc(title)}{sub_html}</td>
    </tr></table>
  </td></tr>"""


def build_email(data, price_data=None, usd_cny=7.15, web_url=""):
    """메일 구성: 시세 → 오늘의 산업 흐름 → 시사점 → 전체 브리프 열기 (BRDB와 같은 구성)."""
    today   = now_kst().strftime("%Y년 %m월 %d일")
    wd      = "월화수목금토일"[now_kst().weekday()]
    spreads = compute_spreads(price_data) if price_data else {}
    arts    = data.get("articles", [])
    trends  = data.get("trends", [])
    preheader = " · ".join(t.get("title", "") for t in trends[:3])[:140]

    # 1) 시세 (판매 제품·벤치마크만. 원료 시세와 목표 가공비는 웹으로 보낸다)
    price_sec = ""
    if price_data:
        price_sec = _email_sec("텅스텐 시세", "KOMIS") + f"""
  <tr>
    <td style="padding:0 22px 6px;">
      <p style="margin:0 0 4px;font-size:12px;color:#64748b;padding:0 6px;{_EF}">
        {now_kst():%Y.%m.%d} · 출처 KOMIS(중국 수출가 USD)·SMM 공개가·기사 · USD/CNY {usd_cny:.2f} ·
        WO3 환산은 회수율 미반영 이론치</p>
      <table width="100%" cellpadding="0" cellspacing="0" border="0"><tr>
        <td style="padding:4px 6px 8px;">{_spread_badges(spreads) or '&nbsp;'}</td></tr></table>
      <table width="100%" cellpadding="0" cellspacing="0" border="0" bgcolor="#ffffff"
             style="font-size:13px;background:#ffffff;border:1px solid #e2e8f0;
                    border-collapse:collapse;">
        <thead><tr bgcolor="#f8fafc" style="background:#f8fafc;">
          <td style="padding:10px 14px;font-size:11px;color:#475569;font-weight:700;
              border-bottom:2px solid #e2e8f0;{_EF}">품목</td>
          <td style="padding:10px 14px;text-align:right;font-size:11px;color:#475569;font-weight:700;
              border-bottom:2px solid #e2e8f0;{_EF}">고시가</td>
          <td style="padding:10px 14px;text-align:right;font-size:11px;color:#475569;font-weight:700;
              border-bottom:2px solid #e2e8f0;{_EF}">WO3 환산</td>
          <td style="padding:10px 14px;text-align:center;font-size:11px;color:#475569;font-weight:700;
              border-bottom:2px solid #e2e8f0;{_EF}">등락</td>
        </tr></thead>
        <tbody>{_price_rows(price_data)}</tbody>
      </table>
      <table width="100%" cellpadding="0" cellspacing="0" border="0" style="margin-top:12px;"><tr>
        <td align="center" bgcolor="#fff7ed" style="background-color:#fff7ed;border:1px solid #fdba74;padding:12px;">
          <a href="{web_url}#price" target="_blank"
             style="font-size:13px;font-weight:700;color:#9a3412;text-decoration:none;{_EF}">원료 시세 · 목표 가공비 자세히 보기 &rarr;</a>
        </td></tr></table>
      <p style="margin:10px 6px 0;color:#94a3b8;font-size:11px;text-align:right;{_EF}">
        목표 가공비는 잠정 전제 기반 · 시세 출처 <b>한국광해광업공단 KOMIS</b> · SMM 공개가·무료 기사(로테르담 APT)</p>
    </td>
  </tr>"""

    # 2) 오늘의 산업 흐름
    tr_html = ""
    for i, t in enumerate(trends):
        sep = f"border-top:1px solid {_E_LINE};" if i else ""
        tr_html += f"""
    <tr><td style="{sep}padding:14px 0;">
      <p style="margin:0 0 6px;font-size:15px;font-weight:700;line-height:1.5;color:{_E_INK};{_EF}">{esc(t.get('title', ''))}</p>
      <p style="margin:0;font-size:14px;line-height:1.7;color:{_E_INK2};{_EF}">{esc(t.get('body', ''))}</p>
    </td></tr>"""
    tr_sec = ""
    if tr_html:
        tr_sec = _email_sec("오늘의 산업 흐름") + f"""
  <tr><td style="padding:0 30px;">
    <table width="100%" cellpadding="0" cellspacing="0" border="0">{tr_html}</table>
  </td></tr>"""

    # 3) 시사점
    ins_html = ""
    for i, ins in enumerate(data.get("insights", [])):
        ins_html += f"""
      <tr>
        <td valign="top" width="26" style="padding:9px 0;font-size:13px;font-weight:700;color:{_E_ACC};{_EF}">{i+1:02d}</td>
        <td style="padding:9px 0;font-size:14px;line-height:1.65;color:{_E_INK};{_EF}">{esc(ins)}</td>
      </tr>"""
    ins_sec = ""
    if ins_html:
        ins_sec = _email_sec("리사이클링 사업자 관점 시사점") + f"""
  <tr><td style="padding:0 30px;">
    <table width="100%" cellpadding="0" cellspacing="0" border="0" bgcolor="#f7f5f2"
           style="background-color:#f7f5f2;border-radius:8px;">
      <tr><td style="padding:8px 18px;">
        <table width="100%" cellpadding="0" cellspacing="0" border="0">{ins_html}</table>
      </td></tr>
    </table>
  </td></tr>"""

    # 4) 전체 브리프 열기 (눈에 띄게)
    by_tag = {}
    for a in arts:
        by_tag[a.get("tag", "")] = by_tag.get(a.get("tag", ""), 0) + 1
    tag_line = " &nbsp;·&nbsp; ".join(f'{esc(t)} <b style="color:#ffffff;">{by_tag[t]}</b>'
                                      for t in TAG_ORDER if by_tag.get(t))
    cta = f"""
  <tr><td style="padding:34px 30px 8px;">
    <table width="100%" cellpadding="0" cellspacing="0" border="0" bgcolor="{_E_INK}"
           style="background-color:{_E_INK};border-radius:12px;">
      <tr><td style="padding:30px 26px 28px;text-align:center;">
        <p style="margin:0 0 6px;font-size:12px;font-weight:700;letter-spacing:2px;color:#fbbf24;{_EF}">
          TODAY'S FULL BRIEF</p>
        <p style="margin:0 0 6px;font-size:19px;font-weight:700;line-height:1.45;color:#ffffff;{_EF}">
          오늘 선별된 기사 {len(arts)}건은 웹에서 확인하세요</p>
        <p style="margin:0 0 22px;font-size:12px;line-height:1.7;color:#a8a29e;{_EF}">{tag_line}</p>
        <table width="100%" cellpadding="0" cellspacing="0" border="0"><tr>
          <td align="center" bgcolor="#fbbf24" style="background-color:#fbbf24;border-radius:10px;">
            <a href="{web_url}" target="_blank"
               style="display:block;padding:20px 12px;font-size:19px;font-weight:800;
                      color:{_E_INK};text-decoration:none;{_EF}">전체 브리프 열기 &rarr;</a>
          </td></tr></table>
        <p style="margin:16px 0 0;font-size:12px;color:#a8a29e;{_EF}">
          주제별 기사 · 원문 링크 · 롱테일 시세 전 품목 · 3개월 추이 · CSV 내려받기</p>
      </td></tr>
    </table>
  </td></tr>"""

    return f"""<!DOCTYPE html>
<html lang="ko">
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width,initial-scale=1.0">
<meta name="color-scheme" content="light only">
<!--[if mso]>
<xml><o:OfficeDocumentSettings><o:AllowPNG/>
<o:PixelsPerInch>96</o:PixelsPerInch></o:OfficeDocumentSettings></xml>
<![endif]-->
<style type="text/css">
  body {{ margin:0; padding:0; background-color:#f0eeeb;
          -webkit-text-size-adjust:100%; -ms-text-size-adjust:100%; }}
  table {{ border-collapse:collapse; mso-table-lspace:0pt; mso-table-rspace:0pt; }}
  a {{ text-decoration:none; }}
  @media only screen and (max-width:620px) {{ .wrap {{ padding:0 !important; }} }}
</style>
</head>
<body style="margin:0;padding:0;background-color:#f0eeeb;">
<div style="display:none;max-height:0;overflow:hidden;opacity:0;">{esc(preheader)}</div>
<table width="100%" cellpadding="0" cellspacing="0" border="0" bgcolor="#f0eeeb" style="background-color:#f0eeeb;">
<tr><td class="wrap" align="center" style="padding:24px 12px;">
<!--[if mso]><table align="center" width="680" cellpadding="0" cellspacing="0" border="0"><tr><td><![endif]-->
<table align="center" width="100%" cellpadding="0" cellspacing="0" border="0" bgcolor="#ffffff"
       style="max-width:680px;margin:0 auto;background-color:#ffffff;border-radius:12px;">

  <tr>
    <td bgcolor="{_E_INK}" style="background-color:{_E_INK};padding:30px 30px 26px;border-radius:12px 12px 0 0;">
      <p style="margin:0 0 8px;font-size:11px;font-weight:700;letter-spacing:2px;color:#fbbf24;{_EF}">
        TUNGSTEN RECYCLING DAILY BRIEF</p>
      <p style="margin:0;font-size:24px;font-weight:700;color:#ffffff;{_EF}">{today} ({wd})</p>
      <p style="margin:10px 0 0;font-size:13px;color:#a8a29e;{_EF}">
        선별 기사 {len(arts)}건 · 산업 흐름 {len(trends)}건 · 시사점 {len(data.get('insights', []))}개</p>
    </td>
  </tr>

  {price_sec}
  {tr_sec}
  {ins_sec}
  {cta}

  <tr>
    <td style="padding:26px 30px 28px;text-align:center;border-top:1px solid {_E_LINE};">
      <p style="margin:0 0 4px;font-size:12px;color:{_E_INK3};{_EF}">
        Tungsten Recycling Daily Brief &nbsp;|&nbsp; {today}</p>
      <p style="margin:0;font-size:11px;color:#a8a29e;{_EF}">&copy; Ben Seo, SungEel HiTech</p>
    </td>
  </tr>
</table>
<!--[if mso]></td></tr></table><![endif]-->
</td></tr></table>
</body></html>"""


def send_email(html_body):
    today = now_kst().strftime("%Y년 %m월 %d일")
    if TEST_MODE:
        to_addr, bcc = GMAIL_USER, []          # 테스트: 본인 계정만, BCC 없음
        subject = f"[TEST] [텅스텐 산업 Daily Brief] {today} {now_kst():%H:%M}"
    else:
        to_addr = TO_EMAIL
        bcc = [a.strip() for a in BCC_EMAIL.split(',') if a.strip()] if BCC_EMAIL else []
        subject = f"[텅스텐 산업 Daily Brief] {today}"
    msg = MIMEMultipart("alternative")
    msg["Subject"] = subject
    msg["From"]    = GMAIL_USER
    msg["To"]      = to_addr
    msg.attach(MIMEText(html_body, "html", "utf-8"))

    with smtplib.SMTP_SSL("smtp.gmail.com", 465) as smtp:
        smtp.login(GMAIL_USER, GMAIL_APP_PASS)
        smtp.sendmail(GMAIL_USER, [to_addr] + bcc, msg.as_string())
    print(f"발송 완료 → {'TEST(발신 계정 본인)' if TEST_MODE else TO_EMAIL} (BCC {len(bcc)}명)")


# ============================================================
# 메인
# ============================================================
def _as_text(v) -> str:
    """Gemini가 문자열 자리에 dict·list·숫자를 넣어도 문자열로 바꾼다."""
    if v is None:
        return ""
    if isinstance(v, str):
        return v.strip()
    if isinstance(v, dict):
        for k in ("text", "body", "content", "insight", "summary", "title"):
            if isinstance(v.get(k), str) and v[k].strip():
                head = v.get("title") if k != "title" and isinstance(v.get("title"), str) else ""
                return (f"{head.strip()}: {v[k].strip()}" if head and head.strip() else v[k].strip())
        return " ".join(_as_text(x) for x in v.values() if x).strip()
    if isinstance(v, (list, tuple)):
        return " ".join(_as_text(x) for x in v if x).strip()
    return str(v)


def _normalize_brief(data) -> dict:
    """Gemini JSON 응답을 렌더러가 기대하는 형태로 맞춘다.

    JSON 모드는 스키마를 강제하지 않는다. 2026-12-03 실행에서 trends가
    [{"title","body"}] 대신 ["문장", ...]으로 와서 build_web이 중단됐다.
      articles : dict 목록. dict가 아닌 항목은 버린다.
      trends   : {"title","body"} 목록. 문자열이면 body로 넣는다.
      insights : 문자열 목록.
    """
    if isinstance(data, list):        # 최상위가 배열로 온 경우
        data = data[0] if data and isinstance(data[0], dict) else {}
    if not isinstance(data, dict):
        data = {}

    arts = []
    for a in data.get("articles") or []:
        if not isinstance(a, dict):
            continue
        for k in ("title", "source", "date", "link", "summary", "tag", "region"):
            if k in a and not isinstance(a[k], str):
                a[k] = _as_text(a[k])
        arts.append(a)

    trends = []
    for t in data.get("trends") or []:
        if isinstance(t, dict):
            title, body = _as_text(t.get("title")), _as_text(t.get("body"))
            if not body:
                body = _as_text({k: v for k, v in t.items() if k != "title"})
        else:
            title, body = "", _as_text(t)
        if title or body:
            trends.append({"title": title, "body": body})

    insights = [s for s in (_as_text(x) for x in (data.get("insights") or [])) if s]

    fixed = {"articles": arts, "trends": trends, "insights": insights}
    for k, v in data.items():          # 그 밖의 키는 그대로 둔다
        fixed.setdefault(k, v)
    return fixed


LAST_RUN_JSON   = "docs/data/last_run.json"   # 직전 성공 실행 시각 (커밋됨)
BACKUP_GAP      = timedelta(hours=25)   # 외부 크론이 성공했으면 다음 날까지 최대 24시간이라 그보다 길 때만 백업 실행
RUN_STARTED_UTC = datetime.utcnow()

# 테스트 모드 (Actions 'Run workflow'에서 test 체크)
#   · 메일은 GMAIL_USER(발신 계정) 한 곳에만. TO_EMAIL·BCC 사용 안 함
#   · 웹은 docs/test/index.html 에만 저장. 실제 브리핑·아카이브는 그대로
#   · last_run.json·seen.json(중복 사전)을 남기지 않음 → 정기 실행에 영향 없음
TEST_MODE = os.environ.get("BRIEF_TEST", "").lower() == "true"


def _skip_backup_schedule() -> bool:
    """GitHub 예약 실행(cron)은 백업이다 (BRDB와 같은 방식).

    정시 실행은 외부 크론(cron-job.org)이 매일 06:10 KST에 수동 실행
    신호로 건다. GitHub 예약 실행은 몇 시간씩 늦게 오므로 직전 성공 후
    22시간 이내면 건너뛴다. 외부 크론이 멈춘 날만 대신 돈다.
    """
    if os.environ.get("GITHUB_EVENT_NAME") != "schedule":
        return False
    try:
        with open(LAST_RUN_JSON, encoding="utf-8") as f:
            last = datetime.fromisoformat(json.load(f)["started_utc"])
    except Exception:
        return False
    gap = RUN_STARTED_UTC - last
    if gap < BACKUP_GAP:
        print(f"예약 실행(백업): 직전 성공 후 {gap.total_seconds()/3600:.1f}시간 - 건너뜀")
        return True
    return False


def save_last_run():
    os.makedirs(os.path.dirname(LAST_RUN_JSON), exist_ok=True)
    with open(LAST_RUN_JSON, "w", encoding="utf-8") as f:
        json.dump({"started_utc": RUN_STARTED_UTC.isoformat(timespec="seconds"),
                   "started_kst": (RUN_STARTED_UTC + timedelta(hours=9)).strftime("%Y-%m-%d %H:%M")},
                  f, ensure_ascii=False, indent=1)


async def main():
    print("=== TRDB 시작 ===" + ("  [TEST 모드: 발신 계정 본인에게만 발송, BCC 없음]" if TEST_MODE else ""))
    if _skip_backup_schedule():
        return

    usd_cny = get_usd_cny_rate()

    price_data = None
    try:
        price_data = await scrape_prices()
    except Exception as e:
        print(f"! 시세 수집 실패({e}) — 시세 없이 계속")
    recalc_spot_change(price_data)

    if price_data:
        sp = compute_spreads(price_data)
        if "중서괴리" in sp:
            print(f"  [지표] 중국-서방 배수 {sp['중서괴리']['x']:.2f}배")
        if "재생가격비" in sp:
            print(f"  [지표] 재생품 가격비 {sp['재생가격비']['pct']:.1f}%")
        tc = sp.get("목표원가")
        if tc:
            print("  [목표 가공비 $/kg-WO3]")
            for mk in tc["markets"]:
                sale = f"${mk['sale']:,.2f}" if mk["sale"] else "없음"
                print(f"   {mk['label']} — 판매 {sale}")
                for r in tc["rows"]:
                    c = r["cells"][mk["id"]]
                    if c["ok"]:
                        print(f"    {r['label']:10s} 원료비 ${c['feed_cost']:8.2f} → {_usd(c['cap'])}  ({c['src']})")
                    else:
                        print(f"    {r['label']:10s} {c['why']}")

    seen     = load_seen()
    print("\n[SMM 목록 페이지 수집 (RSS 대체용)]")
    smm_web  = await fetch_smm_web(get_cutoff_utc())
    articles = collect_rss(seen, smm_web)

    if not articles:
        print("신규 기사 없음 — 시세만 발송")
        data = {"articles": [], "trends": [],
                "insights": ["오늘은 신규 선별 기사가 없습니다. 시세 지표만 확인해 주세요."]}
    else:
        articles = await enrich_articles(articles)
        data     = _normalize_brief(analyze(articles, price_data=price_data, usd_cny=usd_cny,
                                            recent=_recent_titles()))

        from collections import Counter
        arts = data.get("articles", [])
        print(f"\n[선별 결과] {len(arts)}건")
        for t, n in Counter(a.get("tag", "?") for a in arts).most_common():
            print(f"  {t}: {n}건")
        for a in arts:
            print(f"  [{a.get('tag', '?')[:8]:<8}] {a.get('title', '')[:50]}")
        print(f"[트렌드] {len(data.get('trends', []))}개  "
              f"[시사점] {len(data.get('insights', []))}개")

        if not TEST_MODE:
            save_seen(seen, articles)

    hist = append_price_history(price_data, usd_cny,
                                compute_spreads(price_data) if price_data else {})

    os.makedirs("docs/archive", exist_ok=True)
    open("docs/.nojekyll", "w").close()

    stamp = now_kst().strftime("%Y-%m-%d")
    if TEST_MODE:
        os.makedirs("docs/test", exist_ok=True)
        with open("docs/test/index.html", "w", encoding="utf-8") as f:
            f.write(build_web(data, price_data, usd_cny, hist, in_archive=True))
        print("웹 저장(TEST): docs/test/index.html")
        web_url = f"{WEB_BASE}/test/index.html"
    else:
        with open("docs/index.html", "w", encoding="utf-8") as f:
            f.write(build_web(data, price_data, usd_cny, hist, in_archive=False))
        with open(f"docs/archive/{stamp}.html", "w", encoding="utf-8") as f:
            f.write(build_web(data, price_data, usd_cny, hist, in_archive=True))
        build_archive_index()
        print(f"웹 저장: docs/index.html, docs/archive/{stamp}.html")
        web_url = f"{WEB_BASE}/archive/{stamp}.html"

    send_email(build_email(data, price_data=price_data, usd_cny=usd_cny,
                           web_url=web_url))
    if not TEST_MODE:
        save_last_run()
    print("=== 완료 ===")


if __name__ == "__main__":
    asyncio.run(main())