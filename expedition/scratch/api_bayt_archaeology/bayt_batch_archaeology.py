#!/usr/bin/env python3
"""API Instrument #2 -- Bayt al-Hikma Mass Historical Mathematics Archaeology, Pilot 1.

Non-chat, batch-only pipeline over the Islamic scientific heritage corpus:

  Stage 0  live model discovery + Message Batches reachability ($0)
  Sampling deterministic 120-chunk manifest of technical passages
  Stage 1  one Message Batch on the fast/cheap tier (cached Own-Terms-First system prompt)
  Stage 2  $0 local: exact-Q / rational-interval verification + SOP-19 interposition
  Stage 3  one small frontier Message Batch (<= 10 survivors + 1 cross-ranking request)

Hard rules enforced in code:
  * the API key is read in memory only and never printed, logged, hashed or written;
  * every submission is preceded by a conservative worst-case cost bound and aborts if
    ledger spend + bound would exceed --max-usd;
  * all money and all mathematical verification use fractions.Fraction / int (no floats);
  * STATE.json makes reruns resume an existing batch instead of paying twice;
  * no bare asserts.

Stdlib only; intended to run as `python3 -I -B bayt_batch_archaeology.py --max-usd 10.00`.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import re
import subprocess
import sys
import time
import urllib.error
import urllib.request
from datetime import datetime, timezone
from fractions import Fraction
from pathlib import Path
from typing import Any

# ----------------------------------------------------------------------------------------
# Paths
# ----------------------------------------------------------------------------------------
HOME = Path.home()
OUT = Path(__file__).resolve().parent
DATASET = HOME / "hf-datasets" / "islamic-scientific-heritage-text"
KEY_FILE = HOME / "Documents" / "aletheia" / "setup" / "chabi" / "claude.txt"
INTERPOSE_TOOL = HOME / "Projects" / "expedition" / "tools" / "portal_ingest_interpose.py"
RECEIPT = HOME / "Projects" / "expedition" / "scratch" / "api_bayt_archaeology_pilot1_receipt.txt"

MANIFEST = OUT / "PILOT1_MANIFEST.jsonl"
STAGE1 = OUT / "STAGE1_RESULTS.jsonl"
INTERPOSE = OUT / "INTERPOSE_HITS.json"
STAGE3 = OUT / "STAGE3_SYNTHESIS.json"
LEDGER = OUT / "SPEND_LEDGER.jsonl"
REPORT = OUT / "BAYT_ARCHAEOLOGY_PILOT1_REPORT.md"
STATE = OUT / "STATE.json"
MODELS_JSON = OUT / "MODELS_DISCOVERED.json"

API = "https://api.anthropic.com"
API_VERSION = "2023-06-01"

# ----------------------------------------------------------------------------------------
# Secret handling (in-memory only)
# ----------------------------------------------------------------------------------------
_KEY: str | None = None
_KEY_RE = re.compile(r"sk-ant-[A-Za-z0-9_\-]+")


class PilotAbort(RuntimeError):
    """Fail-closed abort; message is scrubbed of secrets before it is shown."""


def _load_key() -> str:
    global _KEY
    if _KEY is None:
        raw = KEY_FILE.read_text(encoding="utf-8-sig").strip()
        found = None
        for line in raw.splitlines():
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            if "=" in line and not line.startswith("sk-ant-"):
                line = line.split("=", 1)[1].strip().strip("'\"")
            m = _KEY_RE.search(line)
            if m:
                found = m.group(0)
                break
        if not found:
            raise PilotAbort("no Anthropic key token found in the configured key file")
        _KEY = found
    return _KEY


def scrub(s: str) -> str:
    """Defense in depth: remove the key and anything key-shaped from any outgoing text."""
    if _KEY:
        s = s.replace(_KEY, "[REDACTED]")
    return _KEY_RE.sub("[REDACTED]", s)


def log(msg: str) -> None:
    print(scrub(f"[{datetime.now(timezone.utc).strftime('%H:%M:%S')}] {msg}"), flush=True)


# ----------------------------------------------------------------------------------------
# HTTP (stdlib urllib)
# ----------------------------------------------------------------------------------------
def _http(method: str, url: str, body: Any = None, *, retry: bool = True, timeout: int = 120,
          raw: bool = False) -> Any:
    if not url.startswith("http"):
        url = API + url
    data = json.dumps(body).encode("utf-8") if body is not None else None
    attempts = 6 if retry else 1
    delay = 4
    last = ""
    for i in range(attempts):
        req = urllib.request.Request(url, data=data, method=method)
        req.add_header("x-api-key", _load_key())
        req.add_header("anthropic-version", API_VERSION)
        if data is not None:
            req.add_header("content-type", "application/json")
        try:
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                payload = resp.read()
                return payload if raw else json.loads(payload.decode("utf-8"))
        except urllib.error.HTTPError as e:
            txt = e.read().decode("utf-8", "replace")[:600]
            last = f"HTTP {e.code}: {txt}"
            # 429/5xx/529 are rejections before any work is created -> safe to retry.
            if e.code in (429, 500, 502, 503, 504, 529) and i + 1 < attempts:
                time.sleep(delay)
                delay = min(delay * 2, 60)
                continue
            raise PilotAbort(scrub(f"{method} {url.split('?')[0]} failed: {last}")) from None
        except (urllib.error.URLError, TimeoutError, ConnectionError) as e:
            last = f"network: {type(e).__name__}"
            if retry and i + 1 < attempts:
                time.sleep(delay)
                delay = min(delay * 2, 60)
                continue
            raise PilotAbort(scrub(f"{method} {url.split('?')[0]} failed: {last}")) from None
    raise PilotAbort(scrub(f"{method} {url} exhausted retries: {last}"))


# ----------------------------------------------------------------------------------------
# Pricing (USD per million tokens, exact Fractions). Batch = 50% of every component.
# (input, output, cache-read multiplier). Cache write (5-minute TTL) = 1.25x input.
# ----------------------------------------------------------------------------------------
PRICES: dict[str, tuple[Fraction, Fraction, Fraction]] = {
    "claude-haiku-5-5": (Fraction(1, 10), Fraction(1, 2), Fraction(1, 10)),
    "claude-haiku-4-5": (Fraction(1), Fraction(5), Fraction(1, 10)),
    "claude-sonnet-5-5": (Fraction(2), Fraction(10), Fraction(1, 20)),
    "claude-sonnet-5": (Fraction(2), Fraction(10), Fraction(1, 10)),
    "claude-opus-5-5": (Fraction(4), Fraction(20), Fraction(1, 20)),
    "claude-opus-5": (Fraction(5), Fraction(25), Fraction(1, 10)),
}
HAIKU_PREF = ("claude-haiku-5-5", "claude-haiku-4-5")
FRONTIER_PREF = ("claude-opus-5-5", "claude-sonnet-5-5", "claude-opus-5", "claude-sonnet-5")
BATCH = Fraction(1, 2)
CACHE_WRITE = Fraction(5, 4)
M = 1_000_000


def price(model: str, *, prompt_tokens: int = 0) -> tuple[Fraction, Fraction, Fraction]:
    if model not in PRICES:
        raise PilotAbort(f"no price on file for model {model}; refusing to spend")
    pin, pout, crm = PRICES[model]
    if model == "claude-haiku-5-5" and prompt_tokens > 100_000:  # long-prompt tier
        pin, pout = Fraction(1, 2), Fraction(5, 2)
    return pin, pout, crm


def cost_of(model: str, usage: dict[str, int], *, batch: bool) -> Fraction:
    inp = int(usage.get("input_tokens") or 0)
    cw = int(usage.get("cache_creation_input_tokens") or 0)
    cr = int(usage.get("cache_read_input_tokens") or 0)
    out = int(usage.get("output_tokens") or 0)
    pin, pout, crm = price(model, prompt_tokens=inp + cw + cr)
    usd = (inp * pin + cw * pin * CACHE_WRITE + cr * pin * crm + out * pout) / M
    return usd * BATCH if batch else usd


def cache_savings(model: str, usage: dict[str, int], *, batch: bool) -> Fraction:
    cw = int(usage.get("cache_creation_input_tokens") or 0)
    cr = int(usage.get("cache_read_input_tokens") or 0)
    pin, _, crm = price(model)
    s = (cr * pin * (1 - crm) - cw * pin * (CACHE_WRITE - 1)) / M
    return s * BATCH if batch else s


def fmt_usd(x: Fraction, places: int = 6) -> str:
    """Exact round-half-up decimal rendering of a Fraction, no floats."""
    scale = 10 ** places
    sign = "-" if x < 0 else ""
    n = abs(x) * scale
    q = n.numerator // n.denominator
    if (n - q) * 2 >= 1:
        q += 1
    return f"{sign}{q // scale}.{q % scale:0{places}d}"


def worst_case_usd(model: str, requests: list[dict[str, Any]]) -> Fraction:
    """Upper bound: every UTF-8 byte of the request JSON is <= 1 token, all billed at the
    cache-write price (the most expensive input class), and every request uses max_tokens."""
    total = Fraction(0)
    for r in requests:
        p = r["params"]
        in_bound = len(json.dumps(p, ensure_ascii=False).encode("utf-8"))
        pin, pout, _ = price(model, prompt_tokens=in_bound)
        if model == "claude-haiku-5-5":
            pin, pout = Fraction(1, 2), Fraction(5, 2)  # assume the long-prompt tier: conservative
        total += (in_bound * pin * CACHE_WRITE + int(p["max_tokens"]) * pout) / M
    return total * BATCH


def ledger_rows() -> list[dict[str, Any]]:
    if not LEDGER.is_file():
        return []
    return [json.loads(x) for x in LEDGER.read_text(encoding="utf-8").splitlines() if x.strip()]


def ledger_spent() -> Fraction:
    return sum((Fraction(r["usd_exact"]) for r in ledger_rows()), Fraction(0))


def ledger_append(row: dict[str, Any]) -> None:
    with LEDGER.open("a", encoding="utf-8") as f:
        f.write(json.dumps(row, ensure_ascii=False, sort_keys=True) + "\n")


def guard(stage: str, bound: Fraction, max_usd: Fraction) -> None:
    spent = ledger_spent()
    log(f"budget guard [{stage}]: spent={fmt_usd(spent)} + worst_case={fmt_usd(bound)} "
        f"vs cap={fmt_usd(max_usd, 2)}")
    if spent + bound > max_usd:
        raise PilotAbort(f"HARD ABORT [{stage}]: spent {fmt_usd(spent)} + worst-case {fmt_usd(bound)} "
                         f"> cap {fmt_usd(max_usd, 2)}")


# ----------------------------------------------------------------------------------------
# State (resume without double-spend)
# ----------------------------------------------------------------------------------------
def state() -> dict[str, Any]:
    return json.loads(STATE.read_text(encoding="utf-8")) if STATE.is_file() else {}


def save_state(st: dict[str, Any]) -> None:
    STATE.write_text(json.dumps(st, indent=2, sort_keys=True), encoding="utf-8")


# ----------------------------------------------------------------------------------------
# Stage 0: discovery ($0)
# ----------------------------------------------------------------------------------------
def discover() -> dict[str, Any]:
    ids: list[str] = []
    after = None
    for _ in range(20):
        q = "?limit=100" + (f"&after_id={after}" if after else "")
        page = _http("GET", "/v1/models" + q)
        ids += [m["id"] for m in page.get("data", [])]
        if not page.get("has_more"):
            break
        after = page.get("last_id")
    fast = next((m for m in HAIKU_PREF if m in ids), None)
    frontier = next((m for m in FRONTIER_PREF if m in ids), None)
    if not fast or not frontier:
        raise PilotAbort(f"required tiers not available (fast={fast}, frontier={frontier})")
    batches = _http("GET", "/v1/messages/batches?limit=1")
    ok = isinstance(batches, dict) and "data" in batches
    info = {"discovered_at": datetime.now(timezone.utc).isoformat(), "model_ids": sorted(ids),
            "fast_model": fast, "frontier_model": frontier, "batches_endpoint_ok": ok}
    MODELS_JSON.write_text(json.dumps(info, indent=2), encoding="utf-8")
    if not ok:
        raise PilotAbort("Message Batches endpoint not reachable")
    log(f"discovered {len(ids)} models; fast={fast} frontier={frontier}; batches endpoint OK")
    return info


# ----------------------------------------------------------------------------------------
# Corpus sampling (deterministic)
# ----------------------------------------------------------------------------------------
# (key, relative jsonl path, record index, quota, source_kind, author-label, work-label)
SOURCES: list[tuple[str, str, int, int, str, str, str]] = [
    ("qanun", "02_astronomy/abu_al_rayhan_al_biruni_362_440h/al_qanun_al_masudi/al_biruni_qanun_masudi.jsonl", 0, 9, "primary", "al-Biruni", "al-Qanun al-Mas'udi"),
    ("gas6", "02_astronomy/fuat_sezgin_gas_astronomy/fuat_sezgin_gas_astronomy.jsonl", 0, 8, "secondary_scholarship", "Fuat Sezgin (GAS VI, astronomy)", "Geschichte des arabischen Schrifttums VI"),
    ("battani", "02_astronomy/openiti_classical_astronomy/openiti_classical_astronomy.jsonl", 0, 8, "primary", "al-Battani", "al-Zij al-Sabi'"),
    ("astrolabe", "02_astronomy/openiti_classical_astronomy/openiti_classical_astronomy.jsonl", 1, 5, "primary", "al-Biruni", "Isti'ab al-wujuh al-mumkina fi san'at al-asturlab"),
    ("durar", "02_astronomy/openiti_classical_astronomy/openiti_classical_astronomy.jsonl", 2, 2, "primary", "al-Biruni", "al-Durar fi sath al-ukar"),
    ("pal-tastih", "02_astronomy/ptolemaeus_arabus_corpus/pal_arabic_fulltexts.jsonl", 0, 4, "primary", "Ptolemy (Arabic tr.)", "Kitab Tastih basit al-kura"),
    ("pal-iqtisas", "02_astronomy/ptolemaeus_arabus_corpus/pal_arabic_fulltexts.jsonl", 1, 3, "primary", "Ptolemy (Arabic tr.)", "Kitab al-Iqtisas"),
    ("pal-tashil", "02_astronomy/ptolemaeus_arabus_corpus/pal_arabic_fulltexts.jsonl", 2, 2, "primary", "Thabit ibn Qurra", "Tashil al-Majisti"),
    ("pal-maslama1", "02_astronomy/ptolemaeus_arabus_corpus/pal_arabic_fulltexts.jsonl", 3, 1, "primary", "Maslama al-Majriti", "Ta'aliq 'ala Tastih basit al-kura"),
    ("pal-maslama2", "02_astronomy/ptolemaeus_arabus_corpus/pal_arabic_fulltexts.jsonl", 4, 1, "primary", "Maslama al-Majriti", "Fasl laysa min al-kitab"),
    ("pal-majisti", "02_astronomy/ptolemaeus_arabus_corpus/pal_arabic_fulltexts.jsonl", 6, 4, "primary", "Ptolemy (tr. Ishaq/Thabit)", "al-Majisti"),
    ("pal-tahrir", "02_astronomy/ptolemaeus_arabus_corpus/pal_arabic_fulltexts.jsonl", 8, 4, "primary", "Nasir al-Din al-Tusi", "Tahrir al-Majisti"),
    ("pal-thabit-idah", "02_astronomy/ptolemaeus_arabus_corpus/pal_arabic_fulltexts.jsonl", 13, 2, "primary", "Thabit ibn Qurra", "Fi Idah al-wajh alladhi dhakara Batlamyus"),
    ("pal-khazin", "02_astronomy/ptolemaeus_arabus_corpus/pal_arabic_fulltexts.jsonl", 14, 2, "primary", "Abu Ja'far al-Khazin", "Sharh al-Majisti"),
    ("pal-shukuk", "02_astronomy/ptolemaeus_arabus_corpus/pal_arabic_fulltexts.jsonl", 19, 4, "primary", "Ibn al-Haytham", "Hall shukuk fi Kitab al-Majisti"),
    ("mafatih", "03_mathematics/abu_abdallah_al_khwarizmi_al_katib_320_387h/mafatih_al_ulum/al_khwarizmi_mafatih_al_ulum.jsonl", 0, 4, "primary", "Abu 'Abdallah al-Khwarizmi al-Katib", "Mafatih al-'ulum"),
    ("zilal", "03_mathematics/abu_al_rayhan_al_biruni_362_440h/ifrad_al_maqal_amr_al_zilal/al_biruni_amr_al_zilal.jsonl", 0, 8, "primary", "al-Biruni", "Ifrad al-maqal fi amr al-zilal"),
    ("awtar", "03_mathematics/abu_al_rayhan_al_biruni_362_440h/istikhraj_al_awtar/al_biruni_istikhraj_al_awtar.jsonl", 0, 8, "primary", "al-Biruni", "Istikhraj al-awtar fi al-da'ira"),
    ("gas5", "03_mathematics/fuat_sezgin_gas_mathematics/fuat_sezgin_gas_mathematics.jsonl", 0, 15, "secondary_scholarship", "Fuat Sezgin (GAS V, mathematics)", "Geschichte des arabischen Schrifttums V"),
    ("hind", "03_mathematics/openiti_classical_mathematics/openiti_classical_mathematics.jsonl", 0, 4, "primary", "al-Biruni", "Tahqiq ma li-l-Hind"),
    ("nicomachus", "03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/madkhal_niqumakhus/thabit_ibn_qurra_niqumakhus_arithmetic.jsonl", 0, 5, "primary", "Nicomachus (tr. Thabit ibn Qurra)", "al-Madkhal ila 'ilm al-'adad"),
    ("conics", "03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/makhrutat_abollonius/thabit_ibn_qurra_makhrutat.jsonl", 0, 3, "primary", "Apollonius (Arabic, Thabit ibn Qurra)", "Kitab al-Makhrutat"),
    ("manazir", "04_physics_optics/openiti_classical_physics_optics/openiti_classical_physics_optics.jsonl", 1, 10, "primary", "Ibn al-Haytham", "Kitab al-Manazir"),
    ("shifa", "04_physics_optics/openiti_classical_physics_optics/openiti_classical_physics_optics.jsonl", 0, 2, "primary", "Ibn Sina", "al-Shifa': al-Tabi'iyyat"),
]
# Negative controls: pure catalog/bibliographic records (expected has_concrete_math_operator=false).
CATALOG_CONTROLS = [
    ("bl-math", "03_mathematics/british_library_mathematics_manuscripts/bl_qdl_mathematics.jsonl", "British Library QDL (mathematics manuscripts catalog)"),
    ("bl-optics", "04_physics_optics/british_library_optics_mechanics/bl_qdl_optics_mechanics.jsonl", "British Library QDL (optics/mechanics manuscripts catalog)"),
]
# Historical authors to target inside the secondary GAS volumes (coverage for figures with no
# primary full text in this corpus).
GAS_AUTHOR_TARGETS = {
    "gas5": ["الكاشي", "الكرجي", "البوزجاني", "أبو الوفاء", "ابن عراق", "الكندي", "الخيام", "السموأل",
             "ابن الهيثم", "الطوسي", "ثابت بن قرة", "أبو كامل", "الخوارزمي", "القوهي", "ابن سهل"],
    "gas6": ["البيروني", "البتاني", "ابن يونس", "الزرقالي", "حبش", "الفرغاني", "ابن عراق", "أبو الوفاء"],
}

MATH_TERMS = [
    "جيب", "جيوب", "وتر", "أوتار", "اوتار", "قوس", "زاوية", "زوايا", "مثلث", "ضلع", "اضلاع", "أضلاع",
    "قطر", "دائرة", "الدائرة", "مربع", "مكعب", "مال", "جذر", "كعب", "ضرب", "قسمة", "نسبة", "مساو",
    "خط", "سطح", "نقطة", "دقيقة", "دقائق", "ثانية", "ثوان", "درجة", "درج", "ميل", "ظل", "أظلال", "مطالع",
    "انعكاس", "انعطاف", "شعاع", "مرآة", "مخروط", "قطع", "عدد", "أعداد", "زوج", "فرد", "برهان", "شكل",
    "محيط", "مساحة", "عمود", "موازي", "متوازي", "مركز", "كرة", "الكرة", "فلك", "تعديل", "حصة", "جزء",
    "أجزاء", "اجزاء", "معادلة", "تضعيف", "تنصيف", "مضروب", "المقسوم", "الباقي", "حاصل", "مجموع",
]
BIBLIO_TERMS = ["مخطوط", "مخطوطات", "مكتبة", "طبع", "نشر", "ورقة", "أوراق", "انظر", "ص.", "ج.",
                "Leiden", "Paris", "Berlin", "Oxford", "Istanbul", "MS", "Ms", "fol", "Bodl", "Br. Mus",
                "حققه", "ترجمه", "المجلة", "Journal", "Zeitschrift", "Bd.", "S."]
_AR_WORD = re.compile(r"[ء-ي]{3,}")
_DIGIT = re.compile(r"[0-9٠-٩]")


def _chunk(text: str) -> list[tuple[int, int]]:
    """Greedy paragraph-aligned windows, target 2,400 chars, bounds [1,500, 3,500]."""
    text_len = len(text)
    spans: list[tuple[int, int]] = []
    units: list[tuple[int, int]] = []
    pos = 0
    for m in re.finditer(r"\n+", text):
        if m.start() > pos:
            units.append((pos, m.start()))
        pos = m.end()
    if pos < text_len:
        units.append((pos, text_len))
    # split overlong units at whitespace
    fine: list[tuple[int, int]] = []
    for a, b in units:
        while b - a > 3000:
            cut = text.rfind(" ", a + 2000, a + 3000)
            cut = cut if cut > a else a + 3000
            fine.append((a, cut))
            a = cut
        fine.append((a, b))
    cur_a = None
    cur_b = None
    for a, b in fine:
        if cur_a is None:
            cur_a, cur_b = a, b
        elif b - cur_a <= 3500:
            cur_b = b
        else:
            spans.append((cur_a, cur_b))
            cur_a, cur_b = a, b
        if cur_b - cur_a >= 2400:
            spans.append((cur_a, cur_b))
            cur_a = cur_b = None
    if cur_a is not None:
        spans.append((cur_a, cur_b))
    return [(a, b) for a, b in spans if 1500 <= b - a <= 3500]


def _score(chunk: str) -> tuple[Fraction, Fraction]:
    toks = chunk.split()
    n_tok = max(1, len(toks))
    quality = Fraction(len(_AR_WORD.findall(chunk)), n_tok)
    k = Fraction(1000, max(1, len(chunk)))
    math_hits = sum(chunk.count(t) for t in MATH_TERMS)
    biblio = sum(chunk.count(t) for t in BIBLIO_TERMS)
    digits = len(_DIGIT.findall(chunk))
    short_line_ratio = Fraction(sum(1 for ln in chunk.splitlines() if 0 < len(ln.strip()) < 6),
                                max(1, len(chunk.splitlines())))
    s = k * (math_hits - 2 * biblio) + k * Fraction(digits, 10) - 20 * short_line_ratio
    return s, quality


def _read_record(rel: str, idx: int) -> dict[str, Any]:
    with (DATASET / rel).open(encoding="utf-8") as f:
        for i, line in enumerate(f):
            if i == idx:
                return json.loads(line)
    raise PilotAbort(f"record {idx} missing in {rel}")


def sample_manifest() -> list[dict[str, Any]]:
    manifest: list[dict[str, Any]] = []
    for key, rel, idx, quota, kind, author, work in SOURCES:
        rec = _read_record(rel, idx)
        text = (rec.get("full_text") or "").replace("\r\n", "\n").replace("\r", "\n")
        spans = _chunk(text)
        scored = []
        for ci, (a, b) in enumerate(spans):
            s, q = _score(text[a:b])
            if q >= Fraction(55, 100):
                scored.append((ci, a, b, s))
        if not scored:
            raise PilotAbort(f"no usable chunks in {key}")
        chosen: list[tuple[int, int, int, Fraction]] = []
        targets = GAS_AUTHOR_TARGETS.get(key)
        if targets:
            # coverage first: best-scoring chunk naming each historical author
            for name in targets:
                if len(chosen) >= quota:
                    break
                cands = [c for c in scored if name in text[c[1]:c[2]] and c not in chosen and c[3] > 0]
                if cands:
                    chosen.append(max(cands, key=lambda c: (c[3], -c[0])))
        else:
            # positional spread: best chunk in each of `quota` contiguous bins
            n = len(scored)
            for bi in range(quota):
                lo, hi = bi * n // quota, (bi + 1) * n // quota
                bin_ = [c for c in scored[lo:hi] if c not in chosen]
                if bin_:
                    chosen.append(max(bin_, key=lambda c: (c[3], -c[0])))
        rest = sorted((c for c in scored if c not in chosen), key=lambda c: (-c[3], c[0]))
        chosen += rest[: quota - len(chosen)]
        for ci, a, b, s in sorted(chosen, key=lambda c: c[0]):
            body = text[a:b]
            manifest.append({
                "chunk_id": f"{key}-{ci:04d}", "source_key": key, "source_kind": kind,
                "rel_path": rel, "record_index": idx, "char_start": a, "char_end": b,
                "author": author, "work": work, "record_title": rec.get("title", ""),
                "record_author": rec.get("author", ""), "char_len": len(body),
                "signal_score": fmt_usd(s, 3), "sha256": hashlib.sha256(body.encode("utf-8")).hexdigest(),
                "text": body,
            })
    for key, rel, label in CATALOG_CONTROLS:
        rows = [json.loads(x) for x in (DATASET / rel).read_text(encoding="utf-8").splitlines() if x.strip()]
        parts, total = [], 0
        for r in rows:
            line = f"{r.get('shelfmark', '')} | {r.get('description', '')} | {r.get('date_text', '')} | {r.get('holding_institution', '')}"
            if total + len(line) > 3000:
                break
            parts.append(line)
            total += len(line) + 1
        body = "\n".join(parts)
        if len(body) < 1500:
            body = (body + "\n") * 2
            body = body[:3000]
        manifest.append({
            "chunk_id": f"{key}-0000", "source_key": key, "source_kind": "catalog_control",
            "rel_path": rel, "record_index": -1, "char_start": 0, "char_end": len(body),
            "author": label, "work": "catalog records (negative control)", "record_title": label,
            "record_author": "", "char_len": len(body), "signal_score": "n/a",
            "sha256": hashlib.sha256(body.encode("utf-8")).hexdigest(), "text": body,
        })
    with MANIFEST.open("w", encoding="utf-8") as f:
        for m in manifest:
            f.write(json.dumps({k: v for k, v in m.items() if k != "text"}, ensure_ascii=False) + "\n")
    return manifest


# ----------------------------------------------------------------------------------------
# Exact-Q / rigorous rational-interval evaluator (Fraction + int only)
# ----------------------------------------------------------------------------------------
class Iv:
    __slots__ = ("lo", "hi")

    def __init__(self, lo: Fraction, hi: Fraction | None = None):
        self.lo = Fraction(lo)
        self.hi = Fraction(lo if hi is None else hi)

    @property
    def point(self) -> bool:
        return self.lo == self.hi

    def __add__(self, o: "Iv") -> "Iv":
        return Iv(self.lo + o.lo, self.hi + o.hi)

    def __sub__(self, o: "Iv") -> "Iv":
        return Iv(self.lo - o.hi, self.hi - o.lo)

    def __mul__(self, o: "Iv") -> "Iv":
        ps = [self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi]
        return Iv(min(ps), max(ps))

    def __truediv__(self, o: "Iv") -> "Iv":
        if o.lo <= 0 <= o.hi:
            raise ValueError("division by an interval containing 0")
        return self * Iv(1 / o.hi, 1 / o.lo)

    def __neg__(self) -> "Iv":
        return Iv(-self.hi, -self.lo)


PREC = 10 ** 45


def _arctan_inv(x: int, terms: int) -> tuple[Fraction, Fraction]:
    s = Fraction(0)
    prev = s
    for k in range(terms + 1):
        prev = s
        s += Fraction((-1) ** k, (2 * k + 1) * x ** (2 * k + 1))
    return (min(prev, s), max(prev, s))


def _pi() -> Iv:
    a_lo, a_hi = _arctan_inv(5, 70)
    b_lo, b_hi = _arctan_inv(239, 25)
    lo, hi = 16 * a_lo - 4 * b_hi, 16 * a_hi - 4 * b_lo
    d = 10 ** 60  # outward-round to a compact rational enclosure (still rigorous)
    return Iv(Fraction(math.floor(lo * d), d), Fraction(math.ceil(hi * d), d))


PI = _pi()


def _iroot(n: int, k: int) -> int:
    if n < 0:
        raise ValueError("negative radicand")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + k - 1) // k)
    while True:
        y = ((k - 1) * x + n // x ** (k - 1)) // k
        if y >= x:
            break
        x = y
    while x ** k > n:
        x -= 1
    while (x + 1) ** k <= n:
        x += 1
    return x


def _root_lo(q: Fraction, k: int) -> Fraction:
    n = q * PREC ** k
    return Fraction(_iroot(n.numerator // n.denominator, k), PREC)


def _root(iv: Iv, k: int) -> Iv:
    if iv.lo < 0:
        raise ValueError("root of negative interval")
    lo = _root_lo(iv.lo, k)
    hi_n = _root_lo(iv.hi, k)
    hi = hi_n if hi_n ** k == iv.hi else hi_n + Fraction(1, PREC)
    if lo ** k == iv.lo and iv.point and hi_n ** k == iv.hi:
        return Iv(lo)
    return Iv(lo, hi)


def _sin_cos_point(x: Fraction, want_sin: bool) -> Iv:
    # Taylor series with explicit Lagrange remainder |x|^(N+1)/(N+1)!
    s = Fraction(0)
    term_k = 1 if want_sin else 0
    n_terms = 80
    for k in range(n_terms):
        e = 2 * k + term_k
        s += Fraction((-1) ** k) * x ** e / math.factorial(e)
    e_next = 2 * n_terms + term_k
    rem = abs(x) ** e_next / math.factorial(e_next)
    return Iv(s - rem, s + rem)


def _trig(iv_rad: Iv, want_sin: bool) -> Iv:
    if iv_rad.hi - iv_rad.lo > 1:
        raise ValueError("trig argument interval too wide")
    exact_mid = (iv_rad.lo + iv_rad.hi) / 2
    d = 10 ** 60
    mid = Fraction(round(exact_mid * d), d)
    half = (iv_rad.hi - iv_rad.lo) / 2 + abs(exact_mid - mid)
    c = _sin_cos_point(mid, want_sin)
    lo, hi = max(Fraction(-1), c.lo - half), min(Fraction(1), c.hi + half)
    return _outward(Iv(lo, hi))


def _outward(iv: Iv) -> Iv:
    """Round an enclosure outward onto the 10^-60 grid (keeps numbers small, stays rigorous)."""
    d = 10 ** 60
    return Iv(Fraction(math.floor(iv.lo * d), d), Fraction(math.ceil(iv.hi * d), d))


def _deg(iv: Iv) -> Iv:
    return iv * PI / Iv(Fraction(180))


FUNCS = {
    "sqrt": lambda v: _root(v, 2),
    "cbrt": lambda v: _root(v, 3),
    "sin_deg": lambda v: _trig(_deg(v), True),
    "cos_deg": lambda v: _trig(_deg(v), False),
    "tan_deg": lambda v: _trig(_deg(v), True) / _trig(_deg(v), False),
    "cot_deg": lambda v: _trig(_deg(v), False) / _trig(_deg(v), True),
    "crd_deg": lambda v: Iv(Fraction(2)) * _trig(_deg(v / Iv(Fraction(2))), True),
}
_TOK = re.compile(r"\s*(?:(?P<sexa>\d+(?:,\d+)*;\d+(?:,\d+)*)|(?P<num>\d+(?:\.\d+)?)|"
                  r"(?P<root>root\[\d+\])|(?P<name>[a-z_]+)|(?P<op>[-+*/^()]))")


def _tokenize(s: str) -> list[tuple[str, str]]:
    s = (s.replace("π", "pi").replace("×", "*").replace("÷", "/").replace("−", "-")
         .replace("**", "^").replace("·", "*").strip().lower())
    out, pos = [], 0
    while pos < len(s):
        m = _TOK.match(s, pos)
        if not m or m.end() == pos:
            raise ValueError(f"cannot parse near {s[pos:pos + 12]!r}")
        kind = m.lastgroup or ""
        out.append((kind, m.group(kind)))
        pos = m.end()
        while pos < len(s) and s[pos].isspace():
            pos += 1
    return out


class _Parser:
    def __init__(self, toks: list[tuple[str, str]]):
        self.t = toks
        self.i = 0
        self.exact = True

    def peek(self) -> tuple[str, str] | None:
        return self.t[self.i] if self.i < len(self.t) else None

    def take(self, val: str | None = None) -> tuple[str, str]:
        tok = self.peek()
        if tok is None or (val is not None and tok[1] != val):
            raise ValueError(f"expected {val!r}, got {tok!r}")
        self.i += 1
        return tok

    def expr(self) -> Iv:
        v = self.term()
        while self.peek() and self.peek()[1] in "+-":
            op = self.take()[1]
            r = self.term()
            v = v + r if op == "+" else v - r
        return v

    def term(self) -> Iv:
        v = self.power()
        while self.peek() and self.peek()[1] in "*/":
            op = self.take()[1]
            r = self.power()
            v = v * r if op == "*" else v / r
        return v

    def power(self) -> Iv:
        base = self.unary()
        if self.peek() and self.peek()[1] == "^":
            self.take("^")
            neg = False
            if self.peek() and self.peek()[1] == "-":
                self.take("-")
                neg = True
            kind, val = self.take()
            if kind != "num" or "." in val:
                raise ValueError("exponent must be an integer literal")
            n = int(val)
            acc = Iv(Fraction(1))
            for _ in range(n):
                acc = acc * base
            if base.point:
                acc = Iv(base.lo ** n)
            return Iv(Fraction(1)) / acc if neg else acc
        return base

    def unary(self) -> Iv:
        if self.peek() and self.peek()[1] == "-":
            self.take("-")
            return -self.unary()
        if self.peek() and self.peek()[1] == "+":
            self.take("+")
            return self.unary()
        return self.primary()

    def primary(self) -> Iv:
        kind, val = self.take()
        if kind == "num":
            return Iv(Fraction(val))
        if kind == "sexa":
            ip, fp = val.split(";")
            whole = 0
            for d in ip.split(","):
                whole = whole * 60 + int(d)
            frac = Fraction(0)
            for j, d in enumerate(fp.split(","), start=1):
                frac += Fraction(int(d), 60 ** j)
            return Iv(whole + frac)
        if kind == "root":
            k = int(val[5:-1])
            self.take("(")
            v = self.expr()
            self.take(")")
            r = _root(v, k)
            self.exact &= r.point
            return r
        if kind == "name":
            if val == "pi":
                self.exact = False
                return PI
            if val in FUNCS:
                self.take("(")
                v = self.expr()
                self.take(")")
                r = FUNCS[val](v)
                self.exact &= r.point
                return r
            raise ValueError(f"unknown name {val}")
        if val == "(":
            v = self.expr()
            self.take(")")
            return v
        raise ValueError(f"unexpected token {val!r}")


def evaluate(s: str) -> tuple[Iv, bool]:
    p = _Parser(_tokenize(s))
    v = p.expr()
    if p.peek() is not None:
        raise ValueError(f"trailing tokens at {p.peek()!r}")
    return v, p.exact and v.point


def check_claim(ec: dict[str, Any]) -> dict[str, Any]:
    rel = (ec or {}).get("relation") or "none"
    if rel == "none":
        return {"verdict": "NO_CLAIM"}
    try:
        lv, lex = evaluate(ec.get("lhs") or "")
        rv, rex = evaluate(ec.get("rhs") or "")
        d = lv - rv
        if rel == "approx":
            tv, _ = evaluate(ec.get("tolerance") or "")
            upper = max(abs(d.lo), abs(d.hi))
            lower = Fraction(0) if d.lo <= 0 <= d.hi else min(abs(d.lo), abs(d.hi))
            verdict = "TRUE" if upper <= tv.lo else ("FALSE" if lower > tv.hi else "UNDECIDED")
        elif rel == "==":
            verdict = ("TRUE" if d.point and d.lo == 0 else
                       "FALSE" if (d.lo > 0 or d.hi < 0) else "UNDECIDED")
        elif rel in ("<", "<="):
            strict = rel == "<"
            ok = d.hi < 0 if strict else d.hi <= 0
            bad = d.lo >= 0 if strict else d.lo > 0
            verdict = "TRUE" if ok else ("FALSE" if bad else "UNDECIDED")
        elif rel in (">", ">="):
            strict = rel == ">"
            ok = d.lo > 0 if strict else d.lo >= 0
            bad = d.hi <= 0 if strict else d.hi < 0
            verdict = "TRUE" if ok else ("FALSE" if bad else "UNDECIDED")
        else:
            return {"verdict": "PARSE_ERROR", "error": f"unknown relation {rel}"}
        method = "exact_Q" if (lex and rex and rel != "approx") else "rigorous_Q_interval"
        width = max(lv.hi - lv.lo, rv.hi - rv.lo)
        return {"verdict": verdict, "method": method,
                "lhs_enclosure": [_short(lv.lo), _short(lv.hi)],
                "rhs_enclosure": [_short(rv.lo), _short(rv.hi)],
                "max_enclosure_width_lt": "0" if width == 0 else f"1e{_exp10_ceil(width)}"}
    except (ValueError, ZeroDivisionError, OverflowError, RecursionError) as e:
        return {"verdict": "PARSE_ERROR", "error": str(e)[:160]}


def _exp10_ceil(x: Fraction) -> int:
    """Smallest integer e with x < 10**e (x > 0)."""
    e = 0
    while Fraction(10) ** e <= x:
        e += 1
    while Fraction(10) ** (e - 1) > x:
        e -= 1
    return e


def _short(x: Fraction) -> str:
    if x.numerator.bit_length() + x.denominator.bit_length() <= 120:
        return str(x)
    return ("-" if x < 0 else "") + fmt_usd(abs(x), 20)  # exact truncation-free rounding to 1e-20


# ----------------------------------------------------------------------------------------
# Prompts
# ----------------------------------------------------------------------------------------
STAGE1_SYSTEM = """You are a historian of mathematics working on the Bayt al-Hikma archaeology programme. You read one passage at a time from classical Arabic mathematical, astronomical and optical writing (al-Biruni, al-Battani, Thabit ibn Qurra, Nasir al-Din al-Tusi, Ibn al-Haytham, Ptolemy in Arabic translation, Nicomachus in Thabit's Arabic, Apollonius' Conics, Ibn Sina's natural philosophy, the Mafatih al-'ulum) or from Fuat Sezgin's Arabic-language history of that literature (Geschichte des arabischen Schrifttums), or from a manuscript catalog. Your only task is faithful extraction under the Own-Terms-First discipline (Law 5).

LAW 5 -- OWN TERMS FIRST, THEN STRIP (Stage A -> Stage B)
Stage A (historical_own_terms): State what the passage does in the author's own conceptual frame and vocabulary: jayb (sine of a circle of given radius, often 60), watar (chord), qaws (arc), zill (shadow, gnomon-based), matali' (ascensions), mayl (declination), ta'dil (equation/correction), hissa (portion), mal / ka'b / jidhr (square / cube / root of the algebraists), nisba (ratio), musawat (equality), 'adad tamm / zawj / fard (perfect / even / odd number), in'ikas / in'itaf (reflection / refraction), qat' (conic section), sexagesimal parts (daqa'iq, thawani). Do NOT smuggle modern apparatus into Stage A: no functions, no limits, no vectors, no 'trigonometric identity', no 'algorithm', no 'variable x'. Name things as the author names them, transliterated, with a short English gloss. If the passage is Sezgin's secondary scholarship, Stage A describes what Sezgin reports the historical author did, and you must not invent technical content Sezgin does not state.
Stage B (bare_mathematical_operator): Only after Stage A, strip every historical label and write the bare, domain-free mathematical operator the passage actually executes or asserts, in one or two precise sentences: e.g. "digit-by-digit extraction of an n-th root using the binomial expansion of (a+b)^n", "linear interpolation in a table of sines at step 1/4 degree", "spherical law of sines on a right spherical triangle", "intersection of a parabola and a hyperbola giving a positive root of a cubic", "rational bound on the ratio of circumference to diameter from inscribed/circumscribed regular polygons", "equal-angle law of reflection; extremal point on a spherical mirror", "sum of the first n odd numbers equals n squared". Be operator-exact; if the passage only names a topic without executing or asserting a concrete operation, say so and set has_concrete_math_operator to false.

WHAT COUNTS AS A CONCRETE OPERATOR
true  -- the passage executes or asserts a specific computation, construction, proof step, table rule, numerical parameter, ratio, identity, inequality, or optical/geometric law.
false -- biography, bibliography, manuscript lists, praise, cosmological narrative without a computation, astrological judgement, OCR noise too damaged to recover a computation, or a mere table of contents. Catalog records are always false. Be strict: a list of book titles about algebra is NOT an algebraic operator.

EXACT CHECKABLE CLAIM
If (and only if) the passage states an explicit number, ratio, sexagesimal constant, identity or inequality, quote or closely paraphrase it in exact_checkable_claim (else null), and encode it in exact_check so it can be verified mechanically with exact rational arithmetic. Encode only what the passage itself states; never import a value from your own memory to make a check pass. Grammar for lhs / rhs / tolerance (plain ASCII):
  integers 17 ; decimals 3.25 ; sexagesimal 3;8,30 means 3 + 8/60 + 30/3600 and 1,5;30 means 65.5 ; operators + - * / ^ (integer exponent only) and parentheses ; pi ; sqrt(x) ; cbrt(x) ; root[k](x) for a k-th root ; sin_deg(x) cos_deg(x) tan_deg(x) cot_deg(x) with x in degrees ; crd_deg(x) = chord of x degrees in a circle of radius 1 (so a chord in a circle of radius 60 is 60*crd_deg(x), and a sine of radius 60 is 60*sin_deg(x)).
  relation is one of "==", "<", "<=", ">", ">=", "approx", "none". Use "approx" for historical tabulated or rounded values, with tolerance = half a unit in the last stated place (e.g. a value given to seconds of a part: tolerance 1/7200). Use "none" with empty lhs/rhs/tolerance when there is no checkable claim.
  Examples: {"lhs":"60*sin_deg(1)","relation":"approx","rhs":"1;2,49,43","tolerance":"1/(2*60^3)"} ; {"lhs":"1+3+5+7","relation":"==","rhs":"4^2","tolerance":""} ; {"lhs":"223/71","relation":"<","rhs":"pi","tolerance":""}.

PRIORITY FOR PURE-Init LEAN 4 FORMALIZATION (novelty_and_lean_priority, integer 1-5)
5 = a crisp exact statement over Nat/Int/rationals that is decidable or provable in core Lean 4 without Mathlib and is historically distinctive (e.g. an explicit sexagesimal bound, a combinatorial sum, a root-extraction recurrence step, an exact ratio identity);
4 = exact and formalizable with modest encoding (finite geometry reduced to rational coordinates, a tabulated value checkable as a rational inequality);
3 = a genuine operator, but formalization needs real-number or geometric infrastructure;
2 = qualitative operator (an optical or kinematic law stated without quantities);
1 = nothing formalizable (biography, catalog, noise).

OUTPUT
Return only the JSON object required by the schema. author_and_work: copy the author and work as they appear in the passage itself if named (Arabic as written, then a transliteration); otherwise use the supplied metadata and mark it "(from metadata)". passage_quality: "clean", "noisy_ocr" (recoverable), or "unreadable". operator_family is the closest single family. Keep each prose field under 90 words. Never fabricate passage content."""

STAGE1_SCHEMA = {
    "type": "object",
    "properties": {
        "has_concrete_math_operator": {"type": "boolean"},
        "author_and_work": {"type": "string"},
        "historical_own_terms": {"type": "string"},
        "bare_mathematical_operator": {"type": "string"},
        "operator_family": {"type": "string", "enum": [
            "root_extraction", "algebraic_equation", "number_theory_combinatorics", "plane_geometry",
            "conic_sections", "chord_sine_table", "spherical_trigonometry", "interpolation",
            "astronomical_parameter", "sexagesimal_arithmetic", "optics_reflection_refraction",
            "mechanics_statics", "none"]},
        "exact_checkable_claim": {"type": ["string", "null"]},
        "exact_check": {
            "type": "object",
            "properties": {
                "lhs": {"type": "string"},
                "relation": {"type": "string", "enum": ["==", "<", "<=", ">", ">=", "approx", "none"]},
                "rhs": {"type": "string"},
                "tolerance": {"type": "string"},
            },
            "required": ["lhs", "relation", "rhs", "tolerance"],
            "additionalProperties": False,
        },
        "passage_quality": {"type": "string", "enum": ["clean", "noisy_ocr", "unreadable"]},
        "novelty_and_lean_priority": {"type": "integer"},
    },
    "required": ["has_concrete_math_operator", "author_and_work", "historical_own_terms",
                 "bare_mathematical_operator", "operator_family", "exact_checkable_claim",
                 "exact_check", "passage_quality", "novelty_and_lean_priority"],
    "additionalProperties": False,
}

STAGE3_SYSTEM = """You are a senior historian of mathematics and a Lean 4 formalization lead for the Foundation-0/bayt-al-hikma repository. You receive one or more audited extractions from classical Arabic mathematical, astronomical and optical passages. Each comes with: the original passage (Arabic), a first-pass Own-Terms-First extraction, an exact rational-arithmetic verification of its numerical claim (computed locally with Python fractions.Fraction and rigorous rational interval enclosures for pi, roots and sines; no floating point), and local lexical interposition matches against the programme's internal archive of pure-mathematics research pillars (math0, quotient-lp-bounds, incentre-lattices, point-charges, bayt-al-hikma, aletheia formal verification).

Your duties, in order:
1. FIDELITY: re-read the Arabic passage and judge whether the first-pass extraction is faithful. Correct it where it is not. Never import content the passage does not contain; if the claim cannot be located in the passage, say so.
2. OWN-TERMS-FIRST STATEMENT (Law 5, Stage A -> B): give a rigorous statement first in the author's own terms (transliterated vocabulary: jayb, watar, qaws, zill, mal, ka'b, nisba, ...), then the bare operator as a precise mathematical statement.
3. EXACT-Q SCRIPT SPEC: specify a short Python script (fractions.Fraction and int only, no floats, no bare asserts) that verifies the claim exactly or by rigorous rational enclosure: inputs, exact steps, expected verdict. If the local verifier returned FALSE or UNDECIDED, diagnose why (transcription, rounding convention, radius-60 versus unit circle, scribal error, or extraction error).
4. BRIDGE VERDICT: for each listed interposition match, decide TRUE_EXACT_OPERATOR_TRANSFER only if the same mathematical operator (not merely shared words such as 'lattice', 'kernel', 'polytope', 'convex', or a shared author name) appears on both sides and a statement could be transported verbatim; otherwise FALSE_FRIEND; use UNDETERMINED only when the match title is too thin to judge. Be strict: most lexical matches are false friends.
5. LEAN TARGETS: propose pure-Init Lean 4 theorem statements (core Lean 4 only, no Mathlib, no `sorry`, provable so that `#print axioms` reports no axioms -- typically by `decide`, `rfl`, `Nat`/`Int` arithmetic, or structural induction; rational quantities encoded as integer cross-multiplication). Give the exact Lean statement text and the proof strategy.

Be concise, exact and honest. Output only the JSON required by the schema."""

STAGE3_SCHEMA_HIT = {
    "type": "object",
    "properties": {
        "chunk_id": {"type": "string"},
        "fidelity": {"type": "string", "enum": ["faithful", "partially_faithful", "unfaithful"]},
        "fidelity_notes": {"type": "string"},
        "own_terms_statement": {"type": "string"},
        "bare_operator_statement": {"type": "string"},
        "exact_q_script_spec": {"type": "string"},
        "exact_q_diagnosis": {"type": "string"},
        "bridge_verdicts": {"type": "array", "items": {
            "type": "object",
            "properties": {
                "match": {"type": "string"},
                "verdict": {"type": "string", "enum": ["TRUE_EXACT_OPERATOR_TRANSFER", "FALSE_FRIEND", "UNDETERMINED"]},
                "justification": {"type": "string"},
            },
            "required": ["match", "verdict", "justification"], "additionalProperties": False}},
        "lean_targets": {"type": "array", "items": {
            "type": "object",
            "properties": {
                "theorem_name": {"type": "string"},
                "lean_statement": {"type": "string"},
                "proof_strategy": {"type": "string"},
                "init_only_feasible": {"type": "boolean"},
            },
            "required": ["theorem_name", "lean_statement", "proof_strategy", "init_only_feasible"],
            "additionalProperties": False}},
    },
    "required": ["chunk_id", "fidelity", "fidelity_notes", "own_terms_statement", "bare_operator_statement",
                 "exact_q_script_spec", "exact_q_diagnosis", "bridge_verdicts", "lean_targets"],
    "additionalProperties": False,
}

STAGE3_SCHEMA_RANK = {
    "type": "object",
    "properties": {
        "top3": {"type": "array", "items": {
            "type": "object",
            "properties": {
                "rank": {"type": "integer"},
                "chunk_id": {"type": "string"},
                "theorem_name": {"type": "string"},
                "lean_statement": {"type": "string"},
                "proof_strategy": {"type": "string"},
                "why_this_rank": {"type": "string"},
            },
            "required": ["rank", "chunk_id", "theorem_name", "lean_statement", "proof_strategy", "why_this_rank"],
            "additionalProperties": False}},
        "programme_notes": {"type": "string"},
    },
    "required": ["top3", "programme_notes"],
    "additionalProperties": False,
}


def _params(model: str, system: str, user: str, schema: dict[str, Any], max_tokens: int, effort: str) -> dict[str, Any]:
    p: dict[str, Any] = {
        "model": model,
        "max_tokens": max_tokens,
        "system": [{"type": "text", "text": system, "cache_control": {"type": "ephemeral"}}],
        "messages": [{"role": "user", "content": user}],
        "output_config": {"format": {"type": "json_schema", "schema": schema}},
    }
    if model != "claude-haiku-4-5":
        p["output_config"]["effort"] = effort
    return p


def stage1_user(m: dict[str, Any]) -> str:
    return (f"SOURCE METADATA (for orientation only)\nchunk_id: {m['chunk_id']}\nsource_kind: {m['source_kind']}\n"
            f"author: {m['author']}\nwork: {m['work']}\nrecord_title: {m['record_title']}\n\n"
            f"PASSAGE\n<<<\n{m['text']}\n>>>")


# ----------------------------------------------------------------------------------------
# Batch plumbing
# ----------------------------------------------------------------------------------------
def submit_or_resume(stage: str, model: str, requests: list[dict[str, Any]], max_usd: Fraction,
                     poll: int) -> tuple[str, dict[str, dict[str, Any]]]:
    st = state()
    bid = st.get(f"{stage}_batch_id")
    if not bid:
        guard(stage, worst_case_usd(model, requests), max_usd)
        resp = _http("POST", "/v1/messages/batches", {"requests": requests}, retry=False, timeout=300)
        bid = resp["id"]
        st[f"{stage}_batch_id"] = bid
        st[f"{stage}_model"] = model
        st[f"{stage}_submitted_at"] = datetime.now(timezone.utc).isoformat()
        save_state(st)
        log(f"{stage}: submitted batch {bid} with {len(requests)} requests on {model}")
    else:
        log(f"{stage}: resuming existing batch {bid} (no resubmission)")
    t0 = time.monotonic()
    while True:
        b = _http("GET", f"/v1/messages/batches/{bid}")
        if b.get("processing_status") == "ended":
            break
        if time.monotonic() - t0 > 6 * 3600:
            raise PilotAbort(f"{stage}: batch {bid} still running after 6h; rerun later to resume")
        log(f"{stage}: {b.get('processing_status')} counts={b.get('request_counts')}")
        time.sleep(poll)
    raw = _http("GET", b["results_url"], raw=True, timeout=300)
    results: dict[str, dict[str, Any]] = {}
    for line in raw.decode("utf-8").splitlines():
        if line.strip():
            r = json.loads(line)
            results[r["custom_id"]] = r["result"]
    # ledger (once per batch)
    if not any(r.get("batch_id") == bid for r in ledger_rows()):
        usage_tot = {"input_tokens": 0, "cache_creation_input_tokens": 0, "cache_read_input_tokens": 0, "output_tokens": 0}
        usd = Fraction(0)
        sav = Fraction(0)
        n_ok = 0
        for res in results.values():
            if res.get("type") == "succeeded":
                n_ok += 1
                u = res["message"].get("usage", {})
                for k in usage_tot:
                    usage_tot[k] += int(u.get(k) or 0)
                usd += cost_of(model, u, batch=True)
                sav += cache_savings(model, u, batch=True)
        ledger_append({"ts": datetime.now(timezone.utc).isoformat(), "stage": stage, "model": model,
                       "batch_id": bid, "n_requests": len(requests), "succeeded": n_ok,
                       "not_succeeded": len(results) - n_ok, "usage": usage_tot, "batch_discount": "0.5",
                       "usd": fmt_usd(usd), "usd_exact": str(usd), "cache_net_savings_usd": fmt_usd(sav)})
        log(f"{stage}: ledger += {fmt_usd(usd)} USD ({n_ok}/{len(results)} succeeded)")
    return bid, results


def parse_json_result(res: dict[str, Any]) -> tuple[dict[str, Any] | None, str]:
    if res.get("type") != "succeeded":
        err = res.get("error", {})
        return None, f"{res.get('type')}: {json.dumps(err)[:200]}"
    msg = res["message"]
    if msg.get("stop_reason") not in ("end_turn", "stop_sequence"):
        return None, f"stop_reason={msg.get('stop_reason')}"
    txt = "".join(b.get("text", "") for b in msg.get("content", []) if b.get("type") == "text")
    try:
        return json.loads(txt), "ok"
    except json.JSONDecodeError as e:
        return None, f"json: {e}"


# ----------------------------------------------------------------------------------------
# Stage 2: interposition (local, $0) with H4 quarantine
# ----------------------------------------------------------------------------------------
TARGET_PILLARS = {"pure_math_formal", "historical_heritage", "physical_engineering"}
NODE_ALLOW = re.compile(r"math0|quotient[- ]?lp|incentre|point[- ]?charges|bayt|heritage|arabic|classical|"
                        r"aletheia|siliquant|al[- ]?kashi|al[- ]?tusi|al[- ]?biruni|treatise|transhistorical", re.I)
NODE_H4_DENY = re.compile(r"\bes\b|evolution|lora|backprop|reinforce|\brl\b|grpo|ppo|quantiz|siliquant|"
                          r"wsp|inference|transformer|llm|gpu|ptx|sm_86|cuda|weft|blockh4|holosphere|"
                          r"silikernel|monarch|fwht|distill|qwen|token|neural|connectome|1p5b|1\.5b", re.I)


def interpose(entry: dict[str, Any]) -> dict[str, Any]:
    ex = entry["extraction"]
    title = ex["author_and_work"][:200]
    claim = ex.get("exact_checkable_claim") or ""
    text = f"{ex['bare_mathematical_operator']}\n{claim}".strip()
    cmd = [sys.executable, "-I", "-B", str(INTERPOSE_TOOL), "--title", title, "--text", text, "--json"]
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=120, check=False)
        out = json.loads(proc.stdout) if proc.returncode == 0 else None
    except (subprocess.TimeoutExpired, json.JSONDecodeError):
        out = None
    if out is None:
        return {"chunk_id": entry["chunk_id"], "available": False}
    op_text = text.lower()
    pillar_rows = []
    for row in out.get("pillar_matrix", []):
        if not row.get("hit"):
            continue
        prims = []
        for mp in row.get("matched_primitives", []):
            in_op = [t for t in mp["terms"] if t in op_text]
            prims.append({"primitive": mp["primitive"], "terms": mp["terms"],
                          "level": "OPERATOR_TEXT" if in_op else "VOCABULARY_ONLY(title/name)"})
        pillar_rows.append({
            "pillar": row["pillar"], "score": row["score"], "primitives": prims,
            "in_target_set": row["pillar"] in TARGET_PILLARS,
            "archive_nodes": [a["node_id"] for a in row.get("archive_nodes", [])]})
    rag_allowed, rag_quarantined, rag_other = [], [], []
    for h in out.get("rag_hits", []):
        label = f"{h.get('node_id')} {h.get('title')}"
        item = {"node_id": h.get("node_id"), "title": h.get("title"), "gate_status": h.get("gate_status")}
        if NODE_H4_DENY.search(label):
            rag_quarantined.append(item)
        elif NODE_ALLOW.search(label):
            rag_allowed.append(item)
        else:
            rag_other.append(item)
    operator_level = [p for p in pillar_rows if p["in_target_set"]
                      and any(x["level"] == "OPERATOR_TEXT" for x in p["primitives"])]
    return {"chunk_id": entry["chunk_id"], "available": True, "title": title,
            "pillars": pillar_rows, "local_operator_level_candidates": len(operator_level) + len(rag_allowed),
            "rag_target_matches": rag_allowed, "rag_h4_quarantined": rag_quarantined,
            "rag_unclassified": rag_other}


# ----------------------------------------------------------------------------------------
# Main
# ----------------------------------------------------------------------------------------
def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--max-usd", required=True, help="hard spend cap in USD, e.g. 10.00")
    ap.add_argument("--dry-run", action="store_true", help="sample + manifest + cost bounds only; no API calls")
    ap.add_argument("--poll-seconds", type=int, default=12)
    ap.add_argument("--stage3-n", type=int, default=10)
    args = ap.parse_args(argv)
    max_usd = Fraction(args.max_usd)
    if max_usd <= 0 or max_usd > 10:
        raise PilotAbort("--max-usd must be in (0, 10.00] for Pilot 1")
    if args.stage3_n < 1 or args.stage3_n > 10:
        raise PilotAbort("--stage3-n must be in [1, 10]")

    manifest = sample_manifest()
    by_id = {m["chunk_id"]: m for m in manifest}
    log(f"manifest: {len(manifest)} chunks from {len({m['source_key'] for m in manifest})} sources")
    if len(manifest) != 120:
        raise PilotAbort(f"expected 120 chunks, sampled {len(manifest)}")

    if args.dry_run:
        reqs = [{"custom_id": m["chunk_id"], "params": _params("claude-haiku-5-5", STAGE1_SYSTEM, stage1_user(m), STAGE1_SCHEMA, 6000, "low")} for m in manifest]
        log(f"dry-run: stage1 worst case on claude-haiku-5-5 = {fmt_usd(worst_case_usd('claude-haiku-5-5', reqs))} USD")
        return 0

    info = discover()
    fast, frontier = info["fast_model"], info["frontier_model"]

    # ---------------- Stage 1 ----------------
    reqs1 = [{"custom_id": m["chunk_id"],
              "params": _params(fast, STAGE1_SYSTEM, stage1_user(m), STAGE1_SCHEMA, 6000, "low")}
             for m in manifest]
    bid1, res1 = submit_or_resume("stage1", fast, reqs1, max_usd, args.poll_seconds)
    stage1: list[dict[str, Any]] = []
    for m in manifest:
        ex, status = parse_json_result(res1.get(m["chunk_id"], {"type": "missing"}))
        row: dict[str, Any] = {"chunk_id": m["chunk_id"], "source_key": m["source_key"],
                               "source_kind": m["source_kind"], "status": status, "extraction": ex}
        if ex is not None:
            pr = ex.get("novelty_and_lean_priority")
            ex["novelty_and_lean_priority"] = max(1, min(5, int(pr))) if isinstance(pr, int) else 1
            row["exact_q"] = check_claim(ex.get("exact_check") or {})
        stage1.append(row)
    with STAGE1.open("w", encoding="utf-8") as f:
        for r in stage1:
            f.write(json.dumps(r, ensure_ascii=False) + "\n")
    ok1 = [r for r in stage1 if r["extraction"] is not None]
    log(f"stage1: {len(ok1)}/{len(stage1)} parsed")

    # ---------------- Stage 2 ----------------
    survivors = [r for r in ok1 if r["extraction"]["has_concrete_math_operator"]
                 and r["extraction"]["novelty_and_lean_priority"] >= 3]
    vrank = {"TRUE": 0, "UNDECIDED": 1, "NO_CLAIM": 2, "PARSE_ERROR": 3, "FALSE": 4}
    survivors.sort(key=lambda r: (-r["extraction"]["novelty_and_lean_priority"],
                                  vrank.get(r["exact_q"]["verdict"], 9), r["chunk_id"]))
    top25 = survivors[:25]
    hits = [interpose(r) for r in top25]
    INTERPOSE.write_text(json.dumps({"schema": "bayt.pilot1.interpose.v1", "n_survivors": len(survivors),
                                     "n_interposed": len(hits), "h4_policy": "RAG matches whose id/title "
                                     "names ML/RL/quantization/inference/hardware tracks are quarantined "
                                     "locally and never sent to the API", "hits": hits},
                                    ensure_ascii=False, indent=2), encoding="utf-8")
    log(f"stage2: {len(survivors)} survivors, {len(hits)} interposed")

    # choose Stage-3 set: priority, exact-Q TRUE, operator-level candidates; <= 2 per source
    hit_by = {h["chunk_id"]: h for h in hits}

    def s3key(r: dict[str, Any]) -> tuple:
        h = hit_by.get(r["chunk_id"], {})
        return (-r["extraction"]["novelty_and_lean_priority"], vrank.get(r["exact_q"]["verdict"], 9),
                -int(h.get("local_operator_level_candidates", 0)), r["chunk_id"])

    chosen: list[dict[str, Any]] = []
    per_src: dict[str, int] = {}
    for r in sorted(top25, key=s3key):
        if r["exact_q"]["verdict"] == "FALSE" and len([x for x in top25 if x["exact_q"]["verdict"] != "FALSE"]) >= args.stage3_n:
            continue
        if per_src.get(r["source_key"], 0) >= 2:
            continue
        chosen.append(r)
        per_src[r["source_key"]] = per_src.get(r["source_key"], 0) + 1
        if len(chosen) >= args.stage3_n:
            break

    # ---------------- Stage 3 ----------------
    def dossier(r: dict[str, Any]) -> str:
        m = by_id[r["chunk_id"]]
        h = hit_by.get(r["chunk_id"], {})
        matches = [{"pillar": p["pillar"], "primitives": [(x["primitive"], x["level"]) for x in p["primitives"]]}
                   for p in h.get("pillars", []) if p["in_target_set"]]
        matches += [{"archive_node": x["node_id"], "title": x["title"]} for x in h.get("rag_target_matches", [])]
        return json.dumps({
            "chunk_id": r["chunk_id"], "metadata": {"author": m["author"], "work": m["work"], "source_kind": m["source_kind"]},
            "passage_arabic": m["text"], "stage1_extraction": r["extraction"],
            "local_exact_q_verification": r["exact_q"], "interposition_matches": matches,
        }, ensure_ascii=False, indent=1)

    reqs3 = [{"custom_id": f"s3-{r['chunk_id']}",
              "params": _params(frontier, STAGE3_SYSTEM, "Audit this single dossier and return the per-hit JSON.\n\n" + dossier(r),
                                STAGE3_SCHEMA_HIT, 24000, "high")} for r in chosen]
    compact = [{"chunk_id": r["chunk_id"], "author_and_work": r["extraction"]["author_and_work"],
                "bare_operator": r["extraction"]["bare_mathematical_operator"],
                "claim": r["extraction"]["exact_checkable_claim"], "exact_check": r["extraction"]["exact_check"],
                "local_exact_q": r["exact_q"]["verdict"], "priority": r["extraction"]["novelty_and_lean_priority"]}
               for r in chosen]
    reqs3.append({"custom_id": "s3-rank-top3",
                  "params": _params(frontier, STAGE3_SYSTEM,
                                    "Across ALL of the following audited hits, select and rank the top 3 pure-Init "
                                    "Lean 4 formalization targets for Foundation-0/bayt-al-hikma (no Mathlib, no "
                                    "sorry, `#print axioms` empty). Prefer exact, historically distinctive, locally "
                                    "verified claims. Return the ranking JSON.\n\n" + json.dumps(compact, ensure_ascii=False, indent=1),
                                    STAGE3_SCHEMA_RANK, 24000, "high")})
    bid3, res3 = submit_or_resume("stage3", frontier, reqs3, max_usd, args.poll_seconds)
    per_hit = []
    for r in chosen:
        out, status = parse_json_result(res3.get(f"s3-{r['chunk_id']}", {"type": "missing"}))
        per_hit.append({"chunk_id": r["chunk_id"], "status": status, "synthesis": out})
    rank, rstatus = parse_json_result(res3.get("s3-rank-top3", {"type": "missing"}))
    STAGE3.write_text(json.dumps({"model": frontier, "batch_id": bid3, "hits": per_hit,
                                  "ranking": rank, "ranking_status": rstatus}, ensure_ascii=False, indent=2),
                      encoding="utf-8")

    # ---------------- Report + receipt ----------------
    write_report_and_receipt(manifest, stage1, survivors, hits, chosen, per_hit, rank, info, bid1, bid3, max_usd)
    return 0


def write_report_and_receipt(manifest, stage1, survivors, hits, chosen, per_hit, rank, info, bid1, bid3, max_usd) -> None:
    ok1 = [r for r in stage1 if r["extraction"] is not None]
    ops = [r for r in ok1 if r["extraction"]["has_concrete_math_operator"]]
    verdicts: dict[str, int] = {}
    for r in ok1:
        v = r["exact_q"]["verdict"]
        verdicts[v] = verdicts.get(v, 0) + 1
    exact_true = [r for r in ok1 if r["exact_q"]["verdict"] == "TRUE"]
    exact_true_ops = [r for r in exact_true if r["extraction"]["has_concrete_math_operator"]]
    fam: dict[str, int] = {}
    for r in ops:
        f_ = r["extraction"]["operator_family"]
        fam[f_] = fam.get(f_, 0) + 1
    bridges_true, bridges_false, bridges_und = [], 0, 0
    for h in per_hit:
        for bv in ((h["synthesis"] or {}).get("bridge_verdicts") or []):
            if bv["verdict"] == "TRUE_EXACT_OPERATOR_TRANSFER":
                bridges_true.append((h["chunk_id"], bv["match"], bv["justification"]))
            elif bv["verdict"] == "FALSE_FRIEND":
                bridges_false += 1
            else:
                bridges_und += 1
    rows = ledger_rows()
    spent = ledger_spent()
    sav = sum((Fraction(r["cache_net_savings_usd"]) for r in rows), Fraction(0))
    usage = {k: sum(int(r["usage"][k]) for r in rows) for k in rows[0]["usage"]} if rows else {}
    controls = [r for r in ok1 if r["source_kind"] == "catalog_control"]
    controls_ok = all(not r["extraction"]["has_concrete_math_operator"] for r in controls)
    top3 = (rank or {}).get("top3") or []
    by_id = {m["chunk_id"]: m for m in manifest}

    L: list[str] = []
    L.append("# Bayt al-Hikma Mass Historical Mathematics Archaeology -- Pilot 1 Report\n")
    L.append(f"Generated {datetime.now(timezone.utc).strftime('%Y-%m-%d %H:%M UTC')} by `bayt_batch_archaeology.py` "
             f"(API Instrument #2). Non-chat, Message Batches only. H4 scope: historical mathematics, astronomy, optics.\n")
    L.append("## Summary\n")
    L.append(f"- Models (live discovery): fast tier `{info['fast_model']}`, frontier `{info['frontier_model']}`; Batches endpoint verified.")
    L.append(f"- Chunks scanned: {len(manifest)} from {len({m['source_key'] for m in manifest})} sources; parsed {len(ok1)}.")
    L.append(f"- Concrete operators extracted: {len(ops)}; survivors (priority >= 3): {len(survivors)}; interposed: {len(hits)}; frontier-audited: {len(chosen)}.")
    L.append(f"- Exact-Q verdicts over all parsed chunks: {json.dumps(verdicts, sort_keys=True)}. TRUE on concrete operators: {len(exact_true_ops)}.")
    L.append(f"- Bridge verdicts (frontier, strict Law 5): TRUE {len(bridges_true)}, FALSE_FRIEND {bridges_false}, UNDETERMINED {bridges_und}.")
    L.append(f"- Negative controls (catalog records) correctly rejected: {'yes' if controls_ok else 'NO'} ({len(controls)}).")
    L.append(f"- Spend: {fmt_usd(spent)} USD of {fmt_usd(max_usd, 2)} cap; net prompt-cache savings {fmt_usd(sav)} USD. Batches: `{bid1}`, `{bid3}`.\n")
    L.append("## Operator families (concrete operators)\n")
    L.append("| family | n |\n|---|---|")
    for k, v in sorted(fam.items(), key=lambda kv: (-kv[1], kv[0])):
        L.append(f"| {k} | {v} |")
    L.append("\n## Sources\n")
    L.append("| source | kind | author / work | chunks | concrete ops |\n|---|---|---|---|---|")
    for key, *_ in SOURCES + [(c[0],) for c in CATALOG_CONTROLS]:
        ms = [m for m in manifest if m["source_key"] == key]
        if not ms:
            continue
        n_ops = sum(1 for r in ops if r["source_key"] == key)
        L.append(f"| {key} | {ms[0]['source_kind']} | {ms[0]['author']} -- {ms[0]['work']} | {len(ms)} | {n_ops} |")
    L.append("\n## Exact-Q verified claims (TRUE)\n")
    L.append("Arithmetic truth of the claim as encoded from the passage, by `fractions.Fraction` (exact) or rigorous rational "
             "interval enclosure (pi, roots, sines). This verifies the arithmetic, not the transcription; fidelity to the "
             "passage is audited in Stage 3 for the frontier set only.\n")
    L.append("| chunk | family | claim | check | method |\n|---|---|---|---|---|")
    for r in exact_true:
        ex = r["extraction"]
        ec = ex["exact_check"]
        cl = (ex.get("exact_checkable_claim") or "").replace("|", "/").replace("\n", " ")[:110]
        L.append(f"| {r['chunk_id']} | {ex['operator_family']} | {cl} | `{ec['lhs']} {ec['relation']} {ec['rhs']}`"
                 f"{' (tol ' + ec['tolerance'] + ')' if ec['relation'] == 'approx' else ''} | {r['exact_q']['method']} |")
    other = [r for r in ok1 if r["exact_q"]["verdict"] in ("FALSE", "UNDECIDED", "PARSE_ERROR")]
    if other:
        L.append("\n### Claims not verified (FALSE / UNDECIDED / PARSE_ERROR)\n")
        L.append("| chunk | verdict | check |\n|---|---|---|")
        for r in other:
            ec = r["extraction"]["exact_check"]
            L.append(f"| {r['chunk_id']} | {r['exact_q']['verdict']} | `{ec['lhs']} {ec['relation']} {ec['rhs']}` {r['exact_q'].get('error', '')} |")
    L.append("\n## Stage 2 -- interposition (top 25 survivors)\n")
    L.append("Local, $0. `OPERATOR_TEXT` = the matched primitive occurs in the label-stripped operator text; "
             "`VOCABULARY_ONLY` = it matched only the title/author name (false-friend risk). RAG matches naming "
             "ML/RL/quantization/inference/hardware tracks are quarantined under H4 and never sent to the API.\n")
    L.append("| chunk | target pillars (level) | allowed archive matches | H4-quarantined |\n|---|---|---|---|")
    for h in hits:
        if not h.get("available"):
            L.append(f"| {h['chunk_id']} | interpose unavailable | | |")
            continue
        tp = "; ".join(f"{p['pillar']}({'/'.join(sorted({x['level'].split('(')[0] for x in p['primitives']}))})"
                       for p in h["pillars"] if p["in_target_set"]) or "-"
        al = ", ".join(x["node_id"] for x in h["rag_target_matches"]) or "-"
        L.append(f"| {h['chunk_id']} | {tp} | {al} | {len(h['rag_h4_quarantined'])} |")
    L.append("\n## Stage 3 -- frontier audit\n")
    for h in per_hit:
        s = h["synthesis"]
        m = by_id[h["chunk_id"]]
        L.append(f"### {h['chunk_id']} -- {m['author']}, {m['work']}\n")
        if not s:
            L.append(f"_no synthesis ({h['status']})_\n")
            continue
        L.append(f"- Fidelity: **{s['fidelity']}** -- {s['fidelity_notes']}")
        L.append(f"- Own terms: {s['own_terms_statement']}")
        L.append(f"- Bare operator: {s['bare_operator_statement']}")
        L.append(f"- Exact-Q script spec: {s['exact_q_script_spec']}")
        L.append(f"- Exact-Q diagnosis: {s['exact_q_diagnosis']}")
        for bv in s["bridge_verdicts"]:
            L.append(f"- Bridge `{bv['match']}`: **{bv['verdict']}** -- {bv['justification']}")
        for t in s["lean_targets"][:3]:
            L.append(f"- Lean target `{t['theorem_name']}` (Init-only feasible: {t['init_only_feasible']}):\n\n```lean\n{t['lean_statement']}\n```\n  Strategy: {t['proof_strategy']}")
        L.append("")
    L.append("## Top 3 pure-Init Lean 4 targets (frontier cross-ranking)\n")
    for t in sorted(top3, key=lambda t: t["rank"]):
        L.append(f"{t['rank']}. **{t['theorem_name']}** ({t['chunk_id']}) -- {t['why_this_rank']}\n\n```lean\n{t['lean_statement']}\n```\n   Strategy: {t['proof_strategy']}\n")
    if rank:
        L.append(f"Programme notes: {rank.get('programme_notes', '')}\n")
    L.append("Lean statements above are proposals from the frontier model; they have not been compiled in this pilot.\n")
    L.append("## Spend ledger\n")
    L.append("| stage | model | batch | ok/total | input | cache write | cache read | output | USD |\n|---|---|---|---|---|---|---|---|---|")
    for r in rows:
        u = r["usage"]
        L.append(f"| {r['stage']} | {r['model']} | `{r['batch_id']}` | {r['succeeded']}/{r['n_requests']} | {u['input_tokens']} | "
                 f"{u['cache_creation_input_tokens']} | {u['cache_read_input_tokens']} | {u['output_tokens']} | {r['usd']} |")
    L.append(f"\nTotal {fmt_usd(spent)} USD (exact Fraction accounting, batch 50% applied; cache write 1.25x, read per-model multiplier). Cap {fmt_usd(max_usd, 2)} USD.\n")
    L.append("## Caveats\n")
    L.append("- al-Kashi, al-Karaji, al-Buzjani, Ibn 'Iraq, al-Kindi and Khayyam have no primary full text in this corpus "
             "(their folders hold catalogs/PDF pointers only); they are reached only through Sezgin's GAS V/VI secondary passages.")
    L.append("- Several primary texts are OCR (al-Qanun al-Mas'udi especially); chunks were gated by an Arabic-word ratio >= 0.55.")
    L.append("- Exact-Q verifies the arithmetic of the claim as the fast-tier model encoded it; a TRUE does not by itself prove the "
             "passage states it. Stage 3 audits fidelity for the frontier set only.")
    L.append("- Interposition is a lexical gate; bridge truth is decided only by the Stage 3 Law-5 audit.")
    REPORT.write_text("\n".join(L) + "\n", encoding="utf-8")
    rsha = hashlib.sha256(REPORT.read_bytes()).hexdigest()

    status = "PASS" if (ok1 and spent <= max_usd and per_hit and any(h["synthesis"] for h in per_hit)) else "PARTIAL"
    top_names = ",".join(t["theorem_name"] for t in sorted(top3, key=lambda t: t["rank"])) or "none"
    receipt = [
        f"STATUS={status}",
        f"MODELS_USED={info['fast_model']}(stage1),{info['frontier_model']}(stage3)",
        f"CHUNKS_SCANNED={len(manifest)} (parsed {len(ok1)}; catalog controls rejected={'yes' if controls_ok else 'no'})",
        f"OPERATORS_EXTRACTED={len(ops)} (survivors p>=3: {len(survivors)}; interposed: {len(hits)}; frontier-audited: {len(chosen)})",
        f"INTERPOSE_TRUE_BRIDGES={len(bridges_true)} (false friends {bridges_false}; undetermined {bridges_und})",
        f"EXACT_Q_VERIFIED={len(exact_true_ops)} TRUE on concrete operators (all verdicts {json.dumps(verdicts, sort_keys=True)})",
        f"TOP_LEAN_TARGETS={top_names}",
        f"TOTAL_USD_SPENT={fmt_usd(spent)}",
        f"BUDGET_CAP_USD={fmt_usd(max_usd, 2)}",
        f"CACHE_SAVINGS_NOTE=net prompt-cache savings {fmt_usd(sav)} USD; cache_read_tokens={usage.get('cache_read_input_tokens', 0)} cache_write_tokens={usage.get('cache_creation_input_tokens', 0)}; batch 50% on all",
        f"BATCH_IDS={bid1},{bid3}",
        f"REPORT_SHA256={rsha}",
        "H4=historical mathematics/astronomy/optics only; ML/RL/quant archive matches quarantined locally",
        f"VERDICT={status}",
    ]
    RECEIPT.write_text(scrub("\n".join(receipt)) + "\n", encoding="utf-8")
    log(f"report sha256 {rsha}; receipt written ({len(receipt)} lines); status {status}")


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except PilotAbort as e:
        print(scrub(f"ABORT: {e}"), file=sys.stderr)
        raise SystemExit(3) from None
