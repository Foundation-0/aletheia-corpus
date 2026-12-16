#!/usr/bin/env python3
"""API Instrument #2 -- Pilot 2: historical physics, optics, mechanics, astronomy & acoustics archaeology.

Builds on the verified Pilot 1 pipeline (../api_bayt_archaeology/bayt_batch_archaeology.py), which is
imported as a library: its exact-Fraction pricing, budget guard, ledger, stdlib HTTP client, in-memory
key loader, chunker and rigorous exact-Q / rational-interval evaluator are reused unchanged. Only
the output paths are rebound to this directory.

  Stage 0  live model discovery + Message Batches reachability ($0)
  Sampling deterministic 240-chunk manifest (235 physics-prioritised + 5 catalog negative controls),
           excluding every span already scanned in Pilot 1
  Stage 1  one Message Batch on claude-haiku-5-5 (cached Own-Terms-First physics system prompt)
  Stage 2  $0 local: exact-Q oracle + verbatim-quote / digit grounding + H4-quarantined interposition
           directly against epistemic_rag.sqlite (non-ML pillars only)
  Stage 3  one Message Batch on claude-opus-5-5 (12-16 survivors + 1 cross-ranking, cached domain brief)
  Stage 4  $0 local: static safety gate + Lean 4 v4.36.0 compile + `#print axioms` on every blueprint

Crash safety: STATE.json is written *before* each batch POST (intent marker with request digest) and
immediately after (batch id). A rerun resumes the recorded batch; an intent marker without an id makes
the rerun look the batch up on the server instead of paying twice. No bare asserts. No floats in money
or verification.

Run:  python3 -I -B bayt_physics_pilot2.py --max-usd 10.00
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import re
import shutil
import sqlite3
import subprocess
import sys
import tempfile
import time
from datetime import datetime, timezone
from fractions import Fraction
from pathlib import Path
from typing import Any

HOME = Path.home()
OUT = Path(__file__).resolve().parent
P1_DIR = HOME / "Projects" / "expedition" / "scratch" / "api_bayt_archaeology"
P1_SCRIPT = P1_DIR / "bayt_batch_archaeology.py"
P1_MANIFEST = P1_DIR / "PILOT1_MANIFEST.jsonl"
RAG_DB = HOME / "Projects" / "expedition" / "cartography" / "epistemic_rag.sqlite"
LEAN_BIN = HOME / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean"
RECEIPT = HOME / "Projects" / "expedition" / "scratch" / "api_bayt_physics_pilot2_receipt.txt"

MANIFEST = OUT / "PILOT2_MANIFEST.jsonl"
STAGE1 = OUT / "STAGE1_RESULTS.jsonl"
STAGE2 = OUT / "STAGE2_ORACLE_INTERPOSE.json"
STAGE3 = OUT / "STAGE3_SYNTHESIS.json"
STAGE4 = OUT / "STAGE4_LEAN_CHECK.json"
LEAN_DIR = OUT / "lean_blueprints"
REPORT = OUT / "PILOT2_PHYSICS_REPORT.md"

N_TOTAL = 240
N_CONTROLS = 5

# ----------------------------------------------------------------------------------------
# Import Pilot 1 as a library and rebind its output paths to this directory.
# ----------------------------------------------------------------------------------------
_spec = importlib.util.spec_from_file_location("bayt_p1", P1_SCRIPT)
if _spec is None or _spec.loader is None:
    raise SystemExit(f"cannot load {P1_SCRIPT}")
P1 = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(P1)
P1.OUT = OUT
P1.LEDGER = OUT / "SPEND_LEDGER.jsonl"
P1.STATE = OUT / "STATE.json"
P1.MODELS_JSON = OUT / "MODELS_DISCOVERED.json"
P1.MANIFEST = MANIFEST
P1.STAGE1 = STAGE1
P1.STAGE3 = STAGE3
P1.REPORT = REPORT
P1.RECEIPT = RECEIPT
P1.INTERPOSE = STAGE2

PilotAbort = P1.PilotAbort
log = P1.log
scrub = P1.scrub
fmt_usd = P1.fmt_usd

# ----------------------------------------------------------------------------------------
# Corpus sampling
# ----------------------------------------------------------------------------------------
OPTICS = ["انعكاس", "ينعكس", "انعطاف", "ينعطف", "مرآة", "المرآة", "مرايا", "المرايا", "شعاع", "الشعاع",
          "ضوء", "الضوء", "الأضواء", "البصر", "المبصر", "مقعرة", "محدبة", "كرية", "محرقة", "الإحراق",
          "قوس قزح", "الهالة", "الشفيف", "المشف", "الخيال", "الصورة", "سهم"]
MECH = ["ثقل", "الثقل", "الأثقال", "ثقيل", "خفيف", "الخفة", "ميزان", "القرسطون", "القبان", "مركز الثقل",
        "الوزن", "وزن", "رطل", "مثقال", "الكثافة", "الكثيف", "حجم", "الماء", "حيل", "بكرة", "الدولاب"]
KINE = ["حركة", "الحركة", "متحرك", "سرعة", "السرعة", "بطء", "زمان", "الزمان", "مسافة", "الخلاء", "الملاء",
        "الميل", "قسري", "فلك التدوير", "التدوير", "الحامل", "الخارج المركز", "معدل المسير", "اختلاف المنظر"]
GEO = ["محيط الأرض", "قطر الأرض", "نصف قطر", "انحطاط", "الأفق", "جبل", "ذراع", "فرسخ", "مساحة الأرض"]
ACOU = ["نغم", "النغم", "نغمة", "الموسيقى", "الموسيقي", "لحن", "الألحان", "الأوتار", "الذي بالكل",
        "الذي بالخمسة", "الذي بالأربعة", "طنين", "إيقاع", "الصوت", "المثل والنصف", "المثل والثلث"]
DOMAIN_TERMS = {"optics": OPTICS, "mech": MECH, "kine": KINE, "geo": GEO, "acou": ACOU}
ALL_PHYS = OPTICS + MECH + KINE + GEO + ACOU

A = "02_astronomy/"
MATH = "03_mathematics/"
PHY = "04_physics_optics/"
PAL = A + "ptolemaeus_arabus_corpus/pal_arabic_fulltexts.jsonl"
OA = A + "openiti_classical_astronomy/openiti_classical_astronomy.jsonl"
OP = PHY + "openiti_classical_physics_optics/openiti_classical_physics_optics.jsonl"

# (key, rel path, record idx, quota, kind, author, work, domain boosts, coverage targets)
SOURCES: list[tuple[str, str, int, int, str, str, str, tuple[str, ...], tuple[str, ...]]] = [
    # --- 04 physics / optics (primary) ---
    ("manazir", OP, 1, 60, "primary", "Ibn al-Haytham", "Kitab al-Manazir", ("optics",), ()),
    ("shifa", OP, 0, 14, "primary", "Ibn Sina", "al-Shifa': al-Tabi'iyyat (al-Sama' al-tabi'i)", ("kine", "mech"),
     ("الخلاء", "السرعة", "الميل", "الثقل", "الزمان", "المسافة", "قسري")),
    ("gas4", PHY + "fuat_sezgin_gas_alchemy_chemistry/fuat_sezgin_gas_alchemy_chemistry.jsonl", 0, 6,
     "secondary_scholarship", "Fuat Sezgin (GAS IV)", "Geschichte des arabischen Schrifttums IV", ("mech",),
     ("ميزان الحكمة", "الأوزان", "البيروني", "الكندي", "الثقل", "الميزان")),
    # --- 02 astronomy ---
    ("qanun", A + "abu_al_rayhan_al_biruni_362_440h/al_qanun_al_masudi/al_biruni_qanun_masudi.jsonl", 0, 22,
     "primary", "al-Biruni", "al-Qanun al-Mas'udi", ("geo", "kine"),
     ("انحطاط الأفق", "انحطاط", "نصف قطر الأرض", "قطر الأرض", "محيط الأرض", "مساحة الأرض", "فلك التدوير",
      "الخارج المركز", "معدل المسير", "اختلاف المنظر", "البعد الأبعد", "الجيب")),
    ("gas6", A + "fuat_sezgin_gas_astronomy/fuat_sezgin_gas_astronomy.jsonl", 0, 14, "secondary_scholarship",
     "Fuat Sezgin (GAS VI, astronomy)", "Geschichte des arabischen Schrifttums VI", ("geo", "kine", "optics"),
     ("ابن الهيثم", "محيط الأرض", "مساحة الأرض", "قطر الأرض", "البيروني", "حبش", "ابن يونس", "البتاني",
      "الفرغاني", "بنو موسى", "الخازن", "فلك التدوير", "ثابت بن قرة", "الكوهي", "الحركة", "الأرصاد")),
    ("battani", OA, 0, 10, "primary", "al-Battani", "al-Zij al-Sabi'", ("kine",), ()),
    ("astrolabe", OA, 1, 6, "primary", "al-Biruni", "Isti'ab al-wujuh al-mumkina fi san'at al-asturlab", ("kine",), ()),
    ("durar", OA, 2, 3, "primary", "al-Biruni", "al-Durar fi sath al-ukar", (), ()),
    ("pal-tahrir", PAL, 8, 8, "primary", "Nasir al-Din al-Tusi", "Tahrir al-Majisti", ("kine",), ("التدوير", "الخارج المركز")),
    ("pal-majisti", PAL, 6, 7, "primary", "Ptolemy (tr. Ishaq/Thabit)", "al-Majisti", ("kine",), ()),
    ("pal-khazin", PAL, 14, 4, "primary", "Abu Ja'far al-Khazin", "Sharh al-Majisti", ("kine",), ()),
    ("pal-shukuk", PAL, 19, 8, "primary", "Ibn al-Haytham", "Hall shukuk fi Kitab al-Majisti", ("kine", "optics"), ()),
    ("pal-thabit-idah", PAL, 13, 3, "primary", "Thabit ibn Qurra", "Fi Idah al-wajh alladhi dhakara Batlamyus", ("kine",), ()),
    ("pal-tastih", PAL, 0, 3, "primary", "Ptolemy (Arabic tr.)", "Kitab Tastih basit al-kura", (), ()),
    ("pal-iqtisas", PAL, 1, 4, "primary", "Ptolemy (Arabic tr.)", "Kitab al-Iqtisas", ("kine",), ()),
    ("pal-tashil", PAL, 2, 2, "primary", "Thabit ibn Qurra", "Tashil al-Majisti", ("kine",), ()),
    ("pal-urdi-a", PAL, 18, 1, "primary", "Mu'ayyad al-Din al-'Urdi", "Muqaddima fi tashih burhan al-shakl al-rabi'", (), ()),
    ("pal-urdi-b", PAL, 21, 1, "primary", "Mu'ayyad al-Din al-'Urdi", "Muqaddima bi-ha yatimmu burhan al-shakl al-rabi'", (), ()),
    ("pal-ikhtilafat", PAL, 9, 1, "primary", "Anonymous", "Muqaddima nafi'a fi ma'rifat al-ikhtilafat", ("kine",), ()),
    # --- 03 mathematics, physics-facing ---
    ("gas5", MATH + "fuat_sezgin_gas_mathematics/fuat_sezgin_gas_mathematics.jsonl", 0, 24, "secondary_scholarship",
     "Fuat Sezgin (GAS V, mathematics)", "Geschichte des arabischen Schrifttums V", ("optics", "mech"),
     ("المحرقة", "مراكز الأثقال", "مركز الثقل", "القوهي", "أرشميدس", "بنو موسى", "بني موسى", "ابن الهيثم",
      "الكندي", "الشعاعات", "الموسيقى", "الميزان", "الخازني", "إيرن", "الحيل", "المناظر", "ثابت بن قرة",
      "منالاوس", "المخروطات", "البيروني", "أبو سهل", "الأثقال", "المرايا", "المرآة")),
    ("zilal", MATH + "abu_al_rayhan_al_biruni_362_440h/ifrad_al_maqal_amr_al_zilal/al_biruni_amr_al_zilal.jsonl", 0, 10,
     "primary", "al-Biruni", "Ifrad al-maqal fi amr al-zilal", ("optics", "geo"), ("الشعاع", "الضوء", "الأفق", "المقياس")),
    ("awtar", MATH + "abu_al_rayhan_al_biruni_362_440h/istikhraj_al_awtar/al_biruni_istikhraj_al_awtar.jsonl", 0, 3,
     "primary", "al-Biruni", "Istikhraj al-awtar fi al-da'ira", (), ("أرشميدس",)),
    ("conics", MATH + "thabit_ibn_qurra_al_harrani_221_288h/makhrutat_abollonius/thabit_ibn_qurra_makhrutat.jsonl", 0, 3,
     "primary", "Apollonius (Arabic, Thabit ibn Qurra)", "Kitab al-Makhrutat", (), ()),
    ("nicomachus", MATH + "thabit_ibn_qurra_al_harrani_221_288h/madkhal_niqumakhus/thabit_ibn_qurra_niqumakhus_arithmetic.jsonl", 0, 4,
     "primary", "Nicomachus (tr. Thabit ibn Qurra)", "al-Madkhal ila 'ilm al-'adad", ("acou",),
     ("تأليف", "التأليفي", "الموسيقى", "اللحون", "المثل والنصف", "المثل والثلث")),
    ("mafatih", MATH + "abu_abdallah_al_khwarizmi_al_katib_320_387h/mafatih_al_ulum/al_khwarizmi_mafatih_al_ulum.jsonl", 0, 6,
     "primary", "Abu 'Abdallah al-Khwarizmi al-Katib", "Mafatih al-'ulum", ("acou", "mech"),
     ("الموسيقى", "النغم", "الحيل", "جر الأثقال", "الأثقال", "القرسطون", "المناظر", "الإيقاع")),
    ("hind", MATH + "openiti_classical_mathematics/openiti_classical_mathematics.jsonl", 0, 8, "primary",
     "al-Biruni", "Tahqiq ma li-l-Hind", ("geo", "mech"),
     ("تجذب", "جاذب", "قطر الأرض", "محيط الأرض", "دوران الأرض", "حركة الأرض", "الأثقال", "الأوزان", "المكاييل")),
]

# 5 negative controls: catalog / bibliographic records only (expected has_concrete_math_operator=false).
# Two are deliberately "hard" (machine descriptions; constellation star counts).
CONTROLS = [
    ("ctl-bl-astro-a", A + "british_library_astronomy_manuscripts/bl_qdl_astronomy.jsonl", 0, "British Library QDL astronomy manuscripts catalog (records from start)"),
    ("ctl-bl-astro-b", A + "british_library_astronomy_manuscripts/bl_qdl_astronomy.jsonl", 55, "British Library QDL astronomy manuscripts catalog (records from #55)"),
    ("ctl-pal-facs", A + "pal_arabic_manuscript_facsimiles/pal_arabic_facsimiles_catalog.jsonl", 0, "Ptolemaeus Arabus manuscript facsimile catalog"),
    ("ctl-jazari", "04_optics_mechanics_chemistry/badi_al_zaman_al_jazari_530_602h/al_hiyal_mechanical_devices/al_jazari_machines_catalog.jsonl", 0, "al-Jazari machines catalog (modern descriptive records)"),
    ("ctl-sufi", A + "abd_al_rahman_al_sufi_291_376h/suwar_al_kawakib_al_thabitah/suwar_al_kawakib_catalog.jsonl", 0, "al-Sufi constellations catalog (modern descriptive records)"),
]


def _pilot1_spans() -> dict[tuple[str, int], list[tuple[int, int]]]:
    spans: dict[tuple[str, int], list[tuple[int, int]]] = {}
    if not P1_MANIFEST.is_file():
        raise PilotAbort("Pilot 1 manifest missing; cannot enforce the no-rescan rule")
    for line in P1_MANIFEST.read_text(encoding="utf-8").splitlines():
        if line.strip():
            r = json.loads(line)
            spans.setdefault((r["rel_path"], int(r["record_index"])), []).append((int(r["char_start"]), int(r["char_end"])))
    return spans


def _overlaps(a: int, b: int, used: list[tuple[int, int]]) -> bool:
    return any(a < y and x < b for x, y in used)


def _phys_score(chunk: str, domains: tuple[str, ...]) -> int:
    hits = sum(chunk.count(t) for t in ALL_PHYS)
    hits += sum(2 * chunk.count(t) for d in domains for t in DOMAIN_TERMS[d])
    return hits


def sample_manifest() -> list[dict[str, Any]]:
    p1 = _pilot1_spans()
    manifest: list[dict[str, Any]] = []
    shortfall = 0
    excluded_p1 = 0
    for key, rel, idx, quota, kind, author, work, domains, targets in SOURCES:
        rec = P1._read_record(rel, idx)
        text = (rec.get("full_text") or "").replace("\r\n", "\n").replace("\r", "\n")
        used = p1.get((rel, idx), [])
        scored = []
        for ci, (a, b) in enumerate(P1._chunk(text)):
            if _overlaps(a, b, used):
                excluded_p1 += 1
                continue
            body = text[a:b]
            s, q = P1._score(body)
            if q < Fraction(55, 100):
                continue
            k = Fraction(1000, max(1, len(body)))
            scored.append((ci, a, b, s + 3 * k * _phys_score(body, domains)))
        chosen: list[tuple[int, int, int, Fraction]] = []
        for name in targets:  # coverage first: best chunk mentioning each target term
            if len(chosen) >= quota:
                break
            cands = [c for c in scored if name in text[c[1]:c[2]] and c not in chosen and c[3] > 0]
            if cands:
                chosen.append(max(cands, key=lambda c: (c[3], -c[0])))
        if not targets:  # positional spread: best chunk per contiguous bin
            n = len(scored)
            for bi in range(quota):
                lo, hi = bi * n // quota, (bi + 1) * n // quota
                bin_ = [c for c in scored[lo:hi] if c not in chosen]
                if bin_:
                    chosen.append(max(bin_, key=lambda c: (c[3], -c[0])))
        rest = sorted((c for c in scored if c not in chosen), key=lambda c: (-c[3], c[0]))
        chosen += rest[: max(0, quota - len(chosen))]
        shortfall += quota - len(chosen)
        for ci, a, b, s in sorted(chosen, key=lambda c: c[0]):
            body = text[a:b]
            manifest.append({
                "chunk_id": f"{key}-{ci:04d}", "source_key": key, "source_kind": kind, "rel_path": rel,
                "record_index": idx, "char_start": a, "char_end": b, "author": author, "work": work,
                "record_title": rec.get("title", ""), "record_author": rec.get("author", ""),
                "char_len": len(body), "signal_score": fmt_usd(s, 3),
                "sha256": hashlib.sha256(body.encode("utf-8")).hexdigest(), "text": body})
    if shortfall:  # top up from the largest physics pool (Manazir), still excluding Pilot 1 + duplicates
        rel, idx = OP, 1
        text = (P1._read_record(rel, idx).get("full_text") or "").replace("\r\n", "\n").replace("\r", "\n")
        have = {m["chunk_id"] for m in manifest}
        pool = []
        for ci, (a, b) in enumerate(P1._chunk(text)):
            cid = f"manazir-{ci:04d}"
            if cid in have or _overlaps(a, b, p1.get((rel, idx), [])):
                continue
            body = text[a:b]
            s, q = P1._score(body)
            if q >= Fraction(55, 100):
                pool.append((s + 3 * Fraction(1000, len(body)) * _phys_score(body, ("optics",)), ci, a, b))
        for s, ci, a, b in sorted(pool, key=lambda t: (-t[0], t[1]))[:shortfall]:
            body = text[a:b]
            manifest.append({
                "chunk_id": f"manazir-{ci:04d}", "source_key": "manazir", "source_kind": "primary", "rel_path": rel,
                "record_index": idx, "char_start": a, "char_end": b, "author": "Ibn al-Haytham", "work": "Kitab al-Manazir",
                "record_title": "كتاب المناظر", "record_author": "الحسن بن الهيثم", "char_len": len(body),
                "signal_score": fmt_usd(s, 3), "sha256": hashlib.sha256(body.encode("utf-8")).hexdigest(), "text": body})
    for key, rel, start, label in CONTROLS:
        rows = [json.loads(x) for x in (P1.DATASET / rel).read_text(encoding="utf-8").split("\n") if x.strip()]
        parts, total = [], 0
        for r in rows[start:]:
            line = " | ".join(str(v) for k, v in r.items() if isinstance(v, (str, int)) and "url" not in k.lower())
            line = line[:700]
            if total + len(line) > 3000:
                break
            parts.append(line)
            total += len(line) + 1
        body = "\n".join(parts)
        manifest.append({
            "chunk_id": f"{key}-0000", "source_key": key, "source_kind": "catalog_control", "rel_path": rel,
            "record_index": -1, "char_start": start, "char_end": start + len(parts), "author": label,
            "work": "catalog records (negative control)", "record_title": label, "record_author": "",
            "char_len": len(body), "signal_score": "n/a",
            "sha256": hashlib.sha256(body.encode("utf-8")).hexdigest(), "text": body})
    ids = [m["chunk_id"] for m in manifest]
    if len(ids) != len(set(ids)):
        raise PilotAbort("duplicate chunk ids in manifest")
    log(f"sampling: excluded {excluded_p1} Pilot-1-overlapping spans; shortfall topped up = {shortfall}")
    with MANIFEST.open("w", encoding="utf-8") as f:
        for m in manifest:
            f.write(json.dumps({k: v for k, v in m.items() if k != "text"}, ensure_ascii=False) + "\n")
    return manifest


# ----------------------------------------------------------------------------------------
# Prompts / schemas
# ----------------------------------------------------------------------------------------
STAGE1_SYSTEM = """You are a historian of the exact sciences working on the Bayt al-Hikma archaeology programme, Pilot 2: historical PHYSICS. You read one passage at a time, from classical Arabic writing on optics, statics, hydrostatics, kinematics, astronomy, geodesy and music theory (Ibn al-Haytham's Kitab al-Manazir and Hall shukuk fi al-Majisti; Ibn Sina's al-Shifa' natural philosophy; al-Biruni's al-Qanun al-Mas'udi, Ifrad al-maqal fi amr al-zilal, Istikhraj al-awtar, Tahqiq ma li-l-Hind, astrolabe and projection treatises; al-Battani's Zij; Ptolemy's Almagest and other works in Arabic translation; Nasir al-Din al-Tusi's Tahrir al-Majisti; Abu Ja'far al-Khazin; Thabit ibn Qurra; al-'Urdi; Nicomachus in Thabit's Arabic; the Mafatih al-'ulum; Apollonius' Conics), or from Fuat Sezgin's Arabic-language Geschichte des arabischen Schrifttums (volumes IV, V, VI), or from a catalog. Your only task is faithful extraction under the Own-Terms-First discipline (Law 5).

LAW 5 -- OWN TERMS FIRST, THEN STRIP (Stage A -> Stage B)
Stage A (historical_own_terms): state what the passage does in the author's own conceptual frame and vocabulary, transliterated with a short English gloss. Useful vocabulary:
  optics -- daw' (light), shu'a' (ray), basar / ibsar (vision), in'ikas (reflection), in'itaf (refraction), mir'at (mirror): musattaha (plane), kuriyya muqa''ara / muhaddaba (concave / convex spherical), makhrutiyya, ustuwaniyya; mir'at muhriqa (burning mirror), nuqtat al-ihraq; 'amud (normal), zawiyat al-in'ikas, khayal (image), mawdi' al-khayal (image location), jism mushiff (transparent body), qaws quzah (rainbow), hala (halo), al-bayt al-muzlim (dark chamber).
  statics / hydrostatics -- thiql (weight, heaviness), khiffa (lightness), mizan (balance), qarastun / qabban (steelyard), 'amud al-mizan (beam), markaz al-thiql (centre of gravity), al-wazn al-nau'i (specific weight), hajm (volume), al-ma' (water), ritl, mithqal, dirham, hiyal (ingenious devices), mayl (inclination / tendency).
  kinematics -- haraka (motion), sur'a (speed), but' (slowness), zaman (time), masafa (distance), khala' (void), mala' (plenum), haraka qasriyya / tabi'iyya (forced / natural motion), mu'awaqa (resistance).
  astronomy -- falak al-tadwir (epicycle), al-falak al-hamil (deferent), al-kharij al-markaz (eccentric), mu'addil al-masir (equant), ikhtilaf al-manzar (parallax), ta'dil (equation), al-bu'd al-ab'ad (apogee), mayl (declination), matali' (ascensions), jayb (sine, radius 60), watar (chord), zill (shadow / cotangent-type function), qaws (arc).
  geodesy -- inhitat al-ufuq (dip of the horizon), nisf qutr al-ard (Earth radius), muhit al-ard (circumference), farsakh, mil, dhira' (cubit), jabal (mountain), qiyas al-ard.
  music -- nagham / naghma (note), lahn, watar (string), al-dhi bi-l-kull (octave), al-dhi bi-l-khamsa (fifth), al-dhi bi-l-arba'a (fourth), tanin (whole tone), al-mithl wa-l-nisf (3:2), al-mithl wa-l-thulth (4:3), al-ta'lif (harmonic composition), iqa' (rhythm).
Do NOT smuggle modern apparatus into Stage A: no vectors, forces in Newtons, wave equations, functions, limits, derivatives, 'density' as mass/volume in modern units, 'trigonometric identity', or 'variable x'. Name things as the author names them. For Sezgin's secondary scholarship, Stage A describes what Sezgin reports the historical author did; never invent technical content Sezgin does not state.
Stage B (bare_mathematical_operator): only after Stage A, strip every historical label and write the bare, domain-free mathematical or physical operator the passage actually executes or asserts, in one or two precise sentences. Examples: "equal-angle reflection: incident and reflected rays make equal angles with the normal and lie in one plane with it"; "on a spherical mirror, find the point reflecting a given source point to a given eye point (Alhazen's problem; reduces to a quartic)"; "refraction toward the normal when passing into a denser medium; deviation increases with incidence angle (qualitative)"; "law of the lever: weights in equilibrium are inversely proportional to their arm lengths"; "specific weight as ratio of weight to weight of an equal volume of water"; "displacement on the eccentric equals displacement on an equivalent epicycle (eccentric-epicycle equivalence)"; "rolling a circle inside a circle of twice its radius makes a point trace a diameter (Tusi couple, linear motion from two circular motions)"; "Earth radius from dip angle a seen from a mountain of height h: R = h cos(a) / (1 - cos(a))"; "musical consonances as superparticular ratios 2:1, 3:2, 4:3, 9:8 with 3:2 * 4:3 = 2:1"; "uniform motion: distance proportional to time at fixed speed". Be operator-exact. If the passage only names a topic without executing or asserting a concrete operation, say so and set has_concrete_math_operator to false.

WHAT COUNTS AS A CONCRETE OPERATOR
true  -- the passage executes or asserts a specific computation, construction, proof step, table rule, numerical parameter, ratio, identity, inequality, equilibrium condition, or optical / kinematic / acoustic law (a qualitative law counts if it is stated precisely, e.g. angle of reflection equals angle of incidence).
false -- biography, bibliography, manuscript lists, praise, cosmology without a law or computation, astrological judgement, alchemical 'balance of the natures' talk with no physical weighing, OCR noise too damaged to recover a computation, a table of contents. Catalog records are ALWAYS false, even when they contain numbers or describe machines -- a catalog describes, it does not execute. Be strict: a list of book titles about optics is NOT an optical operator.

EXACT CHECKABLE CLAIM
If (and only if) the passage itself states an explicit number, ratio, sexagesimal constant, identity, inequality or geometric equality, put a SHORT verbatim quote (copied character-for-character from the passage, 3-25 words, Arabic as written) in claim_quote, a closely faithful paraphrase in exact_checkable_claim, and encode it in exact_check so it can be verified mechanically with exact rational arithmetic. Otherwise claim_quote = "", exact_checkable_claim = null and relation "none". Encode ONLY what the passage states; never import a value from memory to make a check pass; never check a modern constant the author did not state. Grammar for lhs / rhs / tolerance (plain ASCII):
  integers 17 ; decimals 3.25 ; sexagesimal 3;8,30 means 3 + 8/60 + 30/3600 and 1,5;30 means 65.5 ; operators + - * / ^ (integer exponent only) and parentheses ; pi ; sqrt(x) ; cbrt(x) ; root[k](x) ; sin_deg(x) cos_deg(x) tan_deg(x) cot_deg(x) with x in degrees ; crd_deg(x) = chord of x degrees in a circle of radius 1 (so a chord in a radius-60 circle is 60*crd_deg(x) and a radius-60 sine is 60*sin_deg(x)).
  relation is one of "==", "<", "<=", ">", ">=", "approx", "none". Use "approx" for historical tabulated, measured or rounded values with tolerance = half a unit in the last stated place (seconds of a part: 1/7200; whole cubits: 1/2). Use "none" with empty lhs/rhs/tolerance when there is no checkable claim.
  Examples: {"lhs":"60*sin_deg(1)","relation":"approx","rhs":"1;2,49,43","tolerance":"1/(2*60^3)"} ; {"lhs":"(3/2)*(4/3)","relation":"==","rhs":"2","tolerance":""} ; {"lhs":"(9/8)^6","relation":">","rhs":"2","tolerance":""} ; {"lhs":"10*3","relation":"==","rhs":"5*6","tolerance":""} (lever: weight 10 at arm 3 balances weight 5 at arm 6) ; {"lhs":"652*cos_deg(0;34)/(1-cos_deg(0;34))","relation":"approx","rhs":"3,28,0","tolerance":"1/2"} (only if the passage gives height 652, dip 0;34 and that radius).

PRIORITY FOR PURE-Init LEAN 4 FORMALIZATION (novelty_and_lean_priority, integer 1-5)
5 = crisp exact statement over Nat / Int / rationals, decidable or provable in core Lean 4 without Mathlib, historically distinctive (an explicit consonance-ratio lattice fact, a lever equilibrium with stated weights, a specific-weight ratio, a sexagesimal parameter bound, an exact Earth-radius computation from stated data);
4 = exact and formalizable with modest encoding (reflection geometry reduced to rational coordinates, a tabulated value checkable as a rational inequality, epicycle/eccentric equivalence on rational points);
3 = a genuine operator but formalization needs real-number or geometric infrastructure (Alhazen's quartic in general, refraction laws);
2 = qualitative operator stated without quantities;
1 = nothing formalizable (biography, catalog, noise).

OUTPUT
Return only the JSON object required by the schema. author_and_work: as named in the passage itself (Arabic as written, then a transliteration), else from metadata marked "(from metadata)". physical_domain is the closest single domain. passage_quality: "clean", "noisy_ocr" (recoverable) or "unreadable". Keep each prose field under 90 words. Never fabricate passage content."""

FAMILIES = ["optics_reflection", "optics_refraction", "catoptrics_spherical_mirror", "burning_mirror_focus",
            "vision_ray_geometry", "statics_lever_balance", "centre_of_gravity", "hydrostatics_specific_weight",
            "mechanical_device", "kinematics_motion_time", "epicycle_eccentric_model", "tusi_couple_linear_from_circular",
            "planetary_parameter", "parallax_refraction_astronomical", "spherical_trigonometry", "chord_sine_table",
            "geodesy_earth_measure", "acoustics_ratio", "plane_geometry", "conic_sections", "number_ratio_theory",
            "sexagesimal_arithmetic", "interpolation", "none"]
DOMAINS = ["optics", "statics_hydrostatics", "kinematics", "astronomy", "geodesy", "acoustics", "pure_mathematics", "none"]

STAGE1_SCHEMA = {
    "type": "object",
    "properties": {
        "has_concrete_math_operator": {"type": "boolean"},
        "author_and_work": {"type": "string"},
        "physical_domain": {"type": "string", "enum": DOMAINS},
        "historical_own_terms": {"type": "string"},
        "bare_mathematical_operator": {"type": "string"},
        "operator_family": {"type": "string", "enum": FAMILIES},
        "claim_quote": {"type": "string"},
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
    "required": ["has_concrete_math_operator", "author_and_work", "physical_domain", "historical_own_terms",
                 "bare_mathematical_operator", "operator_family", "claim_quote", "exact_checkable_claim",
                 "exact_check", "passage_quality", "novelty_and_lean_priority"],
    "additionalProperties": False,
}

STAGE3_SYSTEM = """You are a senior historian of the exact sciences (optics, statics and hydrostatics, kinematics, astronomy, geodesy, music theory in the Arabic tradition, c. 800-1400 CE) and the Lean 4 formalization lead for two repositories: Foundation-0/bayt-al-hikma (historical exact operators, formalized in their own terms) and aska-physical (exact certificates for physical laws: optics Snell/Fermat/mirrors, statics, kinematics, crystallography, structural mechanics). You receive audited dossiers from Pilot 2 of the Bayt al-Hikma archaeology programme.

Each dossier contains: the original passage (Arabic), a first-pass Own-Terms-First extraction from a fast model, the local exact verification of its numerical claim (Python fractions.Fraction and rigorous rational interval enclosures for pi, roots and sines -- no floating point), whether the quoted claim was found verbatim in the passage, digit grounding of the claim's numerals, and local lexical interposition matches against the programme's internal archive (only physics / pure-mathematics / heritage pillars: aska-physical, Foundation-0/point-charges, continuum, incentre-lattices, math0, quotient-lp-bounds, bayt-al-hikma). Interposition is lexical: most matches are false friends.

DUTIES, in order
1. FIDELITY. Re-read the Arabic. Judge whether the first-pass extraction is faithful; correct it where not. Never import content the passage does not contain; if the claim cannot be located in the passage, say so plainly. Watch for: radius-60 versus unit-circle conventions; sexagesimal misreadings; abjad numerals; OCR damage; Sezgin reporting a work's title versus its content; the alchemical 'mizan' (balance of natures) versus physical weighing.
2. OWN-TERMS-FIRST STATEMENT (Law 5, Stage A). State the result rigorously in the author's own terms and transliterated vocabulary (in'ikas, in'itaf, shu'a', mir'at muhriqa, thiql, markaz al-thiql, qarastun, al-wazn al-nau'i, falak al-tadwir, al-kharij al-markaz, inhitat al-ufuq, al-dhi bi-l-kull, nisba, jayb, watar ...), with the historical context in two or three sentences (what problem, which tradition, what predecessors).
3. MODERN EXACT OPERATOR (Stage B). Derive the bare modern operator as a precise statement with its derivation sketch: e.g. reflection as the involution v -> v - 2(v.n)n with |n|^2 = 1; Alhazen's problem as the quartic in the reflection point; burning-mirror focus of a spherical mirror at R/2 only paraxially (spherical aberration otherwise); lever equilibrium W1*d1 = W2*d2; specific weight as W/W_water at equal volume; Tusi couple as the hypocycloid with ratio 2 giving x = 2r cos t, y = 0; eccentric/epicycle equivalence as commutativity of vector addition; Earth radius R = h cos a / (1 - cos a); consonances as the multiplicative group generated by 2 and 3 with 3/2 * 4/3 = 2 and (9/8)^6 > 2 (Pythagorean comma 3^12 / 2^19).
4. NOVELTY TIER, honestly: N0 = the operator is standard and well documented (the value is a faithful, sourced, machine-checked historical formalization, not a new result); N1 = a historically distinctive formulation, parameter, method or numerical datum that is not routinely formalized and would add a new verified object to the repositories. Most results are N0; say so when true. Never claim a modern discovery.
5. FALSE-FRIEND PRUNING. For each listed interposition match decide TRUE_EXACT_OPERATOR_TRANSFER only if the same mathematical operator (not shared words such as 'mirror', 'lattice', 'balance', 'kernel', 'convex', or a shared author name) appears on both sides and a statement could be transported verbatim; FALSE_FRIEND otherwise; UNDETERMINED only when the match title is too thin to judge.
6. EXACT-Q SCRIPT SPEC. Specify a short Python script (fractions.Fraction and int only, no floats, no bare asserts) verifying the claim exactly or by rigorous rational enclosure. If the local verifier returned FALSE / UNDECIDED / PARSE_ERROR, or the quote was not verbatim, diagnose why (transcription, rounding convention, radius-60, scribal error, extraction error).
7. LEAN 4 BLUEPRINTS. Give one to three COMPLETE, self-contained Lean 4 source files for Lean v4.36.0 core (Init only): no `import` lines at all, no Mathlib, no Std, no `sorry`, no `axiom`, no `native_decide`, no `#eval`, no `unsafe`, no `IO`, no `macro`/`syntax`/`elab`/`run_cmd`. `#print axioms` on every theorem must report that it depends on no axioms -- so prove by `decide` (keep the decision problem small), `rfl`, `Nat`/`Int` lemmas from core (`Nat.mul_comm`, `Nat.le_of_lt_succ`, `omega`), or structural induction. Encode rationals by integer cross-multiplication (a/b = c/d as a*d = c*b), sexagesimal values as integers in units of 60^-k, angles only through stated rational data (no real numbers). Prefer statements that are TRUE to the passage, non-vacuous (no `True`, no hypotheses that make the claim trivial), and parameterized where possible (e.g. a lemma for all n plus the historical instance). Each blueprint has a single main theorem whose name you report in theorem_name; helper defs/lemmas are allowed in the same file. Choose target_repo: Foundation-0/bayt-al-hikma for historically-sourced exact operators, aska-physical for a physics law certificate.

Be concise, exact and honest. Output only the JSON required by the schema."""

STAGE3_SCHEMA_HIT = {
    "type": "object",
    "properties": {
        "chunk_id": {"type": "string"},
        "fidelity": {"type": "string", "enum": ["faithful", "partially_faithful", "unfaithful"]},
        "fidelity_notes": {"type": "string"},
        "own_terms_statement": {"type": "string"},
        "historical_context": {"type": "string"},
        "modern_exact_operator": {"type": "string"},
        "novelty_tier": {"type": "string", "enum": ["N0", "N1"]},
        "novelty_justification": {"type": "string"},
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
        "lean_blueprints": {"type": "array", "items": {
            "type": "object",
            "properties": {
                "theorem_name": {"type": "string"},
                "target_repo": {"type": "string", "enum": ["Foundation-0/bayt-al-hikma", "aska-physical"]},
                "statement_gloss": {"type": "string"},
                "lean_code": {"type": "string"},
                "proof_strategy": {"type": "string"},
            },
            "required": ["theorem_name", "target_repo", "statement_gloss", "lean_code", "proof_strategy"],
            "additionalProperties": False}},
    },
    "required": ["chunk_id", "fidelity", "fidelity_notes", "own_terms_statement", "historical_context",
                 "modern_exact_operator", "novelty_tier", "novelty_justification", "exact_q_script_spec",
                 "exact_q_diagnosis", "bridge_verdicts", "lean_blueprints"],
    "additionalProperties": False,
}

STAGE3_SCHEMA_RANK = {
    "type": "object",
    "properties": {
        "top5": {"type": "array", "items": {
            "type": "object",
            "properties": {
                "rank": {"type": "integer"},
                "chunk_id": {"type": "string"},
                "target_repo": {"type": "string", "enum": ["Foundation-0/bayt-al-hikma", "aska-physical"]},
                "theorem_name": {"type": "string"},
                "lean_statement": {"type": "string"},
                "novelty_tier": {"type": "string", "enum": ["N0", "N1"]},
                "why_this_rank": {"type": "string"},
            },
            "required": ["rank", "chunk_id", "target_repo", "theorem_name", "lean_statement", "novelty_tier", "why_this_rank"],
            "additionalProperties": False}},
        "pruned_false_friends_note": {"type": "string"},
        "programme_notes": {"type": "string"},
    },
    "required": ["top5", "pruned_false_friends_note", "programme_notes"],
    "additionalProperties": False,
}


def stage1_user(m: dict[str, Any]) -> str:
    return (f"SOURCE METADATA (for orientation only)\nchunk_id: {m['chunk_id']}\nsource_kind: {m['source_kind']}\n"
            f"author: {m['author']}\nwork: {m['work']}\nrecord_title: {m['record_title']}\n\n"
            f"PASSAGE\n<<<\n{m['text']}\n>>>")


# ----------------------------------------------------------------------------------------
# Crash-safe batch submission (intent marker before POST; adopt-on-resume; no double spend)
# ----------------------------------------------------------------------------------------
def _digest(requests: list[dict[str, Any]]) -> str:
    return hashlib.sha256(json.dumps(requests, ensure_ascii=False, sort_keys=True).encode("utf-8")).hexdigest()


def _find_orphan(stage: str, n: int, after_iso: str) -> str | None:
    """Look for a batch created at/after our intent marker with the same request count."""
    page = P1._http("GET", "/v1/messages/batches?limit=20")
    t0 = datetime.fromisoformat(after_iso)
    for b in page.get("data", []):
        try:
            created = datetime.fromisoformat(b["created_at"].replace("Z", "+00:00"))
        except (KeyError, ValueError):
            continue
        counts = b.get("request_counts", {}) or {}
        total = sum(int(v or 0) for v in counts.values())
        if created >= t0 and total == n:
            return b["id"]
    return None


def submit_or_resume(stage: str, model: str, requests: list[dict[str, Any]], max_usd: Fraction,
                     poll: int) -> tuple[str, dict[str, dict[str, Any]]]:
    st = P1.state()
    bid = st.get(f"{stage}_batch_id")
    dig = _digest(requests)
    if bid:
        if st.get(f"{stage}_request_digest") not in (None, dig):
            log(f"{stage}: WARNING request digest differs from the submitted batch; resuming the recorded batch anyway (no resubmission)")
        log(f"{stage}: resuming existing batch {bid} (no resubmission)")
    else:
        intent = st.get(f"{stage}_intent")
        if intent:
            orphan = _find_orphan(stage, len(requests), intent["at"])
            if orphan:
                bid = orphan
                st[f"{stage}_batch_id"] = bid
                st[f"{stage}_adopted_orphan"] = True
                P1.save_state(st)
                log(f"{stage}: adopted orphan batch {bid} created after an interrupted submit")
            else:
                raise PilotAbort(f"{stage}: an earlier submit was interrupted and no matching batch was found; "
                                 f"check the console, then delete '{stage}_intent' from STATE.json to resubmit")
        else:
            P1.guard(stage, P1.worst_case_usd(model, requests), max_usd)
            st[f"{stage}_intent"] = {"at": datetime.now(timezone.utc).isoformat(), "n": len(requests), "digest": dig}
            P1.save_state(st)
            resp = P1._http("POST", "/v1/messages/batches", {"requests": requests}, retry=False, timeout=300)
            bid = resp["id"]
            st[f"{stage}_batch_id"] = bid
            st[f"{stage}_model"] = model
            st[f"{stage}_submitted_at"] = datetime.now(timezone.utc).isoformat()
            st[f"{stage}_request_digest"] = dig
            st[f"{stage}_n_requests"] = len(requests)
            st.pop(f"{stage}_intent", None)
            P1.save_state(st)
            log(f"{stage}: submitted batch {bid} with {len(requests)} requests on {model}; STATE.json saved")
    t0 = time.monotonic()
    while True:
        b = P1._http("GET", f"/v1/messages/batches/{bid}")
        if b.get("processing_status") == "ended":
            break
        if time.monotonic() - t0 > 20 * 3600:
            raise PilotAbort(f"{stage}: batch {bid} still running after 20h; rerun later to resume")
        log(f"{stage}: {b.get('processing_status')} counts={b.get('request_counts')}")
        time.sleep(poll)
    raw = P1._http("GET", b["results_url"], raw=True, timeout=300)
    results: dict[str, dict[str, Any]] = {}
    for line in raw.decode("utf-8").splitlines():
        if line.strip():
            r = json.loads(line)
            results[r["custom_id"]] = r["result"]
    if not any(r.get("batch_id") == bid for r in P1.ledger_rows()):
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
                usd += P1.cost_of(model, u, batch=True)
                sav += P1.cache_savings(model, u, batch=True)
        P1.ledger_append({"ts": datetime.now(timezone.utc).isoformat(), "stage": stage, "model": model,
                          "batch_id": bid, "n_requests": len(requests), "succeeded": n_ok,
                          "not_succeeded": len(results) - n_ok, "usage": usage_tot, "batch_discount": "0.5",
                          "usd": fmt_usd(usd), "usd_exact": str(usd), "cache_net_savings_usd": fmt_usd(sav)})
        log(f"{stage}: ledger += {fmt_usd(usd)} USD ({n_ok}/{len(results)} succeeded)")
    return bid, results


# ----------------------------------------------------------------------------------------
# Stage 2a: exact-Q oracle + grounding
# ----------------------------------------------------------------------------------------
_AR_DIGITS = str.maketrans("٠١٢٣٤٥٦٧٨٩۰۱۲۳۴۵۶۷۸۹", "01234567890123456789")
_WS = re.compile(r"\s+")
_DIACRITICS = re.compile(r"[ً-ْـ]")


def _norm(s: str) -> str:
    return _WS.sub(" ", _DIACRITICS.sub("", s.translate(_AR_DIGITS))).strip()


def grounding(ex: dict[str, Any], passage: str) -> dict[str, Any]:
    q = _norm(ex.get("claim_quote") or "")
    p = _norm(passage)
    quote = "NONE" if not q else ("VERBATIM" if q in p else "NOT_FOUND")
    ec = ex.get("exact_check") or {}
    lits = set()
    for side in (ec.get("lhs") or "", ec.get("rhs") or ""):
        for tok in re.findall(r"\d+(?:[.,;]\d+)*", side):
            for part in re.split(r"[.,;]", tok):
                if part and int(part) > 12:
                    lits.add(part)
    p_nums = set(re.findall(r"\d+", p))
    if not lits:
        digits = "NO_LITERALS"
    else:
        found = sorted(x for x in lits if x in p_nums)
        digits = "ALL" if len(found) == len(lits) else ("SOME" if found else "NONE")
    return {"quote": quote, "digit_grounding": digits, "literals_gt12": sorted(lits)}


# ----------------------------------------------------------------------------------------
# Stage 2b: H4-quarantined interposition directly against epistemic_rag.sqlite
# ----------------------------------------------------------------------------------------
# ML / RL / quantization / LLM content: checked on id + title + summary (fail-closed).
H4_DENY = re.compile(
    r"\bes\b|evolution(?:ary)? strateg|lora\b|backprop|reinforcement|\brl\b|grpo|\bppo\b|quantiz|siliquant|\bwsp\b|"
    r"inference|transformer|\bllm|language model|weft|blockh4|holosphere|silikernel|monarch|fwht|distill|qwen|"
    r"\btokens?\b|neural|connectome|1p5b|1\.5b|smollm|\bkv\b|attention|\brvq\b|codebook|fine[- ]?tun|"
    r"training|\bagents?\b|swarm|embedding|perplexity|megakernel|holoemit|silisense|orda|\bai\b|"
    r"machine learning|deep learning|classifier|gradient descent|adamw|optimizer", re.I)
# Compute-hardware tracks: additionally excluded if named in id / title (the only fields ever sent).
H4_DENY_TITLE = re.compile(r"gpu|ptx|sm_86|cuda|rtx|avx|vnni|benchmark|simd", re.I)
F0_ALLOW = re.compile(r"point[- ]?charges|continuum|incentre|math0|quotient[- ]?lp|bayt", re.I)
FTS_STOP = set("the and for with from this that into have has are was were its their they them then than only both "
               "each some many most other more also such these those very just like given which when where while "
               "what over under above between through about passage historical author work stated states state "
               "using used use two three one four five six first second third same equal equals not no any all "
               "into upon per via being been can may must does done make makes made".split())


def _node_allowed(org: str, nid: str, title: str) -> str:
    """Return 'allow' / 'h4' / 'out_of_scope'."""
    label = f"{nid} {title}"
    if org == "aska-physical" or nid.startswith(("repo:aska-physical", "pr:aska-physical")):
        scope = True
    elif org == "Foundation-0" or nid.startswith(("repo:Foundation-0", "pr:Foundation-0")):
        scope = bool(F0_ALLOW.search(label))
    else:
        scope = bool(re.search(r"aska-physical|Foundation-0/(?:point-charges|continuum|incentre|math0|quotient-lp|bayt)", label))
    if not scope:
        return "out_of_scope"
    return "allow"


class Rag:
    def __init__(self, path: Path):
        if not path.is_file():
            raise PilotAbort(f"epistemic_rag.sqlite missing at {path}")
        self.con = sqlite3.connect(f"file:{path}?mode=ro", uri=True)
        self.nodes = {r[0]: {"org": r[1], "title": r[2], "summary": r[3] or "", "type": r[4]}
                      for r in self.con.execute("SELECT id, org, title, summary, node_type FROM nodes")}
        self.allowed: set[str] = set()
        self.quarantined: set[str] = set()
        for nid, n in self.nodes.items():
            if _node_allowed(n["org"], nid, n["title"]) != "allow":
                continue
            if H4_DENY.search(f"{nid} {n['title']} {n['summary']}") or H4_DENY_TITLE.search(f"{nid} {n['title']}"):
                self.quarantined.add(nid)
            else:
                self.allowed.add(nid)

    def query(self, text: str, k: int = 6) -> dict[str, Any]:
        words = [w.lower() for w in re.findall(r"[A-Za-z][A-Za-z\-]{3,}", text)]
        terms = []
        for w in words:
            w = w.strip("-")
            if w and w not in FTS_STOP and w not in terms:
                terms.append(w)
        terms = terms[:18]
        if not terms:
            return {"terms": [], "allowed": [], "n_quarantined": 0}
        expr = " OR ".join('"' + t.replace('"', "") + '"' for t in terms)
        try:
            rows = self.con.execute(
                "SELECT node_id, bm25(fts_chunks) AS s FROM fts_chunks WHERE fts_chunks MATCH ? ORDER BY s LIMIT 200",
                (expr,)).fetchall()
        except sqlite3.Error as e:
            return {"terms": terms, "error": str(e)[:120], "allowed": [], "n_quarantined": 0}
        allowed, nq, seen = [], 0, set()
        for nid, s in rows:
            if nid in seen:
                continue
            seen.add(nid)
            if nid in self.quarantined:
                nq += 1
            elif nid in self.allowed and len(allowed) < k:
                n = self.nodes[nid]
                ttl = f"{nid} {n['title']} {n['summary']}".lower()
                shared = [t for t in terms if t in ttl]
                allowed.append({"node_id": nid, "org": n["org"], "title": n["title"][:200], "shared_terms": shared[:8]})
        return {"terms": terms, "allowed": allowed, "n_quarantined": nq}


# ----------------------------------------------------------------------------------------
# Stage 4: local Lean check ($0)
# ----------------------------------------------------------------------------------------
LEAN_FORBIDDEN = re.compile(
    r"^\s*import\b|#eval|#exit|\bIO\b|run_cmd|run_elab|run_meta|\belab\b|\bmacro\b|\bsyntax\b|initialize|"
    r"@\[extern|implemented_by|\bunsafe\b|\baxiom\b|\bsorry\b|native_decide|\bSystem\b|open\s+Lean|\bLean\.Elab|"
    r"set_option\s+maxRecDepth\s+\d{6,}|admit\b", re.M)


def lean_check(per_hit: list[dict[str, Any]]) -> list[dict[str, Any]]:
    out: list[dict[str, Any]] = []
    if not LEAN_BIN.is_file():
        log("stage4: Lean v4.36.0 toolchain not found; skipping compile")
        return out
    LEAN_DIR.mkdir(exist_ok=True)
    for h in per_hit:
        for j, bp in enumerate((h.get("synthesis") or {}).get("lean_blueprints") or []):
            name = re.sub(r"[^A-Za-z0-9_.]", "", bp.get("theorem_name") or "")
            code = bp.get("lean_code") or ""
            fname = f"{h['chunk_id'].replace('-', '_')}_{j}.lean"
            row: dict[str, Any] = {"chunk_id": h["chunk_id"], "theorem_name": name, "target_repo": bp.get("target_repo"),
                                   "file": f"lean_blueprints/{fname}"}
            (LEAN_DIR / fname).write_text(code + "\n", encoding="utf-8")
            bad = LEAN_FORBIDDEN.search(code)
            if bad:
                row.update(status="REJECTED_STATIC", detail=f"forbidden construct: {bad.group(0).strip()[:40]}")
                out.append(row)
                continue
            thms = re.findall(r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_.']+)", code, re.M)
            if not name or name not in thms:
                if thms:
                    name = thms[-1] if not name else name
            if name not in thms:
                row.update(status="NO_MAIN_THEOREM", detail=f"theorem '{name}' not declared")
                out.append(row)
                continue
            # resolve namespaced name for #print axioms
            ns = re.findall(r"^\s*namespace\s+([A-Za-z0-9_.]+)", code, re.M)
            ends_open = ns and not re.search(rf"^\s*end\s+{re.escape(ns[-1])}\s*$", code, re.M)
            full = name if (not ns or ends_open) else f"{ns[-1]}.{name}"
            src = code + f"\n\n#print axioms {full}\n"
            with tempfile.TemporaryDirectory() as td:
                f = Path(td) / "Blueprint.lean"
                f.write_text(src, encoding="utf-8")
                t0 = time.monotonic()
                try:
                    proc = subprocess.run([str(LEAN_BIN), str(f)], capture_output=True, text=True, timeout=180,
                                          cwd=td, check=False)
                    txt = (proc.stdout + proc.stderr).replace(str(f), "Blueprint.lean")
                    rc = proc.returncode
                except subprocess.TimeoutExpired:
                    txt, rc = "timeout after 180s", -9
                secs = int(time.monotonic() - t0)
            errors = [ln for ln in txt.splitlines() if ": error" in ln or ln.startswith("error")]
            axioms_ok = f"'{full}' does not depend on any axioms" in txt
            if rc == 0 and not errors and axioms_ok and "sorry" not in txt:
                status = "PASS_NO_AXIOMS"
            elif rc == 0 and not errors:
                status = "COMPILES_WITH_AXIOMS"
            elif rc == -9:
                status = "TIMEOUT"
            else:
                status = "COMPILE_ERROR"
            row.update(status=status, seconds=secs, lean_output=txt[-1500:])
            out.append(row)
    return out


# ----------------------------------------------------------------------------------------
# Main
# ----------------------------------------------------------------------------------------
PHYS_FAMILIES = {f for f in FAMILIES if f not in ("plane_geometry", "conic_sections", "number_ratio_theory",
                                                   "sexagesimal_arithmetic", "interpolation", "chord_sine_table",
                                                   "spherical_trigonometry", "none")}
VRANK = {"TRUE": 0, "UNDECIDED": 1, "NO_CLAIM": 2, "PARSE_ERROR": 3, "FALSE": 4}


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--max-usd", required=True, help="hard spend cap in USD, e.g. 10.00")
    ap.add_argument("--dry-run", action="store_true", help="sample + manifest + cost bounds only; no API calls")
    ap.add_argument("--poll-seconds", type=int, default=20)
    ap.add_argument("--stage3-n", type=int, default=14)
    args = ap.parse_args(argv)
    max_usd = Fraction(args.max_usd)
    if max_usd <= 0 or max_usd > 10:
        raise PilotAbort("--max-usd must be in (0, 10.00] for Pilot 2")
    if not 12 <= args.stage3_n <= 16:
        raise PilotAbort("--stage3-n must be in [12, 16]")

    manifest = sample_manifest()
    by_id = {m["chunk_id"]: m for m in manifest}
    n_ctl = sum(1 for m in manifest if m["source_kind"] == "catalog_control")
    log(f"manifest: {len(manifest)} chunks ({n_ctl} controls) from {len({m['source_key'] for m in manifest})} sources")
    if args.dry_run:
        by_src0: dict[str, int] = {}
        for m in manifest:
            by_src0[m["source_key"]] = by_src0.get(m["source_key"], 0) + 1
        log("dry-run: per-source " + json.dumps(by_src0))
    if len(manifest) != N_TOTAL or n_ctl != N_CONTROLS:
        raise PilotAbort(f"expected {N_TOTAL} chunks incl. {N_CONTROLS} controls, sampled {len(manifest)} / {n_ctl}")

    if args.dry_run:
        reqs = [{"custom_id": m["chunk_id"], "params": P1._params("claude-haiku-5-5", STAGE1_SYSTEM, stage1_user(m), STAGE1_SCHEMA, 6000, "low")} for m in manifest]
        log(f"dry-run: stage1 worst case on claude-haiku-5-5 = {fmt_usd(P1.worst_case_usd('claude-haiku-5-5', reqs))} USD")
        rag = Rag(RAG_DB)
        log(f"dry-run: RAG allowed nodes {len(rag.allowed)}, H4-quarantined in-scope nodes {len(rag.quarantined)}")
        by_src: dict[str, int] = {}
        for m in manifest:
            by_src[m["source_key"]] = by_src.get(m["source_key"], 0) + 1
        log("dry-run: per-source " + json.dumps(by_src))
        return 0

    info = P1.discover()
    fast, frontier = info["fast_model"], info["frontier_model"]
    if fast != "claude-haiku-5-5" or frontier != "claude-opus-5-5":
        raise PilotAbort(f"required models unavailable (fast={fast}, frontier={frontier})")

    # ---------------- Stage 1 ----------------
    reqs1 = [{"custom_id": m["chunk_id"],
              "params": P1._params(fast, STAGE1_SYSTEM, stage1_user(m), STAGE1_SCHEMA, 6000, "low")}
             for m in manifest]
    bid1, res1 = submit_or_resume("stage1", fast, reqs1, max_usd, args.poll_seconds)
    stage1: list[dict[str, Any]] = []
    for m in manifest:
        ex, status = P1.parse_json_result(res1.get(m["chunk_id"], {"type": "missing"}))
        row: dict[str, Any] = {"chunk_id": m["chunk_id"], "source_key": m["source_key"],
                               "source_kind": m["source_kind"], "status": status, "extraction": ex}
        if ex is not None:
            pr = ex.get("novelty_and_lean_priority")
            ex["novelty_and_lean_priority"] = max(1, min(5, int(pr))) if isinstance(pr, int) else 1
            row["exact_q"] = P1.check_claim(ex.get("exact_check") or {})
            row["grounding"] = grounding(ex, m["text"])
        stage1.append(row)
    with STAGE1.open("w", encoding="utf-8") as f:
        for r in stage1:
            f.write(json.dumps(r, ensure_ascii=False) + "\n")
    ok1 = [r for r in stage1 if r["extraction"] is not None]
    log(f"stage1: {len(ok1)}/{len(stage1)} parsed")

    # ---------------- Stage 2 ----------------
    survivors = [r for r in ok1 if r["source_kind"] != "catalog_control"
                 and r["extraction"]["has_concrete_math_operator"]
                 and r["extraction"]["novelty_and_lean_priority"] >= 3
                 and r["extraction"]["passage_quality"] != "unreadable"]

    def base_key(r: dict[str, Any]) -> tuple:
        ex = r["extraction"]
        g = r["grounding"]
        return (0 if ex["operator_family"] in PHYS_FAMILIES else 1, -ex["novelty_and_lean_priority"],
                VRANK.get(r["exact_q"]["verdict"], 9), 0 if g["quote"] == "VERBATIM" else 1, r["chunk_id"])

    survivors.sort(key=base_key)
    rag = Rag(RAG_DB)
    pool = survivors[:48]
    hits = {}
    for r in pool:
        ex = r["extraction"]
        hits[r["chunk_id"]] = rag.query(f"{ex['bare_mathematical_operator']} {ex.get('exact_checkable_claim') or ''}")
    STAGE2.write_text(json.dumps({
        "schema": "bayt.pilot2.stage2.v1", "n_parsed": len(ok1), "n_survivors": len(survivors),
        "n_interposed": len(hits), "rag_db": str(RAG_DB), "rag_allowed_nodes": len(rag.allowed),
        "rag_h4_quarantined_nodes": len(rag.quarantined),
        "h4_policy": "Only aska-physical and Foundation-0/{point-charges,continuum,incentre-lattices,math0,"
                     "quotient-lp-bounds,bayt-al-hikma} nodes are eligible; any eligible node whose id/title/summary "
                     "names ML/RL/quantization/LLM/inference/hardware content is quarantined locally and never sent.",
        "oracle": [{"chunk_id": r["chunk_id"], "exact_q": r["exact_q"], "grounding": r["grounding"]} for r in ok1],
        "interpose": hits}, ensure_ascii=False, indent=2), encoding="utf-8")
    log(f"stage2: {len(survivors)} survivors; {len(hits)} interposed; RAG allowed={len(rag.allowed)} quarantined={len(rag.quarantined)}")

    # choose Stage-3 set: physics first, priority, exact-Q, verbatim quote; per-source cap (Manazir 4, others 2)
    chosen: list[dict[str, Any]] = []
    per_src: dict[str, int] = {}
    n_nonfalse = sum(1 for r in pool if r["exact_q"]["verdict"] != "FALSE")
    for r in pool:
        if r["exact_q"]["verdict"] == "FALSE" and n_nonfalse >= args.stage3_n:
            continue
        cap = 4 if r["source_key"] == "manazir" else 2
        if per_src.get(r["source_key"], 0) >= cap:
            continue
        chosen.append(r)
        per_src[r["source_key"]] = per_src.get(r["source_key"], 0) + 1
        if len(chosen) >= args.stage3_n:
            break
    if len(chosen) < 12:
        log(f"stage3: only {len(chosen)} candidates passed the gates (target 12-16)")
    if not chosen:
        raise PilotAbort("no Stage-3 candidates")

    # ---------------- Stage 3 ----------------
    def dossier(r: dict[str, Any]) -> str:
        m = by_id[r["chunk_id"]]
        matches = [{"archive_node": x["node_id"], "org": x["org"], "title": x["title"], "shared_terms": x["shared_terms"]}
                   for x in hits.get(r["chunk_id"], {}).get("allowed", [])]
        for x in matches:  # fail-closed H4 re-check on everything archive-derived that leaves the machine
            if H4_DENY.search(f"{x['archive_node']} {x['title']}") or H4_DENY_TITLE.search(f"{x['archive_node']} {x['title']}"):
                raise PilotAbort(f"H4 violation would be sent: {x['archive_node']}")
        return json.dumps({
            "chunk_id": r["chunk_id"],
            "metadata": {"author": m["author"], "work": m["work"], "source_kind": m["source_kind"]},
            "passage_arabic": m["text"], "stage1_extraction": r["extraction"],
            "local_exact_q_verification": r["exact_q"], "local_grounding": r["grounding"],
            "interposition_matches": matches}, ensure_ascii=False, indent=1)

    reqs3 = [{"custom_id": f"s3-{r['chunk_id']}",
              "params": P1._params(frontier, STAGE3_SYSTEM, "Audit this single dossier and return the per-hit JSON.\n\n" + dossier(r),
                                   STAGE3_SCHEMA_HIT, 32000, "high")} for r in chosen]
    compact = [{"chunk_id": r["chunk_id"], "author_and_work": r["extraction"]["author_and_work"],
                "domain": r["extraction"]["physical_domain"], "family": r["extraction"]["operator_family"],
                "bare_operator": r["extraction"]["bare_mathematical_operator"],
                "claim": r["extraction"]["exact_checkable_claim"], "exact_check": r["extraction"]["exact_check"],
                "local_exact_q": r["exact_q"]["verdict"], "quote": r["grounding"]["quote"],
                "priority": r["extraction"]["novelty_and_lean_priority"]} for r in chosen]
    reqs3.append({"custom_id": "s3-rank-top5",
                  "params": P1._params(frontier, STAGE3_SYSTEM,
                                       "Across ALL of the following Pilot-2 physics survivors, select and rank the top 5 "
                                       "pure-Init Lean 4.36.0 formalization targets (no imports, no sorry, `#print axioms` "
                                       "empty) for Foundation-0/bayt-al-hikma or aska-physical. Prefer exact, historically "
                                       "distinctive, locally verified, verbatim-grounded claims; label each N0 or N1 honestly; "
                                       "note which candidates you pruned as false friends or unfaithful. Return the ranking JSON.\n\n"
                                       + json.dumps(compact, ensure_ascii=False, indent=1),
                                       STAGE3_SCHEMA_RANK, 32000, "high")})
    blob = json.dumps(reqs3, ensure_ascii=False)
    if not all(x in blob for x in ("passage_arabic",)):
        raise PilotAbort("stage3 payload malformed")
    bid3, res3 = submit_or_resume("stage3", frontier, reqs3, max_usd, args.poll_seconds)
    per_hit = []
    for r in chosen:
        out, status = P1.parse_json_result(res3.get(f"s3-{r['chunk_id']}", {"type": "missing"}))
        per_hit.append({"chunk_id": r["chunk_id"], "status": status, "synthesis": out})
    rank, rstatus = P1.parse_json_result(res3.get("s3-rank-top5", {"type": "missing"}))
    STAGE3.write_text(json.dumps({"model": frontier, "batch_id": bid3, "hits": per_hit,
                                  "ranking": rank, "ranking_status": rstatus}, ensure_ascii=False, indent=2),
                      encoding="utf-8")

    # ---------------- Stage 4 (local Lean) ----------------
    lean = lean_check(per_hit)
    STAGE4.write_text(json.dumps({"lean": str(LEAN_BIN), "results": lean}, ensure_ascii=False, indent=2), encoding="utf-8")
    log(f"stage4: {sum(1 for x in lean if x['status'] == 'PASS_NO_AXIOMS')}/{len(lean)} blueprints PASS with no axioms")

    write_report_and_receipt(manifest, stage1, survivors, hits, chosen, per_hit, rank, lean, info, bid1, bid3, max_usd, rag)
    return 0


def write_report_and_receipt(manifest, stage1, survivors, hits, chosen, per_hit, rank, lean, info, bid1, bid3, max_usd, rag) -> None:
    by_id = {m["chunk_id"]: m for m in manifest}
    ok1 = [r for r in stage1 if r["extraction"] is not None]
    ops = [r for r in ok1 if r["extraction"]["has_concrete_math_operator"] and r["source_kind"] != "catalog_control"]
    verdicts: dict[str, int] = {}
    for r in ok1:
        verdicts[r["exact_q"]["verdict"]] = verdicts.get(r["exact_q"]["verdict"], 0) + 1
    exact_true = [r for r in ops if r["exact_q"]["verdict"] == "TRUE"]
    exact_true_verbatim = [r for r in exact_true if r["grounding"]["quote"] == "VERBATIM"]
    quote_stats: dict[str, int] = {}
    for r in ops:
        quote_stats[r["grounding"]["quote"]] = quote_stats.get(r["grounding"]["quote"], 0) + 1
    fam: dict[str, int] = {}
    dom: dict[str, int] = {}
    for r in ops:
        fam[r["extraction"]["operator_family"]] = fam.get(r["extraction"]["operator_family"], 0) + 1
        dom[r["extraction"]["physical_domain"]] = dom.get(r["extraction"]["physical_domain"], 0) + 1
    bridges_true, bridges_false, bridges_und = [], 0, 0
    tiers = {"N0": 0, "N1": 0}
    for h in per_hit:
        s = h["synthesis"] or {}
        if s.get("novelty_tier") in tiers:
            tiers[s["novelty_tier"]] += 1
        for bv in s.get("bridge_verdicts") or []:
            if bv["verdict"] == "TRUE_EXACT_OPERATOR_TRANSFER":
                bridges_true.append((h["chunk_id"], bv["match"], bv["justification"]))
            elif bv["verdict"] == "FALSE_FRIEND":
                bridges_false += 1
            else:
                bridges_und += 1
    rows = P1.ledger_rows()
    spent = P1.ledger_spent()
    sav = sum((Fraction(r["cache_net_savings_usd"]) for r in rows), Fraction(0))
    usage = {k: sum(int(r["usage"][k]) for r in rows) for k in rows[0]["usage"]} if rows else {}
    controls = [r for r in stage1 if r["source_kind"] == "catalog_control"]
    controls_ok = sum(1 for r in controls if r["extraction"] is not None and not r["extraction"]["has_concrete_math_operator"])
    top5 = sorted((rank or {}).get("top5") or [], key=lambda t: t["rank"])
    lean_pass = [x for x in lean if x["status"] == "PASS_NO_AXIOMS"]
    lean_by = {}
    for x in lean:
        lean_by.setdefault(x["chunk_id"], []).append(x)
    unfaithful = [h["chunk_id"] for h in per_hit if (h["synthesis"] or {}).get("fidelity") == "unfaithful"]

    L: list[str] = []
    L.append("# Bayt al-Hikma Archaeology, Pilot 2: Historical Physics, Optics, Mechanics, Astronomy & Acoustics\n")
    L.append(f"Generated {datetime.now(timezone.utc).strftime('%Y-%m-%d %H:%M UTC')} by `bayt_physics_pilot2.py` (API Instrument #2, "
             "per PI directive LPI-103). The run used Message Batches only, with no chat calls. Pilot 1's pricing, guard, ledger and exact-Q "
             "evaluator were imported unchanged. H4 scope: historical physics, optics, mechanics, astronomy, acoustics and physics-facing "
             "mathematics.\n")
    L.append("## Summary\n")
    L.append(f"- Models (live discovery): Stage 1 `{info['fast_model']}`, Stage 3 `{info['frontier_model']}`. Batches: `{bid1}`, `{bid3}`.")
    L.append(f"- Chunks: {len(manifest)} ({N_CONTROLS} catalog negative controls), {len({m['source_key'] for m in manifest})} sources; "
             f"0 overlap with Pilot 1 spans; parsed {len(ok1)}.")
    L.append(f"- Concrete operators (non-control): {len(ops)}. Domains: {json.dumps(dict(sorted(dom.items(), key=lambda kv: -kv[1])))}.")
    L.append(f"- Claim quotes for concrete operators: {json.dumps(quote_stats, sort_keys=True)} (VERBATIM = the quote was found character-for-character in the passage).")
    L.append(f"- Exact-Q verdicts (all parsed): {json.dumps(verdicts, sort_keys=True)}. TRUE on concrete operators: {len(exact_true)}, "
             f"of which {len(exact_true_verbatim)} also have a verbatim quote.")
    L.append(f"- Survivors (priority >= 3, readable): {len(survivors)}; interposed: {len(hits)}; frontier-audited: {len(chosen)}.")
    L.append(f"- Frontier verdicts: novelty {json.dumps(tiers)}; unfaithful extractions pruned: {len(unfaithful)}; bridges TRUE {len(bridges_true)}, "
             f"FALSE_FRIEND {bridges_false}, UNDETERMINED {bridges_und}.")
    L.append(f"- Lean 4 v4.36.0 local check: {len(lean_pass)}/{len(lean)} blueprints compile with `#print axioms` empty.")
    L.append(f"- Negative controls correctly rejected: {controls_ok}/{len(controls)}.")
    L.append(f"- Spend: {fmt_usd(spent)} USD of the {fmt_usd(max_usd, 2)} cap. Net prompt-cache savings were {fmt_usd(sav)} USD.\n")
    L.append("## Corpus availability (read before interpreting coverage)\n")
    L.append("Several figures named in the directive have **no primary full text** in this dataset. Their folders hold only small modern "
             "catalog stubs: al-Khāzinī (*Mīzān al-Ḥikma*: a 7-row specific-gravity table), Kamāl al-Dīn al-Fārisī (*Tanqīḥ al-Manāẓir*), "
             "the Banū Mūsā and al-Jazarī (*Ḥiyal*), Taqī al-Dīn, al-Ṭūsī's *Shakl al-qaṭṭāʿ*, and the al-Battānī / *Tafhīm* catalogs. "
             "Ibn al-Shāṭir and al-Ṭūsī's *Tadhkira* (where the Ṭūsī couple appears) are absent. Al-Kindī and al-Fārābī acoustics are reached "
             "only through Sezgin and the *Mafātīḥ*. These figures are therefore covered only by Sezgin's GAS IV/V/VI secondary passages "
             "and by targeted keyword sampling. Catalog stubs were not treated as primary evidence.\n")
    L.append("## Operator families (concrete operators)\n")
    L.append("| family | n |\n|---|---|")
    for k, v in sorted(fam.items(), key=lambda kv: (-kv[1], kv[0])):
        L.append(f"| {k} | {v} |")
    L.append("\n## Sources\n")
    L.append("| source | kind | author / work | chunks | concrete ops | exact-Q TRUE |\n|---|---|---|---|---|---|")
    keys = [s[0] for s in SOURCES] + [c[0] for c in CONTROLS]
    for key in keys:
        ms = [m for m in manifest if m["source_key"] == key]
        if not ms:
            continue
        n_ops = sum(1 for r in ops if r["source_key"] == key)
        n_t = sum(1 for r in exact_true if r["source_key"] == key)
        L.append(f"| {key} | {ms[0]['source_kind']} | {ms[0]['author']}: {ms[0]['work']} | {len(ms)} | {n_ops} | {n_t} |")
    L.append("\n## Negative controls\n")
    L.append("| control | has_concrete_math_operator | family |\n|---|---|---|")
    for r in controls:
        ex = r["extraction"] or {}
        L.append(f"| {r['chunk_id']} | {ex.get('has_concrete_math_operator', 'unparsed')} | {ex.get('operator_family', '-')} |")
    L.append("\n## Stage 2: exact-Q verified claims (TRUE, concrete operators)\n")
    L.append("These checks confirm the arithmetic of each claim as the Stage 1 model encoded it, using `fractions.Fraction` (exact) or a rigorous rational "
             "interval enclosure (for π, roots and sines). The quote column shows whether the claim quote appears verbatim in the passage. "
             "The digits column shows whether numerals greater than 12 appear as Hindu-Arabic digits; abjad numerals cannot be checked this way.\n")
    L.append("| chunk | family | claim | check | method | quote | digits |\n|---|---|---|---|---|---|---|")
    for r in exact_true:
        ex = r["extraction"]
        ec = ex["exact_check"]
        cl = (ex.get("exact_checkable_claim") or "").replace("|", "/").replace("\n", " ")[:110]
        L.append(f"| {r['chunk_id']} | {ex['operator_family']} | {cl} | `{ec['lhs']} {ec['relation']} {ec['rhs']}`"
                 f"{' (tol ' + ec['tolerance'] + ')' if ec['relation'] == 'approx' else ''} | {r['exact_q']['method']} | "
                 f"{r['grounding']['quote']} | {r['grounding']['digit_grounding']} |")
    other = [r for r in ok1 if r["exact_q"]["verdict"] in ("FALSE", "UNDECIDED", "PARSE_ERROR")]
    if other:
        L.append("\n### Claims not verified (FALSE / UNDECIDED / PARSE_ERROR)\n")
        L.append("| chunk | verdict | check | quote |\n|---|---|---|---|")
        for r in other:
            ec = r["extraction"]["exact_check"]
            L.append(f"| {r['chunk_id']} | {r['exact_q']['verdict']} | `{ec['lhs']} {ec['relation']} {ec['rhs']}` "
                     f"{r['exact_q'].get('error', '')} | {r['grounding']['quote']} |")
    L.append("\n## Stage 2: H4-quarantined interposition (epistemic_rag.sqlite, read-only)\n")
    L.append(f"Eligible archive nodes are restricted to `aska-physical` and `Foundation-0/{{point-charges, continuum, incentre-lattices, math0, "
             f"quotient-lp-bounds, bayt-al-hikma}}`. Of these, {len(rag.allowed)} are allowed. A further {len(rag.quarantined)} in-scope nodes "
             "mention ML/RL/quantization/LLM/hardware content in their id, title or summary, so they were quarantined locally and never sent. "
             "Before submission, every archive-derived string in the Stage 3 payload was checked again against the deny pattern, and the "
             "run would have stopped on any match.\n")
    L.append("| chunk | allowed matches (node: shared terms) | quarantined hits |\n|---|---|---|")
    for cid, h in hits.items():
        al = "; ".join(f"`{x['node_id']}`: {','.join(x['shared_terms'][:4])}" for x in h.get("allowed", [])[:4]) or "-"
        L.append(f"| {cid} | {al} | {h.get('n_quarantined', 0)} |")
    L.append("\n## Stage 3: frontier own-terms-first synthesis\n")
    for h in per_hit:
        s = h["synthesis"]
        m = by_id[h["chunk_id"]]
        L.append(f"### {h['chunk_id']}: {m['author']}, *{m['work']}*\n")
        if not s:
            L.append(f"_no synthesis ({h['status']})_\n")
            continue
        L.append(f"- **Fidelity:** {s['fidelity']}. {s['fidelity_notes']}")
        L.append(f"- **Own terms (Stage A):** {s['own_terms_statement']}")
        L.append(f"- **Historical context:** {s['historical_context']}")
        L.append(f"- **Modern exact operator (Stage B):** {s['modern_exact_operator']}")
        L.append(f"- **Novelty:** {s['novelty_tier']}. {s['novelty_justification']}")
        L.append(f"- **Exact-Q script spec:** {s['exact_q_script_spec']}")
        L.append(f"- **Exact-Q diagnosis:** {s['exact_q_diagnosis']}")
        for bv in s["bridge_verdicts"]:
            L.append(f"- Bridge `{bv['match']}`: **{bv['verdict']}**. {bv['justification']}")
        lr = {x["theorem_name"]: x for x in lean_by.get(h["chunk_id"], [])}
        for j, bp in enumerate(s["lean_blueprints"][:3]):
            st = next((x for x in lean_by.get(h["chunk_id"], []) if x["file"].endswith(f"_{j}.lean")), None)
            stat = st["status"] if st else "not checked"
            L.append(f"- Lean blueprint `{bp['theorem_name']}` → `{bp['target_repo']}`. Local check: **{stat}**. {bp['statement_gloss']}\n\n"
                     f"```lean\n{bp['lean_code'].strip()}\n```\n  Strategy: {bp['proof_strategy']}")
        _ = lr
        L.append("")
    L.append("## Top 5 pure-Init Lean 4 targets (frontier cross-ranking)\n")
    for t in top5:
        L.append(f"{t['rank']}. **{t['theorem_name']}** ({t['chunk_id']} → `{t['target_repo']}`, {t['novelty_tier']}). {t['why_this_rank']}\n\n"
                 f"```lean\n{t['lean_statement']}\n```\n")
    if rank:
        L.append(f"Pruned / false friends: {rank.get('pruned_false_friends_note', '')}\n")
        L.append(f"Programme notes: {rank.get('programme_notes', '')}\n")
    L.append("## Stage 4: local Lean 4 v4.36.0 check ($0)\n")
    L.append("A static gate runs before compilation. It rejects any `import`, `sorry`, `axiom`, `native_decide`, `#eval`, `IO`, `unsafe`, "
             "and any macro or elaborator code. Each file that passes is compiled with the v4.36.0 toolchain, and `#print axioms <main theorem>` is "
             "appended to it. PASS_NO_AXIOMS means the file compiled and Lean reported \"does not depend on any axioms\".\n")
    L.append("| chunk | theorem | repo | status | s | file |\n|---|---|---|---|---|---|")
    for x in lean:
        L.append(f"| {x['chunk_id']} | `{x['theorem_name']}` | {x.get('target_repo')} | {x['status']} | {x.get('seconds', '-')} | `{x['file']}` |")
    L.append("\n## Spend ledger\n")
    L.append("| stage | model | batch | ok/total | input | cache write | cache read | output | USD |\n|---|---|---|---|---|---|---|---|---|")
    for r in rows:
        u = r["usage"]
        L.append(f"| {r['stage']} | {r['model']} | `{r['batch_id']}` | {r['succeeded']}/{r['n_requests']} | {u['input_tokens']} | "
                 f"{u['cache_creation_input_tokens']} | {u['cache_read_input_tokens']} | {u['output_tokens']} | {r['usd']} |")
    L.append(f"\nTotal: {fmt_usd(spent)} USD, using exact Fraction accounting with the 50% batch discount applied (cache write at 1.25x, "
             f"cache read at the per-model multiplier). Cap: {fmt_usd(max_usd, 2)} USD.\n")
    L.append("## Caveats\n")
    L.append("- A TRUE exact-Q verdict verifies the arithmetic of the claim as encoded. Agreement with the source is shown by the verbatim-quote "
             "and digit-grounding columns, and was audited by Stage 3 for the frontier set only.")
    L.append("- Interposition is lexical. A bridge is real only if Stage 3 rules TRUE_EXACT_OPERATOR_TRANSFER.")
    L.append("- The Lean blueprints are frontier-model proposals. Only those marked PASS_NO_AXIOMS were machine-checked here, and none "
             "has been merged into a repository.")
    REPORT.write_text("\n".join(L) + "\n", encoding="utf-8")
    rsha = hashlib.sha256(REPORT.read_bytes()).hexdigest()

    status = "PASS" if (ok1 and spent <= max_usd and any(h["synthesis"] for h in per_hit) and controls_ok == len(controls)) else "PARTIAL"
    top_names = ",".join(t["theorem_name"] for t in top5[:3]) or "none"
    receipt = [
        f"STATUS={status}",
        f"MODELS_USED={info['fast_model']}(stage1),{info['frontier_model']}(stage3)",
        f"CHUNKS_SCANNED={len(manifest)} (parsed {len(ok1)}; P1-overlap 0; controls rejected {controls_ok}/{len(controls)})",
        f"OPERATORS_EXTRACTED={len(ops)} (survivors {len(survivors)}; interposed {len(hits)}; frontier-audited {len(chosen)})",
        f"DOMAINS={json.dumps(dict(sorted(dom.items(), key=lambda kv: -kv[1])), separators=(',', ':'))}",
        f"EXACT_Q_TRUE={len(exact_true)} (verbatim-quoted {len(exact_true_verbatim)}; all {json.dumps(verdicts, sort_keys=True, separators=(',', ':'))})",
        f"NOVELTY={tiers['N0']}xN0,{tiers['N1']}xN1; unfaithful pruned {len(unfaithful)}",
        f"BRIDGES_TRUE={len(bridges_true)} (false friends {bridges_false}; undetermined {bridges_und})",
        f"LEAN_4.36.0_PASS_NO_AXIOMS={len(lean_pass)}/{len(lean)}",
        f"TOP_LEAN_TARGETS={top_names}",
        f"TOTAL_USD_SPENT={fmt_usd(spent)} / CAP {fmt_usd(max_usd, 2)}",
        f"CACHE=net savings {fmt_usd(sav)} USD; read {usage.get('cache_read_input_tokens', 0)} write {usage.get('cache_creation_input_tokens', 0)} tok; batch 50%",
        f"BATCH_IDS={bid1},{bid3}",
        f"REPORT_SHA256={rsha}",
        f"H4=physics/optics/mechanics/astronomy/acoustics only; RAG non-ML pillars {len(rag.allowed)} allowed, {len(rag.quarantined)} quarantined",
        f"VERDICT={status}",
    ]
    if len(receipt) > 16:
        raise PilotAbort("receipt exceeds 16 lines")
    RECEIPT.write_text(scrub("\n".join(receipt)) + "\n", encoding="utf-8")
    log(f"report sha256 {rsha}; receipt written ({len(receipt)} lines); status {status}")


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except PilotAbort as e:
        print(scrub(f"ABORT: {e}"), file=sys.stderr)
        raise SystemExit(3) from None
