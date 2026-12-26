#!/usr/bin/env python3
"""Lean standalone Epistemic Health Checker (`K-07..K-12`, `SOP-21`/`SOP-26`/`SOP-28`; stdlib-only).

Complements mechanical `kaizen_session_scanner.py` (`K-01..K-06`) by auditing scientific &
epistemic retention directly (`GAP-02..GAP-08` from `cave-expedition` Issue #39 / PR #40 + `LPI-13`):
  - K-07: Hot-Cache Mind Crystal verbatim formula retention + `Track S129` char-3-shingle /
          zlib contraction & period-1/2 Markov trapping check on summary sequences.
  - K-08: Living PI Ideas fidelity (`PI_INBOX.jsonl > 0 B` strict JSONL + `PI_IDEAS_LEDGER.md`
          coverage of `ALIVE`/`PARTIAL`/`RESCUE` threads without premature ticket death).
  - K-09: Epistemic RAG index freshness (`epistemic_rag.sqlite`, `EPISTEMIC_WEB_INDEX.json` <= 72h)
          + `EXPERIMENTATION_QUEUE.md` open WIP backlog accounting + track survival summary.
  - K-10: `Track S20d` prose-to-witness & permutation Holm p-value floor check (`p_Holm >= m/(B+1)`).
  - K-11: Portal anti-skim convergence depth check (`SOP-26` / `CS-36`): verifies recent portal
          batches in `frontier_portals.md` have matching convergence/braid receipts in
          `CONVERGENCE_WEAVES.md` or `scratch/PORTALS_*_CONVERGE*.md` (warning on skimmed portals).
  - K-12: Tangential aperture & anti-tunnel-vision concentration check (`SOP-28` / `LPI-49`):
          classifies active open queue rows & recent frontier wave dispatches across 5 orthogonal
          pillars using exact-Q top-2 share (> 3/4), Herfindahl H (> 1/2), normalized Herfindahl
          H* (> 1/2), and active orthogonal strike presence (`>= 1` outside top-2 cluster).

Zero bare asserts, LF-only, zero host-path leaks, R4-parity clean across `-I -B`, `-I -O -B`, `-I -B -W error`.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import importlib.util
import json
import os
from pathlib import Path
import re
import sys
import tempfile
import time
import zlib
from typing import Any

SCHEMA = "aletheia.epistemic_health_check.v1"
_HOLM_FLOOR_RE = re.compile(
    r"B\s*=\s*([0-9][0-9,]*).{0,120}?m\s*=\s*(\d+).{0,120}?p[_-]?(?:Holm|holm)\s*=\s*(0\.\d+)",
    re.DOTALL,
)


def _load_crystal_checker() -> Any:
    p = Path(__file__).resolve().parent / "crystal_formula_check.py"
    spec = importlib.util.spec_from_file_location("crystal_formula_check", str(p))
    if spec is None or spec.loader is None:
        raise RuntimeError("Unable to load crystal_formula_check.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def s129_shingle_jaccard(a: str, b: str, k: int = 3) -> float:
    sa = {a[i:i + k] for i in range(max(0, len(a) - k + 1))} if len(a) >= k else ({a} if a else set())
    sb = {b[i:i + k] for i in range(max(0, len(b) - k + 1))} if len(b) >= k else ({b} if b else set())
    if not sa and not sb:
        return 0.0
    return 1.0 - (len(sa & sb) / len(sa | sb))


def check_s129_sequence(texts: list[str]) -> dict[str, Any]:
    """Compute Track S129 contraction index E and period-1/2 Markov trapping on text sequence."""
    if len(texts) < 2:
        return {"steps": len(texts), "trapped_p1_p2": False, "contraction_e": 0.0}
    c0 = max(1, len(zlib.compress(texts[0].encode("utf-8"))))
    ct = len(zlib.compress(texts[-1].encode("utf-8")))
    dj_0_t = s129_shingle_jaccard(texts[0], texts[-1], k=3)
    contraction_e = 0.5 * dj_0_t + 0.5 * max(0.0, 1.0 - (ct / c0))
    lag1 = s129_shingle_jaccard(texts[-1], texts[-2], k=3)
    lag2 = s129_shingle_jaccard(texts[-1], texts[-3], k=3) if len(texts) >= 3 else 1.0
    return {
        "steps": len(texts),
        "dj_c3_origin_to_end": round(dj_0_t, 4),
        "zlib_ratio_end": round(ct / c0, 4),
        "contraction_e": round(contraction_e, 4),
        "min_lag1_lag2_distance": round(min(lag1, lag2), 4),
        "trapped_p1_p2": min(lag1, lag2) < 0.08,
    }


def check_k07_crystals(exp: Path) -> dict[str, Any]:
    cfc = _load_crystal_checker()
    cdir = exp / "cartography" / "crystals"
    req = [cdir / "kaizen-core.md", cdir / "coordinator_crystal.md"]
    res = [cfc.check_crystal(p, min_formulas=8) for p in req]
    ok = all(r["ok"] for r in res)
    return {
        "gate": "K-07",
        "status": "PASS" if ok else "ALERT",
        "crystals": [{k: r.get(k) for k in ("path", "ok", "formula_count", "approx_tokens", "errors")} for r in res],
    }


def check_k08_pi_fidelity(exp: Path) -> dict[str, Any]:
    inbox = exp / "cartography" / "PI_INBOX.jsonl"
    ledger = exp / "cartography" / "PI_IDEAS_LEDGER.md"
    errors: list[str] = []
    inbox_rows = 0
    open_or_active = 0
    if not inbox.is_file() or inbox.stat().st_size == 0:
        errors.append("PI_INBOX.jsonl missing or 0 bytes (GAP-03 regression)")
    else:
        for idx, line in enumerate(inbox.read_text(encoding="utf-8", errors="replace").splitlines(), 1):
            if not line.strip():
                continue
            try:
                obj = json.loads(line)
            except ValueError as exc:
                errors.append(f"PI_INBOX.jsonl:{idx} invalid JSON: {exc}")
                continue
            if not isinstance(obj, dict) or not obj.get("id") or not obj.get("text"):
                errors.append(f"PI_INBOX.jsonl:{idx} missing id or text (aletheia-deck preview field)")
            inbox_rows += 1
            if obj.get("status") in ("open", "active"):
                open_or_active += 1

    hwi_count = 0
    lpi_count = 0
    if not ledger.is_file() or ledger.stat().st_size < 1024:
        errors.append("PI_IDEAS_LEDGER.md missing or under-populated")
    else:
        ltxt = ledger.read_text(encoding="utf-8", errors="replace")
        hwi_count = len(re.findall(r"\*\*`HWI-\d+\.\d+`\*\*", ltxt))
        lpi_count = len(re.findall(r"\*\*`LPI-\d+`\*\*", ltxt))
        if hwi_count < 67 or lpi_count < 8:
            errors.append(f"PI_IDEAS_LEDGER.md incomplete: LPI={lpi_count}, HWI={hwi_count} (expected >=8, >=67)")

    return {
        "gate": "K-08",
        "status": "PASS" if not errors else "ALERT",
        "inbox_bytes": inbox.stat().st_size if inbox.is_file() else 0,
        "inbox_records": inbox_rows,
        "inbox_open_or_active": open_or_active,
        "ledger_lpi_threads": lpi_count,
        "ledger_hwi_ideas": hwi_count,
        "errors": errors,
    }


def check_k09_rag_and_queues(exp: Path, *, max_rag_age_hours: float = 96.0, now: float | None = None) -> dict[str, Any]:
    ref_now = time.time() if now is None else now
    rag = exp / "cartography" / "epistemic_rag.sqlite"
    web_idx = exp / "cartography" / "EPISTEMIC_WEB_INDEX.json"
    map_md = exp / "cartography" / "RECOVERY_AND_CONVERGENCE_MAP.md"
    q_md = exp / "cartography" / "EXPERIMENTATION_QUEUE.md"
    warnings: list[str] = []
    errors: list[str] = []

    rag_age_h = round((ref_now - rag.stat().st_mtime) / 3600.0, 2) if rag.is_file() else -1.0
    idx_age_h = round((ref_now - web_idx.stat().st_mtime) / 3600.0, 2) if web_idx.is_file() else -1.0
    if rag_age_h < 0 or rag_age_h > max_rag_age_hours:
        errors.append(f"epistemic_rag.sqlite stale or missing (age_hours={rag_age_h} > {max_rag_age_hours})")
    if idx_age_h < 0 or idx_age_h > max_rag_age_hours:
        errors.append(f"EPISTEMIC_WEB_INDEX.json stale or missing (age_hours={idx_age_h} > {max_rag_age_hours})")
    if not map_md.is_file() or map_md.stat().st_size < 2048:
        errors.append("RECOVERY_AND_CONVERGENCE_MAP.md missing or under-populated")

    queued_rows = 0
    if q_md.is_file():
        for line in q_md.read_text(encoding="utf-8", errors="replace").splitlines():
            if line.startswith("|") and re.search(r"\b(QUEUED|IN_PROGRESS|READY)\b", line):
                queued_rows += 1
        if queued_rows > 25:
            warnings.append(f"EXPERIMENTATION_QUEUE.md has {queued_rows} historical open/queued table rows (>25 WIP target; prune/archive stale rows)")

    status = "ALERT" if errors else ("WARN" if warnings else "PASS")
    return {
        "gate": "K-09",
        "status": status,
        "rag_age_hours": rag_age_h,
        "web_index_age_hours": idx_age_h,
        "queue_open_rows": queued_rows,
        "warnings": warnings,
        "errors": errors,
    }


def check_k10_claim_witness_spot(exp: Path) -> dict[str, Any]:
    rep_dir = exp / "verification" / "reports"
    violations: list[str] = []
    scanned = 0
    if rep_dir.is_dir():
        recent = sorted(
            (p for p in rep_dir.glob("*.md") if p.is_file() and not p.is_symlink()),
            key=lambda p: p.stat().st_mtime,
            reverse=True,
        )[:20]
        for p in recent:
            scanned += 1
            txt = p.read_text(encoding="utf-8", errors="replace")
            for m in _HOLM_FLOOR_RE.finditer(txt):
                b_val = int(m.group(1).replace(",", ""))
                m_val = int(m.group(2))
                p_val = float(m.group(3))
                floor = m_val / (b_val + 1)
                if b_val > 0 and p_val + 1e-9 < floor:
                    violations.append(f"{p.name}: p_Holm={p_val} < m/(B+1)={floor:.6f} (B={b_val}, m={m_val})")
    return {
        "gate": "K-10",
        "status": "PASS" if not violations else "ALERT",
        "recent_reports_scanned": scanned,
        "violations": violations,
    }


_PORTAL_HEADING_RE = re.compile(r"^#{1,4}\s+(?:\*\*)?(?:Portal|P)\s*(\d+)\b", re.MULTILINE | re.IGNORECASE)
_PORTAL_RANGE_RE = re.compile(r"\b(?:Portals?\s+|P)(\d{1,5})\s*(?:\.\.|–|-|—|to)\s*(?:P)?(\d{1,5})\b", re.IGNORECASE)
_PORTAL_SINGLE_RE = re.compile(r"\b(?:Portal\s+|P)(\d{1,5})\b", re.IGNORECASE)
_CONVERGE_EVIDENCE_RE = re.compile(
    r"(?:CONV-|OPERATOR_CARD|3x\s*-I|5x\s*bit-exact|oracle|PASS|exact-?\$?\\mathbb|Fraction)",
    re.IGNORECASE,
)


def _extract_covered_portals(text: str) -> set[int]:
    covered: set[int] = set()
    for m in _PORTAL_RANGE_RE.finditer(text):
        lo = int(m.group(1))
        hi = int(m.group(2))
        if lo <= hi and (hi - lo) <= 50:
            covered.update(range(lo, hi + 1))
    for m in _PORTAL_SINGLE_RE.finditer(text):
        covered.add(int(m.group(1)))
    return covered


def check_k11_portal_convergence_depth(exp: Path, *, recent_window: int = 10) -> dict[str, Any]:
    """K-11 Portal Anti-Skim Depth Check: recent portals must have convergence/braid receipts."""
    fp = exp / "cartography" / "frontier_portals.md"
    weaves = exp / "cartography" / "CONVERGENCE_WEAVES.md"
    scratch = exp / "scratch"
    warnings: list[str] = []

    if not fp.is_file():
        return {
            "gate": "K-11",
            "status": "WARN",
            "recent_portals_checked": [],
            "covered_portals": [],
            "uncovered_portals": [],
            "convergence_sources": [],
            "warnings": ["frontier_portals.md missing; cannot audit portal convergence depth"],
        }

    portal_ids = sorted({int(m.group(1)) for m in _PORTAL_HEADING_RE.finditer(fp.read_text(encoding="utf-8", errors="replace"))})
    recent = portal_ids[-recent_window:] if portal_ids else []

    conv_texts: list[str] = []
    conv_sources: list[str] = []
    if weaves.is_file():
        conv_texts.append(weaves.read_text(encoding="utf-8", errors="replace"))
        conv_sources.append("cartography/CONVERGENCE_WEAVES.md")
    if scratch.is_dir():
        for pat in ("PORTALS_*CONVERGE*.md", "SUBQ_4M_RETRO_WEAVE*.md"):
            for p in sorted(scratch.glob(pat)):
                if p.is_file() and not p.is_symlink():
                    conv_texts.append(p.read_text(encoding="utf-8", errors="replace"))
                    conv_sources.append(f"scratch/{p.name}")

    combined = "\n".join(conv_texts)
    covered_all = _extract_covered_portals(combined)
    has_evidence = _CONVERGE_EVIDENCE_RE.search(combined) is not None

    covered = [pid for pid in recent if pid in covered_all]
    uncovered = [pid for pid in recent if pid not in covered_all]
    if recent and not conv_sources:
        warnings.append(f"No convergence receipt files found for recent portals P{recent[0]}..P{recent[-1]}")
    elif uncovered:
        uncov_s = ", ".join(f"P{pid}" for pid in uncovered)
        warnings.append(f"Recent portals lack convergence/braid receipt coverage (K-11 anti-skim): {uncov_s}")
    elif recent and not has_evidence:
        warnings.append("Convergence receipts lack verified oracle/operator-card evidence markers")

    return {
        "gate": "K-11",
        "status": "WARN" if warnings else "PASS",
        "recent_portals_checked": recent,
        "covered_portals": covered,
        "uncovered_portals": uncovered,
        "convergence_sources": conv_sources,
        "warnings": warnings,
    }


_K12_PILLAR_RULES: tuple[tuple[str, re.Pattern[str]], ...] = (
    (
        "Physics/Materials/Metrology",
        re.compile(
            r"\b(physics|continuum|optifab|optical|phase[- ]?unwrap|interferometr|spin[- ]?chain|"
            r"quantum|hamiltonian|truss|prestress|bloch|caelis|causal[- ]?current|thermodynamic|"
            r"gravity|stieltjes|hankel|material|metrology|so\(3\)|riesz|nedo|thomson[- ]?schur|"
            r"modulo[- ]?adc|hinged)\b",
            re.IGNORECASE,
        ),
    ),
    (
        "Biology/Connectomics/History",
        re.compile(
            r"\b(connectome|drosophila|flyem|endocrine|biology|bio[- ]?connect|hist0ria|historia|"
            r"bayt|heritage|islamic|historical|philology|corpus[- ]?sync|classical[- ]?corpora)\b",
            re.IGNORECASE,
        ),
    ),
    (
        "ML/Quant/Kernels",
        re.compile(
            r"\b(hone|siliquant|silikernels|quant|gguf|halo|smollm|gemma|qwen|tokgroup|"
            r"tokenizer|llm|lora|bpw|wgmma|cuda|neural|hf[- ]?card|hf[- ]?pareto|e8qat|strataflux|"
            r"voronoi|jerk|d3[- ]?jerk)\b",
            re.IGNORECASE,
        ),
    ),
    (
        "Pure Math/Geometry/Lean",
        re.compile(
            r"\b(lean|math0|incentre|sphere[- ]?cover|four[- ]?cube|six[- ]?cube|borsuk|gram|"
            r"proof|retrodiction|triad|core[- ]?init|verge|formal|schur|algebraic|lattice|"
            r"quotient[- ]?lp|split[- ]?reflection|expander|golden[- ]?thompson)\b",
            re.IGNORECASE,
        ),
    ),
    (
        "Commercial/Systems/Tooling",
        re.compile(
            r"\b(blueprint|quote|cad|dxf|commercial|grant|compute|burn|pr[- ]?merge|upstream|"
            r"alphaxiv|portal|crystal|kaizen|aletheia|sop28|tangential[- ]?aperture|cave|"
            r"credential|audit[- ]?resync|tangible[- ]?frontier)\b",
            re.IGNORECASE,
        ),
    ),
)
_WAVE_BRIEF_RE = re.compile(r"^BRIEF_ASTRA_B(\d+)_.*\.md$")


def _classify_k12_pillar(title: str, body: str) -> str:
    scores: dict[str, int] = {}
    for name, pat in _K12_PILLAR_RULES:
        scores[name] = 3 * len(pat.findall(title)) + len(pat.findall(body))
    best_name = _K12_PILLAR_RULES[-1][0]
    best_score = -1
    for name, _ in _K12_PILLAR_RULES:
        sc = scores[name]
        if sc > best_score:
            best_score = sc
            best_name = name
    return best_name


def check_k12_tangential_aperture(exp: Path, *, wave_window: int = 5) -> dict[str, Any]:
    """K-12 Tangential Aperture & Anti-Tunnel-Vision Monitor (`SOP-28` / `LPI-49`).

    Computes exact rational top-2 domain share, raw Herfindahl H = sum(p_i^2),
    normalized Herfindahl H* = (D*H - 1)/(D - 1), and active orthogonal strike count
    across 5 domain pillars from active open rows of `EXPERIMENTATION_QUEUE.md` plus
    the latest `wave_window` numbered frontier wave briefs (`scratch/BRIEF_ASTRA_B*.md`).
    """
    q_md = exp / "cartography" / "EXPERIMENTATION_QUEUE.md"
    scratch = exp / "scratch"
    counts: dict[str, int] = {name: 0 for name, _ in _K12_PILLAR_RULES}
    queue_open_items = 0
    wave_dispatch_items = 0

    if not q_md.is_file():
        return {
            "gate": "K-12",
            "status": "WARN",
            "total_items": 0,
            "queue_open_items": 0,
            "wave_dispatch_items": 0,
            "pillar_counts": counts,
            "top2_pillars": [],
            "top2_share": "0/1",
            "herfindahl": "0/1",
            "norm_herfindahl": "0/1",
            "orthogonal_count": 0,
            "orthogonal_share": "0/1",
            "under_explored_pillars": [name for name, _ in _K12_PILLAR_RULES],
            "warnings": ["EXPERIMENTATION_QUEUE.md missing; cannot audit K-12 tangential aperture"],
        }

    for line in q_md.read_text(encoding="utf-8", errors="replace").splitlines():
        if line.startswith("|") and re.search(r"\b(QUEUED|IN_PROGRESS|READY)\b", line):
            cols = [c.strip() for c in line.strip("|").split("|")]
            title = cols[1] if len(cols) > 1 else line[:80]
            body = cols[4] if len(cols) > 4 else line
            pillar = _classify_k12_pillar(title, body)
            counts[pillar] += 1
            queue_open_items += 1

    if wave_window > 0 and scratch.is_dir():
        numbered: list[tuple[int, Path]] = []
        for p in scratch.iterdir():
            if not p.is_file() or p.is_symlink():
                continue
            m = _WAVE_BRIEF_RE.match(p.name)
            if m:
                numbered.append((int(m.group(1)), p))
        numbered.sort(key=lambda kv: (-kv[0], kv[1].name))
        for _, p in numbered[:wave_window]:
            head = p.read_text(encoding="utf-8", errors="replace")[:2048]
            pillar = _classify_k12_pillar(p.name, head)
            counts[pillar] += 1
            wave_dispatch_items += 1

    total = sum(counts.values())
    d = len(_K12_PILLAR_RULES)
    ordered = sorted(counts.items(), key=lambda kv: (-kv[1], kv[0]))
    top2_pillars = [ordered[0][0], ordered[1][0]]
    top2_sum = ordered[0][1] + ordered[1][1]
    ortho_count = total - top2_sum
    sum_sq = sum(v * v for v in counts.values())
    under_explored = [
        name for name, _ in sorted(
            ((k, v) for k, v in counts.items() if k not in top2_pillars),
            key=lambda kv: (kv[1], kv[0]),
        )
    ]

    if total == 0:
        return {
            "gate": "K-12",
            "status": "WARN",
            "total_items": 0,
            "queue_open_items": 0,
            "wave_dispatch_items": 0,
            "pillar_counts": counts,
            "top2_pillars": top2_pillars,
            "top2_share": "0/1",
            "herfindahl": "0/1",
            "norm_herfindahl": "0/1",
            "orthogonal_count": 0,
            "orthogonal_share": "0/1",
            "under_explored_pillars": under_explored,
            "warnings": ["TUNNEL_VISION_ALERT: 0 active open queue/wave items found for K-12 aperture check"],
        }

    top2_share = Fraction(top2_sum, total)
    raw_h = Fraction(sum_sq, total * total)
    norm_h = (raw_h - Fraction(1, d)) / (Fraction(1, 1) - Fraction(1, d))
    ortho_share = Fraction(ortho_count, total)

    top2_exceeds = (4 * top2_sum) > (3 * total)
    norm_h_exceeds = (2 * d * sum_sq) > ((d + 1) * total * total)
    raw_h_exceeds = (2 * sum_sq) > (total * total)
    zero_ortho = ortho_count < 1

    warnings: list[str] = []
    if top2_exceeds or norm_h_exceeds or raw_h_exceeds or zero_ortho:
        reasons: list[str] = []
        if top2_exceeds:
            reasons.append(f"top2_share={top2_share} ({float(top2_share) * 100:.1f}% > 75%)")
        if raw_h_exceeds:
            reasons.append(f"H={raw_h} ({float(raw_h):.3f} > 0.500)")
        if norm_h_exceeds:
            reasons.append(f"H*={norm_h} ({float(norm_h):.3f} > 0.500)")
        if zero_ortho:
            reasons.append("orthogonal_strikes=0")
        under_s = ", ".join(f"{name}={counts[name]}" for name in under_explored)
        warnings.append(
            f"TUNNEL_VISION_ALERT ({'; '.join(reasons)}); top2={top2_pillars}; "
            f"under-explored orthogonal pillars: {under_s}"
        )

    return {
        "gate": "K-12",
        "status": "WARN" if warnings else "PASS",
        "total_items": total,
        "queue_open_items": queue_open_items,
        "wave_dispatch_items": wave_dispatch_items,
        "pillar_counts": counts,
        "top2_pillars": top2_pillars,
        "top2_share": f"{top2_share.numerator}/{top2_share.denominator}",
        "top2_share_float": round(float(top2_share), 4),
        "herfindahl": f"{raw_h.numerator}/{raw_h.denominator}",
        "herfindahl_float": round(float(raw_h), 4),
        "norm_herfindahl": f"{norm_h.numerator}/{norm_h.denominator}",
        "norm_herfindahl_float": round(float(norm_h), 4),
        "orthogonal_count": ortho_count,
        "orthogonal_share": f"{ortho_share.numerator}/{ortho_share.denominator}",
        "under_explored_pillars": under_explored,
        "triggers": {
            "top2_exceeds_3_4": top2_exceeds,
            "norm_herfindahl_exceeds_1_2": norm_h_exceeds,
            "raw_herfindahl_exceeds_1_2": raw_h_exceeds,
            "zero_orthogonal_strikes": zero_ortho,
        },
        "warnings": warnings,
    }


def run_all(exp: Path, *, max_rag_age_hours: float = 96.0) -> dict[str, Any]:
    gates = [
        check_k07_crystals(exp),
        check_k08_pi_fidelity(exp),
        check_k09_rag_and_queues(exp, max_rag_age_hours=max_rag_age_hours),
        check_k10_claim_witness_spot(exp),
        check_k11_portal_convergence_depth(exp),
        check_k12_tangential_aperture(exp),
    ]
    alerts = sum(1 for g in gates if g["status"] == "ALERT")
    warns = sum(1 for g in gates if g["status"] == "WARN")
    return {
        "schema": SCHEMA,
        "overall_status": "HEALTHY" if alerts == 0 else "ALERT",
        "alert_count": alerts,
        "warn_count": warns,
        "gates": gates,
    }


def _self_test() -> dict[str, Any]:
    s129 = check_s129_sequence(["alpha beta gamma delta epsilon", "fixed loop", "fixed loop"])
    if not s129["trapped_p1_p2"] or s129["contraction_e"] <= 0.2:
        raise RuntimeError(f"S129 trap detector failed: {s129}")
    with tempfile.TemporaryDirectory(prefix="epi_chk_") as tmp_s:
        tmp = Path(tmp_s)
        (tmp / "cartography").mkdir()
        (tmp / "cartography" / "PI_INBOX.jsonl").write_text("", encoding="utf-8")
        k08_bad = check_k08_pi_fidelity(tmp)
        if k08_bad["status"] != "ALERT":
            raise RuntimeError("Zero-byte PI_INBOX.jsonl failed to trigger K-08 ALERT")
        (tmp / "cartography" / "frontier_portals.md").write_text("## Portal 998: Foo\n## Portal 999: Bar\n", encoding="utf-8")
        (tmp / "cartography" / "CONVERGENCE_WEAVES.md").write_text("Verified P998 via CONV-TEST PASS.\n", encoding="utf-8")
        k11_skim = check_k11_portal_convergence_depth(tmp)
        if k11_skim["status"] != "WARN" or k11_skim["uncovered_portals"] != [999]:
            raise RuntimeError(f"K-11 failed to flag skimmed portal P999: {k11_skim}")
        (tmp / "cartography" / "CONVERGENCE_WEAVES.md").write_text("Verified P998..P999 via CONV-TEST PASS.\n", encoding="utf-8")
        k11_ok = check_k11_portal_convergence_depth(tmp)
        if k11_ok["status"] != "PASS" or k11_ok["uncovered_portals"]:
            raise RuntimeError(f"K-11 failed to pass covered portals P998..P999: {k11_ok}")
        q_file = tmp / "cartography" / "EXPERIMENTATION_QUEUE.md"
        q_file.write_text(
            "| 1 | `EXP-Q1-HONE-QUANT` | 2026-12-12 | 10/1 | SiliQuant SmolLM2 GGUF quant | W1 | `QUEUED` |\n"
            "| 2 | `EXP-Q2-SILIQUANT-CUDA` | 2026-12-12 | 10/1 | WGMMA CUDA kernel LoRA | W2 | `QUEUED` |\n"
            "| 3 | `EXP-Q3-GEMMA-BPW` | 2026-12-12 | 10/1 | Gemma neural tokenizer quant | W3 | `IN_PROGRESS` |\n"
            "| 4 | `EXP-Q4-HALO-LLM` | 2026-12-12 | 10/1 | HALO LLM quant sweep | W4 | `READY` |\n"
            "| 5 | `EXP-Q5-QWEN-QUANT` | 2026-12-12 | 10/1 | Qwen4 quantization test | W5 | `QUEUED` |\n",
            encoding="utf-8",
        )
        k12_tv = check_k12_tangential_aperture(tmp)
        if k12_tv["status"] != "WARN" or not any("TUNNEL_VISION_ALERT" in w for w in k12_tv["warnings"]):
            raise RuntimeError(f"K-12 failed to flag tunnel-vision queue: {k12_tv}")
        q_file.write_text(
            "| 1 | `EXP-Q1-HONE-QUANT` | 2026-12-12 | 10/1 | SiliQuant SmolLM2 GGUF quant | W1 | `QUEUED` |\n"
            "| 2 | `EXP-Q2-LEAN-SPHERE` | 2026-12-12 | 10/1 | Lean Borsuk sphere proof | W2 | `QUEUED` |\n"
            "| 3 | `EXP-Q3-OPTIFAB-PHASE` | 2026-12-12 | 10/1 | Optical interferometry phase unwrapping | W3 | `IN_PROGRESS` |\n"
            "| 4 | `EXP-Q4-CONNECTOME-BIO` | 2026-12-12 | 10/1 | Drosophila connectome biology endocrine | W4 | `READY` |\n"
            "| 5 | `EXP-Q5-BLUEPRINT-CAD` | 2026-12-12 | 10/1 | Blueprint CAD quote commercial system | W5 | `QUEUED` |\n",
            encoding="utf-8",
        )
        k12_ok = check_k12_tangential_aperture(tmp)
        if k12_ok["status"] != "PASS" or k12_ok["orthogonal_count"] < 1:
            raise RuntimeError(f"K-12 failed to pass balanced multi-domain queue: {k12_ok}")
    return {"schema": SCHEMA, "self_test": "PASS"}


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Standalone Epistemic Health Checker (K-07..K-12).")
    ap.add_argument("--expedition", default=os.path.expanduser("~/Projects/expedition"))
    ap.add_argument("--max-rag-age-hours", type=float, default=96.0)
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--json", action="store_true")
    ns = ap.parse_args(argv)
    if ns.self_test:
        print(json.dumps(_self_test(), sort_keys=True))
        return 0
    report = run_all(Path(os.path.expanduser(ns.expedition)), max_rag_age_hours=ns.max_rag_age_hours)
    if ns.json:
        print(json.dumps(report, indent=2, sort_keys=True))
    else:
        print(f"[epistemic-health] {report['overall_status']} (alerts={report['alert_count']}, warns={report['warn_count']})")
        for g in report["gates"]:
            if g["gate"] == "K-12" and g["status"] == "PASS":
                print(
                    f"  K-12: PASS (top2={g['top2_share']}, H={g['herfindahl']}, "
                    f"H*={g['norm_herfindahl']}, ortho={g['orthogonal_count']}/{g['total_items']})"
                )
            else:
                print(f"  {g['gate']}: {g['status']}")
            for err in g.get("errors", []) + g.get("violations", []):
                print(f"    - ALERT: {err}")
            for w in g.get("warnings", []):
                print(f"    - WARN: {w}")
    return 0 if report["alert_count"] == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
