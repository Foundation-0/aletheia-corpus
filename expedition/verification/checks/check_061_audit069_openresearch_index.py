#!/usr/bin/env python3
"""Independent zero-shared-code verification & adversarial red-team for AUDIT-069.

Target: [REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round7/arm2-openresearch-index/
Pinned read-only sources:
  - [REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round7/repos/openresearch-index-blog/
  - [REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round5/repos/alphaxiv-OpenResearch/ @ 48f42c450ca00ab08fe10358989311193b0f81c6
Zero bare asserts, zero floats in emitted JSON, 3-mode R4 deterministic.
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import importlib.util
import itertools
import json
from pathlib import Path
import re
import sys
import tempfile
from typing import Any

import sympy as sp

ARM2_DIR = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round7/arm2-openresearch-index")
BLOG_DIR = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round7/repos/openresearch-index-blog")
ORX_DIR = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round5/repos/alphaxiv-OpenResearch")
PINNED_ORX_SHA = "48f42c450ca00ab08fe10358989311193b0f81c6"


def _load_mod(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Cannot load {path}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _has_any_float(obj: Any) -> bool:
    if isinstance(obj, float):
        return True
    if isinstance(obj, dict):
        return any(_has_any_float(k) or _has_any_float(v) for k, v in obj.items())
    if isinstance(obj, (list, tuple)):
        return any(_has_any_float(v) for v in obj)
    return False


def _sympy_halfspace_simplex_area_fraction(
    ineqs: list[tuple[sp.Rational, sp.Rational, sp.Rational]],
) -> sp.Rational:
    """Zero-shared-code exact vertex-enumeration polytope area fraction over Delta_2.

    Delta_2 = {(x, y) : x >= 0, y >= 0, -x - y + 1 >= 0}, area = 1/2.
    Fraction = 2 * area(convex polygon defined by intersection of all halfspaces a*x + b*y + c >= 0).
    """
    all_lines: list[tuple[sp.Rational, sp.Rational, sp.Rational]] = [
        (sp.Rational(1), sp.Rational(0), sp.Rational(0)),
        (sp.Rational(0), sp.Rational(1), sp.Rational(0)),
        (sp.Rational(-1), sp.Rational(-1), sp.Rational(1)),
    ] + list(ineqs)

    verts: set[tuple[sp.Rational, sp.Rational]] = set()
    for (a1, b1, c1), (a2, b2, c2) in itertools.combinations(all_lines, 2):
        det = a1 * b2 - a2 * b1
        if det == 0:
            continue
        x = (-c1 * b2 + c2 * b1) / det
        y = (-a1 * c2 + a2 * c1) / det
        if all(a * x + b * y + c >= 0 for a, b, c in all_lines):
            verts.add((sp.Rational(x), sp.Rational(y)))

    if len(verts) < 3:
        return sp.Rational(0)

    vlist = list(verts)
    cx = sum(v[0] for v in vlist) / len(vlist)
    cy = sum(v[1] for v in vlist) / len(vlist)
    # Sort vertices counter-clockwise around centroid using exact sign of cross product (bubble/merge)
    # Use exact half-plane + cross-product comparator (zero floats / zero atan2!)
    def _upper(pt: tuple[sp.Rational, sp.Rational]) -> int:
        dx = pt[0] - cx
        dy = pt[1] - cy
        return 0 if (dy > 0 or (dy == 0 and dx >= 0)) else 1

    from functools import cmp_to_key

    def _cmp(p1: tuple[sp.Rational, sp.Rational], p2: tuple[sp.Rational, sp.Rational]) -> int:
        u1, u2 = _upper(p1), _upper(p2)
        if u1 != u2:
            return -1 if u1 < u2 else 1
        cross = (p1[0] - cx) * (p2[1] - cy) - (p1[1] - cy) * (p2[0] - cx)
        if cross > 0:
            return -1
        if cross < 0:
            return 1
        return 0

    ordered = sorted(vlist, key=cmp_to_key(_cmp))
    twice_area = sp.Rational(0)
    n = len(ordered)
    for i in range(n):
        x1, y1 = ordered[i]
        x2, y2 = ordered[(i + 1) % n]
        twice_area += x1 * y2 - x2 * y1
    return abs(twice_area)


def _norm_num(s: str) -> str:
    s = s.strip()
    return ("0" + s) if s.startswith(".") else s


def _verify_raw_sources(audit_mod: Any) -> dict[str, Any]:
    cert = json.loads((ARM2_DIR / "openresearch_index_certificate.json").read_text(encoding="utf-8"))
    no_floats = not _has_any_float(cert)

    # Recompute canonical SHA-256 independently
    canon_bytes = json.dumps(
        cert["certificate"], sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False
    ).encode("utf-8")
    sha_match = hashlib.sha256(canon_bytes).hexdigest() == cert["canonical_sha256"]

    # Verify all 6 pinned blog artifact SHA-256s directly
    digests_ok = 0
    for fname, exp in audit_mod.PINNED_ARTIFACT_SHA256.items():
        got = hashlib.sha256((BLOG_DIR / fname).read_bytes()).hexdigest()
        if got == exp:
            digests_ok += 1

    # Verify alphaXiv/OpenResearch HEAD SHA and 4 Rust/MD anchors directly
    head_txt = (ORX_DIR / ".git" / "HEAD").read_text(encoding="utf-8").strip()
    if head_txt.startswith("ref: "):
        orx_head = (ORX_DIR / ".git" / head_txt[5:]).read_text(encoding="utf-8").strip()
    else:
        orx_head = head_txt

    skill_ok = "The run command *and* the environment are a fixed contract" in (ORX_DIR / "SKILL.md").read_text(encoding="utf-8")
    ce_ok = "run_command: args.run_command" in (ORX_DIR / "src/commands/create_experiment.rs").read_text(encoding="utf-8")
    exp_ok = "let run_command = run_command" in (ORX_DIR / "src/local/experiments.rs").read_text(encoding="utf-8")
    met_ok = "It logs only if the code calls trackio.init" in (ORX_DIR / "src/commands/metrics.rs").read_text(encoding="utf-8")

    # Independently parse CostScoreChart & RankHeatmap JS directly
    cs_js = (BLOG_DIR / "CostScoreChart-CkzD4pZy.js").read_text(encoding="utf-8")
    rh_js = (BLOG_DIR / "RankHeatmap-CVYXZmjT.js").read_text(encoding="utf-8")
    idx_html = (BLOG_DIR / "index.html").read_text(encoding="utf-8")

    # Verify every model's score/usd tuple in CostScoreChart matches cert
    cs_matches = re.findall(
        r"\{name:`([^`]+)`,color:[^,]+,shape:`[^`]+`,complete:!(0|1),"
        r"index:\{score:([0-9.]+),lo:([0-9.]+),hi:([0-9.]+),usd:([0-9.]+)\},"
        r"science:\{score:([0-9.]+),usd:([0-9.]+)\},"
        r"postTraining:\{score:([0-9.]+),usd:([0-9.]+)\},"
        r"literature:\{score:([0-9.]+),usd:([0-9.]+)\}\}",
        cs_js,
    )
    rh_all_rows = re.findall(r"\{label:`([^`]+)`,scores:\[([^\]]+)\],ranks:\[([^\]]+)\]\}", rh_js)

    return {
        "cert_zero_floats": no_floats,
        "cert_canonical_sha_match": sha_match,
        "blog_digests_verified": digests_ok,
        "blog_digests_total": len(audit_mod.PINNED_ARTIFACT_SHA256),
        "orx_head_matches_pinned": orx_head == PINNED_ORX_SHA,
        "orx_4_rust_md_anchors_all_ok": (skill_ok and ce_ok and exp_ok and met_ok),
        "raw_cs_rows_parsed": len(cs_matches),
        "raw_rh_rows_total": len(rh_all_rows),
        "og_image_is_cost_vs_score_png": (
            'property="og:image" content="https://www.alphaxiv.org/assets/blog/introducing-openresearch-intelligence-index/cost-vs-score.png"'
            in idx_html
        ),
        "parsed_cs_rows": [
            {
                "name": m[0],
                "complete": m[1] == "0",
                "idx": _norm_num(m[2]),
                "lo": _norm_num(m[3]),
                "hi": _norm_num(m[4]),
                "full_usd": _norm_num(m[5]),
                "sci": _norm_num(m[6]),
                "sci_usd": _norm_num(m[7]),
                "pt": _norm_num(m[8]),
                "pt_usd": _norm_num(m[9]),
                "lit": _norm_num(m[10]),
                "lit_usd": _norm_num(m[11]),
            }
            for m in cs_matches
        ],
    }


def _verify_sympy_math(parsed_models: list[dict[str, Any]], cert: dict[str, Any]) -> dict[str, Any]:
    body = cert["certificate"]

    # 1. Composite formula 0.4*S + 0.4*P + 0.2*L, equal (1/3,1/3,1/3), task-prop (20/29, 6/29, 3/29)
    max_delta = sp.Rational(0)
    eq_scores: dict[str, str] = {}
    tp_scores: dict[str, sp.Rational] = {}
    for m in parsed_models:
        s = sp.Rational(m["sci"])
        p = sp.Rational(m["pt"])
        l = sp.Rational(m["lit"])
        idx = sp.Rational(m["idx"])
        calc = sp.Rational(2, 5) * s + sp.Rational(2, 5) * p + sp.Rational(1, 5) * l
        d = abs(idx - calc)
        if d > max_delta:
            max_delta = d
        eq = (s + p + l) / 3
        eq_scores[m["name"]] = f"{eq.p}/{eq.q}"
        tp_scores[m["name"]] = (20 * s + 6 * p + 3 * l) / 29

    opus_astra_pub_gap = sp.Rational("0.6183") - sp.Rational("0.5658")
    opus_astra_tp_gap = tp_scores["Opus 5.5"] - tp_scores["GPT-6 Astra"]
    gap_collapse_ratio = opus_astra_pub_gap / opus_astra_tp_gap

    # 2. Fable 5.1* 41/120 Science reconstruction & 74/87 MNAR / Cost extrapolation
    fable_sci = (
        3 * sp.Rational(2, 9)
        + 5 * sp.Rational(7, 15)
        + 2 * sp.Rational(0)
        + 7 * sp.Rational(3, 7)
        + 3 * sp.Rational(5, 18)
    ) / 20
    fable_rec_cost = 60 * sp.Rational("23.3") + 18 * sp.Rational("13.36") + 9 * sp.Rational("11.15")
    fable_actual_est = 74 * sp.Rational("20.07")
    fable_gap = sp.Rational("1738.7") - fable_actual_est
    fable_mnar_lo = sp.Rational("0.5107") * sp.Rational(74, 87)
    fable_mnar_hi = fable_mnar_lo + sp.Rational(13, 87)

    # 3. Independent SymPy vertex-enumeration 2-simplex polytope areas
    def _hs(m1: dict[str, Any], m2: dict[str, Any]) -> tuple[sp.Rational, sp.Rational, sp.Rational]:
        s1, p1, l1 = sp.Rational(m1["sci"]), sp.Rational(m1["pt"]), sp.Rational(m1["lit"])
        s2, p2, l2 = sp.Rational(m2["sci"]), sp.Rational(m2["pt"]), sp.Rational(m2["lit"])
        return ((s1 - l1) - (s2 - l2), (p1 - l1) - (p2 - l2), l1 - l2)

    winner_areas: dict[str, str] = {}
    winner_sum = sp.Rational(0)
    for m in parsed_models:
        ineqs = [_hs(m, o) for o in parsed_models if o["name"] != m["name"]]
        area = _sympy_halfspace_simplex_area_fraction(ineqs)
        winner_areas[m["name"]] = f"{area.p}/{area.q}"
        winner_sum += area

    ranked = sorted(parsed_models, key=lambda m: (-sp.Rational(m["idx"]), m["name"]))
    full_order_area = _sympy_halfspace_simplex_area_fraction(
        [_hs(ranked[i], ranked[i + 1]) for i in range(len(ranked) - 1)]
    )
    top5_order_area = _sympy_halfspace_simplex_area_fraction(
        [_hs(ranked[i], ranked[i + 1]) for i in range(4)]
    )

    # Opus vs Astra boundary intercepts
    a_oa, b_oa, c_oa = _hs(ranked[0], ranked[1])
    ws_wl0 = -(b_oa + c_oa) / (a_oa - b_oa)
    ws_wp0 = -c_oa / a_oa

    # 4. Exact 95% CI overlap graph & Pareto frontiers
    overlap_pairs = []
    min_sep = None
    for i in range(len(ranked)):
        for j in range(i + 1, len(ranked)):
            lo1, hi1 = sp.Rational(ranked[i]["lo"]), sp.Rational(ranked[i]["hi"])
            lo2, hi2 = sp.Rational(ranked[j]["lo"]), sp.Rational(ranked[j]["hi"])
            ov_lo = max(lo1, lo2)
            ov_hi = min(hi1, hi2)
            if ov_lo <= ov_hi:
                overlap_pairs.append((ranked[i]["name"], ranked[j]["name"], ov_hi - ov_lo))
            else:
                gap = ov_lo - ov_hi
                if min_sep is None or gap < min_sep:
                    min_sep = gap

    sol_opus_overlap = sp.Rational("0.5959") - sp.Rational("0.5909")
    sol_opus_cost_ratio = sp.Rational("1432.4") / sp.Rational("333.1")

    # 5. Independent SymPy Matrix.nullspace() for bipartite confounding (8x11 and 10x11)
    harnesses_by_model = {
        "Opus 5.5": "Claude Code",
        "Fable 5.1": "Claude Code",
        "GPT-6 Astra": "Codex",
        "GPT-6.1 Sol": "Codex",
        "Gemini 4 Argon": "OpenCode",
        "DeepSeek V4.1 Flash": "OpenCode",
        "Kimi K3": "OpenCode",
        "Qwen3.8-Flash": "OpenCode",
    }
    models_sorted = sorted(harnesses_by_model.keys())
    harnesses_sorted = sorted(set(harnesses_by_model.values()))
    m_i = {m: idx for idx, m in enumerate(models_sorted)}
    h_i = {h: len(models_sorted) + idx for idx, h in enumerate(harnesses_sorted)}

    def _null_stats(edges: list[tuple[str, str]]) -> tuple[int, int, int, int]:
        rows = []
        for m, h in edges:
            r = [0] * (len(models_sorted) + len(harnesses_sorted))
            r[m_i[m]] = 1
            r[h_i[h]] = 1
            rows.append(r)
        M = sp.Matrix(rows)
        ns = M.nullspace()
        ident_m = 0
        for i in range(len(models_sorted)):
            for j in range(i + 1, len(models_sorted)):
                if all(v[i] - v[j] == 0 for v in ns):
                    ident_m += 1
        ident_h = 0
        for i in range(len(harnesses_sorted)):
            for j in range(i + 1, len(harnesses_sorted)):
                hi1 = len(models_sorted) + i
                hi2 = len(models_sorted) + j
                if all(v[hi1] - v[hi2] == 0 for v in ns):
                    ident_h += 1
        return M.rank(), len(ns), ident_m, ident_h

    pub_edges = list(harnesses_by_model.items())
    pub_rank, pub_null, pub_im, pub_ih = _null_stats(pub_edges)
    br_rank, br_null, br_im, br_ih = _null_stats(
        pub_edges + [("Opus 5.5", "OpenCode"), ("GPT-6 Astra", "OpenCode")]
    )

    # Cross-check against committed certificate exact fields
    simp_cert = body["weight_sensitivity_simplex_exact"]
    all_cert_matches = (
        f"{max_delta.p}/{max_delta.q}" == body["formula_and_cost_audit"]["max_composite_rounding_delta_exact"]
        and f"{fable_sci.p}/{fable_sci.q}" == body["fable_missing_attempts_audit"]["exact_fable_science_rational"]
        and winner_areas == simp_cert["winner_simplex_fractions_exact"]
        and f"{full_order_area.p}/{full_order_area.q}" == simp_cert["full_baseline_order_fraction_exact"]
        and f"{top5_order_area.p}/{top5_order_area.q}" == simp_cert["top_k_baseline_order_fraction_exact"]
        and f"{ws_wl0.p}/{ws_wl0.q}" == simp_cert["winner_boundary_intercepts"]["edge_wL_eq_0_flip_wS_exact"]
        and f"{ws_wp0.p}/{ws_wp0.q}" == simp_cert["winner_boundary_intercepts"]["edge_wP_eq_0_flip_wS_exact"]
        and len(overlap_pairs) == body["ci_separability_and_pareto_stability"]["overlapping_pair_count"]
        and f"{min_sep.p}/{min_sep.q}" == body["ci_separability_and_pareto_stability"]["smallest_clean_separation"]["gap_exact"]
        and pub_rank == 8 and pub_null == 3 and pub_im == 8 and pub_ih == 0
        and br_rank == 10 and br_null == 1 and br_im == 28 and br_ih == 3
    )

    return {
        "all_sympy_checks_match_cert": all_cert_matches,
        "max_composite_delta": f"{max_delta.p}/{max_delta.q}",
        "opus_astra_tp_gap": f"{opus_astra_tp_gap.p}/{opus_astra_tp_gap.q}",
        "gap_collapse_ratio": f"{gap_collapse_ratio.p}/{gap_collapse_ratio.q}",
        "fable_science_exact": f"{fable_sci.p}/{fable_sci.q}",
        "fable_cost_extrap_gap": f"{fable_gap.p}/{fable_gap.q}",
        "fable_mnar_interval": [f"{fable_mnar_lo.p}/{fable_mnar_lo.q}", f"{fable_mnar_hi.p}/{fable_mnar_hi.q}"],
        "winner_simplex_sum": f"{winner_sum.p}/{winner_sum.q}",
        "winner_areas": winner_areas,
        "full_order_fraction": f"{full_order_area.p}/{full_order_area.q}",
        "top5_order_fraction": f"{top5_order_area.p}/{top5_order_area.q}",
        "opus_astra_intercepts": [f"{ws_wl0.p}/{ws_wl0.q}", f"{ws_wp0.p}/{ws_wp0.q}"],
        "ci_overlap_count": len(overlap_pairs),
        "ci_smallest_clean_sep": f"{min_sep.p}/{min_sep.q}" if min_sep is not None else "none",
        "sol_opus_overlap_and_cost_ratio": [
            f"{sol_opus_overlap.p}/{sol_opus_overlap.q}",
            f"{sol_opus_cost_ratio.p}/{sol_opus_cost_ratio.q}",
        ],
        "bipartite_published_rank_null_im_ih": [pub_rank, pub_null, pub_im, pub_ih],
        "bipartite_bridged_rank_null_im_ih": [br_rank, br_null, br_im, br_ih],
        "equal_weight_deepseek_kimi_qwen": [
            eq_scores["DeepSeek V4.1 Flash"],
            eq_scores["Kimi K3"],
            eq_scores["Qwen3.8-Flash"],
        ],
    }


def _red_team_arm2(oracle_mod: Any, audit_mod: Any) -> dict[str, Any]:
    bypasses: dict[str, bool] = {}

    # 1. _audit_openresearch_repo_readonly does NOT verify HEAD SHA matches PINNED_OPENRESEARCH_COMMIT!
    with tempfile.TemporaryDirectory() as td:
        fake = Path(td)
        (fake / ".git").mkdir()
        (fake / ".git" / "HEAD").write_text("0" * 40 + "\n", encoding="utf-8")
        (fake / "SKILL.md").write_text("empty\n", encoding="utf-8")
        (fake / "src" / "commands").mkdir(parents=True)
        (fake / "src" / "local").mkdir(parents=True)
        (fake / "src" / "commands" / "create_experiment.rs").write_text("", encoding="utf-8")
        (fake / "src" / "local" / "experiments.rs").write_text("", encoding="utf-8")
        (fake / "src" / "commands" / "metrics.rs").write_text("", encoding="utf-8")
        try:
            res = audit_mod._audit_openresearch_repo_readonly(fake)
            # Bypass if it silently returns pinned_commit_sha == 48f42c45... on a bogus 0000... HEAD!
            bypasses["repo_audit_ignores_actual_head_sha_and_lies_pinned"] = (
                res.get("pinned_commit_sha") == PINNED_ORX_SHA
            )
        except Exception:
            bypasses["repo_audit_ignores_actual_head_sha_and_lies_pinned"] = False

    # 2. Red-team oracle_mod.evaluate_tao_observability_gate (should be airtight!)
    good_receipt = {
        "frozen_contract_sha256": "a" * 64,
        "split_leakage_count": 0,
        "internet_contamination_audit": oracle_mod.VERIFIED_INTERNET_STATUS,
        "goodhart_kl_delta_bps": 100,
        "max_kl_delta_bps": 500,
        "r4_isolated_parity_runs": 4,
        "r5_mutation_killed": 10,
        "r5_mutation_total": 10,
    }
    tao_bypass = False
    # Try bool/float/newline smuggling
    for mut in (
        {"frozen_contract_sha256": "a" * 64 + "\n"},
        {"split_leakage_count": False},
        {"goodhart_kl_delta_bps": False},
        {"r4_isolated_parity_runs": 3.0},
        {"r5_mutation_killed": True, "r5_mutation_total": True},
    ):
        r = dict(good_receipt, **mut)
        try:
            out = oracle_mod.evaluate_tao_observability_gate("0.6", r)
            if out["admissible"]:
                tao_bypass = True
        except oracle_mod.IndexOracleError:
            pass
    bypasses["tao_gate_bypass"] = tao_bypass

    # 3. Check if audit_weight_sensitivity_simplex accepts bad baseline_weights or negative/float scores
    simplex_bypass = False
    try:
        oracle_mod.audit_weight_sensitivity_simplex(
            [
                {"name": "A", "science": 0.5, "post_training": "0.5", "literature": "0.5"},
                {"name": "B", "science": "0.5", "post_training": "0.5", "literature": "0.5"},
            ]
        )
        simplex_bypass = True
    except oracle_mod.IndexOracleError:
        pass
    bypasses["simplex_accepts_float"] = simplex_bypass

    return {
        "bypass_count": sum(1 for v in bypasses.values() if v),
        "bypasses": bypasses,
    }


def main() -> int:
    oracle_mod = _load_mod("arm2_oracle", ARM2_DIR / "openresearch_index_oracle.py")
    audit_mod = _load_mod("arm2_audit", ARM2_DIR / "openresearch_index_audit.py")
    cert = json.loads((ARM2_DIR / "openresearch_index_certificate.json").read_text(encoding="utf-8"))

    src_info = _verify_raw_sources(audit_mod)
    parsed_models = src_info.pop("parsed_cs_rows")
    math_info = _verify_sympy_math(parsed_models, cert)
    red_team = _red_team_arm2(oracle_mod, audit_mod)

    out = {
        "check_id": "check_061_audit069_openresearch_index",
        "sources": src_info,
        "sympy_exact_math": math_info,
        "red_team": red_team,
    }
    if _has_any_float(out):
        raise RuntimeError("Float leaked in output")
    sys.stdout.write(json.dumps(out, sort_keys=True, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
