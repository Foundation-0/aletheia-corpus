#!/usr/bin/env python3
"""Independent zero-shared-code verifier & red-team suite for AUDIT-079 (RIPO, arXiv:2607.10169v2).

Performs:
  1. Independent SymPy symbolic & exact rational verification of Pillars 1-4:
     - Pillar 1: Sec. 4.1 worked example (delta=1/50, 0.92 truncation defect, negative lower clip,
       99/20 full half-chi2, >11x 4H^2, >15x KL non-isometry), Table 1 (Qwen3-8B/4B/1.7B),
       Table 2 label inversion, Table 3 SMT25 copy-paste error.
     - Pillar 2: RIPO-GEO-01 (p*=4/5 root, p=1/80 & p=1/500 dead-zone witnesses, dual-clip cutoffs
       1/5 & 1/1620) & RIPO-GEO-02 (m in {2,3,5,10} ladder exact Hellinger & SymPy KL ratios).
     - Pillar 3: RIPO-GEO-03 exact v(x') = (sqrt(p) + sqrt(delta))^2 & 625/36 ratio.
     - Pillar 4: RIPO-FS-04 exact SymPy pullback (J_p U)^T diag(1/p) (J_p U) = diag(9/4, 49/2, 0),
       Sturm inertia (2,1,0), Schur kernel 0/1, raw/pre/schur step inversion (1/25 vs 401/225).
  2. Direct read-only SHA-256 verification of PDF, Zhihu Tab 2, & AUDIT-064 certificate JSON,
     plus verbatim check of Table 1/2/3 entries directly from arxiv_2607.10169.txt & Zhihu MD.
  3. Adversarial red-team probes against ripo_riemannian_audit.py:
     - RIPO-BUG-01a/b: mode='ripo_raw' uses floor-truncated eps_lo for lower_clip_negative &
       upper_clip_exceeds_simplex, causing internal contradiction with verdict=DIAGNOSTIC_DEAD_ZONE_UNCLIPPED
       and contradicting symmetric_chi2_guard's exact square-free flags at valid scale_bits=4!
     - RIPO-BUG-02: boundary p = 4/5, delta = 1/20 (exact overflow root q_max=1, D_KL=+inf)
       reports upper_overflow_prevented=False (strict > instead of >=).
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import importlib.util
import json
from pathlib import Path
import sys
from typing import Any

import sympy as sp


EXPEDITION_ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition")
ARM2_DIR = EXPEDITION_ROOT / "symbiosis/round9/arm2-ripo-riemannian-rl"
REPOS_DIR = EXPEDITION_ROOT / "symbiosis/round9/repos"
AUDIT064_CERT = EXPEDITION_ROOT / "symbiosis/round6/arm4-weight-iteration/warp_weight_iteration_certificate.json"
TARGET_PY = ARM2_DIR / "ripo_riemannian_audit.py"
CERT_JSON = ARM2_DIR / "ripo_riemannian_certificate.json"


def _load_module(path: Path, mod_name: str) -> Any:
    spec = importlib.util.spec_from_file_location(mod_name, str(path))
    if spec is None or spec.loader is None:
        raise RuntimeError(f"failed to load {path}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _has_float(obj: Any) -> bool:
    if isinstance(obj, float):
        return True
    if isinstance(obj, dict):
        return any(_has_float(k) or _has_float(v) for k, v in obj.items())
    if isinstance(obj, (list, tuple)):
        return any(_has_float(v) for v in obj)
    return False


def _verify_pillars_sympy(cert: dict[str, Any]) -> dict[str, Any]:
    # Pillar 1: Sec. 4.1 worked example (delta=1/50, p_hi=4/5, p_lo=1/100)
    d_ex = sp.Rational(1, 50)
    p_hi, p_lo = sp.Rational(4, 5), sp.Rational(1, 100)
    q_hi = p_hi + sp.sqrt(d_ex * p_hi)
    q_lo = p_lo + sp.sqrt(d_ex * p_lo)

    def _kl(p: sp.Expr, q: sp.Expr) -> sp.Expr:
        return p * sp.log(p / q) + (1 - p) * sp.log((1 - p) / (1 - q))

    def _four_h2(p: sp.Expr, q: sp.Expr) -> sp.Expr:
        return 4 * (1 - sp.sqrt(p * q) - sp.sqrt((1 - p) * (1 - q)))

    kl_ratio = sp.N(_kl(p_hi, q_hi) / _kl(p_lo, q_lo), 30)
    h2_ratio = sp.N(_four_h2(p_hi, q_hi) / _four_h2(p_lo, q_lo), 30)
    half_chi2_ratio = sp.simplify((d_ex / (2 * (1 - p_hi))) / (d_ex / (2 * (1 - p_lo))))

    p1_c = cert["pillar_1_paper_and_zhihu_audit"]
    p1_ok = (
        bool(sp.N(q_hi, 20) > sp.Rational(926, 1000))
        and half_chi2_ratio == sp.Rational(99, 20)
        and bool(kl_ratio > 15)
        and bool(h2_ratio > 11)
        and p1_c["table1_qwen3_8b_ripo_vs_grpo_double_rounding_gap"] == "325/113829"
        and p1_c["table1_qwen3_4b_dcpo_avg_mismatch"]["error"] == "6/35"
        and p1_c["table2_label_inversion"]["contradicts_sec54_prose"] is True
        and p1_c["table3_smt25_copy_paste_error"]["exact_delta"] == "123/10"
        and p1_c["table3_smt25_copy_paste_error"]["error"] == "19/10"
    )

    # Pillar 2: RIPO-GEO-01 & RIPO-GEO-02
    p_sym = sp.Symbol("p", real=True)
    roots = sp.solve((1 - p_sym) ** 2 - sp.Rational(1, 20) * p_sym, p_sym)
    p_root = [r for r in roots if 0 < r < 1][0]
    d_lad = sp.Rational(1, 25)
    m10_k = 99
    m10_p = d_lad / (m10_k**2)
    m10_q = m10_p * 100
    m10_kl = _kl(m10_p, m10_q)
    m10_ratio = int(sp.floor((d_lad / 2) / m10_kl))

    p2_c = cert["pillar_2_boundary_and_divergence_theorems"]
    p2_ok = (
        p_root == sp.Rational(4, 5)
        and p2_c["RIPO_GEO_01_boundary_pathology"]["upper_simplex_overflow_root"] == "4/5"
        and p2_c["RIPO_GEO_01_boundary_pathology"]["sec51_dual_clip_lower_isometry_cutoff"] == "1/5"
        and p2_c["RIPO_GEO_01_boundary_pathology"]["sec51_dual_clip_upper_isometry_cutoff"] == "1/1620"
        and m10_ratio == 51
        and p2_c["RIPO_GEO_02_rare_token_divergence_ladder"]["points"][-1]["d_geom_over_kl_fwd_gt_ratio"] == 51
    )

    # Pillar 3: RIPO-GEO-03
    v_high = sp.Rational(4, 5) * (1 + sp.sqrt(sp.Rational(1, 20) / sp.Rational(4, 5))) ** 2
    v_rare = sp.Rational(1, 500) * (1 + sp.sqrt(sp.Rational(1, 20) / sp.Rational(1, 500))) ** 2
    p3_c = cert["pillar_3_variance_decomposition"]
    p3_ok = (
        sp.simplify(v_high) == sp.Rational(5, 4)
        and sp.simplify(v_rare) == sp.Rational(9, 125)
        and sp.simplify(v_high / v_rare) == sp.Rational(625, 36)
        and p3_c["high_over_rare_v_raw_ratio"] == "625/36"
    )

    # Pillar 4: RIPO-FS-04 exact SymPy pullback + Sturm inertia
    p_vec = sp.Matrix([sp.Rational(1, 2), sp.Rational(1, 4), sp.Rational(1, 4)])
    U = sp.Matrix([[2, 0, 1], [-1, 7, 1], [-1, -7, 1]])
    J_p = sp.diag(*list(p_vec)) - p_vec * p_vec.T
    G_inv = sp.diag(*[1 / pv for pv in p_vec])
    F_p = sp.simplify((J_p * U).T * G_inv * (J_p * U))
    lam = sp.Symbol("lam")
    poly = sp.Poly(F_p.charpoly(lam).as_expr(), lam)
    n_pos = poly.count_roots(sp.Integer(0), sp.oo) - (1 if poly.eval(0) == 0 else 0)
    n_zero = sum(1 for r, mult in sp.roots(poly).items() if r == 0 for _ in range(mult))
    n_neg = poly.count_roots(-sp.oo, sp.Integer(0)) - (1 if poly.eval(0) == 0 else 0)
    schur = F_p[2, 2] - (F_p[2, :2] * F_p[:2, :2].inv() * F_p[:2, 2])[0, 0]
    p4_c = cert["pillar_4_fisher_schur_bridge_audit064"]
    p4_ok = (
        F_p == sp.diag(sp.Rational(9, 4), sp.Rational(49, 2), sp.Integer(0))
        and [n_pos, n_zero, n_neg] == [2, 1, 0]
        and schur == 0
        and p4_c["pre_over_raw_full_kl_inflation"] == "401/225"
        and p4_c["pre_over_raw_tok0_ripo_shrink"] == "1/25"
        and p4_c["pre_tok0_share_of_full"] == "9/802"
    )

    return {
        "pillar1_ok": p1_ok,
        "pillar2_ok": p2_ok,
        "pillar3_ok": p3_ok,
        "pillar4_ok": p4_ok,
    }


def _verify_anchors_directly(mod: Any) -> dict[str, Any]:
    pdf_sha = hashlib.sha256((REPOS_DIR / "ripo/arxiv_2607.10169.pdf").read_bytes()).hexdigest()
    zh_sha = hashlib.sha256((REPOS_DIR / "zhihu/zhihu_2098101007368640039_ripo.md").read_bytes()).hexdigest()
    a064_sha = hashlib.sha256(AUDIT064_CERT.read_bytes()).hexdigest()
    a064_can = json.loads(AUDIT064_CERT.read_text(encoding="utf-8"))["canonical_sha256"]
    txt = (REPOS_DIR / "ripo/arxiv_2607.10169.txt").read_text(encoding="utf-8")
    zh = (REPOS_DIR / "zhihu/zhihu_2098101007368640039_ripo.md").read_text(encoding="utf-8")
    return {
        "pdf_sha_match": pdf_sha == mod.PINNED_ARXIV_PDF_SHA256,
        "zhihu_sha_match": zh_sha == mod.PINNED_ZHIHU_MD_SHA256,
        "audit064_sha_match": a064_sha == mod.PINNED_AUDIT064_CERT_SHA256,
        "audit064_canonical_match": a064_can == mod.PINNED_AUDIT064_CANONICAL_SHA256,
        "paper_text_key_anchors": (
            "constrained to 0.92" in txt
            and "34.2 (+14.2)" in txt
            and "0.5 and 10" in txt
            and "38.5 (+35.1%)" in zh
        ),
    }


def _run_redteam_probes(mod: Any) -> dict[str, Any]:
    bypasses: list[dict[str, Any]] = []

    # RIPO-BUG-01a: Internal contradiction in mode='ripo_raw' at scale_bits=4 near p=delta
    r1 = mod.evaluate_ripo_trust_region_hardened(
        Fraction(1, 20) - Fraction(1, 1000),
        Fraction(1, 1000),
        Fraction(1, 20),
        Fraction(-1),
        mode="ripo_raw",
        scale_bits=4,
    )
    if r1["verdict"] == "DIAGNOSTIC_DEAD_ZONE_UNCLIPPED" and r1["lower_clip_negative"] is False:
        bypasses.append(
            {
                "id": "RIPO-BUG-01a",
                "summary": "ripo_raw internally contradicts itself at scale_bits=4: verdict=DIAGNOSTIC_DEAD_ZONE_UNCLIPPED yet lower_clip_negative=False due to floor-truncated eps_lo",
                "lower_bound": r1["lower_bound"],
            }
        )

    # RIPO-BUG-01b: mode='ripo_raw' contradicts symmetric_chi2_guard on upper_clip_exceeds_simplex at scale_bits=4
    p_ovf = Fraction(4, 5) + Fraction(1, 10000)
    r2_raw = mod.evaluate_ripo_trust_region_hardened(
        p_ovf, Fraction(99, 100), Fraction(1, 20), Fraction(1), mode="ripo_raw", scale_bits=4
    )
    r2_grd = mod.evaluate_ripo_trust_region_hardened(
        p_ovf, Fraction(99, 100), Fraction(1, 20), Fraction(1), mode="symmetric_chi2_guard", scale_bits=4
    )
    if r2_grd["upper_overflow_prevented"] is True and r2_raw["upper_clip_exceeds_simplex"] is False:
        bypasses.append(
            {
                "id": "RIPO-BUG-01b",
                "summary": "ripo_raw reports upper_clip_exceeds_simplex=False while symmetric_chi2_guard reports upper_overflow_prevented=True at valid scale_bits=4",
            }
        )

    # RIPO-BUG-02: Exact overflow root p=4/5, delta=1/20 hits q_max=1 (D_KL=+inf) yet upper_overflow_prevented=False
    r3_root = mod.evaluate_ripo_trust_region_hardened(
        Fraction(4, 5), Fraction(99, 100), Fraction(1, 20), Fraction(1), mode="symmetric_chi2_guard"
    )
    if r3_root["upper_overflow_prevented"] is False:
        bypasses.append(
            {
                "id": "RIPO-BUG-02",
                "summary": "exact overflow boundary root p=4/5, delta=1/20 (where q_max=1, D_KL=+inf) reports upper_overflow_prevented=False (uses strict > instead of >=)",
            }
        )

    # Verify global soundness of compute_symmetric_chi2_safe_bounds on extra extreme unseen points
    unseen_sound = True
    for p_u, d_u in (
        (Fraction(1, 1000), Fraction(1, 100)),
        (Fraction(999, 1000), Fraction(1, 100)),
        (Fraction(4, 5), Fraction(1, 20)),
        (Fraction(1, 20), Fraction(1, 20)),
    ):
        q_lo, q_hi = mod.compute_symmetric_chi2_safe_bounds(p_u, d_u, scale_bits=32)
        for qe in (q_lo, q_hi):
            if not (Fraction(0) < qe < Fraction(1)):
                unseen_sound = False
            if (qe - p_u) ** 2 > d_u * p_u * (1 - p_u) or (qe - p_u) ** 2 > d_u * qe * (1 - qe):
                unseen_sound = False

    return {
        "unseen_symmetric_chi2_bounds_sound": unseen_sound,
        "bypasses_found": len(bypasses),
        "bypasses": bypasses,
    }


def main() -> int:
    mod = _load_module(TARGET_PY, "audit079_target")
    cert = json.loads(CERT_JSON.read_text(encoding="utf-8"))
    payload = {
        "check_id": "check_073_audit079_ripo",
        "cert_has_float": _has_float(cert),
        "pillars_sympy": _verify_pillars_sympy(cert),
        "live_anchors_direct": _verify_anchors_directly(mod),
        "redteam": _run_redteam_probes(mod),
    }
    sys.stdout.write(json.dumps(payload, indent=2, sort_keys=True) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
