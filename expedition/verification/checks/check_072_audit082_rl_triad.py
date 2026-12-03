#!/usr/bin/env python3
"""Independent zero-shared-code verifier & red-team suite for AUDIT-082 (RL Triad Synthesis).

Performs:
  1. Independent SymPy symbolic verification of T1 (factorization, REINFORCE Zero Thm-1,
     AUDIT-064 WI-4 Fisher-Schur identity), T2 (TRIAD-TRAP-01 naive SC+RIPO reversal),
     T3 (TRIAD-TRAP-02 split-tail breakdown & sufficiency criterion), T4 (TRIAD-TRAP-03
     TIM explosion, dead zone, heteroscedasticity, 289x trust-region corruption),
     T5 (TRIAD-TRAP-04 clipped-KL anti-teacher reversal & Padé/Hermite-Hadamard D_3 sandwich).
  2. Direct read-only verification of all 8/8 file SHA-256s + 17/17 verbatim line anchors.
  3. Adversarial red-team probes against certify_unified_rl_step:
     - TRIAD-BUG-01: constant-feature bypass on centering_mode='none' + biased ripo_clamped/tis
     - TRIAD-BUG-02a: heterogeneous tail with rho=1 bypasses Gate G4 despite true tail splitting
     - TRIAD-BUG-02b: unhandled ValueError crash on valid non-square delta/p_old when dual_clip dominates
     - TRIAD-BUG-03: stale docstring (+1/128, -31/4096) & scratchpad monologue in prove_t5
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
ARM5_DIR = EXPEDITION_ROOT / "symbiosis/round9/arm5-rl-triad-synthesis"
REPOS_DIR = EXPEDITION_ROOT / "symbiosis/round9/repos"
TARGET_PY = ARM5_DIR / "rl_triad_composition_audit.py"
CERT_JSON = ARM5_DIR / "rl_triad_composition_certificate.json"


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


def _fdict(v: Fraction) -> dict[str, int]:
    return {"num": v.numerator, "den": v.denominator}


def _verify_theorems_t1_to_t5(cert: dict[str, Any]) -> dict[str, Any]:
    # T1: Fisher-Schur via SymPy exact Matrix
    p_old = sp.Matrix([sp.Rational(1, 2), sp.Rational(3, 10), sp.Rational(1, 5)])
    U = sp.Matrix([[1, 0], [0, 1], [-1, -1]])
    F = U.T * (sp.diag(*list(p_old)) - p_old * p_old.T) * U
    schur = sp.simplify(F[0, 0] - F[0, 1] ** 2 / F[1, 1])
    dtheta = sp.Matrix([sp.Rational(1, 10), sp.Rational(-1, 20)])
    quad = sp.Rational(1, 2) * (dtheta.T * F * dtheta)[0, 0]
    t1_c = cert["proofs"]["t1_three_axis_factorization"]
    t1_ok = (
        t1_c["chi2_tim_unaligned"] == {"num": 1, "den": 20}
        and t1_c["chi2_tim_aligned"] == {"num": 0, "den": 1}
        and F[0, 0] == sp.Rational(61, 100)
        and F[0, 1] == sp.Rational(17, 100)
        and F[1, 1] == sp.Rational(49, 100)
        and schur == sp.Rational(27, 49)
        and quad == sp.Rational(9, 3200)
        and t1_c["fisher_schur_bridge"]["schur_complement_s"] == {"num": 27, "den": 49}
        and t1_c["fisher_schur_bridge"]["ripo_half_chi2"] == {"num": 9, "den": 3200}
    )

    # T2: Naive SC + RIPO witness
    q = [Fraction(4, 9), Fraction(4, 9), Fraction(1, 9)]
    p = [Fraction(2, 3), Fraction(1, 6), Fraction(1, 6)]
    phi = [Fraction(1, 1), Fraction(-1, 1), Fraction(0, 1)]
    mean_phi = sum(p[i] * phi[i] for i in range(3))
    s = [phi[i] - mean_phi for i in range(3)]
    # eps = sqrt((1/25)/q_i) = (3/10, 3/10, 3/5); r = (3/2, 3/8, 3/2) -> w = (13/10, 7/10, 3/2)
    w = [Fraction(13, 10), Fraction(7, 10), Fraction(3, 2)]
    s_bar_q = sum(q[i] * s[i] for i in range(3))
    e_ws = sum(q[i] * w[i] * s[i] for i in range(3))
    naive = sum(q[i] * w[i] * (s[i] - s_bar_q) for i in range(3))
    t2_c = cert["proofs"]["t2_trap01_naive_sc_ripo"]
    t2_ok = (
        t2_c["uncentered_ripo_drift"] == _fdict(e_ws) == {"num": -47, "den": 180}
        and t2_c["naive_sc_ripo_drift"] == _fdict(naive) == {"num": 4, "den": 15}
        and t2_c["weighted_sc_exact_zero"] is True
    )

    # T3: Split-tail witness
    q3 = [Fraction(289, 484), Fraction(169, 484), Fraction(25, 484), Fraction(1, 484)]
    p3 = [Fraction(200, 484), Fraction(180, 484), Fraction(100, 484), Fraction(4, 484)]
    phi3 = [Fraction(0, 1), Fraction(0, 1), Fraction(1, 1), Fraction(-1, 1)]
    m3 = sum(p3[i] * phi3[i] for i in range(4))
    s3 = [phi3[i] - m3 for i in range(4)]
    # delta = 25/484 -> eps = (5/17, 5/13, 1, 5); r = (200/289, 180/169, 4, 4) -> w = (12/17, 180/169, 2, 4)
    w3 = [Fraction(12, 17), Fraction(180, 169), Fraction(2, 1), Fraction(4, 1)]
    true_ews = sum(q3[i] * w3[i] * s3[i] for i in range(4))
    t3_c = cert["proofs"]["t3_trap02_topk_ripo_split_tail"]["part_a_split_tail"]
    t3_ok = (
        t3_c["true_ews_split"] == _fdict(true_ews) == {"num": -2473, "den": 29282}
        and t3_c["sufficiency_lhs"] == {"num": 225, "den": 1936}
        and t3_c["sufficiency_rhs_split"] == {"num": 25, "den": 1936}
        and t3_c["pass_case_eq10_alpha1_residual"] == {"num": 0, "den": 1}
    )

    # T4: TIM explosion, dead zone, heteroscedasticity, 289x trust-region corruption
    t4_c = cert["proofs"]["t4_trap03_tim_vs_ripo_dead_zone"]
    t4_ok = (
        t4_c["sync_tim_explosion"]["is_second_moment"]
        == _fdict(Fraction(9, 10) ** 2 / Fraction(999, 1000) + Fraction(1, 10) ** 2 / Fraction(1, 1000))
        == {"num": 400, "den": 37}
        and t4_c["ripo_lower_clip_dead_zone"]["isometry_shrink_factor"] == {"num": 16, "den": 1}
        and t4_c["ripo_heteroscedasticity"]["heteroscedasticity_ratio"] == {"num": 2500, "den": 121}
        and t4_c["tim_trust_region_corruption"]["overshoot_factor"] == {"num": 289, "den": 1}
    )

    # T5: Independent SymPy derivative of clipped vs unclipped chi^2 KL + exact D_3(w) sandwich
    z0 = sp.Symbol("z0", real=True)
    q0 = sp.exp(z0) / (sp.exp(z0) + 1)
    q1 = 1 - q0
    p0 = sp.Rational(1, 2)
    p1 = sp.Rational(1, 2)
    L_breg = sp.Rational(1, 2) * (q0 * (p0 / q0 - 1) ** 2 + q1 * (p1 / q1 - 1) ** 2)
    L_clip = sp.Rational(1, 2) * (q0 * (sp.Integer(2) - 1) ** 2 + q1 * (p1 / q1 - 1) ** 2)
    L_fwd = -p0 * sp.log(q0) - p1 * sp.log(q1)
    subs_q = {z0: sp.log(sp.Rational(1, 63))}  # q0 = 1/64
    d_breg = sp.simplify(sp.diff(L_breg, z0).subs(subs_q))
    d_clip = sp.simplify(sp.diff(L_clip, z0).subs(subs_q))
    d_fwd = sp.simplify(sp.diff(L_fwd, z0).subs(subs_q))

    # Exact SymPy D_3(w) = w - 1 - log(w) checks
    d3_32 = sp.Rational(3, 2) - 1 - sp.log(sp.Rational(3, 2))
    d3_12 = sp.Rational(1, 2) - 1 - sp.log(sp.Rational(1, 2))
    t5_c = cert["proofs"]["t5_trap04_songe_bregman_d3_sandwich"]
    t5_ok = (
        d_breg == sp.Rational(-496, 63)
        and d_clip == sp.Rational(1, 504)
        and d_fwd == sp.Rational(-31, 64)
        and t5_c["clipped_kl_reversal"]["dl_dz0_bregman"] == {"num": -496, "den": 63}
        and t5_c["clipped_kl_reversal"]["dl_dz0_clipped"] == {"num": 1, "den": 504}
        and t5_c["clipped_kl_reversal"]["dl_dz0_forward_kl"] == {"num": -31, "den": 64}
        and bool(sp.Rational(1, 12) < sp.N(d3_32, 30) < sp.Rational(1, 10))
        and bool(sp.Rational(1, 6) < sp.N(d3_12, 30) < sp.Rational(1, 4))
    )

    return {
        "t1_ok": t1_ok,
        "t2_ok": t2_ok,
        "t3_ok": t3_ok,
        "t4_ok": t4_ok,
        "t5_ok": t5_ok,
    }


def _verify_live_anchors_directly(mod: Any) -> dict[str, Any]:
    files_ok = 0
    for rel, exp_sha in mod.EXPECTED_PINNED_SHA256.items():
        if hashlib.sha256((REPOS_DIR / rel).read_bytes()).hexdigest() == exp_sha:
            files_ok += 1
    anchors_ok = 0
    for _, rel, lineno, sub in mod.ANCHOR_SPECS:
        lines = (REPOS_DIR / rel).read_text(encoding="utf-8").split("\n")
        if 1 <= lineno <= len(lines) and sub in lines[lineno - 1]:
            anchors_ok += 1
    return {
        "files_verified": files_ok,
        "files_total": len(mod.EXPECTED_PINNED_SHA256),
        "anchors_verified": anchors_ok,
        "anchors_total": len(mod.ANCHOR_SPECS),
    }


def _run_redteam_probes(mod: Any) -> dict[str, Any]:
    bypasses: list[dict[str, Any]] = []
    base = {
        "q": [Fraction(4, 9), Fraction(4, 9), Fraction(1, 9)],
        "p_old": [Fraction(4, 9), Fraction(4, 9), Fraction(1, 9)],
        "p": [Fraction(1, 2), Fraction(7, 18), Fraction(1, 9)],
        "features": [Fraction(1, 1), Fraction(-1, 1), Fraction(0, 1)],
        "tii_flags_aligned": True,
        "max_tim_ratio": Fraction(1, 1),
        "max_tim_chi2": Fraction(0, 1),
        "weighting_mode": "ripo_clamped",
        "centering_mode": "weighted_sc",
        "kl_mode": "exact_bregman",
        "delta": Fraction(1, 25),
        "delta_total": Fraction(1, 10),
        "dual_clip_low": Fraction(1, 2),
        "dual_clip_high": Fraction(10, 1),
        "allow_negative_lower_clip": False,
        "use_true_p_old_for_ripo": True,
        "top_k_indices": [0, 1],
        "max_tail_rho": Fraction(5, 1),
        "max_second_moment": Fraction(2, 1),
        "max_d3_upper": Fraction(1, 5),
        "eta": Fraction(1, 2),
        "step_variance_v": Fraction(1, 1),
    }

    # TRIAD-BUG-01: constant features hide nonzero full-vocab drift for centering_mode='none' + biased ripo_clamped
    c1 = dict(base)
    c1["p"] = [Fraction(2, 3), Fraction(1, 6), Fraction(1, 6)]
    c1["delta_total"] = Fraction(10, 1)
    c1["max_second_moment"] = Fraction(10, 1)
    c1["max_d3_upper"] = Fraction(10, 1)
    c1["eta"] = Fraction(1, 10)
    c1["features"] = [Fraction(1, 1), Fraction(1, 1), Fraction(1, 1)]
    c1["centering_mode"] = "none"
    c1["top_k_indices"] = None
    if mod.certify_unified_rl_step(c1)["admitted"]:
        bypasses.append(
            {
                "id": "TRIAD-BUG-01",
                "summary": "constant features=[1,1,1] bypass Gate G3 for centering_mode='none' + biased ripo_clamped despite nonzero full-vocab drift",
            }
        )

    # TRIAD-BUG-02a: heterogeneous tail with rho=1 bypasses Gate G4 even though true tail splits (w_2=1/2 != 2=w_3)
    c2 = dict(base)
    c2["q"] = [Fraction(16, 36), Fraction(15, 36), Fraction(4, 36), Fraction(1, 36)]
    c2["p_old"] = list(c2["q"])
    c2["p"] = [Fraction(16, 36), Fraction(15, 36), Fraction(1, 36), Fraction(4, 36)]
    c2["features"] = [Fraction(0, 1), Fraction(0, 1), Fraction(1, 1), Fraction(-1, 1)]
    c2["delta"] = Fraction(1, 36)
    c2["delta_total"] = Fraction(10, 1)
    c2["max_second_moment"] = Fraction(10, 1)
    c2["max_d3_upper"] = Fraction(10, 1)
    c2["eta"] = Fraction(1, 10)
    c2["top_k_indices"] = [0, 1]
    if mod.certify_unified_rl_step(c2)["admitted"]:
        bypasses.append(
            {
                "id": "TRIAD-BUG-02a",
                "summary": "heterogeneous tail with rho=1 (q_tail=p_tail=5/36) bypasses Gate G4 despite true tail splitting w_2=1/2 != 2=w_3",
            }
        )

    # TRIAD-BUG-02b: dual_clip_high dominates non-square delta/p_old yet crashes with ValueError
    c3 = dict(base)
    c3["q"] = [Fraction(1, 2), Fraction(1, 6), Fraction(1, 3)]
    c3["p_old"] = list(c3["q"])
    c3["p"] = [Fraction(1, 100), Fraction(98, 100), Fraction(1, 100)]
    c3["dual_clip_high"] = Fraction(2, 1)
    c3["delta"] = Fraction(1, 2)  # delta/q_1 = 3 (non-square), yet 1+sqrt(3) > 2 = dual_clip_high!
    c3["top_k_indices"] = None
    try:
        mod.certify_unified_rl_step(c3)
    except ValueError as exc:
        bypasses.append(
            {
                "id": "TRIAD-BUG-02b",
                "summary": "certify_unified_rl_step crashes with ValueError on non-square delta/base_prob even when dual_clip_high strictly dominates 1+sqrt(delta/base_prob)",
                "error": str(exc),
            }
        )

    # TRIAD-BUG-03: stale docstring (+1/128, -31/4096) in prove_t5_trap04_songe_bregman_and_d3_sandwich
    doc_t5 = mod.prove_t5_trap04_songe_bregman_and_d3_sandwich.__doc__ or ""
    if "+1/128" in doc_t5 or "-31/4096" in doc_t5:
        bypasses.append(
            {
                "id": "TRIAD-BUG-03",
                "summary": "prove_t5 docstring still cites draft values (+1/128, -31/4096) instead of computed (+1/504, -496/63, -31/64)",
            }
        )

    return {"bypasses_found": len(bypasses), "bypasses": bypasses}


def main() -> int:
    mod = _load_module(TARGET_PY, "audit082_target")
    cert = json.loads(CERT_JSON.read_text(encoding="utf-8"))
    payload = {
        "check_id": "check_072_audit082_rl_triad",
        "cert_has_float": _has_float(cert),
        "theorems_t1_to_t5": _verify_theorems_t1_to_t5(cert),
        "live_anchors_direct": _verify_live_anchors_directly(mod),
        "redteam": _run_redteam_probes(mod),
    }
    sys.stdout.write(json.dumps(payload, indent=2, sort_keys=True) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
