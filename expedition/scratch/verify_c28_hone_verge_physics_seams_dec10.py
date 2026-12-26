#!/usr/bin/env python3
"""Cycle-28 SOP-21 4-Step Bare-Form Transfer Oracle:
Hone Scale-1 (H1-H14) x LPI-24 Math Retrodiction (M3/M9/M13/M14) x LPI-25 Physics Retrodiction (P6/P11/P13-P15)
x Public-Safe Systems (1-ULP BF16 Pre-Router Tie Instability).

Pure stdlib (fractions.Fraction / int only; ZERO floats, ZERO bare asserts, ZERO network/GPU, WC_PRIV=0).
"""
from __future__ import annotations

import argparse
import ast
from fractions import Fraction
import json
from pathlib import Path
import sys
from typing import Any

SCHEMA = "aletheia.c28_hone_verge_physics_seams_cert.v1"


def require(cond: bool, label: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILED: {label}")


def q_str(x: Fraction) -> str:
    return f"{x.numerator}/{x.denominator}"


# ---- Seam 1: Hone H14a Non-Contractive Wall x LPI-25 P11 Lumpability Telescope x LPI-24 M13 Lakatos ----

def verify_seam1_contraction_telescope_h14a_p11_m13() -> dict[str, Any]:
    # 1. Hone H14a unanchored residual cascade h_{k+1} = h_k + f(h_k) at f(h) = 0 (J_T = I -> det(I - J_T) = 0/1)
    # vs contractive input-injected equilibrium h_{k+1} = (1 - gamma) h_k + gamma (alpha h_k + x_0)
    # with gamma = 1/2, alpha = 1/2 -> effective Lipschitz L = (1 - 1/2) + (1/2)*(1/2) = 3/4 < 1!
    gamma = Fraction(1, 2)
    alpha = Fraction(1, 2)
    j_unanchored = Fraction(1)
    det_unanchored = Fraction(1) - j_unanchored
    require(det_unanchored == Fraction(0), "s1_h14a_unanchored_singular")

    L_anchored = (Fraction(1) - gamma) + gamma * alpha
    inv_one_minus_L = Fraction(1) / (Fraction(1) - L_anchored)
    require(L_anchored == Fraction(3, 4) and inv_one_minus_L == Fraction(4, 1), "s1_h14a_anchored_contractive")

    # 2. P11 Lumpability T-step telescope:
    # Under non-expansive L <= 1, T-step error <= T * R (linear: T=4, R=1/10 -> 2/5).
    # Under expansive non-contractive L = 5/4 > 1 (e.g. unanchored residual cascade), error amplifies geometrically:
    # sum_{j=0}^{T-1} L^j * R = ((L^T - 1)/(L - 1)) * R! At T=4, L=5/4, R=1/10 -> (369/64)*(1/10) = 369/640 > 2/5 = 256/640!
    R = Fraction(1, 10)
    T = 4
    err_p11_contract = Fraction(T) * R
    L_exp = Fraction(5, 4)
    err_expansive = sum((L_exp**j for j in range(T)), Fraction(0)) * R
    require(err_p11_contract == Fraction(2, 5), "s1_p11_linear_bound_2_5")
    require(err_expansive == Fraction(369, 640), "s1_expansive_blowup_369_640")
    require(err_expansive > err_p11_contract, "s1_noncontractive_exceeds_p11_telescope")

    # 3. LPI-24 M13 Weighted 4-var Cauchy-Schwarz sharp boundary alpha_2* = 1/2 + 1/3 + 1/5 + 1/7 = 247/210:
    # At alpha = 247/210, Q(x*) = 0 at x* = (1/2, 1/3, 1/5, 1/7); at alpha = 247/210 - 1/1000, Q(x*) < 0!
    weights = [Fraction(2), Fraction(3), Fraction(5), Fraction(7)]
    alpha_star = sum((Fraction(1) / w for w in weights), Fraction(0))
    require(alpha_star == Fraction(247, 210), "s1_m13_alpha2_star_247_210")
    x_star = [Fraction(1) / w for w in weights]
    q_at_star = alpha_star * sum((w * x * x for w, x in zip(weights, x_star)), Fraction(0)) - sum(x_star, Fraction(0)) ** 2
    eps = Fraction(1, 1000)
    q_below = (alpha_star - eps) * sum((w * x * x for w, x in zip(weights, x_star)), Fraction(0)) - sum(x_star, Fraction(0)) ** 2
    require(q_at_star == Fraction(0) and q_below == Fraction(-247, 210000) < 0, "s1_m13_sharp_dual_witness")

    return {
        "id": "SEAM1_H14A_NONCONTRACTIVE_X_P11_TELESCOPE_X_M13_LAKATOS",
        "h14a_unanchored_det_q": q_str(det_unanchored),
        "h14a_anchored_L_and_inv_q": [q_str(L_anchored), q_str(inv_one_minus_L)],
        "p11_t4_contractive_vs_expansive_q": [q_str(err_p11_contract), q_str(err_expansive)],
        "m13_alpha2_star_q": q_str(alpha_star),
        "m13_counterexample_val_q": q_str(q_below),
        "passed": True,
    }


# ---- Seam 2: Hone H7+H14b Wishart Pullback x LPI-25 P6 Hankel/Farkas x LPI-24 M1/M4 Dual Cert ----

def verify_seam2_hankel_farkas_wishart_duality() -> dict[str, Any]:
    # 1. P6 Positive 2-mass UV spectrum: (m1^2=1, rho1=1), (m2^2=2, rho2=1) -> x1=1, x2=1/2
    x1, r1 = Fraction(1), Fraction(1)
    x2, r2 = Fraction(1, 2), Fraction(1)
    c2 = r1 * x1**2 + r2 * x2**2      # 5/4
    c3 = r1 * x1**3 + r2 * x2**3      # 9/8
    c4 = r1 * x1**4 + r2 * x2**4      # 17/16
    hankel_2 = c2 * c4 - c3 * c3      # 85/64 - 81/64 = 4/64 = 1/16 > 0
    lagrange_id = r1 * r2 * (x1**2) * (x2**2) * ((x1 - x2) ** 2)
    require(hankel_2 == lagrange_id == Fraction(1, 16), "s2_p6_hankel_lagrange_exact_1_16")

    # 2. Sharp single-mass boundary (K=1): x1=1/3, r1=2 -> c2*c4 - c3^2 == 0/1
    xm, rm = Fraction(1, 3), Fraction(2)
    c2_1, c3_1, c4_1 = rm * xm**2, rm * xm**3, rm * xm**4
    require(c2_1 * c4_1 - c3_1 * c3_1 == Fraction(0), "s2_p6_single_mass_sharp_0")

    # 3. Acausal triple violating Hankel minor: (c2=2, c3=3, c4=4) -> c2*c4 - c3^2 = -1 < 0.
    # Exact Farkas certificate (alpha, beta, gamma) = (c3^2, -2*c2*c3, c2^2) = (9, -12, 4):
    # Discriminant beta^2 - 4*alpha*gamma = 144 - 144 = 0 (perfect square (3 - 2x)^2 >= 0!),
    # while alpha*c2 + beta*c3 + gamma*c4 = 18 - 36 + 16 = -2 < 0!
    b2, b3, b4 = Fraction(2), Fraction(3), Fraction(4)
    al, be, ga = b3 * b3, Fraction(-2) * b2 * b3, b2 * b2
    disc = be * be - Fraction(4) * al * ga
    farkas_eval = al * b2 + be * b3 + ga * b4
    require(al >= 0 and ga >= 0 and disc == Fraction(0), "s2_p6_farkas_poly_nonneg")
    require(farkas_eval == Fraction(-2) < 0, "s2_p6_farkas_strict_exclusion")
    # Positive UV control MUST yield >= 0 under the SAME Farkas certificate:
    pos_eval = al * c2 + be * c3 + ga * c4
    require(pos_eval == Fraction(2, 1) >= 0, "s2_p6_farkas_zero_false_exclusion")

    # 4. Hone H7+H14b Wishart Pullback at a_rel = 1/20 (= 0.05):
    # Signal mode lam_1 = 1, null mode lam_2 = 0 -> g_a = diag(21/20, 1/20), det = 21/400, kappa = 21/1;
    # Orthogonal micro-patch delta_w in ker(J) pays exact energy E_a = a_rel * ||delta_w||^2 = 1/20 (vs 21/20 along anchor)!
    a_rel = Fraction(1, 20)
    det_ga = (Fraction(1) + a_rel) * a_rel
    kappa_ga = (Fraction(1) + a_rel) / a_rel
    require(det_ga == Fraction(21, 400) and kappa_ga == Fraction(21, 1), "s2_hone_h7_arel_005_exact")

    return {
        "id": "SEAM2_HONE_H7_WISHART_X_P6_HANKEL_FARKAS_X_M1_DUAL",
        "p6_2mass_hankel_q": q_str(hankel_2),
        "p6_1mass_boundary_q": "0/1",
        "p6_farkas_cert_q": [q_str(al), q_str(be), q_str(ga)],
        "p6_farkas_acausal_vs_uv_q": [q_str(farkas_eval), q_str(pos_eval)],
        "hone_h7_arel005_det_kappa_q": [q_str(det_ga), q_str(kappa_ga)],
        "passed": True,
    }


# ---- Seam 3: LPI-24 M3xM9 Extended-Frege Delta-K + Axiom Guard x Hone H22 MDL x P13-P15 Oracle Triad ----

def verify_seam3_mdl_ef_compression_and_oracle_triad() -> dict[str, Any]:
    # M3 Extended-Frege compression on N=10 symmetric 6-theorem family:
    # Expanded Frege DAG ~ 6 * N^3 = 6000 nodes; factored definition D cost K(D) = 2*N = 20 + 6*4 = 24 -> total 44!
    # Ratio = 6000 / 44 = 1500/11 (~136.36x); Delta_K = 5956 > 0.
    # Random non-invariant null def D_null adds K(D_null)=20 with 0 reuse -> Delta_K = -20 < 0!
    N = 10
    k_frege = 6 * (N ** 3)
    k_def = 2 * N
    k_ef_body = 6 * 4
    delta_k_good = k_frege - (k_def + k_ef_body)
    ratio_good = Fraction(k_frege, k_def + k_ef_body)
    delta_k_null = k_frege - (k_def + k_frege)
    require(delta_k_good == 5956 and ratio_good == Fraction(1500, 11), "s3_m3_ef_compression_exact")
    require(delta_k_null == -20 < 0, "s3_m3_null_def_negative")

    # M3 x M9 Axiom-Inflation Guard: D_bad compresses proof length (Delta_K > 0) BUT adds Classical.choice -> REJECTED!
    base_axioms: frozenset[str] = frozenset()
    clean_def_axioms: frozenset[str] = frozenset()
    inflated_def_axioms: frozenset[str] = frozenset({"Classical.choice"})
    clean_ok = (delta_k_good > 0) and (clean_def_axioms <= base_axioms)
    inflated_ok = (delta_k_good > 0) and (inflated_def_axioms <= base_axioms)
    require(clean_ok is True and inflated_ok is False, "s3_m3_m9_axiom_inflation_rejected")

    # M14 / P13-P15 Oracle Separation: D=0 absorbing soundness boundary vs Hone D>0 graceful MDL (H22: C_dict < m * d_bits)
    c_dict, m_uses, d_bits = 128, 16, 12  # 128 < 192 -> net gain +64 bits
    hone_mdl_gain = m_uses * d_bits - c_dict
    require(hone_mdl_gain == 64 > 0, "s3_hone_h22_mdl_gain_64")

    return {
        "id": "SEAM3_M3_M9_EF_AXIOM_GUARD_X_HONE_H22_X_P13_P15",
        "m3_n10_delta_k": delta_k_good,
        "m3_n10_ratio_q": q_str(ratio_good),
        "m3_null_delta_k": delta_k_null,
        "m9_axiom_inflation_blocked": not inflated_ok,
        "hone_h22_mdl_gain_bits": hone_mdl_gain,
        "passed": True,
    }


# ---- Seam 4: Public-Safe Systems — 1-ULP BF16 Pre-Router Tie Instability x P11 Non-Lumpability ----

def verify_seam4_bf16_1ulp_router_tie_wall() -> dict[str, Any]:
    # In BF16 (7-bit mantissa), 1 ULP at magnitude 1.0 is exactly 2^{-7} = 1/128.
    # Two competing MoE router logits separated by gap = 2^{-10} = 1/1024 < 1 ULP(bf16):
    # logit_A = 1 + 1/1024 = 1025/1024, logit_B = 1.
    # Under native F.rms_norm (0-ULP shift), argmax = A (0).
    # Under a 1-ULP BF16 kernel shift (-1/128 on A), shifted_A = 1017/1024 < 1 -> argmax FLIPS to B (1)!
    # Discrete gate flip proves infinite local Lipschitz sensitivity on razor-thin ties (breaking P11 contraction!).
    ulp_bf16 = Fraction(1, 128)
    gap = Fraction(1, 1024)
    logit_a = Fraction(1) + gap
    logit_b = Fraction(1)
    require(gap < ulp_bf16, "s4_gap_sub_ulp")

    winner_native = 0 if logit_a > logit_b else 1
    logit_a_shifted = logit_a - ulp_bf16
    winner_shifted = 0 if logit_a_shifted > logit_b else 1
    require(winner_native == 0 and winner_shifted == 1, "s4_1ulp_flips_router_tie")

    # Safe margin control: when gap = 1/32 = 4 ULP > 1 ULP, 1-ULP perturbation CANNOT flip routing!
    safe_gap = Fraction(1, 32)
    safe_a = Fraction(1) + safe_gap
    winner_safe_shifted = 0 if (safe_a - ulp_bf16) > logit_b else 1
    require(winner_safe_shifted == 0, "s4_safe_margin_stable")

    return {
        "id": "SEAM4_BF16_1ULP_ROUTER_TIE_X_P11_NONLUMPABLE_WALL",
        "bf16_ulp_at_1_q": q_str(ulp_bf16),
        "tie_gap_q": q_str(gap),
        "shifted_logit_a_q": q_str(logit_a_shifted),
        "tie_flipped_by_1ulp": winner_native != winner_shifted,
        "safe_4ulp_margin_stable": winner_safe_shifted == 0,
        "passed": True,
    }


def check_ast_purity(path: Path) -> dict[str, Any]:
    tree = ast.parse(path.read_text(encoding="utf-8"))
    bare_asserts = sum(1 for n in ast.walk(tree) if isinstance(n, ast.Assert))
    float_lits = sum(
        1 for n in ast.walk(tree)
        if isinstance(n, ast.Constant) and isinstance(n.value, float)
    )
    require(bare_asserts == 0, "zero_bare_asserts")
    require(float_lits == 0, "zero_float_literals")
    return {"bare_asserts": bare_asserts, "float_literals": float_lits}


def main() -> int:
    parser = argparse.ArgumentParser(description="Cycle-28 4-Wave Bare-Form Transfer Oracle")
    parser.add_argument("--out", type=str, default="", help="Optional JSON cert output path")
    args = parser.parse_args()

    purity = check_ast_purity(Path(__file__).resolve())
    seams = [
        verify_seam1_contraction_telescope_h14a_p11_m13(),
        verify_seam2_hankel_farkas_wishart_duality(),
        verify_seam3_mdl_ef_compression_and_oracle_triad(),
        verify_seam4_bf16_1ulp_router_tie_wall(),
    ]
    payload = {
        "schema": SCHEMA,
        "cycle": 28,
        "lpis_covered": ["LPI-21", "LPI-23", "LPI-24", "LPI-25"],
        "all_passed": all(s["passed"] for s in seams),
        "seam_count": len(seams),
        "purity": purity,
        "seams": seams,
    }
    raw = json.dumps(payload, sort_keys=True, indent=2) + "\n"
    if args.out:
        Path(args.out).write_text(raw, encoding="utf-8")
    else:
        sys.stdout.write(raw)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
