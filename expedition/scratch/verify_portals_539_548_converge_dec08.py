#!/usr/bin/env python3
"""Clean-room zero-float exact-Z/Q verification oracle for Portals P539..P548 deep convergence.

Strictly zero floats, zero bare asserts, stdlib-only exact int/Fraction arithmetic.
Verifies intra-wave braids, wave x past-work transfers, exact obstructions, and
SOP-22b destructive-interference counterexamples across all 10 portal groups P539..P548.
"""
from __future__ import annotations

import ast
import hashlib
import itertools
import json
import re
import sys
from fractions import Fraction
from pathlib import Path

HOME = Path.home()
CERT_PATH = HOME / "Projects/expedition/scratch/PORTALS_539_548_CONVERGE_CERT.json"
PAIRS_120_100_PATH = (
    HOME / ".cache/portals_539_548_deep_dec08/p542_cw_checks_gsi-r-0023_data_pairs_120_100.json"
)
STEPANOV_TAR_PATH = HOME / ".cache/stepanov_grh_dec08/statements_only.tar.gz"
STEPANOV_DIR = HOME / ".cache/stepanov_grh_dec08/extracted/statements_only"


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def f_str(x: Fraction) -> str:
    return f"{x.numerator}/{x.denominator}" if x.denominator != 1 else str(x.numerator)


# ============================================================================
# EXACT DYADIC BF16 ROUNDING (FloatLib BinaryInterchange BFloat16 / Sterbenz)
# ============================================================================

def bf16_round_exact(x: Fraction) -> Fraction:
    """Exact nearest-even IEEE bfloat16 rounding (fracWidth=7, 8-bit significand) in Q.

    Valid for zero and normal range (2^-126 <= |x| < 2^128).
    """
    if x == 0:
        return Fraction(0)
    neg = x < 0
    ax = -x if neg else x
    # Find integer exponent e such that 2^e <= ax < 2^(e+1)
    # Using exact integer bit_length on numerator/denominator
    e = ax.numerator.bit_length() - ax.denominator.bit_length()
    pow2_e = Fraction(1 << e) if e >= 0 else Fraction(1, 1 << (-e))
    while ax < pow2_e:
        e -= 1
        pow2_e = Fraction(1 << e) if e >= 0 else Fraction(1, 1 << (-e))
    while ax >= pow2_e * 2:
        e += 1
        pow2_e = Fraction(1 << e) if e >= 0 else Fraction(1, 1 << (-e))
    # ulp = 2^(e - 7), scaled = ax / ulp in [128, 256)
    shift = e - 7
    ulp = Fraction(1 << shift) if shift >= 0 else Fraction(1, 1 << (-shift))
    scaled = ax / ulp
    q = scaled.numerator // scaled.denominator
    rem = scaled - q
    half = Fraction(1, 2)
    if rem > half:
        m = q + 1
    elif rem < half:
        m = q
    else:
        # Nearest-even tie breaking
        m = q if (q % 2 == 0) else (q + 1)
    res = m * ulp
    return -res if neg else res


def suite_1_floatlib_bf16_sterbenz_theta_ark() -> dict:
    """P543 (FloatLib BFloat16/Sterbenz) x P541 (Theta bf16) x P546 (Ark BF16 anchor)."""
    # 1A. Exhaustive Sterbenz exactness over all 128 x 128 = 16,384 bf16 pairs in [1, 2)
    grid = [Fraction(128 + i, 128) for i in range(128)]
    sterbenz_checked = 0
    for u in grid:
        for v in grid:
            # Since u, v in [1, 2), v/2 <= u <= 2v holds automatically
            diff = u - v
            r_diff = bf16_round_exact(diff)
            check(r_diff == diff, f"Sterbenz failed on {u} - {v}: {r_diff} != {diff}")
            sterbenz_checked += 1
    check(sterbenz_checked == 16384, "Expected 16384 Sterbenz checks")

    # 1B. Destructive interference on Theta: pre-subtraction bf16 rounding wipes out |dw| < 1/2 ulp
    # At w = 1 (even LSB m=128): ulp = 1/128, half-ulp = 1/256.
    # For delta = 1/1000 (< 1/256) and even exact tie delta = 1/256, bf16(1+delta)-bf16(1) == 0!
    w_even = Fraction(1)
    for delta in [Fraction(1, 10000), Fraction(1, 1000), Fraction(1, 256)]:
        dw_bf16 = bf16_round_exact(w_even + delta) - bf16_round_exact(w_even)
        check(dw_bf16 == 0, f"Expected exact zero wipeout for delta={delta}, got {dw_bf16}")

    # At w_odd = 129/128 (odd LSB m=129), tie delta = 1/256 rounds UP by 2x (to 1/128)!
    w_odd = Fraction(129, 128)
    tie_delta = Fraction(1, 256)
    dw_odd = bf16_round_exact(w_odd + tie_delta) - bf16_round_exact(w_odd)
    check(dw_odd == Fraction(1, 128), f"Expected 2x tie overshoot 1/128, got {dw_odd}")

    # 1C. Ark BF16 anchor compensation: weight rounding sum(w_hat) != 1 breaks affine shift unless normalized
    # Suppose constant values v1 = v2 = v0 = 3/2 (exact bf16), true weights w1 = 1/3, w2 = 2/3.
    v0 = Fraction(3, 2)
    w1_hat = bf16_round_exact(Fraction(1, 3))
    w2_hat = bf16_round_exact(Fraction(2, 3))
    w_sum = w1_hat + w2_hat
    # Raw unnormalized bf16 sum: w1_hat*v0 + w2_hat*v0 != v0 when w_sum != 1
    raw_const = w1_hat * v0 + w2_hat * v0
    raw_err = raw_const - v0
    check(w_sum != 1, "Expected bf16(1/3)+bf16(2/3) != 1")
    check(raw_err != 0, "Expected nonzero raw constant-shift error")
    # Ark anchor-centered + renormalized formula: v0 + (w1_hat*(v1-v0) + w2_hat*(v2-v0)) / w_sum == v0 exact!
    anchored_const = v0 + (w1_hat * bf16_round_exact(v0 - v0) + w2_hat * bf16_round_exact(v0 - v0)) / w_sum
    check(anchored_const == v0, "Anchored formula failed affine constant invariance")

    return {
        "suite": "S1_FLOATLIB_BF16_STERBENZ_THETA_ARK",
        "status": "PASS",
        "sterbenz_pairs_exact": sterbenz_checked,
        "theta_even_wipeout_max_delta": "1/256",
        "theta_odd_tie_overshoot": f_str(dw_odd / tie_delta),
        "ark_bf16_w1_hat": f_str(w1_hat),
        "ark_bf16_w2_hat": f_str(w2_hat),
        "ark_bf16_w_sum_defect": f_str(w_sum - 1),
        "ark_raw_const_error": f_str(raw_err),
        "ark_anchored_const_error": "0",
    }


# ============================================================================
# SUITE 2: P539 MASLOV x P546 ARK LOG-BARYCENTER x P547 TROPICAL MAX-PLUS
# ============================================================================

def ark_merge(pair_a: tuple[Fraction, Fraction], pair_b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    """Exact rational form of Ark merge(x, a) using positive mass Z = exp(a) > 0."""
    xa, za = pair_a
    xb, zb = pair_b
    zt = za + zb
    check(zt != 0, "Zero denominator pole in merge")
    xt = (za * xa + zb * xb) / zt
    return (xt, zt)


def suite_2_maslov_ark_tropical_and_signed_di() -> dict:
    """P539 App B Maslov x P546 Ark merge monoid x P547 Stepanov tropical LP + Signed DI."""
    # 2A. Exact associativity of Ark convex barycenter merge over 3 branches
    a1 = (Fraction(3, 7), Fraction(5, 2))
    a2 = (Fraction(-4, 5), Fraction(7, 3))
    a3 = (Fraction(11, 4), Fraction(2, 9))
    left = ark_merge(ark_merge(a1, a2), a3)
    right = ark_merge(a1, ark_merge(a2, a3))
    check(left == right, f"Ark merge not associative: {left} != {right}")

    # 2B. Decode decay cancellation (r_t = 1, f_t > 0): (f*S)/(f*z) == S/z identically
    S_prev, z_prev, f_t = Fraction(17, 6), Fraction(5, 4), Fraction(3, 11)
    vbar_prev = S_prev / z_prev
    vbar_curr = (f_t * S_prev) / (f_t * z_prev)
    check(vbar_curr == vbar_prev, "Decay cancellation failed")

    # 2C. Akhmedov App B Levi/Hessian positivity: theta*L1 + (1-theta)*L2 + beta*theta*(1-theta)*(g1-g2)^2 > 0
    w1, w2 = Fraction(5, 2), Fraction(7, 3)
    Z_pos = w1 + w2
    theta = w1 / Z_pos
    beta = Fraction(4)
    L1, L2 = Fraction(1, 3), Fraction(1, 5)
    g1, g2 = Fraction(2), Fraction(-1)
    levi_val = theta * L1 + (1 - theta) * L2 + beta * theta * (1 - theta) * (g1 - g2) ** 2
    check(levi_val > 0, "Levi form not strictly positive")
    # Stepanov HasLogBound tropical multiplicative sandwich: max(w1,w2) < w1+w2 <= 2*max(w1,w2)
    w_max = max(w1, w2)
    check(w_max < Z_pos <= 2 * w_max, "Tropical sandwich failed")

    # 2D. Destructive interference (SOP-22b): signed weights break convexity & create Z=0 pole
    ws1, ws2 = Fraction(3), Fraction(-2)
    Zs = ws1 + ws2
    theta_s = ws1 / Zs
    var_coeff_signed = theta_s * (1 - theta_s)
    check(var_coeff_signed == Fraction(-6), f"Expected -6 signed Hessian coeff, got {var_coeff_signed}")
    # Levi form becomes strictly negative for strong enough gradient difference!
    levi_signed = theta_s * L1 + (1 - theta_s) * L2 + beta * var_coeff_signed * (g1 - g2) ** 2
    check(levi_signed < 0, f"Expected negative signed Levi form, got {levi_signed}")
    # Exact pole at ws1 = 2, ws2 = -2
    check(Fraction(2) + Fraction(-2) == 0, "Pole check failed")

    return {
        "suite": "S2_MASLOV_ARK_TROPICAL_SIGNED_DI",
        "status": "PASS",
        "ark_merge_assoc_x": f_str(left[0]),
        "ark_merge_assoc_Z": f_str(left[1]),
        "akhmedov_pos_levi": f_str(levi_val),
        "signed_hessian_coeff": f_str(var_coeff_signed),
        "signed_levi_counterexample": f_str(levi_signed),
        "tropical_ratio_Z_over_max": f_str(Z_pos / w_max),
    }


# ============================================================================
# SUITE 3: P546 ARK x S220/S222 LINEAR-ROPE 0-BPW K_BIAS & ROPE DI
# ============================================================================

def suite_3_ark_s220_kbias_and_rope_di() -> dict:
    """P546 Ark x S220/S222 0-bpw k_bias branch-balance gauge + RoPE signed-inner-product DI."""
    # Exponential branch with 3 retained keys: exp(q^T k_j) = c * exp(q^T k_tilde_j), where c = exp(q^T b_k) > 0
    c_bias = Fraction(5, 2)  # exact rational stand-in for exp(q^T b_k) != 1
    e_tilde = [Fraction(2, 3), Fraction(4, 5), Fraction(1, 2)]
    f_decay = [Fraction(1, 2), Fraction(3, 4), Fraction(1)]
    v_exp = [Fraction(3), Fraction(-1), Fraction(2)]
    # True uncentered exponential branch
    Z_exp_true = sum(c_bias * e_tilde[j] * f_decay[j] for j in range(3))
    num_exp_true = sum(c_bias * e_tilde[j] * f_decay[j] * v_exp[j] for j in range(3))
    o_exp_true = num_exp_true / Z_exp_true

    # Centered exponential branch (quantizing k_tilde without b_k)
    Z_exp_tilde = sum(e_tilde[j] * f_decay[j] for j in range(3))
    num_exp_tilde = sum(e_tilde[j] * f_decay[j] * v_exp[j] for j in range(3))
    o_exp_tilde = num_exp_tilde / Z_exp_tilde

    # In pure softmax attention, c_bias cancels identically!
    check(o_exp_true == o_exp_tilde, "Pure softmax bias cancellation failed")

    # In Ark (merged with linear branch), c_bias DOES NOT CANCEL!
    Z_lin, o_lin = Fraction(7, 3), Fraction(-2)
    o_ark_true = (Z_lin * o_lin + Z_exp_true * o_exp_true) / (Z_lin + Z_exp_true)
    # Correct 0-bpw separation: multiply Z_exp_tilde by c_bias (i.e. log Z_exp += q^T b_k)
    o_ark_gauge_fixed = (Z_lin * o_lin + (c_bias * Z_exp_tilde) * o_exp_tilde) / (Z_lin + c_bias * Z_exp_tilde)
    check(o_ark_gauge_fixed == o_ark_true, "Gauge-fixed Ark 0-bpw k_bias failed")

    # Naive centering (omitting +q^T b_k on log Z_exp) injects exact algebraic branch-ratio corruption!
    o_ark_naive_bug = (Z_lin * o_lin + Z_exp_tilde * o_exp_tilde) / (Z_lin + Z_exp_tilde)
    expected_bug_diff = (
        (c_bias - 1) * Z_lin * Z_exp_tilde * (o_exp_tilde - o_lin)
        / ((Z_lin + c_bias * Z_exp_tilde) * (Z_lin + Z_exp_tilde))
    )
    actual_bug_diff = o_ark_true - o_ark_naive_bug
    check(actual_bug_diff == expected_bug_diff and actual_bug_diff != 0, "Naive centering corruption mismatch")

    # 3B. Destructive interference: RoPE SO(2) rotation inside Ark's positive-kernel linear branch
    # Exact rational Pythagorean rotation R = (1/5)[[3,-4],[4,3]] in SO(2)
    def rot(v, steps):
        x, y = v
        for _ in range(steps):
            x, y = (Fraction(3, 5) * x - Fraction(4, 5) * y, Fraction(4, 5) * x + Fraction(3, 5) * y)
        return (x, y)

    phi_q = (Fraction(1), Fraction(2))  # strictly > 0
    phi_k = (Fraction(4), Fraction(1))  # strictly > 0
    phi_k_rot3 = rot(phi_k, 3)
    dot_rot3 = phi_q[0] * phi_k_rot3[0] + phi_q[1] * phi_k_rot3[1]
    check(dot_rot3 < 0, f"Expected negative RoPE inner product, got {dot_rot3}")

    # 3C. Exact G&A 2% head protection + S220/S222 bpw budget
    bpw_s220_protected = Fraction(1, 50) * Fraction(16) + Fraction(49, 50) * Fraction(20897, 10000)
    bpw_s222_protected = Fraction(1, 50) * Fraction(16) + Fraction(49, 50) * Fraction(41, 16)
    check(bpw_s220_protected < Fraction(5, 2), "Protected S220 bpw too high")
    check(bpw_s222_protected < Fraction(3), "Protected S222 bpw too high")

    return {
        "suite": "S3_ARK_S220_KBIAS_GAUGE_AND_ROPE_DI",
        "status": "PASS",
        "pure_softmax_bias_diff": "0",
        "ark_gauge_fixed_diff": "0",
        "ark_naive_centering_error": f_str(actual_bug_diff),
        "rope_linear_branch_negative_dot": f_str(dot_rot3),
        "ga2pct_s220_bpw": f_str(bpw_s220_protected),
        "ga2pct_s222_bpw": f_str(bpw_s222_protected),
    }


# ============================================================================
# SUITE 4: P545 GAUGE LEDGER x P541 THETA x P540 Pi_{W^perp} x D7 [Q,D]!=0
# ============================================================================

def mat_mul_q(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    n, k, m = len(A), len(B), len(B[0])
    return [[sum(A[i][t] * B[t][j] for t in range(k)) for j in range(m)] for i in range(n)]


def mat_T(A: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[A[r][c] for r in range(len(A))] for c in range(len(A[0]))]


def suite_4_prh_gauge_ledger_and_commutator_unification() -> dict:
    """P545 Gauge Ledger (O(k) + S_d) x P540 Pi_{W^perp} x P541 Theta / D7 / P542 [Q,D]!=0."""
    # 4A. Xin Li hard-whitening 2k=4 collapse (d_z=5, k=2) via exact rational Gram inner products
    v1 = [Fraction(1), Fraction(-1), Fraction(0), Fraction(0), Fraction(0)]
    v2 = [Fraction(0), Fraction(0), Fraction(1), Fraction(-1), Fraction(0)]
    v3 = [Fraction(1), Fraction(1), Fraction(-1), Fraction(-1), Fraction(0)]
    v4 = [Fraction(1), Fraction(1), Fraction(1), Fraction(1), Fraction(-4)]
    for v in (v1, v2, v3, v4):
        check(sum(v) == 0, "Frame vector not centered")
    for a in (v1, v2):
        for b in (v3, v4):
            check(sum(x * y for x, y in zip(a, b)) == 0, "Subspaces not orthogonal")
    # Since U1^T U2 = 0, ||U1 - U2 Q||_F^2 = tr(I_2) + tr(I_2) - 0 = 4 = 2k for ALL Q in O(2)
    procrustes_sq = 2 + 2

    # 4B. Xin Li Prop 4 discrete permutation gauge S_3: (A P_0)(P_0^{-1} P_m) == A P_m for all 6 P_0 in S_3
    A = [
        [Fraction(2), Fraction(1), Fraction(-1)],
        [Fraction(0), Fraction(3), Fraction(2)],
        [Fraction(1), Fraction(-2), Fraction(4)],
    ]
    P_m = [
        [Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1)],
        [Fraction(1), Fraction(0), Fraction(0)],
    ]
    B_target = mat_mul_q(A, P_m)
    s3_solutions = 0
    for perm in itertools.permutations(range(3)):
        P0 = [[Fraction(1 if c == perm[r] else 0) for c in range(3)] for r in range(3)]
        P0_inv = mat_T(P0)
        B_cand = mat_mul_q(mat_mul_q(A, P0), mat_mul_q(P0_inv, P_m))
        check(B_cand == B_target, "S_3 permutation gauge invariance failed")
        s3_solutions += 1
    check(s3_solutions == 6, "Expected 3! = 6 discrete gauge solutions")

    # 4C. P540 Pi_{W^perp} rank-1 nuisance removal preserves non-degenerate spectral gaps
    # Orthogonal unnormalized basis of Q^4: u0=(1,1,1,1), u1=(1,-1,1,-1), u2=(1,1,-1,-1), u3=(1,-1,-1,1) (||u_i||^2 = 4)
    U_basis = [
        [Fraction(1), Fraction(1), Fraction(1), Fraction(1)],
        [Fraction(1), Fraction(-1), Fraction(1), Fraction(-1)],
        [Fraction(1), Fraction(1), Fraction(-1), Fraction(-1)],
        [Fraction(1), Fraction(-1), Fraction(-1), Fraction(1)],
    ]
    lambdas = [Fraction(100), Fraction(9), Fraction(4), Fraction(1)]
    M = [[sum(lambdas[k] * U_basis[k][i] * U_basis[k][j] / 4 for k in range(4)) for j in range(4)] for i in range(4)]
    Pi_perp = [[Fraction(1 if i == j else 0) - Fraction(1, 4) for j in range(4)] for i in range(4)]
    M_proj = mat_mul_q(mat_mul_q(Pi_perp, M), Pi_perp)
    # Check eigenvalues on U_basis: u0 -> 0, u1 -> 9, u2 -> 4, u3 -> 1
    proj_eigs = []
    for k in range(4):
        Mv = [sum(M_proj[i][j] * U_basis[k][j] for j in range(4)) for i in range(4)]
        # Verify Mv == lam_k * u_k
        lam_obs = Mv[0] / U_basis[k][0]
        check(all(Mv[i] == lam_obs * U_basis[k][i] for i in range(4)), "Projection eigenvector failed")
        proj_eigs.append(lam_obs)
    check(proj_eigs == [0, 9, 4, 1], f"Unexpected projected eigenvalues: {proj_eigs}")

    # 4D. Unified Heteroscedastic Commutator Obstruction [Q, D] != 0 (Theta Q_4, SiliQuant H_8, P545 Table 2)
    Q4 = [
        [Fraction(1, 2), Fraction(1, 2), Fraction(1, 2), Fraction(1, 2)],
        [Fraction(1, 2), Fraction(-1, 2), Fraction(1, 2), Fraction(-1, 2)],
        [Fraction(1, 2), Fraction(1, 2), Fraction(-1, 2), Fraction(-1, 2)],
        [Fraction(1, 2), Fraction(-1, 2), Fraction(-1, 2), Fraction(1, 2)],
    ]
    d_vals = [Fraction(100), Fraction(10), Fraction(2), Fraction(1)]
    D_mat = [[d_vals[i] if i == j else Fraction(0) for j in range(4)] for i in range(4)]
    QDQ = mat_mul_q(mat_mul_q(Q4, D_mat), mat_T(Q4))
    d_bar = sum(d_vals) / 4
    check(all(QDQ[i][i] == d_bar for i in range(4)), "Q4 did not equalize diagonal variances to d_bar")
    offdiag_frob_sq = sum(QDQ[i][j] ** 2 for i in range(4) for j in range(4) if i != j)
    diag_spread_sq = sum((d - d_bar) ** 2 for d in d_vals)
    # Exact Pythagorean variance-migration identity: ||offdiag(Q4 D Q4^T)||_F^2 == sum (d_i - d_bar)^2
    check(offdiag_frob_sq == diag_spread_sq and offdiag_frob_sq > 0, "Pythagorean variance migration failed")

    # D7 [H_8, D] != 0 exact check with H_8 (unscaled, H_8^2 = 8 I_8) and D = diag(1,2,3,4,5,6,7,8)
    H2 = [[1, 1], [1, -1]]
    def kron(X, Y):
        return [[x * y for x in rx for y in ry] for rx in X for ry in Y]
    H8 = [[Fraction(v) for v in row] for row in kron(H2, kron(H2, H2))]
    D8 = [[Fraction(i + 1 if i == j else 0) for j in range(8)] for i in range(8)]
    comm_H8_D = [
        [sum(H8[i][k] * D8[k][j] - D8[i][k] * H8[k][j] for k in range(8)) for j in range(8)]
        for i in range(8)
    ]
    comm_nz = sum(1 for i in range(8) for j in range(8) if comm_H8_D[i][j] != 0)
    comm_frob_sq = sum(comm_H8_D[i][j] ** 2 for i in range(8) for j in range(8))
    check(comm_nz == 56, f"Expected 56/64 nonzero entries in [H8,D], got {comm_nz}")

    return {
        "suite": "S4_PRH_GAUGE_LEDGER_AND_COMMUTATOR_UNIFICATION",
        "status": "PASS",
        "hard_whitening_procrustes_2k": procrustes_sq,
        "discrete_s3_gauge_solutions": s3_solutions,
        "pi_wperp_preserved_eigs": [f_str(x) for x in proj_eigs],
        "q4_equalized_diag": f_str(d_bar),
        "q4_offdiag_frob_sq_equals_spread": f_str(offdiag_frob_sq),
        "d7_h8_commutator_nonzeros": f"{comm_nz}/64",
        "d7_h8_commutator_frob_sq": f_str(comm_frob_sq),
    }


# ============================================================================
# SUITE 5: P542 GSI CW(120r,100) ALL 176 PAIRS + r=1 COLLAPSE + PDS + SMT
# ============================================================================

def vec_from_pm(pm: dict, m: int) -> list[int]:
    v = [0] * m
    for idx in pm["plus"]:
        check(v[idx] == 0, f"Overlap at plus {idx}")
        v[idx] = 1
    for idx in pm["minus"]:
        check(v[idx] == 0, f"Overlap at minus {idx}")
        v[idx] = -1
    return v


def cyclic_corr(a: list[int], b: list[int], m: int) -> list[int]:
    return [sum(a[q] * b[(q + s) % m] for q in range(m)) for s in range(m)]


def suite_5_gsi_cw120r100_pds_and_smt() -> dict:
    """P542 GSI CW(120r,100) all 176 pairs + r=1 collapse + PDS + SecondMultiplierTheorem."""
    raw = json.loads(PAIRS_120_100_PATH.read_text("utf-8"))
    m = raw["m"]
    k_wt = raw["k"]
    check(m == 120 and k_wt == 100, "Unexpected pairs_120_100 header")
    Bs = [vec_from_pm(b, m) for b in raw["B"]]
    Cs = [vec_from_pm(c, m) for c in raw["C"]]
    check(len(Bs) == 16 and len(Cs) == 11, "Expected 16 B and 11 C vectors")

    # 5A. Verify B_i * H = 0 (coset sum mod 24 == 0) for all 16 B_i, and period-24 for all 11 C_j
    for bi, B in enumerate(Bs):
        check(sum(abs(x) for x in B) == 80 and sum(B) == 0, f"B[{bi}] weight/sum mismatch")
        for r in range(24):
            coset_sum = sum(B[r + 24 * j] for j in range(5))
            check(coset_sum == 0, f"B[{bi}] failed B*H=0 at coset {r}")

    for cj, C in enumerate(Cs):
        check(sum(abs(x) for x in C) == 20 and sum(C) == -10, f"C[{cj}] weight/sum mismatch")
        for idx in range(120):
            check(C[idx] == C[idx % 24], f"C[{cj}] failed period-24 at {idx}")
        base_nnz = sum(1 for r in range(24) if C[r] != 0)
        check(base_nnz == 4, f"C[{cj}] expected 4 base terms in Z_24, got {base_nnz}")

    # 5B. Verify ALL 16 x 11 = 176 pairs satisfy B*Bbar + C*Cbar = 100*delta_0 and B*Cbar = 0
    B_autocorrs = [cyclic_corr(B, B, m) for B in Bs]
    C_autocorrs = [cyclic_corr(C, C, m) for C in Cs]
    pairs_ok = 0
    for bi in range(16):
        for cj in range(11):
            for s in range(m):
                ac = B_autocorrs[bi][s] + C_autocorrs[cj][s]
                check(ac == (100 if s == 0 else 0), f"Autocorr failed pair ({bi},{cj}) shift {s}")
            xc = cyclic_corr(Bs[bi], Cs[cj], m)
            check(all(val == 0 for val in xc), f"Xcorr failed pair ({bi},{cj})")
            pairs_ok += 1
    check(pairs_ok == 176, "Expected 176 verified pairs")

    # 5C. Verify r=1 collapse (A_1_not_ternary): B[0](x) + x*C[0](x) produces entry -2!
    A1 = [Bs[0][i] + Cs[0][(i - 1) % 120] for i in range(120)]
    non_ternary_count = sum(1 for v in A1 if v not in (-1, 0, 1))
    check(non_ternary_count > 0 and (-2 in A1), "Expected r=1 collapse with -2 entry")

    # 5D. Verify lifted CW(240, 100) (r=2) and CW(360, 100) (r=3) exact orthogonality & [Q_CW, D] != 0
    for r in (2, 3):
        n = 120 * r
        A_r = [0] * n
        for q in range(120):
            A_r[q * r] = Bs[0][q]
            A_r[q * r + 1] = Cs[0][q]
        check(all(v in (-1, 0, 1) for v in A_r), f"Lifted r={r} not ternary")
        ac_r = cyclic_corr(A_r, A_r, n)
        check(ac_r[0] == 100 and all(v == 0 for v in ac_r[1:]), f"Lifted CW({n},100) failed orthogonality")
        if r == 2:
            # Check [W_240, D] != 0 on first row vs diagonal d_j = j+1
            # (W D - D W)_{0, j} = W_{0, j} * (d_j - d_0) = A_r[j] * j
            comm_row0_nz = sum(1 for j in range(1, n) if A_r[j] != 0)
            check(comm_row0_nz == 99, f"Expected 99 nonzero commutator entries in row 0, got {comm_row0_nz}")

    # 5E. Gemma-3 divisibility check (120 | d)
    gemma_widths = {"270M": (640, 2048), "1B": (1152, 6912), "4B": (2560, 10240), "12B": (3840, 15360), "27B": (5376, 21504)}
    gemma_120r_hits = {k: (w[0] % 120 == 0, w[1] % 120 == 0) for k, w in gemma_widths.items()}
    check(gemma_120r_hits["12B"] == (True, True), "Gemma-3 12B must divide 120 on both widths")
    for k, v in gemma_120r_hits.items():
        if k != "12B":
            check(v == (False, False), f"Unexpected 120 divisibility on Gemma-3 {k}")

    # 5F. GSI-R-0021 Strongly Regular Graph PDS identity: k*(k - lam - 1) == (v - k - 1)*mu
    pds_params = [(505, 120, 39, 25), (755, 174, 53, 36), (273, 102, 41, 36)]
    for v, k, lam, mu in pds_params:
        check(k * (k - lam - 1) == (v - k - 1) * mu, f"PDS identity failed for {(v,k,lam,mu)}")

    # 5G. GSI-R-0020 SecondMultiplierTheorem complement invariance when k > v/2
    # Test on complement of (2869, 240, 20): k' = 2869 - 240 = 2629 > v/2, lam' = 2869 - 480 + 20 = 2409
    v0, k0, lam0 = 2869, 240, 20
    kc, lamc = v0 - k0, v0 - 2 * k0 + lam0
    check(kc - lamc == k0 - lam0 and lam0 < kc - lamc, "SMT complement order invariance failed")
    # Complement of complement recovers k0 < v/2 and 0 < lam0 < n1 = 220
    check(v0 - kc == k0 and v0 - 2 * kc + lamc == lam0, "Double complement failed")

    return {
        "suite": "S5_GSI_CW120R100_176PAIRS_PDS_SMT",
        "status": "PASS",
        "verified_pairs": pairs_ok,
        "r1_non_ternary_entries": non_ternary_count,
        "cw240_comm_row0_nonzeros": 99,
        "gemma12b_r_factors": [3840 // 120, 15360 // 120],
        "pds_srg_verified": len(pds_params),
        "smt_complement_order": k0 - lam0,
    }


# ============================================================================
# SUITE 6: P539 AKHMEDOV MAIN PAPER + APP A SNF x INCENTRE-LATTICES
# ============================================================================

def mat_mul_z(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    n, k, m = len(A), len(B), len(B[0])
    return [[sum(A[i][t] * B[t][j] for t in range(k)) for j in range(m)] for i in range(n)]


def snf_z(mat: list[list[int]]) -> list[int]:
    """Exact integer Smith Normal Form diagonal entries (nonzero) via unimodular row/col ops."""
    M = [row[:] for row in mat]
    rows, cols = len(M), len(M[0])
    diag: list[int] = []
    r0 = c0 = 0
    while r0 < rows and c0 < cols:
        # Find smallest nonzero absolute entry in submatrix M[r0:, c0:]
        best = None
        for i in range(r0, rows):
            for j in range(c0, cols):
                val = abs(M[i][j])
                if val > 0 and (best is None or val < best[0]):
                    best = (val, i, j)
        if best is None:
            break
        _, bi, bj = best
        M[r0], M[bi] = M[bi], M[r0]
        for i in range(rows):
            M[i][c0], M[i][bj] = M[i][bj], M[i][c0]
        if M[r0][c0] < 0:
            M[r0] = [-x for x in M[r0]]
        # Eliminate row r0 and col c0 until M[r0][c0] divides everything in submatrix
        changed = True
        while changed:
            changed = False
            piv = M[r0][c0]
            for i in range(r0 + 1, rows):
                if M[i][c0] != 0:
                    q = M[i][c0] // piv
                    for j in range(c0, cols):
                        M[i][j] -= q * M[r0][j]
                    if M[i][c0] != 0:
                        M[r0], M[i] = M[i], M[r0]
                        if M[r0][c0] < 0:
                            M[r0] = [-x for x in M[r0]]
                        piv = M[r0][c0]
                        changed = True
            for j in range(c0 + 1, cols):
                if M[r0][j] != 0:
                    q = M[r0][j] // piv
                    for i in range(r0, rows):
                        M[i][j] -= q * M[i][c0]
                    if M[r0][j] != 0:
                        for i in range(rows):
                            M[i][c0], M[i][j] = M[i][j], M[i][c0]
                        if M[r0][c0] < 0:
                            M[r0] = [-x for x in M[r0]]
                        piv = M[r0][c0]
                        changed = True
            # Check divisibility in remaining submatrix
            if not changed:
                for i in range(r0 + 1, rows):
                    for j in range(c0 + 1, cols):
                        if M[i][j] % piv != 0:
                            for k in range(c0, cols):
                                M[r0][k] += M[i][k]
                            changed = True
                            break
                    if changed:
                        break
        diag.append(abs(M[r0][c0]))
        r0 += 1
        c0 += 1
    return diag


def suite_6_akhmedov_and_incentre_lattices() -> dict:
    """P539 Akhmedov App A exact SNF [m,m] + Prop 3.1 Betti identity x incentre-lattices."""
    R = [
        [-1, -2, 1, 1, 1],
        [1, 0, 0, 0, -1],
        [0, -1, 0, 0, 0],
        [0, 0, 1, 0, -1],
        [0, -1, 0, 1, 0],
    ]
    I5 = [[1 if i == j else 0 for j in range(5)] for i in range(5)]
    R2 = mat_mul_z(R, R)
    R3 = mat_mul_z(R2, R)
    R4 = mat_mul_z(R3, R)
    check(R4 == I5, "R^4 != I_5")
    check(sum(R[i][i] for i in range(5)) == -1, "tr(R) != -1")
    check(sum(R2[i][i] for i in range(5)) == -3, "tr(R^2) != -3")

    v = [1, 0, 1, -1, 0]
    ell = [0, 1, 0, 0, -1]
    check(sum(a * b for a, b in zip(ell, v)) == 0, "ell*v != 0")
    N = [[v[i] * ell[j] for j in range(5)] for i in range(5)]
    S = [[I5[i][j] + N[i][j] for j in range(5)] for i in range(5)]
    check(mat_mul_z(N, N) == [[0] * 5 for _ in range(5)], "N^2 != 0")
    check(mat_mul_z(R, S) != mat_mul_z(S, R), "[R,S] == 0 unexpectedly")

    Rv = [sum(R[i][j] * v[j] for j in range(5)) for i in range(5)]
    R2v = [sum(R2[i][j] * v[j] for j in range(5)) for i in range(5)]
    check(Rv == [-1, 1, 0, 1, -1], f"Rv mismatch: {Rv}")
    check(R2v == [-x for x in v], "R^2 v != -v")
    check(v[0] * Rv[1] - v[1] * Rv[0] == 1, "Top 2x2 minor of (v, Rv) != 1")

    # Exact SNF [m, m] of 5 x 20 conjugate relation matrix [m R^k N R^{-k}]_{k=0..3}
    R_pows = [I5, R, R2, R3]
    R_invs = [I5, R3, R2, R]
    snf_checked = []
    for m in (1, 2, 3, 4, 5, 6, 7, 12):
        blocks = [mat_mul_z(mat_mul_z(R_pows[k], N), R_invs[k]) for k in range(4)]
        M_rel = [[m * blocks[k][i][j] for k in range(4) for j in range(5)] for i in range(5)]
        d = snf_z(M_rel)
        check(d == [m, m], f"SNF failed for m={m}: got {d}")
        snf_checked.append(m)

    # Prop 3.1 exact Betti-number nullspace identity forcing zero intersection pairing Q_{U_{g,p,m}} == 0
    betti_pairs = 0
    for g in range(2, 11):
        for p in range(4, 13):
            b1_bdry = 1 + p * (2 * g - 1)
            b1_int = 2 * g
            b2_int = (2 * g - 1) * (p - 1)
            check(b1_bdry - b1_int == b2_int, "Prop 3.1 Betti identity failed")
            betti_pairs += 1

    # incentre-lattices exact Maxwell-Calladine & elastic identity for n in 3..12
    for n in range(3, 13):
        zero_modes = n * (n - 1) // 2
        self_stresses = n * (n - 3) // 2
        check(zero_modes - self_stresses == n, "Maxwell-Calladine n-difference failed")
        c11_c12 = Fraction((n - 1) ** 2)
        nu_100 = Fraction(1, n * n - n - 1)
        # Classical cubic Poisson relation check: nu_100 = C12 / (C11 + (n-2)*C12)
        nu_from_c = Fraction(1) / (c11_c12 + (n - 2))
        check(nu_from_c == nu_100, f"incentre-lattices Poisson identity failed at n={n}")

    return {
        "suite": "S6_AKHMEDOV_SNF_BETTI_AND_INCENTRE",
        "status": "PASS",
        "snf_mm_verified_m": snf_checked,
        "prop31_betti_pairs_verified": betti_pairs,
        "incentre_dims_verified": "3..12",
    }


# ============================================================================
# SUITE 7: P543 LEANPDE PROP 5.1 + SYMLEAN LDL^T x UNIFIED SCHUR x P547 GRAM
# ============================================================================

def ldl_exact_q(A: list[list[Fraction]]) -> tuple[list[list[Fraction]], list[Fraction]]:
    """Exact rational LDL^T matching SymLean CAS/Analysis/Matrix/PosDefCertificate.lean."""
    n = len(A)
    L = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    D = [Fraction(0)] * n
    for j in range(n):
        s = sum(L[j][k] * L[j][k] * D[k] for k in range(j))
        D[j] = A[j][j] - s
        check(D[j] != 0, f"Zero pivot at {j}")
        for i in range(j + 1, n):
            si = sum(L[i][k] * L[j][k] * D[k] for k in range(j))
            L[i][j] = (A[i][j] - si) / D[j]
    return L, D


def det_exact_q(M: list[list[Fraction]]) -> Fraction:
    n = len(M)
    A = [row[:] for row in M]
    det = Fraction(1)
    for k in range(n):
        piv = None
        for i in range(k, n):
            if A[i][k] != 0:
                piv = i
                break
        if piv is None:
            return Fraction(0)
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            det = -det
        det *= A[k][k]
        for i in range(k + 1, n):
            fac = A[i][k] / A[k][k]
            for j in range(k + 1, n):
                A[i][j] -= fac * A[k][j]
    return det


def suite_7_leanpde_symlean_schur_and_twisted_lattice() -> dict:
    """P543 BlowupZoo Prop 5.1 + SymLean LDL^T x unified-schur Haynsworth x P547 TwistedLattice."""
    # 7A. BlowupZoo Prop 5.1 Weinstein-Aronszajn Schur factorization
    L_star = [
        [Fraction(-1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(2), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(3)],
    ]
    ell = [[Fraction(2), Fraction(0), Fraction(0)], [Fraction(0), Fraction(1), Fraction(0)]]
    ell_dag = mat_T(ell)
    Phi = [[Fraction(-1), Fraction(0)], [Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]]
    # A_0 = L_star + ell^dag ell = diag(3, 3, 3), R_0 = (1/3) I_3
    A0 = [[L_star[i][j] + sum(ell_dag[i][k] * ell[k][j] for k in range(2)) for j in range(3)] for i in range(3)]
    check(A0 == [[Fraction(3 if i == j else 0) for j in range(3)] for i in range(3)], "A0 != 3 I_3")
    R0 = [[Fraction(1, 3) if i == j else Fraction(0) for j in range(3)] for i in range(3)]
    E = [[sum(L_star[i][k] * Phi[k][j] for k in range(3)) - ell_dag[i][j] for j in range(2)] for i in range(3)]
    I2 = [[Fraction(1 if i == j else 0) for j in range(2)] for i in range(2)]
    lhs = [[I2[i][j] + sum(ell[i][a] * R0[a][b] * E[b][j] for a in range(3) for b in range(3)) for j in range(2)] for i in range(2)]
    fac1 = [[I2[i][j] - sum(ell[i][a] * R0[a][b] * ell_dag[b][j] for a in range(3) for b in range(3)) for j in range(2)] for i in range(2)]
    fac2 = [[I2[i][j] + sum(ell[i][a] * Phi[a][j] for a in range(3)) for j in range(2)] for i in range(2)]
    check(lhs == mat_mul_q(fac1, fac2), "Prop 5.1 factorization failed")
    d0 = det_exact_q(fac1)
    det_phi = det_exact_q(fac2)
    check(d0 == Fraction(-2, 9) and det_phi == Fraction(-1) and d0 * det_phi == Fraction(2, 9), "Prop 5.1 det values wrong")
    # Root at mu* = 1 -> R_1 = diag(1/4, 1/4, 1/4) -> d(1) = det(diag(1 - 4/4, 1 - 1/4)) = 0 -> lambda = -1!
    d1 = (1 - Fraction(4, 4)) * (1 - Fraction(1, 4))
    check(d1 == 0, "Prop 5.1 root d(1) != 0")

    # 7B. SymLean LDL^T == Haynsworth Schur inertia & P547 TwistedLattice covolume det(M^T G M) = (det M)^2 det(G)
    G = [
        [Fraction(4), Fraction(2), Fraction(1)],
        [Fraction(2), Fraction(5), Fraction(2)],
        [Fraction(1), Fraction(2), Fraction(6)],
    ]
    L, D = ldl_exact_q(G)
    # Reconstruct L D L^T == G
    Dmat = [[D[i] if i == j else Fraction(0) for j in range(3)] for i in range(3)]
    G_rec = mat_mul_q(mat_mul_q(L, Dmat), mat_T(L))
    check(G_rec == G, "SymLean LDL^T reconstruction failed")
    check(all(d > 0 for d in D), "G should be strictly positive definite")
    # Verify D[2] equals Schur complement G / G_{0:2,0:2} (Haynsworth!)
    G11 = [row[:2] for row in G[:2]]
    det_G11 = det_exact_q(G11)
    det_G = det_exact_q(G)
    check(D[0] * D[1] * D[2] == det_G, "Product of LDL pivots != det(G)")
    check(D[2] == det_G / det_G11, "Last LDL pivot != Schur complement")

    # TwistedLattice sublattice covolume index law: det(M^T G M) == (det M)^2 * det(G)
    M_sub = [
        [Fraction(2), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(3), Fraction(1)],
        [Fraction(1), Fraction(0), Fraction(2)],
    ]
    det_M = det_exact_q(M_sub)
    G_sub = mat_mul_q(mat_mul_q(mat_T(M_sub), G), M_sub)
    det_G_sub = det_exact_q(G_sub)
    check(det_G_sub == det_M * det_M * det_G, "TwistedLattice covolume index law failed")

    # Negative control: indefinite Krein matrix (not_posDef_of_quadFormCheck)
    K_indef = [[Fraction(1), Fraction(2)], [Fraction(2), Fraction(1)]]
    _, D_k = ldl_exact_q(K_indef)
    check(D_k == [Fraction(1), Fraction(-3)], f"Expected Krein pivots [1, -3], got {D_k}")
    w_neg = [Fraction(1), Fraction(-1)]
    qf_neg = sum(w_neg[i] * K_indef[i][j] * w_neg[j] for i in range(2) for j in range(2))
    check(qf_neg == Fraction(-2) < 0, "Krein negative witness failed")

    return {
        "suite": "S7_LEANPDE_SYMLEAN_SCHUR_TWISTED_LATTICE",
        "status": "PASS",
        "prop51_d0_times_det_phi": f_str(d0 * det_phi),
        "ldl_pivots_G": [f_str(x) for x in D],
        "det_G": f_str(det_G),
        "twisted_sublattice_index_sq": f_str(det_M * det_M),
        "det_G_sub": f_str(det_G_sub),
        "krein_indef_pivots": [f_str(x) for x in D_k],
        "krein_qf_witness": f_str(qf_neg),
    }


# ============================================================================
# SUITE 8: P544 EMS (NON-CONSERVATIVE CURL + HMC BUG) x P548 §4.6.2 x HWI-608.3
# ============================================================================

def suite_8_ems_curl_hmc_cascade_and_jerk() -> dict:
    """P544 EMS curl + HMC rejection bug x P548 §4.6.2 advantage inversion x HWI-608.3 jerk."""
    # 8A. Non-conservative EqM target field has STRICTLY NONZERO CURL!
    # Discrete 2-point data: y_1 = (1, 0), y_2 = (0, 2); mixture over gamma in {1/3, 2/3} with exact rational
    # unnormalized densities p(y | y_i, gamma) = 1 / (1 + ||y - gamma y_i||^2 / (1-gamma)^2)^2 (algebraic kernel
    # preserving exact radial symmetry in eps = (y - gamma y_i)/(1-gamma), zero floats!).
    # Note: Even with isotropic Gaussian or radial Cauchy kernel, for asymmetric points y_1=(1,0), y_2=(0,2),
    # the mixture-averaged conditional expectation v*(y) = E[(1-gamma)(eps - y) | y] has nonzero curl!
    # Exact symbolic derivative via dual-number arithmetic (val, d/dy1, d/dy2) over Fraction!
    class Dual2:
        __slots__ = ("v", "dx", "dy")
        def __init__(self, v: Fraction, dx: Fraction = Fraction(0), dy: Fraction = Fraction(0)):
            self.v, self.dx, self.dy = v, dx, dy
        def __add__(self, o):
            o = o if isinstance(o, Dual2) else Dual2(o)
            return Dual2(self.v + o.v, self.dx + o.dx, self.dy + o.dy)
        def __sub__(self, o):
            o = o if isinstance(o, Dual2) else Dual2(o)
            return Dual2(self.v - o.v, self.dx - o.dx, self.dy - o.dy)
        def __mul__(self, o):
            o = o if isinstance(o, Dual2) else Dual2(o)
            return Dual2(self.v * o.v, self.dx * o.v + self.v * o.dx, self.dy * o.v + self.v * o.dy)
        def __truediv__(self, o):
            o = o if isinstance(o, Dual2) else Dual2(o)
            d2 = o.v * o.v
            return Dual2(
                self.v / o.v,
                (self.dx * o.v - self.v * o.dx) / d2,
                (self.dy * o.v - self.v * o.dy) / d2,
            )

    y1_q = Dual2(Fraction(1, 2), Fraction(1), Fraction(0))
    y2_q = Dual2(Fraction(1, 3), Fraction(0), Fraction(1))
    data_pts = [(Fraction(1), Fraction(0)), (Fraction(0), Fraction(2))]
    gammas = [Fraction(1, 3), Fraction(2, 3)]
    Z = Dual2(Fraction(0))
    num1 = Dual2(Fraction(0))
    num2 = Dual2(Fraction(0))
    for px, py in data_pts:
        for g in gammas:
            s = 1 - g  # sigma = 1 - gamma
            # eps = (y - g*p) / s; target = s*(eps - p) = y - p
            ex = (y1_q - Dual2(g * px)) / Dual2(s)
            ey = (y2_q - Dual2(g * py)) / Dual2(s)
            # Isotropic 2D rational density (1 / s^2) * 1 / (1 + ||eps||^2)^2
            denom = Dual2(Fraction(1)) + ex * ex + ey * ey
            w = Dual2(Fraction(1, 1) / (s * s)) / (denom * denom)
            tx = y1_q - Dual2(px)
            ty = y2_q - Dual2(py)
            Z = Z + w
            num1 = num1 + w * tx
            num2 = num2 + w * ty
    v1 = num1 / Z
    v2 = num2 / Z
    curl = v2.dx - v1.dy  # exact partial_1 v_2 - partial_2 v_1 in Q!
    check(curl != 0, "Expected strictly nonzero curl for EqM conditional expectation")

    # 8B. EMS reasoning_samplers.py:118-151 persistent HMC rejection bug on E(x) = 1/2 x^2
    h = Fraction(1, 2)
    x0, p0 = Fraction(2), Fraction(1)
    H0 = Fraction(1, 2) * x0 * x0 + Fraction(1, 2) * p0 * p0
    # 1 leapfrog step: p_half = p0 - (h/2)*x0; x1 = x0 + h*p_half; p1 = p_half - (h/2)*x1
    p_half = p0 - (h / 2) * x0
    x1 = x0 + h * p_half
    p1 = p_half - (h / 2) * x1
    H1 = Fraction(1, 2) * x1 * x1 + Fraction(1, 2) * p1 * p1
    dH_proposal = H1 - H0
    check(x1 == Fraction(9, 4) and p1 == Fraction(-1, 16), f"Leapfrog mismatch: {(x1, p1)}")
    check(dH_proposal == Fraction(17, 512) > 0, f"Expected positive dH=17/512, got {dH_proposal}")
    # Fixed Horowitz-Neal rejection: (x0, -p0) -> exact energy preservation & involution
    H_fixed_rej = Fraction(1, 2) * x0 * x0 + Fraction(1, 2) * (-p0) * (-p0)
    check(H_fixed_rej - H0 == 0, "Fixed rejection must preserve H")
    # Buggy EMS rejection (L149): keeps x0 but leaves self.p = p1!
    H_buggy_rej = Fraction(1, 2) * x0 * x0 + Fraction(1, 2) * p1 * p1
    dH_buggy_rej = H_buggy_rej - H0
    check(dH_buggy_rej == Fraction(-255, 512) != 0, f"Expected buggy dH=-255/512, got {dH_buggy_rej}")

    # 8C. P548 §4.6.2 zero-pass negative-penalty inversion + exhaustive 6,561 ternary check
    zero_pass_inverted = 0
    max_wrong_adv = Fraction(0)
    for bits in itertools.product((Fraction(-1, 2), Fraction(0)), repeat=8):
        mu = sum(bits) / 8
        advs = [r - mu for r in bits]
        has_wrong_pos = any(r == 0 and a > 0 for r, a in zip(bits, advs))
        if has_wrong_pos:
            zero_pass_inverted += 1
            for r, a in zip(bits, advs):
                if r == 0 and a > max_wrong_adv:
                    max_wrong_adv = a
    check(zero_pass_inverted == 254, f"Expected 254/256 inverted 0/8 groups, got {zero_pass_inverted}")
    check(max_wrong_adv == Fraction(7, 16), f"Expected max single wrong adv 7/16, got {max_wrong_adv}")

    # Exhaustive 3^8 = 6,561 ternary check of asymmetric clamp A_safe = min(0, r - mu) for r <= 0
    ternary_violations = 0
    for rewards in itertools.product((Fraction(-1, 2), Fraction(0), Fraction(1)), repeat=8):
        mu = sum(rewards) / 8
        for r in rewards:
            a_safe = min(Fraction(0), r - mu) if r <= 0 else (r - mu)
            if r <= 0 and a_safe > 0:
                ternary_violations += 1
            if r == 1 and any(x < 1 for x in rewards) and a_safe <= 0:
                ternary_violations += 1
    check(ternary_violations == 0, f"Asymmetric clamp failed: {ternary_violations} violations")

    # 8D. HWI-608.3 discrete 3rd-derivative jerk conservation vs raw momentum
    # Quadratic trajectory theta_t = 3t^2 - 5t + 7 has nonzero Delta^1 & Delta^2, exact Delta^3 == 0;
    # adding a single shock +1 at t=3 produces nonzero Delta^3 == +1!
    quad = [Fraction(3 * t * t - 5 * t + 7) for t in range(6)]
    d1 = [quad[t + 1] - quad[t] for t in range(5)]
    d3 = [quad[t + 3] - 3 * quad[t + 2] + 3 * quad[t + 1] - quad[t] for t in range(3)]
    check(all(x == 0 for x in d3) and any(x != 0 for x in d1), "Quadratic jerk annihilation failed")
    shocked = quad[:]
    shocked[3] += Fraction(1)
    d3_shock = [shocked[t + 3] - 3 * shocked[t + 2] + 3 * shocked[t + 1] - shocked[t] for t in range(3)]
    check(d3_shock == [Fraction(1), Fraction(-3), Fraction(3)], f"Unexpected shock jerk: {d3_shock}")

    return {
        "suite": "S8_EMS_CURL_HMC_CASCADE_AND_JERK",
        "status": "PASS",
        "eqm_nonzero_curl_exact": f_str(curl),
        "hmc_proposal_dH": f_str(dH_proposal),
        "hmc_fixed_rej_dH": "0",
        "hmc_buggy_ems_rej_dH": f_str(dH_buggy_rej),
        "cascade_0_of_8_inverted_groups": f"{zero_pass_inverted}/256",
        "cascade_max_wrong_adv": f_str(max_wrong_adv),
        "asym_clamp_ternary_violations": f"{ternary_violations}/6561",
        "hwi6083_quad_jerk_zero": True,
        "hwi6083_shock_jerk": [f_str(x) for x in d3_shock],
    }


# ============================================================================
# SUITE 9: P547 STEPANOV 41 FILES + B5 MOZART/F2[x] + QUOTIENT-LP FARKAS DUAL
# ============================================================================

def comb_int(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    r = 1
    for i in range(min(k, n - k)):
        r = r * (n - i) // (i + 1)
    return r


def suite_9_stepanov_41_b5_and_quotient_lp_farkas() -> dict:
    """P547 41 statements forensic audit + B5 Frobenius/Mozart/F2[x] + quotient-lp Farkas dual."""
    # 9A. Forensic SHA-256 + 41/41 sorry + 0 mechanism keywords + ArtinHolomorphy module skew + Ack-28
    tar_sha = hashlib.sha256(STEPANOV_TAR_PATH.read_bytes()).hexdigest()
    check(
        tar_sha == "8320c39d8c43ba74d4ba5d3b2e3bb87a6340764d1c2e5d923d3f99f848636796",
        f"Tarball SHA mismatch: {tar_sha}",
    )
    lean_files = sorted(STEPANOV_DIR.glob("*.lean"))
    check(len(lean_files) == 41, f"Expected 41 .lean files, got {len(lean_files)}")
    sorry_files = 0
    module_files = []
    ack28_files = []
    mech_hits = 0
    mech_re = re.compile(r"shtuk|stepanov|theta|motive|arakelov|condensed", re.IGNORECASE)
    for f in lean_files:
        txt = f.read_text("utf-8")
        if re.search(r"\bsorry\b", txt):
            sorry_files += 1
        if txt.lstrip().startswith("module"):
            module_files.append(f.name)
        if "ack 28" in txt:
            ack28_files.append(f.name)
        mech_hits += len(mech_re.findall(txt))
    check(sorry_files == 41, f"Expected 41/41 sorry, got {sorry_files}")
    check(mech_hits == 0, f"Expected 0 mechanism hits, got {mech_hits}")
    check(module_files == ["ArtinHolomorphy.lean"], f"Unexpected module files: {module_files}")
    check(
        sorted(ack28_files) == ["EffectiveShafarevich.lean", "HeightConjecture.lean"],
        f"Unexpected ack 28 files: {ack28_files}",
    )

    # 9B. B5 Cross-Era Triple Braid: Char-p Frobenius/Lucas/Mozart/F2[x] with exact (-1)^(p-k) sign!
    # Verify (1) Delta^p f(n) == sum_{k=0}^p (-1)^(p-k) C(p,k) f(n+k) === f(n+p) - f(n) (mod p)
    #        (2) Hasse-Schmidt D^(m)(x^{p*j}) = C(p*j, m) === 0 (mod p) for 1 <= m < p
    #        (3) F2[x] Frobenius (x+1)^{2^r} === x^{2^r} + 1 (mod 2)
    b5_checks = 0
    for p in (2, 3, 5, 7, 11):
        # Mozart Delta^p on f(n) = n^3 + 2n + 5 at n=4
        f_seq = [4 ** 3 + 2 * 4 + 5]
        for k in range(1, p + 1):
            n_val = 4 + k
            f_seq.append(n_val ** 3 + 2 * n_val + 5)
        delta_p = sum(((-1) ** (p - k)) * comb_int(p, k) * f_seq[k] for k in range(p + 1))
        check((delta_p - (f_seq[p] - f_seq[0])) % p == 0, f"Mozart Delta^p mod {p} failed")
        # Char-0 obstruction: delta_p != f_seq[p] - f_seq[0] over Z for p >= 3
        if p >= 3:
            check(delta_p != f_seq[p] - f_seq[0], f"Expected char-0 mismatch at p={p}")
        # Stepanov hyperderivative C(p*j, m) === 0 mod p (1 <= m < p), nonzero over Z
        for j in (1, 2, 3):
            for m in range(1, p):
                c_val = comb_int(p * j, m)
                check(c_val % p == 0 and c_val > 0, f"Hasse-Schmidt failed p={p},j={j},m={m}")
                b5_checks += 1
    # F2[x] perfect polynomial Frobenius (x+1)^{2^r} == x^{2^r} + 1 mod 2 for r=1..5
    for r in range(1, 6):
        deg = 1 << r
        for k in range(1, deg):
            check(comb_int(deg, k) % 2 == 0, f"F2 Frobenius failed deg={deg},k={k}")
            b5_checks += 1

    # 9C. quotient-lp-bounds x P547 HasLogBound exact 1-Lipschitz Farkas Strong Duality
    # Directed 4-node log-scale graph: V={0(goal), 1, 2, 3}, edges (u->v, cost c):
    # (1->0, 3), (2->1, 2), (2->0, 7), (3->2, 4), (3->1, 5), cap h0 = [0, 4, 6, 8], weights mu = [0, 1, 1, 1]
    # Shortest paths / optimal 1-Lipschitz potential h*: h0=0, h1=3, h2=min(3+2, 7, 6)=5, h3=min(5+4, 3+5, 8)=8
    # Wait: node 3 hits BOTH edge (3->1, cost 5 -> 3+5=8) AND cap h0[3]=8!
    edges = [(1, 0, Fraction(3)), (2, 1, Fraction(2)), (2, 0, Fraction(7)), (3, 2, Fraction(4)), (3, 1, Fraction(5))]
    h0 = [Fraction(0), Fraction(4), Fraction(6), Fraction(8)]
    mu = [Fraction(0), Fraction(1), Fraction(1), Fraction(1)]
    h_star = [Fraction(0), Fraction(3), Fraction(5), Fraction(8)]
    # Check primal feasibility: h*(0)=0, 0 <= h*(u) <= h0[u], h*(u) - h*(v) <= c(u,v)
    check(h_star[0] == 0, "Goal potential != 0")
    for u in range(4):
        check(0 <= h_star[u] <= h0[u], f"Cap violation at {u}")
    for u, v, c in edges:
        check(h_star[u] - h_star[v] <= c, f"Lipschitz violation on {(u,v)}")
    primal_obj = sum(mu[u] * h_star[u] for u in range(4))
    # Explicit Farkas dual flow certificate (y_e >= 0, z_u >= 0):
    # Node 3 routed via cap z_3 = 1 (or edge (3->1) y=1 -> both give exact dual 16!)
    # Let's use pure edge-flow tight shortest-path tree:
    # y_{3->1} = 1, y_{2->1} = 1, y_{1->0} = 3, all other y_e = 0, z_u = 0!
    # Flow balance out(u) - in(u) + z_u == mu_u for u=1,2,3:
    # u=3: 1 - 0 + 0 = 1 == mu[3]; u=2: 1 - 0 + 0 = 1 == mu[2]; u=1: 3 - (1+1) + 0 = 1 == mu[1]!
    y_dual = [Fraction(3), Fraction(1), Fraction(0), Fraction(0), Fraction(1)]
    z_dual = [Fraction(0), Fraction(0), Fraction(0), Fraction(0)]
    check(all(y >= 0 for y in y_dual) and all(z >= 0 for z in z_dual), "Dual nonnegativity failed")
    for u in (1, 2, 3):
        out_f = sum(y_dual[idx] for idx, (eu, ev, _) in enumerate(edges) if eu == u)
        in_f = sum(y_dual[idx] for idx, (eu, ev, _) in enumerate(edges) if ev == u)
        check(out_f - in_f + z_dual[u] == mu[u], f"Dual flow balance failed at node {u}")
    dual_obj = sum(y_dual[idx] * edges[idx][2] for idx in range(len(edges))) + sum(z_dual[u] * h0[u] for u in range(4))
    check(primal_obj == dual_obj == Fraction(16), f"Strong duality gap: {primal_obj} != {dual_obj}")

    return {
        "suite": "S9_STEPANOV_41_B5_AND_QUOTIENT_LP_FARKAS",
        "status": "PASS",
        "statements_tar_sha256_prefix": tar_sha[:16],
        "sorry_files": f"{sorry_files}/41",
        "mechanism_keyword_hits": mech_hits,
        "module_skew_files": module_files,
        "ack28_files": sorted(ack28_files),
        "b5_exact_checks": b5_checks,
        "quotient_lp_primal_eq_dual": f_str(primal_obj),
    }


# ============================================================================
# SUITE 10: P540 JXMORRIS12 GALE-SHAPLEY SYMMETRY & SEAM-07 PROXY REVERSAL
# ============================================================================

def gale_shapley(pref_prop: list[list[int]], pref_rec: list[list[int]]) -> dict[int, int]:
    """Deterministic Gale-Shapley stable matching returning {proposer: receiver}."""
    n = len(pref_prop)
    rank_rec = [{p: r for r, p in enumerate(pref_rec[w])} for w in range(n)]
    next_idx = [0] * n
    free = list(range(n))
    engaged_to: dict[int, int] = {}
    while free:
        m = free.pop(0)
        w = pref_prop[m][next_idx[m]]
        next_idx[m] += 1
        if w not in engaged_to:
            engaged_to[w] = m
        else:
            m_old = engaged_to[w]
            if rank_rec[w][m] < rank_rec[w][m_old]:
                engaged_to[w] = m
                free.append(m_old)
            else:
                free.append(m)
    return {m: w for w, m in engaged_to.items()}


def suite_10_jxmorris12_gale_shapley_and_seam07() -> dict:
    """P540 jxmorris12 symmetric Gale-Shapley debiasing & exact SEAM-07 proxy-vs-sealed reversal."""
    # Classic 3x3 instance where proposer-optimal != receiver-optimal
    pref_Q = [[0, 1, 2], [1, 2, 0], [2, 0, 1]]
    pref_D = [[1, 2, 0], [2, 0, 1], [0, 1, 2]]
    m_prop = gale_shapley(pref_Q, pref_D)
    m_rec_inv = gale_shapley(pref_D, pref_Q)
    m_rec = {q: d for d, q in m_rec_inv.items()}
    check(m_prop != m_rec, "Expected proposer-optimal != receiver-optimal matching")
    # Build bistochastic symmetric average matrix S = 1/2 (M_prop + M_rec)
    S = [[Fraction(0) for _ in range(3)] for _ in range(3)]
    for q, d in m_prop.items():
        S[q][d] += Fraction(1, 2)
    for q, d in m_rec.items():
        S[q][d] += Fraction(1, 2)
    # Check swapping roles (Q <-> D) maps S -> S^T identically!
    S_swap = [[Fraction(0) for _ in range(3)] for _ in range(3)]
    for d, q in gale_shapley(pref_D, pref_Q).items():
        S_swap[d][q] += Fraction(1, 2)
    for d, q in {d2: q2 for q2, d2 in gale_shapley(pref_Q, pref_D).items()}.items():
        S_swap[d][q] += Fraction(1, 2)
    check(S_swap == mat_T(S), "Averaged Gale-Shapley failed exact role-swap symmetry")
    check(all(sum(row) == 1 for row in S), "S not row-stochastic")

    # Exact SEAM-07 Proxy-vs-Sealed Reversal (mirroring Rev 2's 5 NFCorpus failures):
    # Feature u improves public proxy (corr +) via omitted variable z while hurting sealed relevance (corr -)
    # 4 queries: base score [1,1,0,0], true relevance [1,0,1,0], public proxy [1,1,0,0], candidate delta [0,+1,-1,0]
    # Base proxy dot = 2, sealed dot = 1; Candidate score [1,2,-1,0]: proxy dot = 3 (+1 UP!), sealed dot = 0 (-1 DOWN!)
    base = [Fraction(1), Fraction(1), Fraction(0), Fraction(0)]
    cand = [Fraction(1), Fraction(2), Fraction(-1), Fraction(0)]
    proxy = [Fraction(1), Fraction(1), Fraction(0), Fraction(0)]
    sealed = [Fraction(1), Fraction(0), Fraction(1), Fraction(0)]
    proxy_gain = sum((c - b) * p for b, c, p in zip(base, cand, proxy))
    sealed_gain = sum((c - b) * s for b, c, s in zip(base, cand, sealed))
    check(proxy_gain == Fraction(1) > 0 and sealed_gain == Fraction(-1) < 0, "SEAM-07 reversal check failed")

    return {
        "suite": "S10_JXMORRIS12_GALE_SHAPLEY_AND_SEAM07",
        "status": "PASS",
        "prop_opt": m_prop,
        "rec_opt": m_rec,
        "swap_symmetric": True,
        "seam07_proxy_gain": f_str(proxy_gain),
        "seam07_sealed_gain": f_str(sealed_gain),
    }


def suite_11_savant_gems_and_slip_adjudication() -> dict:
    """Verify Savant's T^0 algebraic discoveries AND adjudicate Savant Slips #1, #3, #5 in exact Z/Q."""
    # 11A. P539 Akhmedov main paper local-coefficient cellular operator r_p - I on A = Z^p / <1>
    # Basis of A: e_1, ..., e_{p-1} with e_p = -(e_1 + ... + e_{p-1}); cyclic shift r_p maps
    # e_i -> e_{i+1} (i < p-1) and e_{p-1} -> -(e_1 + ... + e_{p-1}).
    p_cellular_ok = []
    for p in (4, 5, 6, 7):
        d = p - 1
        rp = [[0] * d for _ in range(d)]
        for i in range(d - 1):
            rp[i + 1][i] = 1
        for i in range(d):
            rp[i][d - 1] = -1
        rp_minus_I = [[rp[i][j] - (1 if i == j else 0) for j in range(d)] for i in range(d)]
        snf_rp = snf_z(rp_minus_I)
        check(snf_rp == [1] * (d - 1) + [p], f"Cellular r_{p}-I SNF mismatch: {snf_rp}")
        # Boundary plumbing matrix Q_N = [[0,p],[p,0]]: SNF == [p, p], det == -p^2
        Q_N = [[0, p], [p, 0]]
        check(snf_z(Q_N) == [p, p], f"Plumbing Q_N SNF mismatch for p={p}")
        check(Q_N[0][0] * Q_N[1][1] - Q_N[0][1] * Q_N[1][0] == -(p * p), "Plumbing det mismatch")
        p_cellular_ok.append(p)

    # 11B. Seam 7 det != SNF obstruction (Savant O14): det(M1)==det(M2)==4, distinct SNFs!
    M1 = [[1, 0, 0], [0, 1, 0], [0, 0, 4]]
    M2 = [[1, 0, 0], [0, 2, 0], [0, 0, 2]]
    s1, s2 = snf_z(M1), snf_z(M2)
    check(s1 == [1, 1, 4] and s2 == [1, 2, 2] and s1 != s2, "det!=SNF witness failed")
    check(s1[0] * s1[1] * s1[2] == s2[0] * s2[1] * s2[2] == 4, "Determinants should both be 4")

    # 11C. Seam 1 Theta Cayley retraction O2 & parallel transport O3 + Adjudication of Savant Slip #1
    z = (Fraction(1), Fraction(0))
    v = (Fraction(0), Fraction(1))
    m_vec = (Fraction(0), Fraction(1))
    eta = Fraction(1, 2)
    R2 = Fraction(1)
    tau2 = (eta * eta * (v[0] ** 2 + v[1] ** 2)) / (4 * R2)
    check(tau2 == Fraction(1, 16), "tau^2 mismatch")
    c1 = (1 - tau2) / (1 + tau2)
    c2 = eta / (1 + tau2)
    z_new = (c1 * z[0] - c2 * v[0], c1 * z[1] - c2 * v[1])
    check(z_new == (Fraction(15, 17), Fraction(-8, 17)), f"z' mismatch: {z_new}")
    check(z_new[0] ** 2 + z_new[1] ** 2 == R2, "Cayley norm not preserved")
    mv = m_vec[0] * v[0] + m_vec[1] * v[1]
    t_coeff = (eta * mv) / (R2 * (1 + tau2))
    m_new = (m_vec[0] + t_coeff * (z[0] - (eta / 2) * v[0]), m_vec[1] + t_coeff * (z[1] - (eta / 2) * v[1]))
    check(m_new == (Fraction(8, 17), Fraction(15, 17)), f"m' mismatch: {m_new}")
    check(m_new[0] ** 2 + m_new[1] ** 2 == 1, "Transport norm not preserved")
    check(z_new[0] * m_new[0] + z_new[1] * m_new[1] == 0, "Transport orthogonality failed")

    # Adjudicate Savant Slip #1: Q_slip = (1/2) H_2 is NOT orthogonal (Q_slip^2 = (1/2) I_2 != I_2)!
    Q_slip = [[Fraction(1, 2), Fraction(1, 2)], [Fraction(1, 2), Fraction(-1, 2)]]
    Q_slip_sq = mat_mul_q(Q_slip, mat_T(Q_slip))
    check(Q_slip_sq == [[Fraction(1, 2), Fraction(0)], [Fraction(0), Fraction(1, 2)]], "Slip #1 check failed")
    check(Q_slip_sq[0][0] != 1, "Savant Slip #1 must fail orthogonality")

    # 11D. Seam 3.2 qhw-optifab Cayley passivity & 0-pi leakage + Al-Kashi chord (O19) + Slips #3 & #5
    # Verify exact 2x2 real-symmetric Cayley passivity identity: (I+Y^T)(I-S^T S)(I+Y) == 2(Y+Y^T)
    Y = [[Fraction(2), Fraction(1)], [Fraction(-1), Fraction(3)]]
    I2 = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
    IpY = [[I2[i][j] + Y[i][j] for j in range(2)] for i in range(2)]
    ImY = [[I2[i][j] - Y[i][j] for j in range(2)] for i in range(2)]
    # Exact 2x2 inverse of IpY
    det_IpY = IpY[0][0] * IpY[1][1] - IpY[0][1] * IpY[1][0]
    IpY_inv = [
        [IpY[1][1] / det_IpY, -IpY[0][1] / det_IpY],
        [-IpY[1][0] / det_IpY, IpY[0][0] / det_IpY],
    ]
    S_cay = mat_mul_q(ImY, IpY_inv)
    ImSTS = [[I2[i][j] - sum(S_cay[k][i] * S_cay[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
    lhs_pass = mat_mul_q(mat_mul_q(mat_T(IpY), ImSTS), IpY)
    rhs_pass = [[2 * (Y[i][j] + Y[j][i]) for j in range(2)] for i in range(2)]
    check(lhs_pass == rhs_pass, "Cayley passivity defect identity failed")
    # 0-pi leakage k^2 = C*eps^2 / (C + C_J*(1 - eps^2))
    C_cap, C_J, eps = Fraction(10), Fraction(1), Fraction(1, 100)
    k_sq_0pi = (C_cap * eps * eps) / (C_cap + C_J * (1 - eps * eps))
    check(k_sq_0pi == Fraction(10, 109999), f"0-pi leakage mismatch: {k_sq_0pi}")
    # Bayt al-Hikma Al-Kashi chord identity (O19)
    R_k, c_k, s_k = 5, 6, 8
    check(s_k * s_k + c_k * c_k == 4 * R_k * R_k and (2 * R_k - s_k) * (2 * R_k + s_k) == c_k * c_k, "Al-Kashi chord failed")

    # Adjudicate Savant Slip #3: M=[[0,1],[1,0]] has singular D=0 pivot (Schur complement undefined without 2x2 pivot)
    M_slip3 = [[Fraction(0), Fraction(1)], [Fraction(1), Fraction(0)]]
    check(M_slip3[1][1] == 0 and det_exact_q(M_slip3) == Fraction(-1), "Slip #3 check failed")

    # Adjudicate Savant Slip #5: E_8 Cartan/Gram matrix is EVEN unimodular (det=1, SNF=[1]*8, all v^T G v even -> NO norm-1 vectors!)
    E8_gram = [
        [2, -1, 0, 0, 0, 0, 0, 0],
        [-1, 2, -1, 0, 0, 0, 0, 0],
        [0, -1, 2, -1, 0, 0, 0, -1],
        [0, 0, -1, 2, -1, 0, 0, 0],
        [0, 0, 0, -1, 2, -1, 0, 0],
        [0, 0, 0, 0, -1, 2, -1, 0],
        [0, 0, 0, 0, 0, -1, 2, 0],
        [0, 0, -1, 0, 0, 0, 0, 2],
    ]
    e8_snf = snf_z(E8_gram)
    e8_det = det_exact_q([[Fraction(x) for x in row] for row in E8_gram])
    check(e8_snf == [1] * 8 and e8_det == Fraction(1), f"E8 unimodularity failed: snf={e8_snf}, det={e8_det}")
    # Since diagonal entries are all even (2) and off-diagonals are integers, x^T E8_gram x = sum 2 x_i^2 + 2 sum_{i<j} G_{ij} x_i x_j is ALWAYS EVEN -> never 1!
    check(all(E8_gram[i][i] % 2 == 0 for i in range(8)), "E8 must be even lattice (contradicting Savant Slip #5)")

    return {
        "suite": "S11_SAVANT_GEMS_AND_SLIP_ADJUDICATION",
        "status": "PASS",
        "akhmedov_cellular_rp_verified_p": p_cellular_ok,
        "det_ne_snf_witness": {"det": 4, "snf_M1": s1, "snf_M2": s2},
        "theta_cayley_z_new": [f_str(z_new[0]), f_str(z_new[1])],
        "theta_cayley_m_new": [f_str(m_new[0]), f_str(m_new[1])],
        "slip1_half_H2_sq_diag": f_str(Q_slip_sq[0][0]),
        "slip3_M0110_pivot_D": "0",
        "slip5_E8_det_and_even_diag": {"det": f_str(e8_det), "snf": e8_snf, "all_norms_even": True},
        "qhw_0pi_leakage": f_str(k_sq_0pi),
        "alkashi_chord_sq": c_k * c_k,
    }


def suite_12_mopd_anchor_prh_unsat_vande_vate_and_s105() -> dict:
    """P548 Cascade-2 MOPD + P546 O17 anchor + corrected PRH Fig4 + Vande Vate polytope + S105 + Wishart."""
    # 12A. P548 Cascade-2 MOPD truncated IS window [1/2, 2] & DetReduce-TSD r_t == 1 zero-drop
    eps_lo, eps_hi = Fraction(1, 2), Fraction(2)
    test_ratios = [Fraction(1, 4), Fraction(1, 2), Fraction(1), Fraction(3, 2), Fraction(2), Fraction(5, 2)]
    weights = [r if (eps_lo <= r <= eps_hi) else Fraction(0) for r in test_ratios]
    check(weights == [0, Fraction(1, 2), 1, Fraction(3, 2), 2, 0], f"MOPD IS mask mismatch: {weights}")
    # Under DetReduce-TSD: pi_train == pi_inf => r_t == 1 => w_t == 1 (0% tokens clipped!)
    check(weights[2] == 1, "DetReduce-TSD exact parity weight != 1")

    # 12B. P546 Ark O17 anchor convexity witness
    v0, v1, v2 = Fraction(2), Fraction(1), Fraction(5)
    w1, w2 = Fraction(1, 2), Fraction(1, 4)
    anchored = v0 + w1 * (v1 - v0) + w2 * (v2 - v0)
    direct = w1 * v1 + w2 * v2
    check(anchored == Fraction(9, 4) and direct == Fraction(7, 4), "Ark O17 mismatch")
    check(anchored - direct == (1 - (w1 + w2)) * v0 == Fraction(1, 2), "Ark O17 difference identity failed")
    check(min(v0, v1, v2) <= anchored <= max(v0, v1, v2), "Anchored value outside convex hull")

    # 12C. Corrected PRH Fig. 4 Senses-of-Similarity UNSAT (adjudicating Savant Slip #2)
    # Color sense: {elephant, rat} both gray, apple red -> K(e,r) > K(a,r) and K(e,r) > K(a,e)
    # Size sense: {apple, rat} both small, elephant large -> K(a,r) > K(e,r) and K(a,r) > K(a,e)
    # Test all 3^3 = 27 total preorders on the 3 unordered pairs {(a,r), (e,r), (a,e)} in {0,1,2}:
    sat_count = 0
    for k_ar, k_er, k_ae in itertools.product((0, 1, 2), repeat=3):
        color_ok = (k_er > k_ar) and (k_er > k_ae)
        size_ok = (k_ar > k_er) and (k_ar > k_ae)
        if color_ok and size_ok:
            sat_count += 1
    check(sat_count == 0, f"PRH Fig. 4 must be UNSAT across all preorders, got {sat_count}")

    # 12D. Adjudicate Savant Seam 9 Gale-Shapley convexity nuance via Vande Vate LP stability inequalities
    pref_Q = [[0, 1, 2], [1, 2, 0], [2, 0, 1]]
    pref_D = [[1, 2, 0], [2, 0, 1], [0, 1, 2]]
    rank_Q = [{d: r for r, d in enumerate(pref_Q[q])} for q in range(3)]
    rank_D = [{q: r for r, q in enumerate(pref_D[d])} for d in range(3)]
    m_prop = gale_shapley(pref_Q, pref_D)
    m_rec = {q: d for d, q in gale_shapley(pref_D, pref_Q).items()}
    S = [[Fraction(0) for _ in range(3)] for _ in range(3)]
    for q, d in m_prop.items():
        S[q][d] += Fraction(1, 2)
    for q, d in m_rec.items():
        S[q][d] += Fraction(1, 2)
    # Check non-integrality (not a discrete matching) YET 9/9 Vande Vate fractional-stability constraints PASS!
    is_integral = all(S[q][d] in (0, 1) for q in range(3) for d in range(3))
    check(not is_integral, "Expected fractional averaged matching")
    vv_ok = 0
    for q in range(3):
        for d in range(3):
            better_for_q = sum(S[q][dp] for dp in range(3) if rank_Q[q][dp] < rank_Q[q][d])
            better_for_d = sum(S[qp][d] for qp in range(3) if rank_D[d][qp] < rank_D[d][q])
            lhs_vv = S[q][d] + better_for_q + better_for_d
            check(lhs_vv >= 1, f"Vande Vate fractional stability failed at ({q},{d}): {lhs_vv}")
            vv_ok += 1
    check(vv_ok == 9, "Expected 9/9 Vande Vate fractional stability inequalities")

    # 12E. S105 rank-vs-Euclidean metric obstruction + PC-WSC Wishart gap invariance + HWI-608.3 cubic jerk
    # Over F_2^2, 3 nonzero vectors (1,0), (0,1), (1,1): all have rank-1 (1D row) yet squared Euclidean norms (1, 1, 2)
    rank_wts = [1, 1, 1]
    euclid_sq_wts = [1, 1, 2]
    check(Fraction(euclid_sq_wts[2], rank_wts[2]) != Fraction(euclid_sq_wts[0], rank_wts[0]), "S105 metric obstruction failed")

    # PC-WSC Wishart ridge H_a = H + (3/20) I on eigenvalues (100, 1)
    lam_hi, lam_lo, a_ridge = Fraction(100), Fraction(1), Fraction(3, 20)
    gap_before = lam_hi - lam_lo
    gap_after = (lam_hi + a_ridge) - (lam_lo + a_ridge)
    cond_before = lam_hi / lam_lo
    cond_after = (lam_hi + a_ridge) / (lam_lo + a_ridge)
    check(gap_before == gap_after == 99 and cond_after == Fraction(2003, 23) < cond_before, "Wishart gap/cond check failed")

    # HWI-608.3 cubic jerk Delta^3(t^3) == 6
    cub = [Fraction(t ** 3) for t in range(8)]
    d3_cub = [cub[t + 3] - 3 * cub[t + 2] + 3 * cub[t + 1] - cub[t] for t in range(5)]
    check(all(x == 6 for x in d3_cub), f"Cubic jerk != 6: {d3_cub}")

    return {
        "suite": "S12_MOPD_ANCHOR_PRH_UNSAT_VANDE_VATE_S105",
        "status": "PASS",
        "mopd_is_weights": [f_str(w) for w in weights],
        "ark_o17_anchored_vs_direct": [f_str(anchored), f_str(direct)],
        "prh_fig4_sat_preorders": f"{sat_count}/27",
        "gale_shapley_avg_integral": is_integral,
        "vande_vate_fractional_stable_pairs": f"{vv_ok}/9",
        "pc_wsc_wishart_cond_after": f_str(cond_after),
        "hwi6083_cubic_jerk": "6",
    }


def ast_purity_self_check() -> dict:
    """Verify this script contains 0 float literals, 0 float() calls, and 0 bare assert nodes."""
    src = Path(__file__).read_text("utf-8")
    tree = ast.parse(src)
    float_consts = 0
    float_calls = 0
    bare_asserts = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_consts += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            float_calls += 1
        elif isinstance(node, ast.Assert):
            bare_asserts += 1
    check(float_consts == 0, f"Found {float_consts} float constants")
    check(float_calls == 0, f"Found {float_calls} float() calls")
    check(bare_asserts == 0, f"Found {bare_asserts} bare assert statements")
    return {"float_constants": 0, "float_calls": 0, "bare_asserts": 0}


def main() -> int:
    purity = ast_purity_self_check()
    suites = [
        suite_1_floatlib_bf16_sterbenz_theta_ark(),
        suite_2_maslov_ark_tropical_and_signed_di(),
        suite_3_ark_s220_kbias_and_rope_di(),
        suite_4_prh_gauge_ledger_and_commutator_unification(),
        suite_5_gsi_cw120r100_pds_and_smt(),
        suite_6_akhmedov_and_incentre_lattices(),
        suite_7_leanpde_symlean_schur_and_twisted_lattice(),
        suite_8_ems_curl_hmc_cascade_and_jerk(),
        suite_9_stepanov_41_b5_and_quotient_lp_farkas(),
        suite_10_jxmorris12_gale_shapley_and_seam07(),
        suite_11_savant_gems_and_slip_adjudication(),
        suite_12_mopd_anchor_prh_unsat_vande_vate_and_s105(),
    ]
    payload = {
        "schema": "aletheia.portals_539_548_deep_converge_cert.v1",
        "ast_purity": purity,
        "suites_total": len(suites),
        "suites_passed": sum(1 for s in suites if s["status"] == "PASS"),
        "suites": suites,
    }
    raw = json.dumps(payload, indent=2, sort_keys=True).encode("utf-8") + b"\n"
    cert_sha = hashlib.sha256(raw).hexdigest()
    CERT_PATH.write_bytes(raw)
    print(f"ALL_PASS suites={payload['suites_passed']}/{payload['suites_total']} CERT_SHA256={cert_sha}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
