#!/usr/bin/env python3
"""Clean-room zero-float exact-Z/Q oracle for SubQ Savant 4M Retroactive Weave (2026-12-08).

Independently verifies the top 5 surviving algebraic/combinatorial/spectral
transfers from Pass 1 + Pass 2 AND formally witnesses every algebraic slip
caught during clean-room audit (Law 3 & Law 4).

Invariants:
- Pure int / fractions.Fraction / math.comb (ZERO float literals or float calls).
- ZERO bare `assert` statements (all checks emit structured pass/fail gates and
  fail closed with non-zero exit code on any mismatch).
- Deterministic JSON receipt (`SUBQ_4M_WEAVE_CERT.json`) for 3x -I -B bit-exact parity.
"""
from __future__ import annotations

import ast
import hashlib
import itertools
import json
import math
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

CERT_PATH = Path(__file__).resolve().parent / "SUBQ_4M_WEAVE_CERT.json"


def check(gates: dict[str, bool], name: str, cond: bool) -> None:
    gates[name] = bool(cond)


def frac_str(x: Fraction) -> str:
    return f"{x.numerator}/{x.denominator}" if x.denominator != 1 else str(x.numerator)


def mat_mul(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    m, k, n = len(A), len(B), len(B[0])
    return [
        [sum((A[i][t] * B[t][j] for t in range(k)), Fraction(0)) for j in range(n)]
        for i in range(m)
    ]


def mat_T(A: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def mat_sub(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def det2(M: list[list[Fraction]]) -> Fraction:
    return M[0][0] * M[1][1] - M[0][1] * M[1][0]


def dot(u: list[Fraction], v: list[Fraction]) -> Fraction:
    return sum((a * b for a, b in zip(u, v)), Fraction(0))


def norm_sq(u: list[Fraction]) -> Fraction:
    return dot(u, u)


def solve_linear_exact(A: list[list[Fraction]], b: list[Fraction]) -> list[Fraction] | None:
    """Exact Gaussian elimination over Q; returns None if singular."""
    n = len(b)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        M[col] = [x / pv for x in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                M[r] = [M[r][c] - f * M[col][c] for c in range(n + 1)]
    return [M[i][n] for i in range(n)]


def cone_proj_exact(rays: list[list[Fraction]], x: list[Fraction]) -> dict[str, Any]:
    """Exact KKT active-set projection onto cone(rays) over Q."""
    d = len(x)
    k = len(rays)
    best_dist: Fraction | None = None
    best_y: list[Fraction] = [Fraction(0)] * d
    best_active: list[int] = []
    best_mults: list[Fraction] = []

    for r in range(k + 1):
        for idxs in itertools.combinations(range(k), r):
            if r == 0:
                y = [Fraction(0)] * d
                mults: list[Fraction] = []
            else:
                R = [rays[i] for i in idxs]
                G = [[dot(R[a], R[b]) for b in range(r)] for a in range(r)]
                rhs = [dot(R[a], x) for a in range(r)]
                sol = solve_linear_exact(G, rhs)
                if sol is None or any(c < 0 for c in sol):
                    continue
                y = [sum((sol[a] * R[a][j] for a in range(r)), Fraction(0)) for j in range(d)]
                mults = sol
            resid = [x[j] - y[j] for j in range(d)]
            # KKT polar condition: <ray_i, x - y> <= 0 for all rays, and <y, x - y> == 0
            if all(dot(rays[i], resid) <= 0 for i in range(k)) and dot(y, resid) == 0:
                dist = norm_sq(resid)
                if best_dist is None or dist < best_dist:
                    best_dist = dist
                    best_y = y
                    best_active = list(idxs)
                    best_mults = mults

    # Span projection (unconstrained linear combination of rays)
    G_all = [[dot(rays[a], rays[b]) for b in range(k)] for a in range(k)]
    rhs_all = [dot(rays[a], x) for a in range(k)]
    sol_span = solve_linear_exact(G_all, rhs_all)
    if sol_span is not None:
        y_span = [sum((sol_span[a] * rays[a][j] for a in range(k)), Fraction(0)) for j in range(d)]
        d_span_sq = norm_sq([x[j] - y_span[j] for j in range(d)])
    else:
        d_span_sq = Fraction(-1)

    return {
        "d_span_sq": frac_str(d_span_sq),
        "d_cone_sq": frac_str(best_dist) if best_dist is not None else "NONE",
        "active_indices": best_active,
        "multipliers": [frac_str(m) for m in best_mults],
        "y_star": [frac_str(c) for c in best_y],
    }


def sylvester_hadamard(order: int) -> list[list[Fraction]]:
    H: list[list[Fraction]] = [[Fraction(1)]]
    while len(H) < order:
        n = len(H)
        top = [H[i] + H[i] for i in range(n)]
        bot = [H[i] + [-x for x in H[i]] for i in range(n)]
        H = top + bot
    return H


def suite1_b2_cone_vs_span(gates: dict[str, bool]) -> dict[str, Any]:
    r0 = [Fraction(1), Fraction(0)]
    r1 = [Fraction(3, 5), Fraction(4, 5)]
    x = [Fraction(0), Fraction(1)]
    res = cone_proj_exact([r0, r1], x)
    check(gates, "s1_d_span_zero", res["d_span_sq"] == "0")
    check(gates, "s1_d_cone_9_25", res["d_cone_sq"] == "9/25")
    check(gates, "s1_active_ray1", res["active_indices"] == [1])
    check(gates, "s1_kkt_mult_4_5", res["multipliers"] == ["4/5"])
    check(gates, "s1_ystar_exact", res["y_star"] == ["12/25", "16/25"])

    # Controls + Refutation of Pass 2 L316 hallucinated "44/25"
    ctrl_inside = cone_proj_exact([r0, r1], [Fraction(1), Fraction(1)])
    ctrl_drop_r1 = cone_proj_exact([r0], x)
    ctrl_flip_r0 = cone_proj_exact([[-Fraction(1), Fraction(0)], r1], x)
    ctrl_flip_r1 = cone_proj_exact([r0, [Fraction(-3, 5), Fraction(-4, 5)]], x)
    ctrl_flip_r1x = cone_proj_exact([r0, [Fraction(-3, 5), Fraction(4, 5)]], x)

    check(gates, "s1_ctrl_inside_zero", ctrl_inside["d_cone_sq"] == "0")
    check(gates, "s1_ctrl_drop_r1_one", ctrl_drop_r1["d_cone_sq"] == "1")
    check(gates, "s1_refute_pass2_44_25", all(
        c["d_cone_sq"] != "44/25" for c in (ctrl_flip_r0, ctrl_flip_r1, ctrl_flip_r1x)
    ))
    check(gates, "s1_flip_values_0_1_0", (
        ctrl_flip_r0["d_cone_sq"] == "0"
        and ctrl_flip_r1["d_cone_sq"] == "1"
        and ctrl_flip_r1x["d_cone_sq"] == "0"
    ))
    return {
        "main": res,
        "ctrl_inside": ctrl_inside["d_cone_sq"],
        "ctrl_drop_r1": ctrl_drop_r1["d_cone_sq"],
        "pass2_44_25_refutation": {
            "flip_ray0_neg": ctrl_flip_r0["d_cone_sq"],
            "flip_ray1_neg": ctrl_flip_r1["d_cone_sq"],
            "flip_ray1_x_neg": ctrl_flip_r1x["d_cone_sq"],
        },
    }


def suite2_d7_h8_d_commutator(gates: dict[str, bool]) -> dict[str, Any]:
    H = sylvester_hadamard(8)  # H^T H = 8 I_8; normalized H_norm = (1/sqrt(8)) H
    D = [[Fraction(8 if i == 0 and j == 0 else (1 if i == j else 0)) for j in range(8)] for i in range(8)]

    # Exact rational conjugate A = H_norm D H_norm = (1/8) H D H
    HDH_raw = mat_mul(mat_mul(H, D), H)
    A = [[HDH_raw[i][j] / 8 for j in range(8)] for i in range(8)]
    expected_A = [[Fraction(15, 8) if i == j else Fraction(7, 8) for j in range(8)] for i in range(8)]
    check(gates, "s2_A_eq_I_plus_7_8_J", A == expected_A)

    # Squared norms of col 0 for exact operator orderings:
    # A e_0 = (H_norm D H_norm) e_0 -> norm^2 = 71/8
    col0_A_sq = norm_sq([A[i][0] for i in range(8)])
    # (D H_norm) e_0 has norm^2 = (1/8) ||D H e_0||^2 = 71/8 (Pass 2 L137/L318 wrongly claimed 64!)
    DH = mat_mul(D, H)
    col0_DH_sq = norm_sq([DH[i][0] for i in range(8)]) / 8
    # (H_norm D) e_0 has norm^2 = (1/8) ||H D e_0||^2 = ||D e_0||^2 = 64
    HD = mat_mul(H, D)
    col0_HD_sq = norm_sq([HD[i][0] for i in range(8)]) / 8

    check(gates, "s2_col0_HDH_sq_71_8", col0_A_sq == Fraction(71, 8))
    check(gates, "s2_col0_DH_sq_71_8_catches_pass2_flip", col0_DH_sq == Fraction(71, 8))
    check(gates, "s2_col0_HD_sq_64", col0_HD_sq == Fraction(64))

    # Nonzero counts: [H_norm, D] = (1/sqrt(8))(H D - D H) has exact nnz = 14/64
    comm = mat_sub(HD, DH)
    nnz_comm = sum(1 for i in range(8) for j in range(8) if comm[i][j] != 0)
    # Off-diagonal nonzeros of A - I = (7/8) J is 56/64 (total 64/64), catching Pass 2 L128/L318 conflation
    nnz_A_minus_I_offdiag = sum(1 for i in range(8) for j in range(8) if i != j and A[i][j] != 0)
    nnz_A_minus_I_total = sum(1 for i in range(8) for j in range(8) if (A[i][j] - (1 if i == j else 0)) != 0)

    check(gates, "s2_nnz_commutator_14_of_64", nnz_comm == 14)
    check(gates, "s2_nnz_A_minus_I_offdiag_56_catches_pass2", nnz_A_minus_I_offdiag == 56)
    check(gates, "s2_nnz_A_minus_I_total_64", nnz_A_minus_I_total == 64)

    # Scalar falsifier: D_scalar = 3 I_8 commutes exactly
    D3 = [[Fraction(3 if i == j else 0) for j in range(8)] for i in range(8)]
    comm_scalar = mat_sub(mat_mul(H, D3), mat_mul(D3, H))
    nnz_comm_scalar = sum(1 for i in range(8) for j in range(8) if comm_scalar[i][j] != 0)
    check(gates, "s2_scalar_D_commutes_zero", nnz_comm_scalar == 0)

    return {
        "col0_HDH_sq": frac_str(col0_A_sq),
        "col0_DH_sq_actual": frac_str(col0_DH_sq),
        "col0_HD_sq_actual": frac_str(col0_HD_sq),
        "nnz_commutator_HD_minus_DH": nnz_comm,
        "nnz_offdiag_A_minus_I": nnz_A_minus_I_offdiag,
        "nnz_total_A_minus_I": nnz_A_minus_I_total,
        "scalar_D_commutator_nnz": nnz_comm_scalar,
    }


def suite3_b1_cayley_retraction(gates: dict[str, bool]) -> dict[str, Any]:
    # 1) Scalar identity (1 - a^2)^2 + (2a)^2 == (1 + a^2)^2 over Q
    grid = [Fraction(1, 2), Fraction(3, 7), Fraction(-5, 11), Fraction(1), Fraction(0), Fraction(2)]
    all_scalar = all((1 - a * a) ** 2 + (2 * a) ** 2 == (1 + a * a) ** 2 for a in grid)
    check(gates, "s3_scalar_identity_grid", all_scalar)

    # 2) Theta S^127 exact Cayley retraction + Q_4 = I_32 (x) (1/2) H_4
    H4 = sylvester_hadamard(4)
    Q4_blk = [[H4[i][j] / 2 for j in range(4)] for i in range(4)]
    Q4_sq = mat_mul(Q4_blk, Q4_blk)
    I4 = [[Fraction(1 if i == j else 0) for j in range(4)] for i in range(4)]
    check(gates, "s3_Q4_block_involution", Q4_sq == I4)

    # z in Q^128 on sphere ||z||^2 = 128, v_perp orthogonal to z
    z = [Fraction(1) for _ in range(128)]
    v_perp = [Fraction(1 if i % 2 == 0 else -1) * Fraction((i % 5) + 1, 7) for i in range(128)]
    # Make strictly orthogonal by adjusting first two coords symmetrically
    s_dot = dot(z, v_perp)
    v_perp[0] -= s_dot / 2
    v_perp[1] -= s_dot / 2
    check(gates, "s3_theta_v_orthogonal", dot(z, v_perp) == 0)

    R_sq = Fraction(128)
    eta = Fraction(3, 5)
    tau_sq = (eta * eta * norm_sq(v_perp)) / (4 * R_sq)
    c_fac = (1 - tau_sq) / (1 + tau_sq)
    s_fac = eta / (1 + tau_sq)
    z_next = [c_fac * z[i] - s_fac * v_perp[i] for i in range(128)]
    check(gates, "s3_theta_s127_exact_norm_128", norm_sq(z_next) == R_sq)

    # Q_4 preserves norm on arbitrary non-trivial rational vector (427/3 check)
    x4 = [Fraction(10), Fraction(5), Fraction(4), Fraction(1, 3)]
    qx4 = [sum((Q4_blk[i][j] * x4[j] for j in range(4)), Fraction(0)) for i in range(4)]
    check(gates, "s3_Q4_norm_isometry", norm_sq(qx4) == norm_sq(x4))

    # 3) HoloSphere SU(2) Cayley quaternion + SO(3) double-cover witness
    w = [Fraction(3, 5), Fraction(1, 7), Fraction(-2, 7)]
    nw2 = norm_sq(w)
    denom = 1 + nw2
    q = [(1 - nw2) / denom, 2 * w[0] / denom, 2 * w[1] / denom, 2 * w[2] / denom]
    check(gates, "s3_holosphere_su2_unit_norm", norm_sq(q) == Fraction(1))

    def quat_rot_mat(qv: list[Fraction]) -> list[list[Fraction]]:
        q0, q1, q2, q3 = qv
        return [
            [1 - 2 * (q2 * q2 + q3 * q3), 2 * (q1 * q2 - q0 * q3), 2 * (q1 * q3 + q0 * q2)],
            [2 * (q1 * q2 + q0 * q3), 1 - 2 * (q1 * q1 + q3 * q3), 2 * (q2 * q3 - q0 * q1)],
            [2 * (q1 * q3 - q0 * q2), 2 * (q2 * q3 + q0 * q1), 1 - 2 * (q1 * q1 + q2 * q2)],
        ]

    neg_q = [-c for c in q]
    Rq = quat_rot_mat(q)
    Rnq = quat_rot_mat(neg_q)
    check(gates, "s3_su2_so3_double_cover_adjoint_eq", Rq == Rnq)
    check(gates, "s3_su2_fundamental_ne", q != neg_q)

    # 4) S131 retention at c=1/2 is 9/25 and sign reversal at c=2 is -3/5
    c_half = Fraction(1, 2)
    ret_half = ((1 - c_half * c_half) / (1 + c_half * c_half)) ** 2
    c_two = Fraction(2)
    cos_two = (1 - c_two * c_two) / (1 + c_two * c_two)
    check(gates, "s3_s131_retention_9_25", ret_half == Fraction(9, 25))
    check(gates, "s3_s131_sign_reversal_c2", cos_two == Fraction(-3, 5))

    return {
        "theta_tau_sq": frac_str(tau_sq),
        "theta_z_next_norm_sq": frac_str(norm_sq(z_next)),
        "holosphere_q_norm_sq": frac_str(norm_sq(q)),
        "s131_retention_c_half": frac_str(ret_half),
        "s131_cos_c_two": frac_str(cos_two),
    }


def suite4_b5_frobenius_stepanov_mozart(gates: dict[str, bool]) -> dict[str, Any]:
    # 1) Stepanov hyperderivative D^(m)(x^(p*j)) = C(p*j, m) x^(p*j-m) == 0 mod p for 1 <= m < p
    primes = [2, 3, 5, 7, 11, 73]
    stepanov_ok = True
    for p in primes:
        for j in range(1, 5):
            for m in range(1, p):
                if math.comb(p * j, m) % p != 0:
                    stepanov_ok = False
    check(gates, "s4_stepanov_hyperderiv_vanishes_char_p", stepanov_ok)
    check(gates, "s4_stepanov_char0_nonzero_p7", math.comb(7, 1) == 7)

    # 2) Finite-difference Frobenius Delta^p f(n) == f(n+p) - f(n) (mod p) for primes
    def delta_p(p: int, f_vals: list[int], n: int) -> int:
        return sum(((-1) ** (p - k)) * math.comb(p, k) * f_vals[n + k] for k in range(p + 1))

    frob_prime_ok = True
    for p in (2, 3, 5, 7):
        vals = [n ** 3 + 2 * n ** 2 + 5 * n + 1 for n in range(p + 6)]
        for n in range(6):
            lhs = delta_p(p, vals, n) % p
            rhs = (vals[n + p] - vals[n]) % p
            if lhs != rhs:
                frob_prime_ok = False
    check(gates, "s4_frobenius_delta_p_primes", frob_prime_ok)

    # Mozart K.550 opening notes mod 12 (Eb-D-D x3 -> Bb5 = [3,2,2,3,2,2,3,2,2,10] in Z_12)
    k550 = [3, 2, 2, 3, 2, 2, 3, 2, 2, 10]
    d1 = [(k550[i + 1] - k550[i]) % 3 for i in range(len(k550) - 1)]
    d2 = [(d1[i + 1] - d1[i]) % 3 for i in range(len(d1) - 1)]
    d3 = [(d2[i + 1] - d2[i]) % 3 for i in range(len(d2) - 1)]
    check(gates, "s4_mozart_k550_d1_mod3", d1 == [2, 0, 1, 2, 0, 1, 2, 0, 2])
    check(gates, "s4_mozart_k550_d2_mod3", d2 == [1, 1, 1, 1, 1, 1, 1, 2])
    check(gates, "s4_mozart_k550_d3_mod3", d3 == [0, 0, 0, 0, 0, 0, 1])

    # Composite falsifier p=4: C(4,2) = 6 != 0 mod 4
    vals4 = [n ** 2 for n in range(6)]
    lhs4 = delta_p(4, vals4, 0) % 4
    rhs4 = (vals4[4] - vals4[0]) % 4
    # For f(n) = 1 if n==2 else 0, Delta^4 f(0) = +6 == 2 != 0 = f(4) - f(0) mod 4
    imp = [0, 0, 1, 0, 0]
    check(gates, "s4_composite_p4_fails", (delta_p(4, imp, 0) % 4) != ((imp[4] - imp[0]) % 4))

    # Refutation of Pass 2 L281 missing (-1)^(p-k) sign: for p=3, f(n)=1, unsigned sum = 8 == 2 != 0 mod 3
    unsigned_p3_const1 = sum(math.comb(3, k) * 1 for k in range(4)) % 3
    check(gates, "s4_catches_pass2_L281_missing_sign", unsigned_p3_const1 == 2)

    # F_2[x] Frobenius (x+1)^(2^n) == x^(2^n) + 1 (mod 2) vs Euler prime q=5 carry obstruction
    f2_ok = all(all(math.comb(1 << n, k) % 2 == 0 for k in range(1, 1 << n)) for n in range(1, 6))
    check(gates, "s4_f2_poly_frobenius_n1_5", f2_ok)
    check(gates, "s4_integer_carry_euler_q5", (5 + 1) % 4 == 2)

    return {
        "mozart_d1": d1,
        "mozart_d2": d2,
        "mozart_d3": d3,
        "composite_p4_delta_mod4": delta_p(4, imp, 0) % 4,
        "pass2_L281_unsigned_p3_const1_mod3": unsigned_p3_const1,
        "f2_poly_degrees": [(1 << n) * 2 - 2 for n in range(1, 6)],
    }


def suite5_c2_b4_weinstein(gates: dict[str, bool]) -> dict[str, Any]:
    # 1) C2 exact finite-set enumeration for K=4 (all 256 maps & 24 S_4 permutations)
    map_hist = {0: 0, 1: 0, 2: 0}
    acc_maps: list[Fraction] = []
    for f in itertools.product(range(4), repeat=4):
        fixed = sum(1 for i in range(4) if f[i] == i)
        map_hist[2 if fixed >= 2 else fixed] += 1
        acc_maps.append(Fraction(fixed, 4))
    mean_maps = sum(acc_maps, Fraction(0)) / len(acc_maps)
    var_maps = sum(((a - mean_maps) ** 2 for a in acc_maps), Fraction(0)) / len(acc_maps)
    check(gates, "s5_c2_maps_hist_81_108_67", map_hist == {0: 81, 1: 108, 2: 67})
    check(gates, "s5_c2_maps_var_3_64", var_maps == Fraction(3, 64))
    check(gates, "s5_c2_b12_var_1_256", var_maps / 12 == Fraction(1, 256))

    perm_hist = {0: 0, 1: 0, 2: 0}
    acc_perms: list[Fraction] = []
    for p in itertools.permutations(range(4)):
        fixed = sum(1 for i in range(4) if p[i] == i)
        perm_hist[2 if fixed >= 2 else fixed] += 1
        acc_perms.append(Fraction(fixed, 4))
    mean_perms = sum(acc_perms, Fraction(0)) / len(acc_perms)
    var_perms = sum(((a - mean_perms) ** 2 for a in acc_perms), Fraction(0)) / len(acc_perms)
    check(gates, "s5_c2_s4_hist_9_8_7", perm_hist == {0: 9, 1: 8, 2: 7})
    check(gates, "s5_c2_s4_var_1_16", var_perms == Fraction(1, 16))

    # 2) B4 bilinear Kronecker risk + Pass 2 L114 missing-square catch + Krein vs Symplectic sign split
    A = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(2)]]
    G = [[Fraction(3), Fraction(0)], [Fraction(0), Fraction(1)]]
    A2G = mat_mul(mat_mul(A, A), G)
    AG = mat_mul(A, G)
    tr_A2G = A2G[0][0] + A2G[1][1]
    tr_AG = AG[0][0] + AG[1][1]
    check(gates, "s5_b4_tr_A2G_eq_7", tr_A2G == Fraction(7))
    check(gates, "s5_b4_catches_pass2_L114_tr_AG_eq_5", tr_AG == Fraction(5))

    W = [[Fraction(2), Fraction(1)], [Fraction(1), Fraction(3)]]
    detW = det2(W)
    J_krein = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(-1)]]
    J_symp = [[Fraction(0), Fraction(1)], [Fraction(-1), Fraction(0)]]
    det_krein = det2(mat_mul(mat_mul(mat_T(W), J_krein), W))
    det_symp = det2(mat_mul(mat_mul(mat_T(W), J_symp), W))
    check(gates, "s5_krein_det_neg_sq", det_krein == -(detW * detW))
    check(gates, "s5_symplectic_det_pos_sq_catches_1C_B3", det_symp == +(detW * detW))

    # 3) B1(1A) LeanPDE Weinstein-Aronszajn 3x3 Schur determinant identity
    Lstar = [
        [Fraction(-1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(2), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(3)],
    ]
    ell = [
        [Fraction(2), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0)],
    ]
    ell_T = mat_T(ell)
    R0 = [
        [Fraction(1, 3), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1, 3), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1, 3)],
    ]
    Phi = [
        [Fraction(-1), Fraction(0)],
        [Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0)],
    ]
    E = mat_sub(mat_mul(Lstar, Phi), ell_T)
    I2 = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
    lhs_M = [[I2[i][j] + mat_mul(mat_mul(ell, R0), E)[i][j] for j in range(2)] for i in range(2)]
    fac1 = mat_sub(I2, mat_mul(mat_mul(ell, R0), ell_T))
    fac2 = [[I2[i][j] + mat_mul(ell, Phi)[i][j] for j in range(2)] for i in range(2)]
    rhs_M = mat_mul(fac1, fac2)
    check(gates, "s5_weinstein_matrix_eq", lhs_M == rhs_M)
    check(gates, "s5_weinstein_det_2_9", det2(lhs_M) == Fraction(2, 9))
    check(gates, "s5_weinstein_d0_neg_2_9", det2(fac1) == Fraction(-2, 9))
    check(gates, "s5_weinstein_det_I_lPhi_neg1", det2(fac2) == Fraction(-1))

    return {
        "c2_maps_var": frac_str(var_maps),
        "c2_s4_var": frac_str(var_perms),
        "b4_tr_A2G": frac_str(tr_A2G),
        "b4_tr_AG_pass2_bug": frac_str(tr_AG),
        "krein_det": frac_str(det_krein),
        "symplectic_det": frac_str(det_symp),
        "weinstein_det": frac_str(det2(lhs_M)),
    }


def ast_self_hygiene_check(gates: dict[str, bool]) -> dict[str, int]:
    tree = ast.parse(Path(__file__).read_text("utf-8"))
    float_lits = 0
    float_calls = 0
    bare_asserts = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            float_calls += 1
        elif isinstance(node, ast.Assert):
            bare_asserts += 1
    check(gates, "hygiene_zero_float_literals", float_lits == 0)
    check(gates, "hygiene_zero_float_calls", float_calls == 0)
    check(gates, "hygiene_zero_bare_asserts", bare_asserts == 0)
    return {"float_literals": float_lits, "float_calls": float_calls, "bare_asserts": bare_asserts}


def main() -> int:
    gates: dict[str, bool] = {}
    results = {
        "schema": "subq_4m_weave_oracle_cert.v1",
        "suite1_b2_cone_vs_span": suite1_b2_cone_vs_span(gates),
        "suite2_d7_h8_d_commutator": suite2_d7_h8_d_commutator(gates),
        "suite3_b1_cayley_retraction": suite3_b1_cayley_retraction(gates),
        "suite4_b5_frobenius_stepanov_mozart": suite4_b5_frobenius_stepanov_mozart(gates),
        "suite5_c2_b4_weinstein": suite5_c2_b4_weinstein(gates),
        "ast_hygiene": ast_self_hygiene_check(gates),
        "gates": gates,
    }
    passed = sum(1 for v in gates.values() if v)
    total = len(gates)
    results["summary"] = {
        "gates_passed": passed,
        "gates_total": total,
        "all_pass": passed == total,
    }
    payload = json.dumps(results, indent=2, sort_keys=True) + "\n"
    CERT_PATH.write_text(payload, "utf-8")
    digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    print(f"ORACLE_VERDICT={'PASS' if passed == total else 'FAIL'} GATES={passed}/{total} CERT_SHA256={digest}")
    if passed != total:
        failed = [k for k, v in gates.items() if not v]
        print("FAILED_GATES:", failed, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
