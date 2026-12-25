#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Clean-room exact-Q / Q[i] verification oracle for Wave-1 Convergence Weaving.

Zero floats, zero bare asserts, zero GPU, zero external dependencies.
Reproduces identical JSON output across -I -B, -I -O -B, and -I -B -W error.
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys
from typing import Any


Q = Fraction
Qi = tuple[Q, Q]


def q(num: int, den: int = 1) -> Q:
    return Fraction(num, den)


def qi(re: Q | int, im: Q | int = 0) -> Qi:
    return (Fraction(re), Fraction(im))


def qi_add(a: Qi, b: Qi) -> Qi:
    return (a[0] + b[0], a[1] + b[1])


def qi_sub(a: Qi, b: Qi) -> Qi:
    return (a[0] - b[0], a[1] - b[1])


def qi_mul(a: Qi, b: Qi) -> Qi:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def qi_conj(a: Qi) -> Qi:
    return (a[0], -a[1])


def qi_norm2(a: Qi) -> Q:
    return a[0] * a[0] + a[1] * a[1]


def qi_div(a: Qi, b: Qi) -> Qi:
    n2 = qi_norm2(b)
    if n2 == 0:
        raise ZeroDivisionError("division by zero in Q[i]")
    num = qi_mul(a, qi_conj(b))
    return (num[0] / n2, num[1] / n2)


def qi_pow(a: Qi, exp: int) -> Qi:
    res = qi(1, 0)
    base = a
    e = exp
    while e > 0:
        if e & 1:
            res = qi_mul(res, base)
        base = qi_mul(base, base)
        e >>= 1
    return res


def mat_mul_q(A: list[list[Q]], B: list[list[Q]]) -> list[list[Q]]:
    m, k, n = len(A), len(B), len(B[0])
    out: list[list[Q]] = []
    for i in range(m):
        row: list[Q] = []
        for j in range(n):
            s = q(0)
            for t in range(k):
                s += A[i][t] * B[t][j]
            row.append(s)
        out.append(row)
    return out


def mat_add_q(A: list[list[Q]], B: list[list[Q]]) -> list[list[Q]]:
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_scale_q(s: Q, A: list[list[Q]]) -> list[list[Q]]:
    return [[s * v for v in row] for row in A]


def mat_T_q(A: list[list[Q]]) -> list[list[Q]]:
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def eye_q(n: int) -> list[list[Q]]:
    return [[q(1 if i == j else 0) for j in range(n)] for i in range(n)]


def mat_vec_q(A: list[list[Q]], v: list[Q]) -> list[Q]:
    return [sum((A[i][j] * v[j] for j in range(len(v))), q(0)) for i in range(len(A))]


def dot_q(u: list[Q], v: list[Q]) -> Q:
    return sum((a * b for a, b in zip(u, v)), q(0))


def cross3_q(u: list[Q], v: list[Q]) -> list[Q]:
    return [
        u[1] * v[2] - u[2] * v[1],
        u[2] * v[0] - u[0] * v[2],
        u[0] * v[1] - u[1] * v[0],
    ]


def det2_q(M: list[list[Q]]) -> Q:
    return M[0][0] * M[1][1] - M[0][1] * M[1][0]


def inv2_q(M: list[list[Q]]) -> list[list[Q]]:
    d = det2_q(M)
    if d == 0:
        raise ZeroDivisionError("singular 2x2 matrix")
    return [
        [M[1][1] / d, -M[0][1] / d],
        [-M[1][0] / d, M[0][0] / d],
    ]


def outer_q(u: list[Q], v: list[Q]) -> list[list[Q]]:
    return [[a * b for b in v] for a in u]


def mat_eq_qi(A: list[list[Qi]], B: list[list[Qi]]) -> bool:
    if len(A) != len(B) or len(A[0]) != len(B[0]):
        return False
    for i in range(len(A)):
        for j in range(len(A[0])):
            if A[i][j] != B[i][j]:
                return False
    return True


def fmt_q(x: Q) -> str:
    return f"{x.numerator}/{x.denominator}" if x.denominator != 1 else str(x.numerator)


class Oracle:
    def __init__(self) -> None:
        self.sections: dict[str, list[dict[str, Any]]] = {}
        self.total_checks = 0

    def check(self, section: str, name: str, ok: bool, witness: dict[str, Any]) -> None:
        if not isinstance(ok, bool):
            raise TypeError(f"{section}.{name}: ok must be bool")
        if not ok:
            raise RuntimeError(f"CHECK FAILED: {section}.{name} witness={witness}")
        self.sections.setdefault(section, []).append({"name": name, "ok": True, "witness": witness})
        self.total_checks += 1


# ---------------------------------------------------------------------------
# Seam 1: Diffusion (Honeycomb / DDIM / v-Chart) x PCS-WY / Hopf / Exit Map
# ---------------------------------------------------------------------------
def verify_seam1_diffusion_pcs(ora: Oracle) -> None:
    sec = "seam1_diffusion_pcs_honeycomb_exit"

    # 1.1 Exact algebraic duality: H(v; r, 0) + D_hc(v; 1-r) = (1+r)I, H*D_hc = r I
    test_vectors = [
        ("d2_pyth", [q(3, 5), q(4, 5)], q(1, 4)),
        ("d3_pyth", [q(1, 3), q(2, 3), q(2, 3)], q(2, 5)),
        ("d4_half", [q(1, 2), q(1, 2), q(1, 2), q(1, 2)], q(3, 7)),
    ]
    for label, v, r in test_vectors:
        d = len(v)
        I_d = eye_q(d)
        P_v = outer_q(v, v)
        H = mat_add_q(I_d, mat_scale_q(-(q(1) - r), P_v))
        D_hc = mat_add_q(mat_scale_q(r, I_d), mat_scale_q(q(1) - r, P_v))
        lhs_sum = mat_add_q(H, D_hc)
        rhs_sum = mat_scale_q(q(1) + r, I_d)
        lhs_prod = mat_mul_q(H, D_hc)
        rhs_prod = mat_scale_q(r, I_d)
        ora.check(sec, f"honeycomb_pcs_sum_prod_{label}", lhs_sum == rhs_sum and lhs_prod == rhs_prod, {
            "dim": d, "r": fmt_q(r), "unit_norm2": fmt_q(dot_q(v, v))
        })

    # 1.2 RMSNorm ideal Jacobian P_x = I - x x^T = H(x; 0, 0)
    x3 = [q(1, 3), q(2, 3), q(2, 3)]
    P_orth = mat_add_q(eye_q(3), mat_scale_q(q(-1), outer_q(x3, x3)))
    ora.check(
        sec,
        "rmsnorm_jacobian_eq_pcs_r0",
        mat_mul_q(P_orth, P_orth) == P_orth and mat_vec_q(P_orth, x3) == [q(0), q(0), q(0)],
        {"trace_P_orth": fmt_q(sum((P_orth[i][i] for i in range(3)), q(0)))},
    )

    # 1.3 Exact d=2 complex coincidence: H(u_-; r, phi) == D_hc^C(u_+; 1 - r e^{i phi})
    u_plus = [qi(q(3, 5), q(0)), qi(q(0), q(4, 5))]
    u_minus = [qi(q(0), q(4, 5)), qi(q(3, 5), q(0))]
    ip = qi_add(qi_mul(qi_conj(u_plus[0]), u_minus[0]), qi_mul(qi_conj(u_plus[1]), u_minus[1]))
    n_p = qi_norm2(u_plus[0]) + qi_norm2(u_plus[1])
    n_m = qi_norm2(u_minus[0]) + qi_norm2(u_minus[1])
    r_c = q(2, 3)
    e_iphi = qi(q(5, 13), q(12, 13))
    a_c = (r_c * e_iphi[0], r_c * e_iphi[1])
    beta_c = qi_sub(qi(1, 0), a_c)

    H_c: list[list[Qi]] = [[qi(0, 0), qi(0, 0)], [qi(0, 0), qi(0, 0)]]
    D_c: list[list[Qi]] = [[qi(0, 0), qi(0, 0)], [qi(0, 0), qi(0, 0)]]
    for i in range(2):
        for j in range(2):
            delta = qi(1, 0) if i == j else qi(0, 0)
            um_ij = qi_mul(u_minus[i], qi_conj(u_minus[j]))
            up_ij = qi_mul(u_plus[i], qi_conj(u_plus[j]))
            H_c[i][j] = qi_sub(delta, qi_mul(beta_c, um_ij))
            D_c[i][j] = qi_add(qi_mul(a_c, delta), qi_mul(beta_c, up_ij))
    ora.check(
        sec,
        "d2_complex_pcs_eq_honeycomb",
        ip == qi(0, 0) and n_p == q(1) and n_m == q(1) and mat_eq_qi(H_c, D_c),
        {"r": fmt_q(r_c), "exp_iphi": [fmt_q(e_iphi[0]), fmt_q(e_iphi[1])], "u_plus_perp_u_minus": True},
    )

    # 1.4 Honest d>=3 non-coincidence control: trace(H) = d-1+r != 1+(d-1)r = trace(D_hc)
    r3 = q(1, 2)
    tr_H3 = q(2) + r3
    tr_D3 = q(1) + q(2) * r3
    ora.check(
        sec,
        "d3_pcs_ne_honeycomb_trace_obstruction",
        tr_H3 != tr_D3 and (tr_H3 - tr_D3) == q(1, 2),
        {"trace_H_d3": fmt_q(tr_H3), "trace_D_hc_d3": fmt_q(tr_D3), "gap": fmt_q(tr_H3 - tr_D3)},
    )

    # 1.5 DDIM/VP rational circle, unbounded epsilon->x0 gain, terminal KL blowup, and v-chart slack
    gains: dict[str, str] = {}
    for n in (2, 10, 100):
        u = q(n - 1, n)
        A = q(1) - u * u
        B = q(2) * u
        D = q(1) + u * u
        gain = B / A
        ora.check(
            sec,
            f"ddim_circle_and_unbounded_gain_n{n}",
            A * A + B * B == D * D and gain > q(n - 1) and D * D - B * B == A * A,
            {"u": fmt_q(u), "B_over_A": fmt_q(gain), "lower_bound": n - 1},
        )
        gains[str(n)] = fmt_q(gain)

    # Terminal reverse KL multiplier B_inc / (2 A_inc U) blows up as U -> 0+
    A_inc, B_inc = q(99, 100), q(1, 100)
    kl_mults = [B_inc / (q(2) * A_inc * U) for U in (q(1, 10), q(1, 100), q(1, 10000))]
    ora.check(
        sec,
        "ddpm_terminal_kl_multiplier_blowup",
        kl_mults == [q(5, 99), q(50, 99), q(5000, 99)] and kl_mults[2] == q(1000) * kl_mults[0],
        {"kl_mults": [fmt_q(x) for x in kl_mults]},
    )

    # 1.6 Hopf/PCS pairwise Lipschitz boundary vs pole contraction (Round 2 falsification integrated)
    # For w1, w2 in Q[i], Bloch chord ratio squared under w -> r w is r^2 / (D_r(z1) D_r(z2))
    r_p = q(1, 2)
    z_thresh = -(q(1) - r_p) / (q(1) + r_p)  # -1/3

    def hopf_s(w: Qi) -> list[Q]:
        n2 = qi_norm2(w)
        den = q(1) + n2
        return [q(2) * w[0] / den, q(2) * w[1] / den, (q(1) - n2) / den]

    def chord_sq(a: list[Q], b: list[Q]) -> Q:
        return sum(((x - y) * (x - y) for x, y in zip(a, b)), q(0))

    def pair_ratio_sq(w1: Qi, w2: Qi, r_val: Q) -> Q:
        s1, s2 = hopf_s(w1), hopf_s(w2)
        s1p, s2p = hopf_s((r_val * w1[0], r_val * w1[1])), hopf_s((r_val * w2[0], r_val * w2[1]))
        return chord_sq(s1p, s2p) / chord_sq(s1, s2)

    exp_sq = pair_ratio_sq(qi(2, 0), qi(-2, 0), r_p)        # z = -3/5 < -1/3 -> 25/16 > 1
    rim_sq = pair_ratio_sq(qi(1, 1), qi(-1, -1), r_p)       # z = -1/3 -> 1
    cap_sq = pair_ratio_sq(qi(1, 0), qi(-1, 0), r_p)        # z = 0 > -1/3 -> 16/25 < 1
    # Pole distance ratio at z = -3/5 is still < 1!
    z_exp = hopf_s(qi(2, 0))[2]
    pole_ratio_at_exp = (q(2) * r_p * r_p) / ((q(1) + r_p * r_p) + (q(1) - r_p * r_p) * z_exp)
    ora.check(
        sec,
        "pcs_pairwise_expansion_vs_pole_contraction",
        z_thresh == q(-1, 3)
        and exp_sq == q(25, 16)
        and rim_sq == q(1)
        and cap_sq == q(16, 25)
        and pole_ratio_at_exp == q(5, 8)
        and pole_ratio_at_exp < q(1) < exp_sq,
        {
            "r": fmt_q(r_p),
            "z_threshold": fmt_q(z_thresh),
            "z_witness": fmt_q(z_exp),
            "pole_ratio_sq": fmt_q(pole_ratio_at_exp),
            "pair_ratio_sq_expand": fmt_q(exp_sq),
            "pair_ratio_sq_rim": fmt_q(rim_sq),
            "pair_ratio_sq_cap": fmt_q(cap_sq),
        },
    )

    # 1.7 Honest solver comparison: explicit beats Pade at x=1, g=1/10; explicit blows up at x=5/2
    def q_sq_explicit(x: Q, g: Q) -> Q:
        t = (x * g) / q(2)
        return ((q(1) - x) ** 2 + t * t) / (q(1) + t * t)

    def q_sq_pade(x: Q) -> Q:
        return ((q(1) - x / q(2)) / (q(1) + x / q(2))) ** 2

    def q_sq_mid(x: Q, g: Q) -> Q:
        t = (x * g) / q(2)
        return ((q(1) - x / q(2)) ** 2 + t * t) / ((q(1) + x / q(2)) ** 2 + t * t)

    qe1, qp1, qm1 = q_sq_explicit(q(1), q(1, 10)), q_sq_pade(q(1)), q_sq_mid(q(1), q(1, 10))
    qe2, qp2 = q_sq_explicit(q(5, 2), q(1, 10)), q_sq_pade(q(5, 2))
    ora.check(
        sec,
        "solver_regime_separation_explicit_vs_pade",
        qe1 == q(1, 401)
        and qp1 == q(1, 9)
        and qm1 == q(101, 901)
        and qe1 < qp1 < qm1
        and qe2 == q(29, 13)
        and qe2 > q(1)
        and qp2 == q(1, 81)
        and qp2 < q(1),
        {
            "at_x1_g1_10": {"explicit": fmt_q(qe1), "pade": fmt_q(qp1), "midpoint": fmt_q(qm1)},
            "at_x5_2_g1_10": {"explicit_blowup": fmt_q(qe2), "pade_stable": fmt_q(qp2)},
        },
    )

    # 1.8 Non-autonomous terminal rotation U (cos = 5/13 ~ 67.38 deg) vs repeated iteration drift
    U_exit = [[q(5, 13), q(-12, 13)], [q(12, 13), q(5, 13)]]
    e1 = [q(1), q(0)]
    y1 = mat_vec_q(U_exit, e1)
    y2 = mat_vec_q(U_exit, y1)
    ora.check(
        sec,
        "terminal_exit_not_recurrent_step",
        dot_q(y1, y1) == q(1) and dot_q(y1, e1) == q(5, 13) and dot_q(y2, e1) == q(-119, 169) and dot_q(y2, e1) < q(0),
        {"cos_once": fmt_q(dot_q(y1, e1)), "cos_twice": fmt_q(dot_q(y2, e1))},
    )


# ---------------------------------------------------------------------------
# Seam 2: SG-Hub (SchurEig x Stiefel Q^T Q = I x unique_maximizer_iff_gap x MCP)
# ---------------------------------------------------------------------------
def verify_seam2_sg_hub_mcp(ora: Oracle) -> None:
    sec = "seam2_sg_hub_schur_stiefel_mcp"

    # 2.1 Tall isometric Stiefel Q in Q^{3x2} (d_in=2 < d_hub=3): Q^T Q = I_2, Q Q^T != I_3
    Q_st = [
        [q(3, 5), q(-12, 25)],
        [q(4, 5), q(9, 25)],
        [q(0), q(4, 5)],
    ]
    QtQ = mat_mul_q(mat_T_q(Q_st), Q_st)
    QQt = mat_mul_q(Q_st, mat_T_q(Q_st))
    tr_QQt = sum((QQt[i][i] for i in range(3)), q(0))
    ora.check(
        sec,
        "stiefel_tall_isometry_and_coisometry_impossibility",
        QtQ == eye_q(2) and tr_QQt == q(2) and QQt != eye_q(3) and mat_mul_q(QQt, QQt) == QQt,
        {"d_in": 2, "d_hub": 3, "trace_QQt": fmt_q(tr_QQt)},
    )

    # 2.2 Exact SEIG-2 pre-docking projection loss: S* - S_R* = (b - b_R)^T C (b - b_R)
    C = [[q(1001, 10), q(100)], [q(100), q(1001, 10)]]
    mu = [q(1), q(0)]
    C_inv = inv2_q(C)
    b = mat_vec_q(C_inv, mu)
    S_star = dot_q(mu, b)

    # Dropping pure-nuisance sensor X_2 via R = [1, 0]
    R_drop = [[q(1), q(0)]]
    RC = mat_mul_q(R_drop, C)
    RCRt = mat_mul_q(RC, mat_T_q(R_drop))[0][0]
    Rmu = mat_vec_q(R_drop, mu)[0]
    b_drop = [R_drop[0][0] * Rmu / RCRt, R_drop[0][1] * Rmu / RCRt]
    S_drop = (Rmu * Rmu) / RCRt
    diff_b = [b[i] - b_drop[i] for i in range(2)]
    quad_loss = dot_q(diff_b, mat_vec_q(C, diff_b))

    # Preserving b in range(R^T): R_keep = [1001, -1000]
    R_keep = [[q(1001), q(-1000)]]
    RCRt_k = mat_mul_q(mat_mul_q(R_keep, C), mat_T_q(R_keep))[0][0]
    Rmu_k = mat_vec_q(R_keep, mu)[0]
    S_keep = (Rmu_k * Rmu_k) / RCRt_k

    # Unwhitened World IG direction a_world = (1, 1) on K_raw = Q Sigma_EE Q^T
    a_world = [q(1), q(1)]
    S_world = (dot_q(a_world, mu) ** 2) / dot_q(a_world, mat_vec_q(C, a_world))

    ora.check(
        sec,
        "seig2_pre_docking_projection_loss_exact",
        S_star == q(10010, 2001)
        and S_drop == q(10, 1001)
        and S_star / S_drop == q(1002001, 2001)
        and S_star - S_drop == quad_loss
        and S_keep == S_star
        and S_world == q(5, 2001)
        and S_star / S_world == q(2002),
        {
            "S_star": fmt_q(S_star),
            "S_drop_X2": fmt_q(S_drop),
            "ratio_star_over_drop": fmt_q(S_star / S_drop),
            "exact_loss_quad": fmt_q(quad_loss),
            "S_world_unwhitened": fmt_q(S_world),
            "ratio_star_over_world": fmt_q(S_star / S_world),
        },
    )

    # 2.3 Exact rational-C^{1/2} SG-Hub operator K_Schur = Q L^{-1} B L^{-1} Q^T
    # L = [[5, 4], [4, 5]] SPD (eigs 9, 1) -> C2 = L^2 = [[41, 40], [40, 41]] (corr 40/41)
    L = [[q(5), q(4)], [q(4), q(5)]]
    L_inv = inv2_q(L)
    C2 = mat_mul_q(L, L)
    B1 = outer_q(mu, mu)
    B_tilde = mat_mul_q(mat_mul_q(L_inv, B1), L_inv)
    K_schur = mat_mul_q(mat_mul_q(Q_st, B_tilde), mat_T_q(Q_st))
    # Exact eigenvector in R^3: v_star = Q L^{-1} mu
    v_star = mat_vec_q(Q_st, mat_vec_q(L_inv, mu))
    Kv = mat_vec_q(K_schur, v_star)
    lam1 = dot_q(v_star, v_star)  # since B_tilde = (L^{-1} mu)(L^{-1} mu)^T and Q^T Q = I
    tr_K = sum((K_schur[i][i] for i in range(3)), q(0))
    S2_naive = q(1) / C2[0][0]
    ora.check(
        sec,
        "sg_hub_k_schur_exact_spectral_gap_and_rigidity",
        C2 == [[q(41), q(40)], [q(40), q(41)]]
        and lam1 == q(41, 81)
        and tr_K == lam1
        and Kv == [lam1 * x for x in v_star]
        and mat_mul_q(K_schur, K_schur) == mat_scale_q(lam1, K_schur)
        and lam1 / S2_naive == q(1681, 81),
        {
            "delta_schur_gap": fmt_q(lam1),
            "rank": 1,
            "S_naive": fmt_q(S2_naive),
            "whitening_gain": fmt_q(lam1 / S2_naive),
            "v_star": [fmt_q(x) for x in v_star],
        },
    )

    # 2.4 Non-Gaussian XOR / bilinear coincidence obstruction + Paired-RoPE U(1) invariance
    states = [(q(1), q(1)), (q(1), q(-1)), (q(-1), q(1)), (q(-1), q(-1))]
    cov_e1_X = sum((e1 * (e1 * e2) for e1, e2 in states), q(0)) / q(4)
    cov_e2_X = sum((e2 * (e1 * e2) for e1, e2 in states), q(0)) / q(4)
    # Additive bias S(e1, e2) = c0 + c1*e1 + c2*e2 has 4-corner contrast S++ + S-- - S+- - S-+ == 0
    c0, c1, c2 = q(3), q(7), q(-5)
    S_add = lambda a, b: c0 + c1 * a + c2 * b
    delta_add = S_add(q(1), q(1)) + S_add(q(-1), q(-1)) - S_add(q(1), q(-1)) - S_add(q(-1), q(1))
    # Bilinear coincidence gate S_bil(a, b) = -(1/2) a b gives exact Delta = -2
    S_bil = lambda a, b: q(-1, 2) * a * b
    delta_bil = S_bil(q(1), q(1)) + S_bil(q(-1), q(-1)) - S_bil(q(1), q(-1)) - S_bil(q(-1), q(1))

    # Paired-RoPE U(1) invariance vs raw-coordinate bug
    u_z = qi(q(2), q(3))
    v_z = qi(q(-1), q(5))
    zeta = qi(q(3, 5), q(4, 5))
    u_rot, v_rot = qi_mul(zeta, u_z), qi_mul(zeta, v_z)
    herm_before = qi_mul(qi_conj(u_z), v_z)
    herm_after = qi_mul(qi_conj(u_rot), v_rot)
    raw_bug_before = u_z[1] * v_z[1]
    raw_bug_after = u_rot[1] * v_rot[1]

    ora.check(
        sec,
        "xor_bilinear_obstruction_and_paired_rope_u1_fix",
        cov_e1_X == q(0)
        and cov_e2_X == q(0)
        and delta_add == q(0)
        and delta_bil == q(-2)
        and herm_before == herm_after
        and raw_bug_before != raw_bug_after,
        {
            "delta_additive": fmt_q(delta_add),
            "delta_bilinear": fmt_q(delta_bil),
            "hermitian_inner": [fmt_q(herm_before[0]), fmt_q(herm_before[1])],
            "raw_im_prod_before": fmt_q(raw_bug_before),
            "raw_im_prod_after": fmt_q(raw_bug_after),
        },
    )


# ---------------------------------------------------------------------------
# Seam 3: Bayt al-Hikma (al-Tusi, al-Biruni, Ibn al-Haytham, al-Kashi)
# ---------------------------------------------------------------------------
def verify_seam3_bayt_al_hikma(ora: Oracle) -> None:
    sec = "seam3_bayt_al_hikma_operators"

    # 3.1 Planar al-Tusi conjugate sum breaks 1D real P<=2 wall via 2nd-order realification
    # while symmetric average (M+ + M-)/2 = a I annihilates planar curl identically
    a_t, b_t = q(3, 5), q(4, 5)
    M_pos = [[a_t, -b_t], [b_t, a_t]]
    M_neg = [[a_t, b_t], [-b_t, a_t]]
    M_avg = mat_scale_q(q(1, 2), mat_add_q(M_pos, M_neg))
    # Period-4 real oscillation via planar al-Tusi conjugate pair (i^t + (-i)^t)/2
    seq_p4 = [qi_add(qi_pow(qi(0, 1), t), qi_pow(qi(0, -1), t))[0] / q(2) for t in range(8)]
    ora.check(
        sec,
        "al_tusi_planar_curl_annihilation_and_p4_conjugate_pair",
        M_avg == [[a_t, q(0)], [q(0), a_t]]
        and seq_p4 == [q(1), q(0), q(-1), q(0), q(1), q(0), q(-1), q(0)],
        {"M_avg_diag": fmt_q(a_t), "p4_real_seq": [fmt_q(x) for x in seq_p4[:4]]},
    )

    # 3.2 Spherical S^2 al-Tusi hippopede deviation: R_z(th) R_y(-al) R_z(-2th) R_y(al) e3
    ca, sa = q(4, 5), q(3, 5)
    ct, st = q(3, 5), q(4, 5)
    c2t = ct * ct - st * st
    s2t = q(2) * st * ct

    def Rz(c: Q, s: Q) -> list[list[Q]]:
        return [[c, -s, q(0)], [s, c, q(0)], [q(0), q(0), q(1)]]

    def Ry(c: Q, s: Q) -> list[list[Q]]:
        return [[c, q(0), s], [q(0), q(1), q(0)], [-s, q(0), c]]

    p_hip = mat_vec_q(
        mat_mul_q(mat_mul_q(Rz(ct, st), Ry(ca, -sa)), mat_mul_q(Rz(c2t, -s2t), Ry(ca, sa))),
        [q(0), q(0), q(1)],
    )
    px_formula = q(2) * sa * (q(1) - ca) * st * st * ct
    ora.check(
        sec,
        "al_tusi_spherical_s2_hippopede_exact",
        p_hip == [q(288, 3125), q(-2616, 3125), q(337, 625)]
        and p_hip[0] == px_formula
        and dot_q(p_hip, p_hip) == q(1),
        {"p_hippopede": [fmt_q(x) for x in p_hip]},
    )

    # 3.3 al-Biruni stereographic half-angle t = tan(theta/2) == Hopf real slice == DDIM circle
    t1, t2 = q(1, 200), q(7, 1360)
    biruni_R = lambda t: (q(1) - t * t) / (q(2) * t * t)
    R1, R2 = biruni_R(t1), biruni_R(t2)
    rel_R_err_base2 = (R1 - R2) / R2
    rel_t_err_base2 = (t2 - t1) / t2
    amp_ratio_base2 = rel_R_err_base2 / rel_t_err_base2
    rel_R_err_base1 = (R1 - R2) / R1
    rel_t_err_base1 = (t2 - t1) / t1
    amp_ratio_base1 = rel_R_err_base1 / rel_t_err_base1
    sens_exact = q(2) / (q(1) - t1 * t1)
    # Match Hopf s(t) with rational circle ((1-t^2)/(1+t^2), 2t/(1+t^2))
    t_test = q(1, 3)
    hopf_real = [q(2) * t_test / (q(1) + t_test * t_test), q(0), (q(1) - t_test * t_test) / (q(1) + t_test * t_test)]
    ora.check(
        sec,
        "al_biruni_stereographic_hopf_ddim_pole_exact",
        R1 == q(39999, 2)
        and rel_R_err_base2 == q(36800, 616517)
        and amp_ratio_base2 == q(1288000, 616517)
        and rel_R_err_base1 == q(36800, 653317)
        and amp_ratio_base1 == q(1251200, 653317)
        and sens_exact == q(80000, 39999)
        and dot_q(hopf_real, hopf_real) == q(1)
        and hopf_real == [q(3, 5), q(0), q(4, 5)],
        {
            "R1_over_h": fmt_q(R1),
            "rel_err_base2": fmt_q(rel_R_err_base2),
            "amp_ratio_base2": fmt_q(amp_ratio_base2),
            "rel_err_base1": fmt_q(rel_R_err_base1),
            "amp_ratio_base1": fmt_q(amp_ratio_base1),
            "log_sens": fmt_q(sens_exact),
        },
    )

    # 3.4 Honest non-convergence control: Ibn al-Haytham Alhazen quartic irreducible (mod 3 resolvent)
    P_alh = lambda t: q(3) * t**4 + q(7) * t**3 - q(12) * t**2 - t + q(1)
    cand_vals = [P_alh(x) for x in (q(1), q(-1), q(1, 3), q(-1, 3))]
    ferrari_mod3 = [(y**3 + 24 * y**2 - 76 * y - 1568) % 3 for y in range(3)]
    astroid = lambda x, y: (x * x + y * y - q(1)) ** 3 + q(27) * x * x * y * y
    ast_in, ast_out = astroid(q(1, 4), q(1, 4)), astroid(q(1, 2), q(1, 2))
    ora.check(
        sec,
        "ibn_al_haytham_quartic_non_mobius_obstruction",
        cand_vals == [q(-2), q(-14), q(-10, 27), q(-2, 9)]
        and ferrari_mod3 == [1, 1, 1]
        and ast_in == q(-289, 512)
        and ast_out == q(25, 16),
        {
            "rational_root_evals": [fmt_q(v) for v in cand_vals],
            "ferrari_mod3": ferrari_mod3,
            "astroid_in": fmt_q(ast_in),
            "astroid_out": fmt_q(ast_out),
        },
    )

    # 3.5 al-Kashi contraction 625/624 & rationalized PCS-WY Re(beta) Q1.15 cancellation cure
    L_kashi = q(3) * q(1, 50) ** 2 / q(3, 4)
    kashi_gain = q(1) / (q(1) - L_kashi)

    def round_nearest_grid(val: Q, scale: int) -> Q:
        # Exact round-half-to-even on grid 1/scale
        scaled = val * scale
        n = scaled.numerator
        d = scaled.denominator
        quot, rem = divmod(n, d)
        twice_rem = 2 * rem
        if twice_rem > d or (twice_rem == d and (quot & 1)):
            quot += 1
        return Fraction(quot, scale)

    # Small Pythagorean angle t = 1/512 -> cos(phi) = 262143/262145, sin(phi) = 1024/262145
    t_small = q(1, 512)
    cos_p = (q(1) - t_small * t_small) / (q(1) + t_small * t_small)
    sin_p = (q(2) * t_small) / (q(1) + t_small * t_small)
    r_k = q(1)  # pure unitary phase step isolating angular cancellation in Re(beta) = 1 - r cos(phi)
    exact_re_beta = (q(1) - r_k) + r_k * (sin_p * sin_p) / (q(1) + cos_p)
    exact_naive = q(1) - r_k * cos_p
    # Q1.15 grid (scale = 32768)
    cos_q15 = round_nearest_grid(cos_p, 32768)
    sin_q15 = round_nearest_grid(sin_p, 32768)
    naive_q15 = q(1) - cos_q15
    kashi_q15 = (sin_q15 * sin_q15) / (q(1) + cos_q15)
    rel_err_kashi = abs(kashi_q15 - exact_re_beta) / exact_re_beta

    ora.check(
        sec,
        "al_kashi_contraction_and_pcs_q115_cancellation_cure",
        L_kashi == q(1, 625)
        and kashi_gain == q(625, 624)
        and exact_re_beta == exact_naive == q(2, 262145)
        and naive_q15 == q(0)
        and kashi_q15 == q(1, 131072)
        and rel_err_kashi == q(1, 262144),
        {
            "L_kashi": fmt_q(L_kashi),
            "banach_gain": fmt_q(kashi_gain),
            "exact_re_beta": fmt_q(exact_re_beta),
            "naive_Q115_collapsed": fmt_q(naive_q15),
            "kashi_rationalized_Q115": fmt_q(kashi_q15),
            "kashi_rel_err": fmt_q(rel_err_kashi),
        },
    )


# ---------------------------------------------------------------------------
# Seam 4: Tangential Aperture (LOP3 2-Bit Quadrature + EIM-1 + Mod-8 Parity)
# ---------------------------------------------------------------------------
def verify_seam4_lop3_quadrature_mod8(ora: Oracle) -> None:
    sec = "seam4_lop3_quadrature_mod8_parity"

    # 4.1 2-bit Gray mu_4 = {+1, +i, -1, -i} & single-instruction PTX LOP3 LUTs
    gray_to_qi = {
        (0, 0): qi(1, 0),
        (0, 1): qi(0, 1),
        (1, 1): qi(-1, 0),
        (1, 0): qi(0, -1),
    }
    rot_ok = all(
        gray_to_qi[(b, 1 - a)] == qi_mul(qi(0, 1), val)
        for (a, b), val in gray_to_qi.items()
    )

    def eval_lop3_imm(imm: int, a: int, b: int, c: int) -> int:
        # Standard PTX LOP3 truth-table bit index: 4*a + 2*b + c
        return (imm >> (4 * a + 2 * b + c)) & 1

    # A=m (mask), B=a, C=b: 0x10 = m&~a&~b (+1), 0x20 = m&~a&b (+i), 0x80 = m&a&b (-1), 0x40 = m&a&~b (-i)
    luts = {"p1": 0x10, "pi": 0x20, "m1": 0x80, "mi": 0x40}
    lut_ok = True
    for m in (0, 1):
        for a in (0, 1):
            for b in (0, 1):
                outs = {k: eval_lop3_imm(imm, m, a, b) for k, imm in luts.items()}
                expected_sum = 0 if m == 0 else 1
                if sum(outs.values()) != expected_sum:
                    lut_ok = False
                if m == 1:
                    vec = qi(outs["p1"] - outs["m1"], outs["pi"] - outs["mi"])
                    if vec != gray_to_qi[(a, b)]:
                        lut_ok = False
    ora.check(sec, "lop3_2bit_gray_mu4_exact_partition", rot_ok and lut_ok, {"ptx_imms_hex": {k: hex(v) for k, v in luts.items()}})

    # 4.2 Real-multiplier P>=3 obstruction vs zero-multiplier dyadic P*=4 carrier
    r_d4 = q(15, 16)  # 1 - 2^{-4}
    # Check real multiplier obstruction for both +r and -r
    real_pos_amps = {P: q(1) / (q(1) - r_d4**P) ** 2 for P in range(1, 9)}
    real_neg_amps = {P: q(1) / (q(1) - (-r_d4) ** P) ** 2 for P in range(1, 9)}
    real_obstr_ok = all(real_pos_amps[1] > real_pos_amps[P] for P in range(2, 9)) and all(
        real_neg_amps[2] > real_neg_amps[P] for P in range(3, 9)
    )

    # Dyadic P*=4 carrier lambda = i * r (exact shift-sub-swap, ZERO multipliers)
    def quad_amp_sq(r_val: Q, P: int) -> Q:
        lam = qi(q(0), r_val)
        denom = qi_sub(qi(1, 0), qi_pow(lam, P))
        return q(1) / qi_norm2(denom)

    amps_s4 = {P: quad_amp_sq(r_d4, P) for P in range(1, 17)}
    p4_global_max_s4 = all(amps_s4[4] > amps_s4[P] for P in range(1, 17) if P != 4)
    ratio_4_vs_2_s4 = amps_s4[4] / amps_s4[2]

    r_d5 = q(31, 32)  # 1 - 2^{-5}
    ratio_4_vs_2_s5 = quad_amp_sq(r_d5, 4) / quad_amp_sq(r_d5, 2)

    # Exact rational control of Opus Strike 4 Qual. 5: P*=6, r=1/2 -> |z+(1)|^2 = 4/3 > 4096/3969 = |z+(6)|^2
    # Since cos(pi/3) = 1/2, |1 - r e^{i pi/3}|^2 = 1 - r + r^2 = 3/4 at r=1/2
    amp1_p6 = q(1) / (q(1) - q(1, 2) + q(1, 4))
    amp6_p6 = q(1) / (q(1) - q(1, 2) ** 6) ** 2
    ora.check(
        sec,
        "dyadic_p4_breaks_real_obstruction_and_p6_control",
        real_obstr_ok
        and p4_global_max_s4
        and ratio_4_vs_2_s4 == q(65536, 961)
        and ratio_4_vs_2_s5 == q(1048576, 3969)
        and amp1_p6 == q(4, 3)
        and amp6_p6 == q(4096, 3969)
        and amp1_p6 > amp6_p6,
        {
            "s4_P4_over_P2_power": fmt_q(ratio_4_vs_2_s4),
            "s5_P4_over_P2_power": fmt_q(ratio_4_vs_2_s5),
            "p6_r_half_amp1_sq": fmt_q(amp1_p6),
            "p6_r_half_amp6_sq": fmt_q(amp6_p6),
        },
    )

    # 4.3 EIM-1 TBR-8 8-subslot bitwise quadrature demodulation vs blind popcount
    def tbr8_quad_power(byte_val: int) -> tuple[int, int]:
        re_acc = (byte_val & 0x11).bit_count() - (byte_val & 0x44).bit_count()
        im_acc = (byte_val & 0x22).bit_count() - (byte_val & 0x88).bit_count()
        return (byte_val.bit_count(), re_acc * re_acc + im_acc * im_acc)

    pop_p4, pwr_p4 = tbr8_quad_power(0x11)  # subslots 0, 4 (period 4)
    pop_p2, pwr_p2 = tbr8_quad_power(0x55)  # subslots 0, 2, 4, 6 (period 2 antiphase)
    ora.check(
        sec,
        "eim1_tbr8_quadrature_demod_vs_blind_popcount",
        pop_p4 == 2 and pwr_p4 == 4 and pop_p2 == 4 and pwr_p2 == 0,
        {"byte_0x11": {"pop": pop_p4, "p4_power": pwr_p4}, "byte_0x55": {"pop": pop_p2, "p4_power": pwr_p2}},
    )

    # 4.4 Universal Mod-8 Product-Sphere Quantization Parity Law + Opus Qual 1 exact fraction diff
    brief_frac_diff = q(3, 64516) - q(465, 10000000)
    # Odd L=127: d0=4 attains exact midpoint x=(1/2,1/2,1/2,1/2) on S^3, while d0=2,3,8 blocked mod 8
    odd_L = 127
    s3_odd_coords = [q(1, 2)] * 4
    s3_odd_scaled_2L = [int(2 * odd_L * c) for c in s3_odd_coords]  # [127,127,127,127] all odd
    # Even L=128: d0=4 blocked (4 != 0 mod 8), while d0=8 (S^7) ATTAINS exact midpoint via 8 odd squares
    even_L = 128
    s7_even_odds = [255, 21, 7, 3, 3, 1, 1, 1]
    s7_sum_sq = sum(k * k for k in s7_even_odds)
    parity_blocked_odd = [d0 for d0 in range(1, 9) if (d0 % 8) != ((4 * odd_L * odd_L) % 8)]
    parity_blocked_even = [d0 for d0 in range(1, 9) if (d0 % 8) != ((4 * even_L * even_L) % 8)]
    ora.check(
        sec,
        "universal_mod8_product_sphere_parity_law",
        brief_frac_diff == q(3, 32258000000)
        and sum(k * k for k in s3_odd_scaled_2L) == 4 * odd_L * odd_L
        and all((k & 1) == 1 for k in s3_odd_scaled_2L)
        and s7_sum_sq == 4 * even_L * even_L
        and all((k & 1) == 1 for k in s7_even_odds)
        and (3 in parity_blocked_odd and 4 not in parity_blocked_odd)
        and (3 in parity_blocked_even and 4 in parity_blocked_even and 8 not in parity_blocked_even),
        {
            "brief_3_64516_minus_465e_7": fmt_q(brief_frac_diff),
            "odd_L127_blocked_dims": parity_blocked_odd,
            "even_L128_blocked_dims": parity_blocked_even,
            "s7_even_L128_witness": s7_even_odds,
        },
    )


# ---------------------------------------------------------------------------
# Seam 5: Master Unification — Complement-Survival Law (6 Obstructions)
# ---------------------------------------------------------------------------
def verify_seam5_master_unification(ora: Oracle) -> None:
    sec = "seam5_master_complement_survival"

    # 5.1 D4 8x8 A_2 signed orbit vector invisible to 64->10 orbit quotient vs 528 lossless blocks
    def d4_orbit_of(r: int, c: int) -> list[tuple[tuple[int, int], int]]:
        # (coord, det_sign): 4 rotations (+1), 4 reflections (-1)
        rot_pts = [(r, c), (c, 7 - r), (7 - r, 7 - c), (7 - c, r)]
        ref_pts = [(c, r), (r, 7 - c), (7 - c, 7 - r), (7 - r, c)]
        return [(pt, 1) for pt in rot_pts] + [(pt, -1) for pt in ref_pts]

    v_a2 = [q(0)] * 64
    for (r, c), sgn in d4_orbit_of(0, 1):
        v_a2[8 * r + c] += q(sgn)
    norm2_a2 = dot_q(v_a2, v_a2)
    # Orbit sum (A1 projection) vanishes identically on every orbit!
    orbit_sum = sum(v_a2, q(0))
    blocks_528 = 10 * 10 + 6 * 6 + 6 * 6 + 10 * 10 + 16 * 16
    ora.check(
        sec,
        "d4_a2_orbit_erasure_vs_528_blocks",
        norm2_a2 == q(8) and orbit_sum == q(0) and blocks_528 == 528,
        {"a2_norm2": fmt_q(norm2_a2), "orbit_sum": fmt_q(orbit_sum), "lossless_dim": blocks_528},
    )

    # 5.2 moment_two_sided_blind vs moment_rightCovariant chirality separation
    X = [[q(1), q(2)], [q(0), q(1)], [q(1), q(1)]]
    R_mir = [[q(1), q(0)], [q(0), q(-1)]]
    X_mir = mat_mul_q(X, mat_T_q(R_mir))
    # Gram X X^T is blind
    G_orig = mat_mul_q(X, mat_T_q(X))
    G_mir = mat_mul_q(X_mir, mat_T_q(X_mir))
    # Two-sided equivariant M = X^T X is blind
    M2_orig = mat_mul_q(mat_T_q(X), X)
    M2_mir = mat_mul_q(mat_T_q(X_mir), X_mir)
    # One-sided covariant M = W^T X with invariant W = [e_1, e_2] flips det +1 -> -1
    W_inv = [[q(1), q(0)], [q(0), q(1)], [q(0), q(0)]]
    M1_orig = mat_mul_q(mat_T_q(W_inv), X)
    M1_mir = mat_mul_q(mat_T_q(W_inv), X_mir)
    ora.check(
        sec,
        "chirality_two_sided_blind_vs_one_sided_flip",
        G_orig == G_mir
        and det2_q(M2_orig) == det2_q(M2_mir) == q(3)
        and det2_q(M1_orig) == q(1)
        and det2_q(M1_mir) == q(-1),
        {
            "det_two_sided_orig": fmt_q(det2_q(M2_orig)),
            "det_two_sided_mir": fmt_q(det2_q(M2_mir)),
            "det_one_sided_orig": fmt_q(det2_q(M1_orig)),
            "det_one_sided_mir": fmt_q(det2_q(M1_mir)),
        },
    )

    # 5.3 nrdxp prefix_omission_paradox + T3 future-pullback separation (exact log2 via powers of 2)
    # Uniform over (X, S) in {0,1}^2: A1=S, O1=X^S, A2=S.
    # For dyadic uniform distributions of size 2^k, H(V) in bits is exact integer/rational!
    def exact_bits_entropy(counts: dict[Any, int], total: int) -> Q:
        # Exact when every nonzero p = c/total is a power of 2 (here total=4, c in {1,2,4})
        h = q(0)
        for c in counts.values():
            if c == 0:
                continue
            ratio = Fraction(total, c)
            if ratio.denominator != 1 or (ratio.numerator & (ratio.numerator - 1)) != 0:
                raise ValueError("non-dyadic probability in exact bit check")
            bits = ratio.numerator.bit_length() - 1
            h += Fraction(c, total) * bits
        return h

    rows = [(x, s, s, x ^ s, s) for x in (0, 1) for s in (0, 1)]  # (X, S, A1, O1, A2)

    def count_proj(idxs: tuple[int, ...]) -> dict[tuple[int, ...], int]:
        d: dict[tuple[int, ...], int] = {}
        for r in rows:
            k = tuple(r[i] for i in idxs)
            d[k] = d.get(k, 0) + 1
        return d

    H = lambda idxs: exact_bits_entropy(count_proj(idxs), 4)
    # I(X; A2 | A1, O1) = H(X, A1, O1) + H(A2, A1, O1) - H(X, A2, A1, O1) - H(A1, O1)
    I_full = H((0, 2, 3)) + H((4, 2, 3)) - H((0, 4, 2, 3)) - H((2, 3))
    # I(X; A2 | O1) = H(X, O1) + H(A2, O1) - H(X, A2, O1) - H(O1)
    I_omitted = H((0, 3)) + H((4, 3)) - H((0, 4, 3)) - H((3,))
    # T3 dynamic pullback: I(X; S) = 0 now, yet I(X; S, O1) = 1 bit after O1 arrives
    I_now = H((0,)) + H((1,)) - H((0, 1))
    I_future = H((0,)) + H((1, 3)) - H((0, 1, 3))
    ora.check(
        sec,
        "nrdxp_prefix_omission_and_t3_pullback_exact_bits",
        I_full == q(0) and I_omitted == q(1) and I_now == q(0) and I_future == q(1),
        {
            "I_X_A2_given_A1_O1_bits": fmt_q(I_full),
            "I_X_A2_given_O1_phantom_bits": fmt_q(I_omitted),
            "I_X_S_present_bits": fmt_q(I_now),
            "I_X_S_O1_future_bits": fmt_q(I_future),
        },
    )

    # 5.4 PRH factorized kernel (I-P)KP = 0 with strict gap 1/4 yet 100% task erasure
    alpha, beta = q(1, 2), q(3, 4)
    ab_states = [(1, 1), (1, -1), (-1, 1), (-1, -1)]
    K_prh = [
        [(q(1) + alpha * a1 * a2) * (q(1) + beta * b1 * b2) / q(4) for a2, b2 in ab_states]
        for a1, b1 in ab_states
    ]
    vec_a = [q(a) for a, _ in ab_states]
    vec_b = [q(b) for _, b in ab_states]
    Ka = mat_vec_q(K_prh, vec_a)
    Kb = mat_vec_q(K_prh, vec_b)
    # P averages over b -> sends (a,b) to mean over b at fixed a
    P_avg = [[q(1, 2) if a1 == a2 else q(0) for a2, _ in ab_states] for a1, _ in ab_states]
    I_minus_P = mat_add_q(eye_q(4), mat_scale_q(q(-1), P_avg))
    off_blk = mat_mul_q(mat_mul_q(I_minus_P, K_prh), P_avg)
    zero_4 = [[q(0)] * 4 for _ in range(4)]
    ora.check(
        sec,
        "prh_strict_gap_zero_offblock_task_erasure",
        off_blk == zero_4
        and Ka == [alpha * x for x in vec_a]
        and Kb == [beta * x for x in vec_b]
        and (beta - alpha) == q(1, 4)
        and dot_q(vec_a, vec_b) == q(0),
        {"eig_task_a": fmt_q(alpha), "eig_nuisance_b": fmt_q(beta), "gap": fmt_q(beta - alpha)},
    )

    # 5.5 Dory 72 KiB qualification: linear MSE=1 vs conditional entropy=0 on X = a*b
    # Best affine predictor c0 + c1*a + c2*b on uniform {+-1}^2 has c0=c1=c2=0 -> MSE=1
    lin_mse = sum(((q(a * b) - q(0)) ** 2 for a, b in ab_states), q(0)) / q(4)
    H_X_given_ab = exact_bits_entropy({(a, b, a * b): 1 for a, b in ab_states}, 4) - exact_bits_entropy(
        {(a, b): 1 for a, b in ab_states}, 4
    )
    ora.check(
        sec,
        "linear_residual_ne_shannon_entropy",
        lin_mse == q(1) and H_X_given_ab == q(0),
        {"best_linear_mse": fmt_q(lin_mse), "cond_entropy_bits": fmt_q(H_X_given_ab)},
    )

    # 5.6 Round 2 protected-state budget |Q/E_H| on 12-delay + parity at q=1/2
    def horizon_half(span_L: int) -> int:
        d = span_L
        steps = 0
        while d > 0:
            d //= 2
            steps += 1
        return steps

    H_a8 = horizon_half(255)
    H_q15 = horizon_half(65535)
    # 12-symbol delay + 1 parity bit: states differing in delay slots > H_rem merge; remaining delay = max(0, 12-H)
    prot_bits_a8 = max(0, 12 - H_a8) + 1
    prot_bits_q15 = max(0, 12 - H_q15) + 1
    ora.check(
        sec,
        "protected_state_budget_a8_vs_q115",
        H_a8 == 8 and prot_bits_a8 == 5 and H_q15 == 16 and prot_bits_q15 == 1,
        {"A8_H": H_a8, "A8_protected_bits": prot_bits_a8, "Q115_H": H_q15, "Q115_protected_bits": prot_bits_q15},
    )


# ---------------------------------------------------------------------------
# Seam 6: OPUS56_LAPLACIAN_PRECESSION_RECEIPT Qualifications 1, 2, 4, 7, 9
# ---------------------------------------------------------------------------
def verify_seam6_laplacian_precession_quals(ora: Oracle) -> None:
    sec = "seam6_laplacian_precession_qualifications"

    # 6.1 Qual 1: Fixed-field meridian trap vs moving-field escape H(t) = s'(t) at gamma=0, alpha=1
    s = [q(1, 3), q(2, 3), q(2, 3)]
    sp = [q(-4, 5), q(1, 5), q(1, 5)]  # check s . sp = (-4 + 2 + 2)/15 = 0!
    rhs_llg = [-x for x in cross3_q(s, cross3_q(s, sp))]
    # Fixed field H = e3, s in xz-plane (sy=0): -s x (s x e3) has y-component 0
    s_mer = [q(3, 5), q(0), q(4, 5)]
    e3 = [q(0), q(0), q(1)]
    rhs_mer = [-x for x in cross3_q(s_mer, cross3_q(s_mer, e3))]
    ora.check(
        sec,
        "qual1_moving_field_escapes_zero_precession",
        dot_q(s, s) == q(1) and dot_q(s, sp) == q(0) and rhs_llg == sp and rhs_mer[1] == q(0),
        {"moving_field_match": True, "meridian_sy_dot": fmt_q(rhs_mer[1])},
    )

    # 6.2 Qual 2: Implicit midpoint escape at alpha=1, h=4, H=e3 from -e3 to e1
    s0 = [q(0), q(0), q(-1)]
    s1 = [q(1), q(0), q(0)]
    m_mid = [(s0[i] + s1[i]) / q(2) for i in range(3)]
    reg_factor = q(1) + (q(4) * q(1) / q(2)) * dot_q(m_mid, e3)
    rhs_imp = [q(-4) * x for x in cross3_q(m_mid, cross3_q(m_mid, e3))]
    lhs_imp = [s1[i] - s0[i] for i in range(3)]
    ora.check(
        sec,
        "qual2_implicit_midpoint_escape_south_to_equator",
        reg_factor == q(0) and lhs_imp == rhs_imp and dot_q(s0, s0) == q(1) and dot_q(s1, s1) == q(1),
        {"regularity_factor": fmt_q(reg_factor), "s1_minus_s0": [fmt_q(x) for x in lhs_imp]},
    )

    # 6.3 Qual 4 & 7: 9-pt Laplacian O(k^4) isotropy, O(k^6) obstruction, Euler ceiling tau <= 3/8
    wo, wd = q(2, 3), q(1, 6)
    # Taylor coefficients of 2*wo*(cos kx + cos ky - 2) + 4*wd*(cos kx cos ky - 1)
    # Degree 2: -(wo + 2*wd) (kx^2 + ky^2)
    c2 = -(wo + q(2) * wd)
    # Degree 4: (wo/12 + wd/6)(kx^4 + ky^4) + wd * kx^2 ky^2
    c40 = wo / q(12) + wd / q(6)
    c22 = wd
    # Degree 6: -(wo/360 + wd/180)(kx^6 + ky^6) - (wd/12)(kx^4 ky^2 + kx^2 ky^4)
    c60 = -(wo / q(360) + wd / q(180))
    c42 = -(wd / q(12))
    # Symbol at stripe (pi, 0): -4*wo - 8*wd = -4; at checkerboard (pi, pi): -8*wo = -16/3
    sym_pi_0 = q(-4) * wo - q(8) * wd
    sym_pi_pi = q(-8) * wo
    tau_max = q(2) / (-sym_pi_pi)
    # Corner-only stencil (wo=0, wd=1/2) leaves checkerboard (pi, pi) undamped (0)
    corner_checkerboard = q(-8) * q(0) + q(4) * q(1, 2) * (q(-1) * q(-1) - q(1))
    ora.check(
        sec,
        "qual4_qual7_ninept_isotropy_deg6_obstruction_euler_bound",
        c2 == q(-1)
        and c40 == q(1, 12)
        and c22 == q(1, 6)
        and c22 == q(2) * c40
        and c60 == q(-1, 360)
        and c42 == q(-1, 72)
        and c42 != q(3) * c60
        and sym_pi_0 == q(-4)
        and sym_pi_pi == q(-16, 3)
        and corner_checkerboard == q(0)
        and tau_max == q(3, 8),
        {
            "c40": fmt_q(c40),
            "c22": fmt_q(c22),
            "c60": fmt_q(c60),
            "c42": fmt_q(c42),
            "c42_over_c60": fmt_q(c42 / c60),
            "sym_pi_0": fmt_q(sym_pi_0),
            "sym_pi_pi": fmt_q(sym_pi_pi),
            "euler_tau_max": fmt_q(tau_max),
        },
    )

    # 6.4 Qual 9: Carrier-demodulation second difference carries exact drift -i sin(w) (Psi_{t+1}-Psi_{t-1})
    cw, sw = q(3, 5), q(4, 5)
    e_pos = qi(cw, sw)
    e_neg = qi(cw, -sw)
    Psi_prev, Psi_curr, Psi_next = qi(q(2), q(-1)), qi(q(5), q(3)), qi(q(-4), q(7))
    # psi_t = Psi_t e^{-i w t}, multiply by e^{i w t}:
    # e^{iwt}(psi_{t+1} - 2 psi_t + psi_{t-1}) = Psi_{t+1} e^{-iw} - 2 Psi_t + Psi_{t-1} e^{iw}
    lhs_d2 = qi_add(qi_sub(qi_mul(Psi_next, e_neg), (q(2) * Psi_curr[0], q(2) * Psi_curr[1])), qi_mul(Psi_prev, e_pos))
    curv = qi_add(qi_sub(Psi_next, (q(2) * Psi_curr[0], q(2) * Psi_curr[1])), Psi_prev)
    drift = qi_sub(Psi_next, Psi_prev)
    term_curv = (cw * curv[0], cw * curv[1])
    term_drift = qi_mul(qi(q(0), -sw), drift)
    term_shift = (q(2) * (cw - q(1)) * Psi_curr[0], q(2) * (cw - q(1)) * Psi_curr[1])
    rhs_d2 = qi_add(qi_add(term_curv, term_drift), term_shift)
    ora.check(
        sec,
        "qual9_carrier_demod_second_diff_drift_exact",
        lhs_d2 == rhs_d2 and term_drift != qi(0, 0),
        {
            "lhs": [fmt_q(lhs_d2[0]), fmt_q(lhs_d2[1])],
            "drift_term": [fmt_q(term_drift[0]), fmt_q(term_drift[1])],
        },
    )


# ---------------------------------------------------------------------------
# Seam 7: Wave-1b SOP-27 Bedrocks x Round-2 Astra Ultra Cross-Weave
# ---------------------------------------------------------------------------
def verify_seam7_wave1b_round2_sop27_braid(ora: Oracle) -> None:
    sec = "seam7_wave1b_round2_sop27_braid"

    # 7.1 Crystallographic restriction on GL(2, Z) / O(2, Z) + Eisenstein M3 + dyadic deadzone vs floor horizon
    # O(2, Z) element J = [[0, -1], [1, 0]] has order 4; SL(2, Z) Eisenstein M3 = [[0, -1], [1, -1]] has order 3
    J_o2 = [[q(0), q(-1)], [q(1), q(0)]]
    M3_sl2 = [[q(0), q(-1)], [q(1), q(-1)]]
    J2 = mat_mul_q(J_o2, J_o2)
    J4 = mat_mul_q(J2, J2)
    M3_2 = mat_mul_q(M3_sl2, M3_sl2)
    M3_3 = mat_mul_q(M3_2, M3_sl2)

    # Dyadic right-shift deadzone: for y=15, s=4, y - (y >> 4) == 15 (sticks!)
    # Repaired floor contraction d_{j+1} = floor((15/16) d_j) on A8 span L=254 -> H=53, on Q1.15 L=65535 -> H=139
    def floor_horizon(L_span: int, num: int, den: int) -> int:
        d = L_span
        h = 0
        while d > 0:
            d = (d * num) // den
            h += 1
        return h

    deadzone_sticks = (15 - (15 >> 4)) == 15
    H_a8_15_16 = floor_horizon(254, 15, 16)
    H_q15_15_16 = floor_horizon(65535, 15, 16)
    # On 12-delay + parity: at q=15/16, H_a8=53 >= 12 -> only 1 protected bit needed even on A8!
    prot_a8_15_16 = max(0, 12 - H_a8_15_16) + 1
    # Tied-write cancellation check (Round 2 R2): x' = a x + (1 - a) v has fixed point v for ALL phases a with |a|<1
    v_fix = qi(q(7, 3), q(-2, 5))
    a_res = qi(q(0), q(15, 16))
    a_anti = qi(q(-15, 16), q(0))
    tied_res = qi_add(qi_mul(a_res, v_fix), qi_mul(qi_sub(qi(1, 0), a_res), v_fix))
    tied_anti = qi_add(qi_mul(a_anti, v_fix), qi_mul(qi_sub(qi(1, 0), a_anti), v_fix))
    ora.check(
        sec,
        "crystallographic_o2_sl2_and_dyadic_horizon_tied_cancel",
        J2 != eye_q(2)
        and J4 == eye_q(2)
        and M3_2 != eye_q(2)
        and M3_3 == eye_q(2)
        and deadzone_sticks
        and H_a8_15_16 == 53
        and H_q15_15_16 == 139
        and prot_a8_15_16 == 1
        and tied_res == v_fix
        and tied_anti == v_fix,
        {
            "ord_J_O2Z": 4,
            "ord_M3_SL2Z": 3,
            "H_a8_q15_16": H_a8_15_16,
            "H_q115_q15_16": H_q15_15_16,
            "prot_bits_a8_12delay": prot_a8_15_16,
            "tied_write_selectivity": "1",
        },
    )

    # 7.2 Mod-8 integer gap distance: even-L gives gap=3 on S^2 and gap=4 on S^3 (vs 1 on odd-L)
    # Practical impact check: at L=127 S^2 relative saving is 1/1527 (<0.07%), at L=2 S^3 saving >= 1/9 (11.1%)
    def mod8_min_gap(d0: int, L_val: int) -> int:
        r = (d0 - 4 * L_val * L_val) % 8
        return min(r, (8 - r) % 8)

    gap_s2_odd = mod8_min_gap(3, 127)
    gap_s2_even = mod8_min_gap(3, 128)
    gap_s3_odd = mod8_min_gap(4, 127)
    gap_s3_even = mod8_min_gap(4, 2)
    rel_save_l127_s2 = q(1, 3 * 509)
    # For even L=2 on S^3 (d0=4): sum (2k_j+1)^2 = 4(mod 8), 4L^2 = 16 -> |S - 16| >= 4 -> (4L+1) sum t_j >= 4 -> sum t_j >= 4/9
    rel_save_l2_s3 = q(4, 9) / q(4)
    ora.check(
        sec,
        "mod8_gap_distance_and_bitwidth_scaling_honesty",
        gap_s2_odd == 1
        and gap_s2_even == 3
        and gap_s3_odd == 0
        and gap_s3_even == 4
        and rel_save_l127_s2 == q(1, 1527)
        and rel_save_l2_s3 == q(1, 9),
        {
            "gap_s2_odd": gap_s2_odd,
            "gap_s2_even": gap_s2_even,
            "gap_s3_odd": gap_s3_odd,
            "gap_s3_even": gap_s3_even,
            "rel_save_L127_S2": fmt_q(rel_save_l127_s2),
            "rel_save_L2_S3": fmt_q(rel_save_l2_s3),
        },
    )

    # 7.3 Aligned WY 2^64 state conditioning vs linear triangular kappa_inf(T_64) + 3-real-factor theorem (R1)
    # Repeated H(e1; 1/2, 0) n=64 times: state diag(2^-64, 1) -> kappa_2 = 2^64;
    # Triangular T_64 has T_{i,j} = -(1/2)(1/2) (1/2)^{i-j-1} = -(1/2)^{i-j+1} for i>j, T_{ii}=1/2.
    # Row 63 (0-indexed) L1 norm = 1/2 + sum_{k=1}^{63} (1/2)^{k+1} = 1 - 2^{-64}; T^{-1} has diag 2, subdiag 1 -> row L1 = 2 + 63 = 65!
    # Wait: T^{-1} = diag(2,...,2) + strictly_lower(ones), so ||T^{-1}||_inf = 2 + 63 = 65, ||T||_inf = 1 - 2^{-64}!
    n_wy = 64
    kappa_state_64 = q(2**n_wy)
    t_inf_norm = q(1, 2) + sum((q(1, 2) ** (k + 1) for k in range(1, n_wy)), q(0))
    t_inv_inf_norm = q(2) + q(n_wy - 1)
    kappa_inf_T_64 = t_inf_norm * t_inv_inf_norm
    # Exact 3-real-factor realization (Round 2 R1): C G F = r R_phi at r=1/2, (cos,sin)=(-7/25, 24/25)
    r_3 = q(1, 2)
    F_3 = [[q(-1, 2), q(0)], [q(0), q(1)]]
    G_3 = [[q(1), q(0)], [q(0), q(1, 2)]]
    v_ref = [q(3, 5), q(4, 5)]
    C_3 = mat_add_q(eye_q(2), mat_scale_q(q(-2), outer_q(v_ref, v_ref)))  # I - 2 v v^T
    R_phi = [[q(-7, 25), q(-24, 25)], [q(24, 25), q(-7, 25)]]
    prod_CGF = mat_mul_q(C_3, mat_mul_q(G_3, F_3))
    target_rR = mat_scale_q(r_3, R_phi)
    ora.check(
        sec,
        "wy_2pow64_state_vs_linear_T_and_3factor_realization",
        kappa_state_64 == q(1 << 64)
        and t_inf_norm == q((1 << 64) - 1, 1 << 64)
        and t_inv_inf_norm == q(65)
        and kappa_inf_T_64 < q(65)
        and prod_CGF == target_rR
        and mat_mul_q(C_3, C_3) == eye_q(2),
        {
            "kappa2_state_P64": str(1 << 64),
            "kappa_inf_T64_lt": "65",
            "kappa_inf_T64": fmt_q(kappa_inf_T_64),
            "three_real_factors_exact": True,
        },
    )

    # 7.4 Two-phase eventual contraction horizon on S^2 extending Round 2 |Q/E_H| past 25/16 expansion
    # At r=1/2, w=+-2 (z=-3/5): step 1 expands chord by 5/4 to w=+-1 (z=0), then cap z>=0 contracts by q0 = 2r/(1+r^2) = 4/5!
    q0_cap = (q(2) * q(1, 2)) / (q(1) + q(1, 4))  # 4/5
    H_cap_a8 = floor_horizon(254, 4, 5)
    H_eventual_z_m3_5 = 1 + H_cap_a8
    # Unstable south pole fixed point z=-1 has tangent gain 1/r = 2 > 1 (H = infinity)
    south_gain = q(1) / q(1, 2)
    ora.check(
        sec,
        "pcs_two_phase_eventual_horizon_and_pole_obstruction",
        q0_cap == q(4, 5) and H_cap_a8 == 21 and H_eventual_z_m3_5 == 22 and south_gain == q(2),
        {
            "q0_hemisphere": fmt_q(q0_cap),
            "K_reentry_from_w2": 1,
            "H_cap_A8": H_cap_a8,
            "H_eventual_total": H_eventual_z_m3_5,
            "south_pole_tangent_gain": fmt_q(south_gain),
        },
    )

    # 7.5 Dual Schur-Complement Braid: Posterior Schur Scatter R = F^T W (I - P) F on XOR dock & T3 pullback
    # Uniform 4 states (e1, e2) in {+-1}^2, target X = 1_{e1*e2 == 1}; dock Z = e1 (drops e2).
    # Posterior rows F (4x2): state (++): (1,0), (+-): (0,1), (-+): (0,1), (--): (1,0)
    # Code bin indicator M (4x2): bin +1 = {++, +-}, bin -1 = {-+, --}. W = (1/4) I_4.
    W_4 = mat_scale_q(q(1, 4), eye_q(4))
    M_xor = [[q(1), q(0)], [q(1), q(0)], [q(0), q(1)], [q(0), q(1)]]
    F_xor = [[q(1), q(0)], [q(0), q(1)], [q(0), q(1)], [q(1), q(0)]]
    MtWM = mat_mul_q(mat_T_q(M_xor), mat_mul_q(W_4, M_xor))  # (1/2) I_2
    P_bin = mat_mul_q(M_xor, mat_mul_q(inv2_q(MtWM), mat_mul_q(mat_T_q(M_xor), W_4)))
    I_m_P = mat_add_q(eye_q(4), mat_scale_q(q(-1), P_bin))
    R_scatter = mat_mul_q(mat_T_q(F_xor), mat_mul_q(W_4, mat_mul_q(I_m_P, F_xor)))
    B2_xor = R_scatter[0][0] + R_scatter[1][1]
    m0_xor = q(1, 2)  # bin mean posterior is (1/2, 1/2)
    upper_xor = B2_xor / m0_xor
    # Exact rational proof of B2 = 1/2 <= ln 2 <= 1 = B2/m0 via 271/100 < e < 272/100:
    # exp(1/2) < 2 <=> e < 4 (272/100 < 4); 2 < exp(1) <=> 2 < e (2 < 271/100)!
    # Even tighter: verify e bounds from exact Taylor partial sums S_10 < e < S_10 + 1/(10*10!)!
    fact = 1
    e_lo = q(1)
    for k in range(1, 11):
        fact *= k
        e_lo += q(1, fact)
    e_hi = e_lo + q(1, 10 * fact)
    sandwich_ok = (e_hi < q(4)) and (q(2) < e_lo)  # implies 1/2 < ln 2 < 1 identically!

    # Bilinear lifted dock Z_bil = e1*e2 groups {++, --} and {+-, -+} -> R_bil == 0 identically!
    M_bil = [[q(1), q(0)], [q(0), q(1)], [q(0), q(1)], [q(1), q(0)]]
    MtWM_b = mat_mul_q(mat_T_q(M_bil), mat_mul_q(W_4, M_bil))
    P_bil = mat_mul_q(M_bil, mat_mul_q(inv2_q(MtWM_b), mat_mul_q(mat_T_q(M_bil), W_4)))
    R_bil = mat_mul_q(mat_T_q(F_xor), mat_mul_q(W_4, mat_mul_q(mat_add_q(eye_q(4), mat_scale_q(q(-1), P_bil)), F_xor)))
    zero_2 = [[q(0), q(0)], [q(0), q(0)]]

    # T3 pullback audit on mask S: before O1=X^S arrives, present posterior row is (1/2, 1/2) for both S=0,1 -> R_present=0;
    # pullback posterior rows over (S, O1) give exact F_xor rows above -> dropping S merges S=0,1 at O1=0 -> B2_pullback = 1/2 > 0!
    F_present = [[q(1, 2), q(1, 2)], [q(1, 2), q(1, 2)]]
    M_drop_S = [[q(1)], [q(1)]]
    W_2 = mat_scale_q(q(1, 2), eye_q(2))
    # P_const = (1/2) ones(2,2)
    P_const = [[q(1, 2), q(1, 2)], [q(1, 2), q(1, 2)]]
    R_present = mat_mul_q(mat_T_q(F_present), mat_mul_q(W_2, mat_mul_q(mat_add_q(eye_q(2), mat_scale_q(q(-1), P_const)), F_present)))

    ora.check(
        sec,
        "dual_schur_posterior_scatter_xor_and_t3_pullback",
        R_scatter == [[q(1, 4), q(-1, 4)], [q(-1, 4), q(1, 4)]]
        and B2_xor == q(1, 2)
        and upper_xor == q(1)
        and sandwich_ok
        and R_bil == zero_2
        and R_present == zero_2,
        {
            "B2_xor_drop_e2": fmt_q(B2_xor),
            "B2_over_m0": fmt_q(upper_xor),
            "sandwich_exact_proven": "1/2 < ln(2) < 1",
            "R_bilinear_lifted": "0",
            "R_present_before_O1": "0",
            "B2_future_pullback": fmt_q(B2_xor),
        },
    )


# ---------------------------------------------------------------------------
# Seam 8: Wave-2 Dory Stage-1B SOP-27 Surprises x Round 3 PR-CW-TE x Nanbeige
# ---------------------------------------------------------------------------
def verify_seam8_dory_stage1b_sop27_wave2(ora: Oracle) -> None:
    sec = "seam8_dory_stage1b_sop27_wave2"

    # 8.1 H200 8K last_loop AR flip 7.03% -> 8.59% is literally 9/128 -> 11/128 (+2 tokens, z^2 = 64/295 < 1/4)
    p1 = q(9, 128)
    p2 = q(11, 128)
    p_pool = (p1 + p2) / q(2)  # 10/128 = 5/64
    var_diff = p_pool * (q(1) - p_pool) * q(2, 128)
    z_sq = (p2 - p1) ** 2 / var_diff
    ora.check(
        sec,
        "stage1b_8k_flip_9_vs_11_of_128_noise_floor",
        p1 == q(9, 128)
        and p2 == q(11, 128)
        and p_pool == q(5, 64)
        and z_sq == q(64, 295)
        and z_sq < q(1, 4),
        {
            "before_frac": fmt_q(p1),
            "after_frac": fmt_q(p2),
            "delta_tokens_of_128": 2,
            "two_prop_z_sq": fmt_q(z_sq),
        },
    )

    # 8.2 MTP-4 attention-free h_t bottleneck vs Protected-Core copy + RTX 3080 break-even E[L]
    # Measured RTX 3080 E2E: M1=5306/100 tok/s; L3=4375/100 at E[L]=1626/1000; L4=3819/100 at E[L]=1623/1000
    t_m1, t_l3, t_l4 = q(5306, 100), q(4375, 100), q(3819, 100)
    el_l3, el_l4 = q(1626, 1000), q(1623, 1000)
    breakeven_l3 = (t_m1 / t_l3) * el_l3  # ~1.972 > 1.626
    breakeven_l4 = (t_m1 / t_l4) * el_l4  # ~2.255 > 1.623
    # In-dist neb_math marginals p1..4 = [904, 789, 717, 598]/1000: independent chain product > 3.43 > breakeven_l4
    pm = [q(904, 1000), q(789, 1000), q(717, 1000), q(598, 1000)]
    indep_el4 = q(1) + pm[0] + pm[0] * pm[1] + pm[0] * pm[1] * pm[2] + pm[0] * pm[1] * pm[2] * pm[3]
    # Exact information obstruction: 2-bit protected context (c0, c1) in {0,1}^2, h_t = c0 only, target X = c1
    # Dropping c1 (attention-free MLP reading only h_t) yields Posterior Schur Scatter B2 = 1/2 (1 bit lost),
    # whereas Protected-Core-reading drafter (Dflash2 / k=1 loop) reading (c0, c1) yields R = 0 (0 bits lost)!
    W_4 = mat_scale_q(q(1, 4), eye_q(4))
    F_copy = [[q(1), q(0)], [q(0), q(1)], [q(1), q(0)], [q(0), q(1)]]  # target c1 on (00,01,10,11)
    M_ht_only = [[q(1), q(0)], [q(1), q(0)], [q(0), q(1)], [q(0), q(1)]]  # bins by c0 only
    MtWM = mat_mul_q(mat_T_q(M_ht_only), mat_mul_q(W_4, M_ht_only))
    P_ht = mat_mul_q(M_ht_only, mat_mul_q(inv2_q(MtWM), mat_mul_q(mat_T_q(M_ht_only), W_4)))
    R_ht = mat_mul_q(mat_T_q(F_copy), mat_mul_q(W_4, mat_mul_q(mat_add_q(eye_q(4), mat_scale_q(q(-1), P_ht)), F_copy)))
    B2_ht_blind = R_ht[0][0] + R_ht[1][1]
    ora.check(
        sec,
        "mtp4_breakeven_and_protected_core_blindness",
        breakeven_l3 > el_l3
        and breakeven_l4 > el_l4
        and breakeven_l3 > q(197, 100)
        and breakeven_l4 > q(225, 100)
        and indep_el4 > q(343, 100)
        and indep_el4 > breakeven_l4
        and B2_ht_blind == q(1, 2),
        {
            "breakeven_EL_L3": fmt_q(breakeven_l3),
            "breakeven_EL_L4": fmt_q(breakeven_l4),
            "indep_EL4_neb_math": fmt_q(indep_el4),
            "B2_ht_only_copy_loss": fmt_q(B2_ht_blind),
        },
    )

    # 8.3 Equal-byte W8 ablation ledger exact sum = 3,049,760,000 B + Arm A/B <0.008% tie + depth-vs-terminal gain
    byte_ledger = [
        1104592896,  # core_w4
        817889280,   # embed_lm_head_w8
        70287360,    # extra_ablation_w8
        27555840,    # gdp_ab_proj_w8
        17664,       # gdp_alog_dtbias_fp32
        6291456,     # l26_v_proj_bf16
        330147840,   # loop_machinery_bf16
        383385600,   # mlp_down_pinned_w8
        233570304,   # mlp_down_w4
        2539520,     # norms_conv_bf16
        73482240,    # rec_attn_w8
    ]
    total_payload_bytes = sum(byte_ledger)
    # Non-W4 fraction already protected in BOTH arms: (total - core_w4 - mlp_down_w4) / total > 56%
    protected_bytes = total_payload_bytes - 1104592896 - 233570304
    arm_a_gm, arm_b_gm = q(75753, 10000), q(75759, 10000)
    rel_tie = (arm_b_gm - arm_a_gm) / arm_b_gm
    # Depth-damping vs undamped terminal gain: at q=4/5, K=12, even 10x early std (100x var) is damped below 1/2!
    early_damped_var = (q(4, 5) ** 24) * q(100)
    ora.check(
        sec,
        "equal_byte_w8_ledger_pareto_tail_and_depth_damping",
        total_payload_bytes == 3049760000
        and q(protected_bytes, total_payload_bytes) > q(56, 100)
        and rel_tie == q(2, 25253)
        and rel_tie < q(8, 100000)
        and early_damped_var < q(1, 2),
        {
            "equal_payload_bytes": total_payload_bytes,
            "protected_byte_frac_gt": "56/100",
            "arm_a_vs_b_rel_gap": fmt_q(rel_tie),
            "early_100x_var_after_12_steps_q4_5": fmt_q(early_damped_var),
        },
    )

    # 8.4 Pure-Q BF16 non-associativity (atomicAdd race) vs associative Z/2^32Z integer reduction
    def round_bf16_pos(x: Q) -> Q:
        # Exact round-half-to-even for positive dyadic/rational x into BF16 (7-bit mantissa -> 128 steps/octave)
        if x == 0:
            return q(0)
        # Find integer exponent e such that 2^e <= x < 2^(e+1)
        e = 0
        p2 = q(1)
        while p2 * q(2) <= x:
            p2 *= q(2)
            e += 1
        while p2 > x:
            p2 /= q(2)
            e -= 1
        ulp = p2 / q(128)  # 2^(e - 7)
        scaled = x / ulp
        quot, rem = divmod(scaled.numerator, scaled.denominator)
        twice_rem = 2 * rem
        if twice_rem > scaled.denominator or (twice_rem == scaled.denominator and (quot & 1)):
            quot += 1
        return quot * ulp

    bf_a, bf_b, bf_c = q(1), q(1, 256), q(1, 256)
    order1 = round_bf16_pos(round_bf16_pos(bf_a + bf_b) + bf_c)  # (1 + 1/256) + 1/256 -> 1
    order2 = round_bf16_pos(bf_a + round_bf16_pos(bf_b + bf_c))  # 1 + (1/256 + 1/256) -> 129/128
    # Fixed-point integer atomicAdd (scale = 256) is 100% invariant across all 6 permutations of (256, 1, 1)
    int_vals = [256, 1, 1]
    perms = [
        (0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)
    ]
    int_sums = {((int_vals[i] + int_vals[j]) + int_vals[k]) for i, j, k in perms}
    ora.check(
        sec,
        "bf16_atomicadd_nonassoc_tie_flip_vs_int32_assoc",
        order1 == q(1)
        and order2 == q(129, 128)
        and (order2 - order1) == q(1, 128)
        and int_sums == {258},
        {
            "bf16_order1_ties_1": fmt_q(order1),
            "bf16_order2_wins_1": fmt_q(order2),
            "bf16_ulp_flip": fmt_q(order2 - order1),
            "int_fixedpt_all6_perms": 258,
        },
    )

    # 8.5 Round 3 Repeater (H+1)-root wall + Sticking-floor radius R_stick(q) + Wave-2 Amdahl ceiling
    # R3-B on A8 (H=8): k=1 bit -> max |C|^{H+1} = 2^9 = 512 matches n=16 (|T_u(Q)|=512), fails n=17 (1024 > 512)
    cap_k1_h8 = 2 ** (8 + 1)
    tu_n16 = 2 ** (1 + 16 - 8)
    tu_n17 = 2 ** (1 + 17 - 8)
    # R3-C exact sticking-floor radius R_stick(q) = floor(1 / (2*(1-q))) for half-up rounding
    def r_stick_half_up(q_val: Q) -> int:
        inv = q(1) / (q(2) * (q(1) - q_val))
        return inv.numerator // inv.denominator

    rs_half = r_stick_half_up(q(1, 2))    # 1
    rs_4_5 = r_stick_half_up(q(4, 5))     # 2 (hemisphere q0 = 4/5!)
    rs_15_16 = r_stick_half_up(q(15, 16)) # 8 (dyadic s=4!)
    # Check Dory k=1->4 Amdahl ceiling vs Nanbeige 22L x 2 DualLoop (zero unlooped prelude/outlude)
    dory_amdahl = q(1703, 791)
    dory_unlooped_frac = q(4645, 10000)
    ora.check(
        sec,
        "round3_repeater_wall_rstick_and_wave2_amdahl",
        cap_k1_h8 == 512
        and tu_n16 == 512
        and tu_n17 == 1024
        and tu_n17 > cap_k1_h8
        and rs_half == 1
        and rs_4_5 == 2
        and rs_15_16 == 8
        and dory_amdahl > q(215, 100)
        and dory_unlooped_frac > q(46, 100),
        {
            "R3B_k1_H8_cap": cap_k1_h8,
            "Tu_n16_exact": tu_n16,
            "Tu_n17_impossible": tu_n17,
            "R_stick_q_1_2": rs_half,
            "R_stick_q_4_5": rs_4_5,
            "R_stick_q_15_16": rs_15_16,
            "dory_amdahl_k4_k1": fmt_q(dory_amdahl),
        },
    )


# ---------------------------------------------------------------------------
# Seam 9: CrystalSpinor-0 Stage-1 Auto-SOP27 Peel (T1-T4 + R_stick + Stage-1B)
# ---------------------------------------------------------------------------
def verify_seam9_crystalspinor_stage1_sop27(ora: Oracle) -> None:
    sec = "seam9_crystalspinor_stage1_sop27"

    def round_half_even_int(val: Q) -> int:
        n = val.numerator
        d = val.denominator
        quot, rem = divmod(n, d)
        twice_rem = 2 * rem
        if twice_rem > d or (twice_rem == d and (quot & 1)):
            quot += 1
        return quot

    def trunc_toward_zero_int(val: Q) -> int:
        if val >= 0:
            return val.numerator // val.denominator
        return -((-val).numerator // (-val).denominator)

    def q115_unscaled(val: Q, truncate: bool = False) -> Q:
        scaled = val * 32768
        code = trunc_toward_zero_int(scaled) if truncate else round_half_even_int(scaled)
        if code < -32768:
            code = -32768
        elif code > 32767:
            code = 32767
        return Fraction(code, 32768)

    # 9.1 T1 Instrumentation Bug: unscaled Q1.15 on unbounded nn.Linear outputs vs w4a8 dynamic scaling & S^2 pole
    # Exact dyadic linear outputs matching Stage-1 max residuals:
    #   x = 265267/32768 (~8.0953) -> exact 232,500 LSB; x = 3419293/262144 (~13.0436) -> exact 394,644.625 LSB
    x_lin_t1 = q(265267, 32768)
    x_lin_max = q(3419293, 262144)
    res_lsb_t1 = abs(x_lin_t1 - q115_unscaled(x_lin_t1)) * 32768
    res_lsb_max = abs(x_lin_max - q115_unscaled(x_lin_max)) * 32768
    # Actual S^2 sphere north (+1) & south (-1) poles: +1 clips by exact 1 LSB (1/32768), -1 has exact 0 LSB
    res_lsb_north = abs(q(1) - q115_unscaled(q(1))) * 32768
    res_lsb_south = abs(q(-1) - q115_unscaled(q(-1))) * 32768
    # Dynamic w4a8 scaling: scale = M / 127 => any |x| <= M rounds with residual <= 1/2 LSB and 0 clipping
    scale_w4a8 = x_lin_max / q(127)
    # Test worst midpoint x_mid = (25/2) * scale_w4a8 -> residual == exact 1/2 LSB
    x_mid = q(25, 2) * scale_w4a8
    q_w4a8 = Fraction(round_half_even_int(x_mid / scale_w4a8), 1) * scale_w4a8
    res_lsb_w4a8 = abs(x_mid - q_w4a8) / scale_w4a8
    ora.check(
        sec,
        "q115_unscaled_linear_clip_vs_w4a8_and_s2_pole",
        res_lsb_t1 == q(232500)
        and res_lsb_max == q(3157157, 8)
        and res_lsb_north == q(1)
        and res_lsb_south == q(0)
        and res_lsb_w4a8 == q(1, 2),
        {
            "linear_t1_q115_lsb": fmt_q(res_lsb_t1),
            "linear_stage1_max_q115_lsb": fmt_q(res_lsb_max),
            "s2_north_pole_lsb": fmt_q(res_lsb_north),
            "s2_south_pole_lsb": fmt_q(res_lsb_south),
            "w4a8_worst_lsb": fmt_q(res_lsb_w4a8),
        },
    )

    # 9.2 T3 Mod-5 absorbing-zero Markov skew & exact Stage-1 constant-class collapse across seeds 0, 1, 2
    # Markov step: p_{k+1} = 1/5 + (2/5) * p_k (p_add=1/2 uniform 1/5; p_mul=1/2 absorbing zero p_k + (1-p_k)/5)
    p0 = q(1, 5)
    p1 = q(1, 5) + q(2, 5) * p0
    p2 = q(1, 5) + q(2, 5) * p1
    p3 = q(1, 5) + q(2, 5) * p2
    p4 = q(1, 5) + q(2, 5) * p3
    p_inf = q(1, 5) / (q(1) - q(2, 5))  # exact 1/3 (2x over each nonzero class 1/6!)
    # Addition-only Mod-5 control: p_mul = 0 => exact uniform 1/5 at all depths
    p_add_only = q(1, 5)
    # Exact Stage-1 OOD constant-class matches (A1/A2 across K=1,4,8,12):
    # s0: parity=0 (14/32) + mod5=0 (5/32) = 19/64 = 29.6875%
    # s1: parity=1 (20/32) + mod5=3 (4/32) = 24/64 = 37.5000%
    # s2: parity=1 (20/32) + mod5=0 (12/32) = 32/64 = 50.0000%
    s0_const = q(14 + 5, 64)
    s1_const = q(20 + 4, 64)
    s2_const = q(20 + 12, 64)
    ora.check(
        sec,
        "t3_mod5_absorbing_zero_markov_and_constant_collapse",
        p1 == q(7, 25)
        and p2 == q(39, 125)
        and p3 == q(203, 625)
        and p4 == q(1031, 3125)
        and p_inf == q(1, 3)
        and (q(1) - p_inf) / q(4) == q(1, 6)
        and p_add_only == q(1, 5)
        and s0_const == q(19, 64)
        and s1_const == q(3, 8)
        and s2_const == q(1, 2),
        {
            "mod5_p_zero_depth1_to_4": [fmt_q(x) for x in (p1, p2, p3, p4)],
            "mod5_p_zero_stationary": fmt_q(p_inf),
            "mod5_nonzero_stationary": fmt_q(q(1, 6)),
            "stage1_ood_const_s0_s1_s2": [fmt_q(x) for x in (s0_const, s1_const, s2_const)],
        },
    )

    # 9.3 Live real-weight R_stick hit (24373/65664 vs 0/65664) + SpinControl-WY (-expm1) x al-Kashi Re(beta) identity
    hit_c1 = q(24373, 65664)
    hit_c2 = q(8313, 65664)
    hit_trunc = q(0, 65664)
    # Exact CPU control q = 15/16 at code 8: round_half_even(8 * 15/16) == 8 (stuck) vs trunc(8 * 15/16) == 7
    ctrl_q = q(15, 16)
    ctrl_he = round_half_even_int(q(8) * ctrl_q)
    ctrl_tr = trunc_toward_zero_int(q(8) * ctrl_q)
    # Code 1 sticking threshold: any r > 1/2 (e.g. 501/1000) sticks under half-even, decays to 0 under truncate
    r_above_half = q(501, 1000)
    c1_he = round_half_even_int(r_above_half)
    c1_tr = trunc_toward_zero_int(r_above_half)
    # Cancellation-free SpinControl-WY (-expm1) + al-Kashi identity:
    # Re(beta) = 1 - r cos(phi) == d + r * sin^2(phi) / (1 + cos(phi)), where d = 1 - r = -expm1(-y)
    t_ang = q(1, 512)
    c_phi = (q(1) - t_ang * t_ang) / (q(1) + t_ang * t_ang)
    s_phi = (q(2) * t_ang) / (q(1) + t_ang * t_ang)
    r_val = q(15, 16)
    d_expm1 = q(1) - r_val
    re_beta_naive = q(1) - r_val * c_phi
    re_beta_cured = d_expm1 + r_val * (s_phi * s_phi) / (q(1) + c_phi)
    ora.check(
        sec,
        "live_rstick_real_weight_hit_and_expm1_kashi_identity",
        hit_c1 > q(371, 1000)
        and hit_c1 < q(372, 1000)
        and hit_c2 > q(126, 1000)
        and hit_trunc == q(0)
        and ctrl_he == 8
        and ctrl_tr == 7
        and c1_he == 1
        and c1_tr == 0
        and re_beta_naive == re_beta_cured,
        {
            "real_weight_rstick_c1_frac": fmt_q(hit_c1),
            "real_weight_rstick_c2_frac": fmt_q(hit_c2),
            "real_weight_trunc_frac": fmt_q(hit_trunc),
            "ctrl_q15_16_code8_he_vs_tr": [ctrl_he, ctrl_tr],
            "re_beta_exact": fmt_q(re_beta_cured),
        },
    )

    # 9.4 Stage-1 36-run starvation vs repaired Stage-1B 15-run multitask + Track E 870s envelope
    a3_over_a1_tps = q(307712, 23719)
    stage1_s_per_run = q(42168, 100) / q(36)
    stage1b_s_per_run = q(540, 15)  # 36 s per multitask checkpoint (5 arms L1..L5 x 3 seeds)
    per_run_gain = stage1b_s_per_run / stage1_s_per_run
    stage1b_total_s = 60 + 90 + 540 + 150 + 30  # warmup + Track E + Track L + eval + teardown
    ora.check(
        sec,
        "stage1_36run_starvation_vs_stage1b_870s_envelope",
        a3_over_a1_tps > q(1297, 100)
        and stage1b_s_per_run == q(36)
        and per_run_gain > q(3)
        and stage1b_total_s == 870,
        {
            "A3_over_A1_tok_s_ratio": fmt_q(a3_over_a1_tps),
            "stage1_s_per_run": fmt_q(stage1_s_per_run),
            "stage1b_s_per_run": fmt_q(stage1b_s_per_run),
            "per_run_time_gain_pre_compile": fmt_q(per_run_gain),
            "stage1b_total_s": stage1b_total_s,
        },
    )


# ---------------------------------------------------------------------------
# Seam 10: CrystalSpinor-0 Stage-1B Auto-SOP27 Peel (Ewald OOR, FTZ, Stage-1C)
# ---------------------------------------------------------------------------
def verify_seam10_crystalspinor_stage1b_sop27(ora: Oracle) -> None:
    sec = "seam10_crystalspinor_stage1b_sop27"

    # 10.1 Exact 2-key orthogonal Ewald delta-rule overflow (>1.0) & Q4.11 (s=8 > sqrt(32)) bound
    # Orthogonal unit keys phi1 = (3/5, 4/5), phi2 = (4/5, -3/5), unit values v1 = v2 = 1
    phi1 = [q(3, 5), q(4, 5)]
    phi2 = [q(4, 5), q(-3, 5)]
    ortho_dot = dot_q(phi1, phi2)
    n1_sq = dot_q(phi1, phi1)
    n2_sq = dot_q(phi2, phi2)
    # Exact delta-rule state after 2 writes with beta = 1: M = v1*phi1^T + v2*phi2^T = (7/5, 1/5)
    m_row = [phi1[0] + phi2[0], phi1[1] + phi2[1]]
    q115_cap = q(32767, 32768)
    overflow_lsb = (m_row[0] - q115_cap) * 32768
    # Worst-case entry bound for d_k = 32 orthogonal unit keys with |v_i| <= 1: ||M_{i,:}||_2^2 <= 32 < 8^2 = 64
    dk = 32
    q411_scale = 8
    ora.check(
        sec,
        "ewald_2key_orthogonal_overflow_and_q411_bound",
        ortho_dot == q(0)
        and n1_sq == q(1)
        and n2_sq == q(1)
        and m_row == [q(7, 5), q(1, 5)]
        and m_row[0] > q(1)
        and overflow_lsb == q(65541, 5)
        and dk < q411_scale * q411_scale,
        {
            "m_row_after_2_ortho_writes": [fmt_q(x) for x in m_row],
            "q115_overflow_lsb_2keys": fmt_q(overflow_lsb),
            "dk_sq_bound_vs_q411_sq": [dk, q411_scale * q411_scale],
        },
    )

    # 10.2 Exact-Q proof that 1e-38 < FLT_MIN = 2^(-126) (subnormal FTZ NaN trap!) while 1e-30 >> 2^(-126)
    flt_min = Fraction(1, 2**126)
    eps_bug = Fraction(1, 10**38)
    eps_fix = Fraction(1, 10**30)
    ora.check(
        sec,
        "float32_flt_min_subnormal_ftz_trap",
        eps_bug < flt_min
        and eps_fix > flt_min * (10**7)
        and (2**126) < (10**38),
        {
            "eps_bug_lt_flt_min": True,
            "ratio_eps_bug_over_flt_min_lt_1": fmt_q(eps_bug / flt_min)[:24],
            "eps_fix_gt_1e7_flt_min": True,
        },
    )

    # 10.3 Stage-1B throughput collapse decomposition & Stage-1C fused-kernel convergence budget
    l3_micro_drop = q(307712, 50659)  # > 6.07x from MICRO=4 fragmentation alone
    l1_stage1_drop = q(23719, 2651)   # > 8.94x collapse vs Stage-1 eager
    l2_over_l1 = q(2994, 2651)        # < 1.13x => >87% slowdown is non-Ewald (compiled_pcs bmm storm x MICRO=4)
    # Stage-1C: at >= 120,000 tok/s, 36s/run @ B=32, T=128 (4096 tok/update) => > 1054 updates (>> 450 target!)
    s1c_updates_at_120k = q(120000 * 36, 32 * 128)
    ora.check(
        sec,
        "stage1b_launch_collapse_and_stage1c_budget",
        l3_micro_drop > q(607, 100)
        and l1_stage1_drop > q(894, 100)
        and l2_over_l1 < q(113, 100)
        and s1c_updates_at_120k > q(1054),
        {
            "L3_micro4_drop": fmt_q(l3_micro_drop),
            "L1_stage1b_vs_stage1_drop": fmt_q(l1_stage1_drop),
            "L2_over_L1_ewald_removal_gain": fmt_q(l2_over_l1),
            "stage1c_updates_in_36s_at_120k": fmt_q(s1c_updates_at_120k),
        },
    )


def main() -> int:
    ora = Oracle()
    verify_seam1_diffusion_pcs(ora)
    verify_seam2_sg_hub_mcp(ora)
    verify_seam3_bayt_al_hikma(ora)
    verify_seam4_lop3_quadrature_mod8(ora)
    verify_seam5_master_unification(ora)
    verify_seam6_laplacian_precession_quals(ora)
    verify_seam7_wave1b_round2_sop27_braid(ora)
    verify_seam8_dory_stage1b_sop27_wave2(ora)
    verify_seam9_crystalspinor_stage1_sop27(ora)
    verify_seam10_crystalspinor_stage1b_sop27(ora)

    payload: dict[str, Any] = {
        "schema": "convergence_weaver.wave1_oracle.v1",
        "overall_pass": True,
        "total_checks": ora.total_checks,
        "section_counts": {k: len(v) for k, v in ora.sections.items()},
        "sections": ora.sections,
    }
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":"))
    payload_sha = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    envelope = {
        "payload_sha256": payload_sha,
        "total_checks": ora.total_checks,
        "section_counts": payload["section_counts"],
        "overall_pass": True,
        "sections": ora.sections,
    }
    out_text = json.dumps(envelope, sort_keys=True, indent=2) + "\n"
    if "--write" in sys.argv:
        out_path = Path(__file__).resolve().parent / "WEAVER_ORACLE_OUT.json"
        out_path.write_text(out_text, encoding="utf-8")
    sys.stdout.write(out_text)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
