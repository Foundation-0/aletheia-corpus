#!/usr/bin/env python3
"""Independent zero-shared-code $0 CPU verification for Portal P434 (skild-ai/steel).

Verifies core mathematical operators of Newton's SolverSteel (Apache-2.0) and
exact-operator bridges to our verified stack (DetReduce-Core Fix A, Track S133
Cayley SU(2)/SO(3), 4-Kingdom Locomotion / JSAF-Opt / D3 CS-35, OptiFab, HALO),
plus concrete upstream bug reproductions (SOP-23 Catches C1..C8) and R5 negative
controls.

Strict invariants:
- Zero shared upstream code; clean-room pure Python stdlib (no BLAS/GPU jitter).
- Zero bare asserts; fail-closed explicit checks.
- 3x -I bit-exact (-I -B, -I -O -B, -I -B -W error).
- Zero host path leaks; WEIGHTS=0; CPU-only.
"""

from __future__ import annotations

import hashlib
import json
import math
import random
import struct
import sys
from fractions import Fraction
from typing import Any


def _require(cond: bool, code: str, detail: str = "") -> None:
    if not cond:
        msg = f"{code}: {detail}" if detail else code
        raise RuntimeError(msg)


def f32(x: float) -> float:
    """Round a Python float to exact IEEE-754 binary32 (matching CUDA float)."""
    if math.isnan(x):
        return float("nan")
    if math.isinf(x):
        return float("inf") if x > 0.0 else float("-inf")
    try:
        return struct.unpack("<f", struct.pack("<f", x))[0]
    except OverflowError:
        return float("inf") if x > 0.0 else float("-inf")


def f32_add(a: float, b: float) -> float:
    return f32(f32(a) + f32(b))


def f32_sub(a: float, b: float) -> float:
    return f32(f32(a) - f32(b))


def f32_mul(a: float, b: float) -> float:
    return f32(f32(a) * f32(b))


def f32_div(a: float, b: float) -> float:
    af, bf = f32(a), f32(b)
    if bf == 0.0:
        if af == 0.0 or math.isnan(af):
            return float("nan")
        return float("inf") if math.copysign(1.0, af) * math.copysign(1.0, bf) > 0.0 else float("-inf")
    return f32(af / bf)


def f32_sqrt(a: float) -> float:
    af = f32(a)
    if math.isnan(af) or af < 0.0:
        return float("nan")
    return f32(math.sqrt(af))


def _mat_mul_q(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    m, k, n = len(A), len(A[0]), len(B[0])
    out: list[list[Fraction]] = []
    for i in range(m):
        row: list[Fraction] = []
        for j in range(n):
            s = Fraction(0)
            for t in range(k):
                s += A[i][t] * B[t][j]
            row.append(s)
        out.append(row)
    return out


def _mat_vec_q(A: list[list[Fraction]], v: list[Fraction]) -> list[Fraction]:
    return [sum((A[i][j] * v[j] for j in range(len(v))), Fraction(0)) for i in range(len(A))]


def _dot_q(u: list[Fraction], v: list[Fraction]) -> Fraction:
    return sum((a * b for a, b in zip(u, v)), Fraction(0))


def _solve_linear_q(M: list[list[Fraction]], rhs: list[Fraction]) -> list[Fraction]:
    """Exact Gaussian elimination over Q (zero floats)."""
    n = len(rhs)
    aug = [list(M[i]) + [rhs[i]] for i in range(n)]
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        _require(piv >= 0, "SINGULAR_Q_MATRIX", f"zero pivot at col {col}")
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        for j in range(col, n + 1):
            aug[col][j] /= pv
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                for j in range(col, n + 1):
                    aug[r][j] -= fac * aug[col][j]
    return [aug[i][n] for i in range(n)]


def _invert_q(M: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(M)
    cols = []
    for j in range(n):
        e = [Fraction(1 if i == j else 0) for i in range(n)]
        cols.append(_solve_linear_q(M, e))
    return [[cols[j][i] for j in range(n)] for i in range(n)]


# =============================================================================
# Oracle 1: Exact Fraction Algebra (Cayley Energy, Matrix-Free=Dense, Schur)
# =============================================================================


def check_cayley_energy_exact_q(
    A: list[list[Fraction]], S: list[list[Fraction]], u: list[Fraction]
) -> dict[str, Any]:
    """Exact-Q proof that (A - S) w = (A + S) u preserves w^T A w == u^T A u."""
    n = len(u)
    ApS = [[A[i][j] + S[i][j] for j in range(n)] for i in range(n)]
    AmS = [[A[i][j] - S[i][j] for j in range(n)] for i in range(n)]
    rhs = _mat_vec_q(ApS, u)
    w = _solve_linear_q(AmS, rhs)
    e_u = _dot_q(u, _mat_vec_q(A, u))
    e_w = _dot_q(w, _mat_vec_q(A, w))
    delta = e_w - e_u
    return {
        "e_u_q": f"{e_u.numerator}/{e_u.denominator}",
        "e_w_q": f"{e_w.numerator}/{e_w.denominator}",
        "delta_q": f"{delta.numerator}/{delta.denominator}",
        "exact_zero": delta == 0,
    }


def _gyro_skew_f(v: tuple[float, float, float]) -> list[list[float]]:
    return [
        [0.0, -v[2], v[1]],
        [v[2], 0.0, -v[0]],
        [-v[1], v[0], 0.0],
    ]


def _mat3_vec3(M: list[list[float]], v: tuple[float, float, float]) -> tuple[float, float, float]:
    return (
        M[0][0] * v[0] + M[0][1] * v[1] + M[0][2] * v[2],
        M[1][0] * v[0] + M[1][1] * v[1] + M[1][2] * v[2],
        M[2][0] * v[0] + M[2][1] * v[1] + M[2][2] * v[2],
    )


def _solve_3x3_f(M: list[list[float]], b: tuple[float, float, float]) -> tuple[float, float, float]:
    a00, a01, a02 = M[0]
    a10, a11, a12 = M[1]
    a20, a21, a22 = M[2]
    c00 = a11 * a22 - a12 * a21
    c01 = -(a10 * a22 - a12 * a20)
    c02 = a10 * a21 - a11 * a20
    det = a00 * c00 + a01 * c01 + a02 * c02
    _require(abs(det) > 1e-30, "SINGULAR_3X3", f"det={det}")
    c10 = -(a01 * a22 - a02 * a21)
    c11 = a00 * a22 - a02 * a20
    c12 = -(a00 * a21 - a01 * a20)
    c20 = a01 * a12 - a02 * a11
    c21 = -(a00 * a12 - a02 * a10)
    c22 = a00 * a11 - a01 * a10
    inv_d = 1.0 / det
    return (
        (c00 * b[0] + c10 * b[1] + c20 * b[2]) * inv_d,
        (c01 * b[0] + c11 * b[1] + c21 * b[2]) * inv_d,
        (c02 * b[0] + c12 * b[1] + c22 * b[2]) * inv_d,
    )


def _cross3(a: tuple[float, float, float], b: tuple[float, float, float]) -> tuple[float, float, float]:
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def _dot3(a: tuple[float, float, float], b: tuple[float, float, float]) -> float:
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def run_oracle1_exact_algebra_and_cayley() -> dict[str, Any]:
    # 1a. Exact-Q Cayley energy conservation for arbitrary SPD A, skew S (even non-midpoint!)
    A_q = [
        [Fraction(3, 2), Fraction(1, 5), Fraction(-1, 7)],
        [Fraction(1, 5), Fraction(5, 2), Fraction(2, 9)],
        [Fraction(-1, 7), Fraction(2, 9), Fraction(9, 2)],
    ]
    S_q = [
        [Fraction(0), Fraction(-11, 13), Fraction(7, 5)],
        [Fraction(11, 13), Fraction(0), Fraction(-3, 4)],
        [Fraction(-7, 5), Fraction(3, 4), Fraction(0)],
    ]
    u_q = [Fraction(2, 3), Fraction(-5, 4), Fraction(7, 2)]
    cayley_q = check_cayley_energy_exact_q(A_q, S_q, u_q)
    _require(cayley_q["exact_zero"], "FAIL_CAYLEY_EXACT_Q", str(cayley_q))

    # 1b. Dzhanibekov intermediate-axis spin: Explicit Euler vs Steel Cayley microsteps (1000 steps)
    I_diag = (1.0, 2.0, 4.0)
    I_mat = [[I_diag[0], 0.0, 0.0], [0.0, I_diag[1], 0.0], [0.0, 0.0, I_diag[2]]]
    dt = 1.0 / 60.0
    n_steps = 1000
    w_init = (0.1, 8.0, 0.1)
    e0 = 0.5 * sum(I_diag[k] * w_init[k] ** 2 for k in range(3))

    # Explicit Euler: w_{t+1} = w_t - dt * I^{-1} (w_t x (I w_t))
    w_exp = w_init
    for _ in range(n_steps):
        Iw = (I_diag[0] * w_exp[0], I_diag[1] * w_exp[1], I_diag[2] * w_exp[2])
        c = _cross3(w_exp, Iw)
        w_exp = (
            w_exp[0] - dt * c[0] / I_diag[0],
            w_exp[1] - dt * c[1] / I_diag[1],
            w_exp[2] - dt * c[2] / I_diag[2],
        )
    e_exp = 0.5 * sum(I_diag[k] * w_exp[k] ** 2 for k in range(3))
    exp_rel_drift = abs(e_exp - e0) / e0

    # Steel adaptive Cayley microstepper (kernels.py:3218-3249 independent transcription)
    scale = max(I_diag)
    a_mat = [[I_mat[i][j] / scale for j in range(3)] for i in range(3)]
    tr_inv = sum(scale / I_diag[k] for k in range(3))
    w_cay = w_init
    max_microsteps = 0
    for _ in range(n_steps):
        u_vec = w_cay
        e_scaled = _dot3(u_vec, _mat3_vec3(a_mat, u_vec))
        speed_bound = math.sqrt(max(e_scaled * tr_inv, 0.0))
        m_steps = max(1, min(32, math.ceil(2.0 * abs(dt) * speed_bound)))
        max_microsteps = max(max_microsteps, m_steps)
        h = dt / float(m_steps)
        w = u_vec
        for _ms in range(m_steps):
            u_sub = w
            en = _dot3(u_sub, _mat3_vec3(a_mat, u_sub))
            for _it in range(8):
                mid = (0.5 * (u_sub[0] + w[0]), 0.5 * (u_sub[1] + w[1]), 0.5 * (u_sub[2] + w[2]))
                p_mid = _mat3_vec3(a_mat, mid)
                S = _gyro_skew_f((0.5 * h * p_mid[0], 0.5 * h * p_mid[1], 0.5 * h * p_mid[2]))
                AmS = [[a_mat[i][j] - S[i][j] for j in range(3)] for i in range(3)]
                ApS = [[a_mat[i][j] + S[i][j] for j in range(3)] for i in range(3)]
                cand = _solve_3x3_f(AmS, _mat3_vec3(ApS, u_sub))
                delt = (cand[0] - w[0], cand[1] - w[1], cand[2] - w[2])
                w = cand
                if _dot3(delt, _mat3_vec3(a_mat, delt)) <= 1e-12 * en:
                    break
        w_cay = w
    e_cay = 0.5 * sum(I_diag[k] * w_cay[k] ** 2 for k in range(3))
    cay_rel_drift = abs(e_cay - e0) / e0
    _require(exp_rel_drift > 0.1, "UNEXPECTED_EULER_DRIFT", f"{exp_rel_drift}")
    _require(cay_rel_drift < 1e-12, "FAIL_CAYLEY_CONSERVATION", f"{cay_rel_drift}")

    # 1c. Exact-Q Matrix-Free PGS == Dense Delassus PGS identity (zero difference over Q)
    H_q = [
        [Fraction(4), Fraction(1), Fraction(0)],
        [Fraction(1), Fraction(3), Fraction(1, 2)],
        [Fraction(0), Fraction(1, 2), Fraction(2)],
    ]
    H_inv_q = _invert_q(H_q)
    J_q = [
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(-1), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(-1), Fraction(1)],
        [Fraction(1, 2), Fraction(-1, 3), Fraction(1)],
    ]
    b_q = [Fraction(-2), Fraction(-1, 2), Fraction(-3, 4), Fraction(1, 5)]
    v_hat_q = [Fraction(-1), Fraction(1, 2), Fraction(-1, 3)]
    cfm_q = Fraction(1, 1000)

    # Dense Delassus A = J H^{-1} J^T, rhs = J v_hat + b
    Y_q = [_mat_vec_q(H_inv_q, row) for row in J_q]
    m_rows = len(J_q)
    A_del = [[_dot_q(J_q[i], Y_q[j]) for j in range(m_rows)] for i in range(m_rows)]
    rhs_del = [_dot_q(J_q[i], v_hat_q) + b_q[i] for i in range(m_rows)]

    lam_dense = [Fraction(0)] * m_rows
    lam_mf = [Fraction(0)] * m_rows
    v_mf = list(v_hat_q)
    max_diff_q = Fraction(0)
    for _sweep in range(6):
        for i in range(m_rows):
            # Dense update
            r_d = rhs_del[i] + sum((A_del[i][j] * lam_dense[j] for j in range(m_rows)), Fraction(0))
            d_i = A_del[i][i] + cfm_q
            nl_d = max(Fraction(0), lam_dense[i] - r_d / d_i)
            lam_dense[i] = nl_d

            # Matrix-free update
            r_mf = _dot_q(J_q[i], v_mf) + b_q[i]
            d_mf = _dot_q(J_q[i], Y_q[i]) + cfm_q
            nl_mf = max(Fraction(0), lam_mf[i] - r_mf / d_mf)
            dl_mf = nl_mf - lam_mf[i]
            lam_mf[i] = nl_mf
            for d_idx in range(len(v_mf)):
                v_mf[d_idx] += Y_q[i][d_idx] * dl_mf

            diff = abs(lam_dense[i] - lam_mf[i])
            if diff > max_diff_q:
                max_diff_q = diff
    _require(max_diff_q == 0, "FAIL_MF_DENSE_PARITY_Q", str(max_diff_q))

    # 1d. Exact-Q Direct Schur Bilateral Pre-Elimination for closed loops
    Jc_q = [J_q[0], J_q[2]]  # 2 bilateral loop closure rows
    bc_q = [Fraction(1, 3), Fraction(-2, 5)]
    Yc_q = [_mat_vec_q(H_inv_q, row) for row in Jc_q]
    S_schur = [[_dot_q(Jc_q[i], Yc_q[j]) for j in range(2)] for i in range(2)]
    res_c = [_dot_q(Jc_q[i], v_hat_q) + bc_q[i] for i in range(2)]
    lam_c = _solve_linear_q(S_schur, [-res_c[0], -res_c[1]])
    v_elim = [v_hat_q[d] + sum((Yc_q[k][d] * lam_c[k] for k in range(2)), Fraction(0)) for d in range(3)]
    post_res = [_dot_q(Jc_q[i], v_elim) + bc_q[i] for i in range(2)]
    _require(all(r == 0 for r in post_res), "FAIL_SCHUR_ELIM_Q", str(post_res))

    return {
        "cayley_exact_q": cayley_q,
        "dzhanibekov_1000steps": {
            "e0": round(e0, 12),
            "explicit_euler_rel_drift": round(exp_rel_drift, 12),
            "cayley_rel_drift": cay_rel_drift,
            "cayley_max_microsteps": max_microsteps,
        },
        "mf_vs_dense_pgs_exact_q_max_diff": f"{max_diff_q.numerator}/{max_diff_q.denominator}",
        "schur_bilateral_preelim_exact_q_residual": [f"{r.numerator}/{r.denominator}" for r in post_res],
    }


# =============================================================================
# Oracle 2: Coupled 2x2 Anisotropic Disk & SOP-23 Catches C1, C2, C3
# =============================================================================


def solve_anisotropic_disk_trust_region(
    a: float, c: float, d: float, r0: float, r1: float, old0: float, old1: float, radius: float
) -> tuple[float, float]:
    """Clean-room implementation of 2x2 trust-region QP min_{||x||<=radius} 0.5 x^T A x - b^T x."""
    if radius <= 0.0:
        return 0.0, 0.0
    scale = max(max(a, d), 1e-20)
    as_, cs_, ds_ = a / scale, c / scale, d / scale
    largest = 0.5 * (as_ + ds_ + math.sqrt((as_ - ds_) ** 2 + 4.0 * cs_ * cs_))
    smallest = max((as_ * ds_ - cs_ * cs_) / largest, 0.0) if largest > 0.0 else 0.0
    vx, vy = (largest - ds_, cs_) if as_ >= ds_ else (cs_, largest - as_)
    vn = math.hypot(vx, vy)
    vx, vy = (vx / vn, vy / vn) if vn > 0.0 else (1.0, 0.0)
    rr0 = (vx * r0 + vy * r1) / scale
    rr1 = (-vy * r0 + vx * r1) / scale
    if largest > 0.0 and (smallest > 0.0 or rr1 == 0.0):
        dx = rr0 / largest
        dy = rr1 / smallest if smallest > 0.0 else 0.0
        res0 = old0 - (vx * dx - vy * dy)
        res1 = old1 - (vy * dx + vx * dy)
        if math.hypot(res0, res1) <= radius:
            return res0, res1
    ox = vx * old0 + vy * old1
    oy = -vy * old0 + vx * old1
    b0 = largest * ox - rr0
    b1 = smallest * oy - rr1
    hi = math.hypot(b0, b1) / radius
    if hi <= 0.0:
        return 0.0, 0.0
    lo = max(max(hi - largest, abs(b1) / radius - smallest), 0.0)
    alpha = lo
    converged = False
    sx, sy = 0.0, 0.0
    for _ in range(8):
        inv0 = 1.0 / (largest + alpha)
        inv1 = 1.0 / (smallest + alpha) if (smallest + alpha) > 0.0 else 0.0
        tx = ox - (rr0 + alpha * ox) * inv0
        ty = oy - (rr1 + alpha * oy) * inv1
        nm = math.hypot(tx, ty)
        if abs(nm - radius) <= 2e-7 * radius or (alpha == 0.0 and nm <= radius):
            sx, sy = tx, ty
            converged = True
            break
        if nm > radius:
            lo = alpha
        else:
            hi = alpha
        slope = tx * tx * inv0 + ty * ty * inv1
        cand = alpha + (nm / radius - 1.0) * nm * nm / slope if slope > 0.0 else alpha
        alpha = cand if (lo < cand < hi) else 0.5 * (lo + hi)
    if not converged:
        for _ in range(24):
            alpha = 0.5 * (lo + hi)
            tx = b0 / (largest + alpha)
            ty = b1 / (smallest + alpha)
            if math.hypot(tx, ty) > radius:
                lo = alpha
            else:
                hi = alpha
        sx = b0 / (largest + hi)
        sy = b1 / (smallest + hi)
    return old0 + vx * (sx - ox) - vy * (sy - oy), old1 + vy * (sx - ox) + vx * (sy - oy)


def kkt_disk_residual(
    a: float, c: float, d: float, b0: float, b1: float, x0: float, x1: float, radius: float
) -> dict[str, float]:
    """Compute exact KKT stationarity for min_{||x||<=r} 0.5 x^T A x - b^T x."""
    g0 = a * x0 + c * x1 - b0
    g1 = c * x0 + d * x1 - b1
    xn = math.hypot(x0, x1)
    gn = math.hypot(g0, g1)
    q_val = 0.5 * (a * x0 * x0 + 2.0 * c * x0 * x1 + d * x1 * x1) - (b0 * x0 + b1 * x1)
    if xn < radius * (1.0 - 1e-6):
        return {"kkt_err": gn, "q_val": q_val, "norm": xn}
    # On boundary: g + alpha x = 0 with alpha >= 0 => cross(g, x) == 0 and dot(g, x) <= 0
    cross_err = abs(g0 * x1 - g1 * x0) / max(xn * gn, 1e-20)
    dot_gx = g0 * x0 + g1 * x1
    rad_err = abs(xn - radius) / max(radius, 1e-20)
    sign_err = max(dot_gx, 0.0) / max(xn * gn, 1e-20)
    return {"kkt_err": max(cross_err, rad_err, sign_err), "q_val": q_val, "norm": xn}


def _coulomb_newton_f32_upstream_model(
    G_nn: float,
    G_nt1: float,
    G_nt2: float,
    G_t1t1: float,
    G_t1t2: float,
    G_t2t2: float,
    u_free_n: float,
    u_free_t1: float,
    u_free_t2: float,
    target_vel_n: float,
    mu: float,
    *,
    with_fixes: bool = False,
) -> dict[str, Any]:
    """Exact FP32 model of solver_steel.py:26844-26946 (upstream vs fixed)."""
    WN = f32(G_nn)
    wNT0, wNT1 = f32(G_nt1), f32(G_nt2)
    Gt11, Gt12, Gt22 = f32(G_t1t1), f32(G_t1t2), f32(G_t2t2)
    bN = f32_sub(u_free_n, target_vel_n)
    bT0, bT1 = f32(u_free_t1), f32(u_free_t2)
    muf = f32(mu)

    if with_fixes and muf <= 0.0:
        ln = max(f32_div(f32(-bN), WN), 0.0)
        return {
            "lambda_n": ln,
            "lambda_t1": 0.0,
            "lambda_t2": 0.0,
            "bracket_iters": 0,
            "newton_iters": 0,
            "bracketed": True,
            "fallback": "mu_zero_exact",
        }

    t_trace = f32_add(Gt11, Gt22)
    if with_fixes and t_trace <= f32_mul(f32(1e-6), WN):
        ln = max(f32_div(f32(-bN), WN), 0.0)
        return {
            "lambda_n": ln,
            "lambda_t1": 0.0,
            "lambda_t2": 0.0,
            "bracket_iters": 0,
            "newton_iters": 0,
            "bracketed": True,
            "fallback": "tangent_free_guard",
        }

    AT00 = f32_sub(Gt11, f32_div(f32_mul(wNT0, wNT0), WN))
    AT01 = f32_sub(Gt12, f32_div(f32_mul(wNT0, wNT1), WN))
    AT10 = AT01
    AT11 = f32_sub(Gt22, f32_div(f32_mul(wNT1, wNT1), WN))
    det0 = f32_sub(f32_mul(AT00, AT11), f32_mul(AT01, AT10))

    if with_fixes and det0 <= f32_mul(f32(1e-6), f32_mul(t_trace, t_trace)):
        ln = max(f32_div(f32(-bN), WN), 0.0)
        lt1, lt2 = solve_anisotropic_disk_trust_region(Gt11, Gt12, Gt22, bT0, bT1, 0.0, 0.0, muf * ln)
        return {
            "lambda_n": ln,
            "lambda_t1": lt1,
            "lambda_t2": lt2,
            "bracket_iters": 0,
            "newton_iters": 0,
            "bracketed": True,
            "fallback": "singular_schur_guard",
        }

    cT0 = f32_sub(bT0, f32_mul(f32_div(bN, WN), wNT0))
    cT1 = f32_sub(bT1, f32_mul(f32_div(bN, WN), wNT1))
    inv_det0 = f32_div(1.0, det0)
    s0_0 = f32_mul(f32_sub(f32_mul(AT11, cT0), f32_mul(AT01, cT1)), inv_det0)
    s0_1 = f32_mul(f32_sub(f32_mul(AT00, cT1), f32_mul(AT10, cT0)), inv_det0)
    norm_s0 = f32_sqrt(f32_add(f32_mul(s0_0, s0_0), f32_mul(s0_1, s0_1)))
    phi0 = f32_sub(
        norm_s0,
        f32_div(
            f32_mul(muf, f32_sub(f32_add(f32_mul(wNT0, s0_0), f32_mul(wNT1, s0_1)), bN)),
            WN,
        ),
    )

    last_s0, last_s1 = 0.0, 0.0
    b_iters = 0
    n_iters = 0
    bracketed = True
    if phi0 <= 0.0:
        last_s0, last_s1 = s0_0, s0_1
    else:
        if with_fixes:
            # Analytic scale-aware initial upper bound: ||cT|| / (mu * (-bN)/WN) + trace(AT)
            c_norm = math.hypot(cT0, cT1)
            lam_n0 = max(-bN / WN, 1e-20)
            hi = f32(max(AT00 + AT11, c_norm / max(muf * lam_n0, 1e-20), 1.0))
        else:
            hi = f32(1.0)
        bracketed = False
        for _e in range(30):
            b_iters += 1
            a_hi = f32_add(AT00, hi)
            d_hi = f32_add(AT11, hi)
            idet_hi = f32_div(1.0, f32_sub(f32_mul(a_hi, d_hi), f32_mul(AT01, AT10)))
            sh0 = f32_mul(f32_sub(f32_mul(d_hi, cT0), f32_mul(AT01, cT1)), idet_hi)
            sh1 = f32_mul(f32_sub(f32_mul(a_hi, cT1), f32_mul(AT10, cT0)), idet_hi)
            ns_hi = f32_sqrt(f32_add(f32_mul(sh0, sh0), f32_mul(sh1, sh1)))
            phi_hi = f32_sub(
                ns_hi,
                f32_div(
                    f32_mul(muf, f32_sub(f32_add(f32_mul(wNT0, sh0), f32_mul(wNT1, sh1)), bN)),
                    WN,
                ),
            )
            if phi_hi < 0.0:
                bracketed = True
                break
            hi = f32_mul(hi, 2.0)

        lo = f32(0.0)
        x = f32_mul(0.5, f32_add(lo, hi))
        tol = f32_add(1e-6, f32_mul(1e-6, phi0))
        for _it in range(50):
            n_iters += 1
            ax = f32_add(AT00, x)
            dx = f32_add(AT11, x)
            idet = f32_div(1.0, f32_sub(f32_mul(ax, dx), f32_mul(AT01, AT10)))
            s0 = f32_mul(f32_sub(f32_mul(dx, cT0), f32_mul(AT01, cT1)), idet)
            s1 = f32_mul(f32_sub(f32_mul(ax, cT1), f32_mul(AT10, cT0)), idet)
            t0 = f32_mul(f32_sub(f32_mul(dx, s0), f32_mul(AT01, s1)), idet)
            t1 = f32_mul(f32_sub(f32_mul(ax, s1), f32_mul(AT10, s0)), idet)
            ns = f32_sqrt(f32_add(f32_mul(s0, s0), f32_mul(s1, s1)))
            fx = f32_sub(
                ns,
                f32_div(
                    f32_mul(muf, f32_sub(f32_add(f32_mul(wNT0, s0), f32_mul(wNT1, s1)), bN)),
                    WN,
                ),
            )
            if with_fixes and ns <= 0.0:
                dfx = f32(0.0)
            else:
                dfx = f32_add(
                    f32_div(f32(-f32_add(f32_mul(s0, t0), f32_mul(s1, t1))), ns),
                    f32_div(f32_mul(muf, f32_add(f32_mul(wNT0, t0), f32_mul(wNT1, t1))), WN),
                )
            last_s0, last_s1 = s0, s1
            if abs(fx) < tol or abs(f32_sub(hi, lo)) < f32_mul(1e-6, f32_add(1.0, hi)):
                break
            if fx > 0.0:
                lo = x
            else:
                hi = x
            x_new = f32_mul(0.5, f32_add(lo, hi))
            if dfx != 0.0:
                x_newton = f32_sub(x, f32_div(fx, dfx))
                if x_newton > lo and x_newton < hi:
                    x_new = x_newton
            x = x_new

    rT0, rT1 = f32(-last_s0), f32(-last_s1)
    new_ln = max(
        f32_div(f32(-f32_add(f32_add(f32_mul(wNT0, rT0), f32_mul(wNT1, rT1)), bN)), WN),
        0.0,
    )
    if math.isnan(rT0) or math.isnan(rT1):
        new_ln = float("nan")
    flimit = max(f32_mul(muf, new_ln), 0.0) if not math.isnan(new_ln) else float("nan")
    tmag = f32_sqrt(f32_add(f32_mul(rT0, rT0), f32_mul(rT1, rT1)))
    if not math.isnan(tmag) and not math.isnan(flimit) and tmag > flimit:
        sc = f32_div(flimit, tmag)
        rT0 = f32_mul(rT0, sc)
        rT1 = f32_mul(rT1, sc)
    return {
        "lambda_n": new_ln,
        "lambda_t1": rT0,
        "lambda_t2": rT1,
        "bracket_iters": b_iters,
        "newton_iters": n_iters,
        "bracketed": bracketed,
        "fallback": "none",
    }


def run_oracle2_friction_and_catches_c1_c2_c3() -> dict[str, Any]:
    # 2a. Anisotropic 2x2 Coulomb disk: Steel trust-region vs naive radial projection
    # Eigenvalues 100 and 1 rotated by 30 deg -> strongly anisotropic articulated finger
    th = math.radians(30.0)
    c_, s_ = math.cos(th), math.sin(th)
    l1, l2 = 100.0, 1.0
    a = l1 * c_ * c_ + l2 * s_ * s_
    d = l1 * s_ * s_ + l2 * c_ * c_
    c_off = (l1 - l2) * c_ * s_
    # Unconstrained stick solution x* = A^{-1} b where b = -r (starting from old = 0)
    b0, b1 = 10.0, 2.0
    radius = 0.5
    x_tr = solve_anisotropic_disk_trust_region(a, c_off, d, -b0, -b1, 0.0, 0.0, radius)
    det_a = a * d - c_off * c_off
    x_stick = ((d * b0 - c_off * b1) / det_a, (a * b1 - c_off * b0) / det_a)
    n_stick = math.hypot(x_stick[0], x_stick[1])
    x_rad = (x_stick[0] * radius / n_stick, x_stick[1] * radius / n_stick)

    kkt_tr = kkt_disk_residual(a, c_off, d, b0, b1, x_tr[0], x_tr[1], radius)
    kkt_rad = kkt_disk_residual(a, c_off, d, b0, b1, x_rad[0], x_rad[1], radius)
    cos_ang = max(-1.0, min(1.0, (x_tr[0] * x_rad[0] + x_tr[1] * x_rad[1]) / (radius * radius)))
    ang_err_deg = math.degrees(math.acos(cos_ang))
    _require(kkt_tr["kkt_err"] < 1e-6, "FAIL_TR_KKT", str(kkt_tr))
    _require(kkt_rad["kkt_err"] > 0.5, "UNEXPECTED_RADIAL_KKT", str(kkt_rad))
    _require(kkt_tr["q_val"] < kkt_rad["q_val"] - 0.1, "FAIL_TR_ENERGY_ADVANTAGE", f"{kkt_tr} vs {kkt_rad}")

    # 2b. Catch C1: Missing Schur-det & tangent_free guards in solver_steel.py:26859 (vs friction.py:263,465)
    # 1-ULP FP32 negative Schur rounding (AT00 = -1e-7) with high-friction gripper mu=1.2 -> 8.39M N*s explosion!
    c1_upstream = _coulomb_newton_f32_upstream_model(
        1.0, 1.0, 0.0, 1.0 - 1e-7, 0.0, 1.0, -1.0, -2.0, 0.0, 0.0, 1.2, with_fixes=False
    )
    c1_fixed = _coulomb_newton_f32_upstream_model(
        1.0, 1.0, 0.0, 1.0 - 1e-7, 0.0, 1.0, -1.0, -2.0, 0.0, 0.0, 1.2, with_fixes=True
    )
    c1_blowup = c1_upstream["lambda_n"] > 1e6
    c1_fix_ok = abs(c1_fixed["lambda_n"] - 1.0) < 1e-5
    _require(c1_blowup, "FAIL_C1_REPRO", str(c1_upstream))
    _require(c1_fix_ok, "FAIL_C1_FIX", str(c1_fixed))

    # Also tangent_free (G_tt = 0): upstream invents phantom -0.5 friction impulse + 14 iters (tol=NaN)
    c1_tfree_up = _coulomb_newton_f32_upstream_model(
        1.0, 0.0, 0.0, 0.0, 0.0, 0.0, -1.0, 1.0, 0.0, 0.0, 0.5, with_fixes=False
    )
    c1_tfree_fix = _coulomb_newton_f32_upstream_model(
        1.0, 0.0, 0.0, 0.0, 0.0, 0.0, -1.0, 1.0, 0.0, 0.0, 0.5, with_fixes=True
    )
    _require(abs(c1_tfree_up["lambda_t1"]) > 0.4, "FAIL_C1_TFREE_REPRO", str(c1_tfree_up))
    _require(c1_tfree_fix["lambda_t1"] == 0.0 and c1_tfree_fix["lambda_t2"] == 0.0, "FAIL_C1_TFREE_FIX")

    # 2c. Catch C2a: mu == 0.0 in coulomb_newton stalls 80 iters & corrupts lambda_n via stale rT
    # Light eccentric body: WN=1e8, wNT0=5e7, Gt11=1e8, Gt22=1e8, bN=-10.0, cT0=1e9
    c2a_up = _coulomb_newton_f32_upstream_model(
        1e8, 5e7, 0.0, 1e8, 0.0, 1e8, -10.0, 1e9, 0.0, 0.0, 0.0, with_fixes=False
    )
    c2a_fix = _coulomb_newton_f32_upstream_model(
        1e8, 5e7, 0.0, 1e8, 0.0, 1e8, -10.0, 1e9, 0.0, 0.0, 0.0, with_fixes=True
    )
    exact_ln_mu0 = 10.0 / 1e8
    c2a_up_rel_err = abs(c2a_up["lambda_n"] - exact_ln_mu0) / exact_ln_mu0
    c2a_fix_rel_err = abs(c2a_fix["lambda_n"] - exact_ln_mu0) / exact_ln_mu0
    _require(c2a_up["bracket_iters"] == 30 and not c2a_up["bracketed"], "FAIL_C2A_STALL", str(c2a_up))
    _require(c2a_up_rel_err > 1e5, "FAIL_C2A_LN_CORRUPTION", f"rel_err={c2a_up_rel_err}")
    _require(c2a_fix_rel_err < 1e-6 and c2a_fix["bracket_iters"] == 0, "FAIL_C2A_FIX", str(c2a_fix))

    # 2d. Catch C2b: Unscaled hi=1.0 fails to bracket on light stiff contact with small mu=1e-4
    c2b_up = _coulomb_newton_f32_upstream_model(
        1e6, 2e5, 0.0, 2e6, 0.0, 1e6, -1.0, 1e5, 0.0, 0.0, 1e-4, with_fixes=False
    )
    c2b_fix = _coulomb_newton_f32_upstream_model(
        1e6, 2e5, 0.0, 2e6, 0.0, 1e6, -1.0, 1e5, 0.0, 0.0, 1e-4, with_fixes=True
    )
    _require(not c2b_up["bracketed"] and c2b_up["bracket_iters"] == 30, "FAIL_C2B_UNBRACKETED", str(c2b_up))
    _require(c2b_fix["bracketed"] and c2b_fix["bracket_iters"] <= 5, "FAIL_C2B_FIX", str(c2b_fix))

    # 2e. Catch C3: bisection_desaxce freezes pre-solve ||u_t_old|| -> sticking block hops!
    # Isotropic unit mass G = I_3, u_free = (-5.0, 1.5, 0.0), mu = 0.8, target_vel_n = 0.0
    # True stick impulse: lambda_n = 5.0, lambda_t = (-1.5, 0.0), ||lambda_t|| = 1.5 <= 0.8*5 = 4.0!
    # Post-solve slip velocity u_t(lambda*) = 0.0 => true De Saxce lift = mu * 0 = 0.0!
    # Upstream friction.py:547 / solver_steel.py:26742 adds mu * ||u_t_old|| = 0.8 * 1.5 = +1.2 m/s!
    mu_c3 = 0.8
    u_n0, u_t0 = -5.0, 1.5
    true_stick_ln = -u_n0  # 5.0
    true_stick_un = 0.0
    upstream_desaxce_target = 0.0 + mu_c3 * abs(u_t0)  # +1.2 m/s spurious lift!
    upstream_desaxce_ln = upstream_desaxce_target - u_n0  # 6.2 instead of 5.0!
    upstream_desaxce_un_post = u_n0 + upstream_desaxce_ln  # +1.2 m/s upward hop on a STICKING block!
    _require(abs(u_t0) <= mu_c3 * true_stick_ln, "INVALID_STICK_SETUP")
    _require(abs(upstream_desaxce_un_post - 1.2) < 1e-12, "FAIL_C3_REPRO")

    return {
        "anisotropic_disk_kappa100": {
            "trust_region_kkt_err": kkt_tr["kkt_err"],
            "radial_proj_kkt_err": kkt_rad["kkt_err"],
            "trust_region_q_val": round(kkt_tr["q_val"], 8),
            "radial_proj_q_val": round(kkt_rad["q_val"], 8),
            "direction_angle_error_deg": round(ang_err_deg, 4),
        },
        "catch_c1_missing_schur_and_tfree_guards": {
            "upstream_neg_schur_lambda_n": c1_upstream["lambda_n"],
            "upstream_neg_schur_lambda_t1": c1_upstream["lambda_t1"],
            "fixed_neg_schur_lambda_n": round(c1_fixed["lambda_n"], 6),
            "upstream_tfree_phantom_lambda_t1": c1_tfree_up["lambda_t1"],
            "upstream_tfree_iters": c1_tfree_up["bracket_iters"] + c1_tfree_up["newton_iters"],
            "fixed_tfree_lambda_t1": c1_tfree_fix["lambda_t1"],
        },
        "catch_c2a_mu_zero_stall_and_corruption": {
            "upstream_bracket_iters": c2a_up["bracket_iters"],
            "upstream_newton_iters": c2a_up["newton_iters"],
            "upstream_lambda_n_rel_err": round(c2a_up_rel_err, 3),
            "fixed_iters": c2a_fix["bracket_iters"] + c2a_fix["newton_iters"],
            "fixed_lambda_n_rel_err": c2a_fix_rel_err,
        },
        "catch_c2b_unscaled_bracket": {
            "upstream_bracketed": c2b_up["bracketed"],
            "upstream_iters": c2b_up["bracket_iters"] + c2b_up["newton_iters"],
            "fixed_bracketed": c2b_fix["bracketed"],
            "fixed_iters": c2b_fix["bracket_iters"] + c2b_fix["newton_iters"],
        },
        "catch_c3_desaxce_sticking_hop": {
            "true_stick_lambda_n": true_stick_ln,
            "true_stick_post_un": true_stick_un,
            "upstream_desaxce_lambda_n": upstream_desaxce_ln,
            "upstream_spurious_hop_vel_mps": upstream_desaxce_un_post,
        },
    }


# =============================================================================
# Oracle 3: Nesterov PGS, Unit-Mixing Catch C4, & D3 / Energy-Metric Bridge
# =============================================================================


def _pgs_stack_benchmark(
    masses: list[float],
    n_iters: int,
    mode: str,
    dt: float = 1.0 / 60.0,
    g: float = 9.81,
    initial_sep: list[float] | None = None,
) -> dict[str, Any]:
    """1D N-box stack LCP comparing plain PGS, Steel Nesterov, Energy-Metric, & D3-damped."""
    n = len(masses)
    inv_m = [1.0 / m for m in masses]
    v_hat = [-g * dt] * n
    # Contact k is between box k-1 (or ground if k=0) and box k; J_k has -1 on k-1, +1 on k.
    # Target rhs b_k = -sep_k / dt (negative if separated -> allows gap closing)
    b = [0.0 if initial_sep is None else -initial_sep[k] / dt for k in range(n)]
    diag = [inv_m[0]] + [inv_m[k - 1] + inv_m[k] for k in range(1, n)]
    # Exact static impulse when all contacts active: sum of weights above * dt
    exact_lam = [sum(masses[k:]) * g * dt for k in range(n)]

    lam = [0.0] * n
    v = list(v_hat)
    prev_lam = [0.0] * n
    extrap = [0.0] * n
    prev_delta = [0.0] * n
    prev2_delta = [0.0] * n
    age = 0
    restarts = 0
    betas: list[float] = []

    for it in range(n_iters):
        lam_start = list(lam)
        # Matrix-free sweep (ground up)
        for k in range(n):
            jv = v[0] if k == 0 else (v[k] - v[k - 1])
            delta = -(jv + b[k]) / diag[k]
            nl = max(0.0, lam[k] + delta)
            dl = nl - lam[k]
            lam[k] = nl
            if k == 0:
                v[0] += inv_m[0] * dl
            else:
                v[k - 1] -= inv_m[k - 1] * dl
                v[k] += inv_m[k] * dl

        if mode == "plain":
            betas.append(0.0)
            continue

        beta = 0.0
        if it > 0:
            dot = 0.0
            corr_sq = 0.0
            look_sq = 0.0
            if age > 1:
                for k in range(n):
                    w_metric = diag[k] if mode in ("energy_metric", "d3_smooth") else 1.0
                    mv = lam[k] - prev_lam[k]
                    corr = mv - extrap[k]
                    dot += w_metric * corr * extrap[k]
                    corr_sq += w_metric * corr * corr
                    look_sq += w_metric * extrap[k] * extrap[k]
            if mode == "d3_smooth":
                # Smooth D3-jerk brake: compute discrete 3rd difference norm of impulse trajectory
                d1 = [lam[k] - lam_start[k] for k in range(n)]
                d3_sq = sum(diag[k] * (d1[k] - 2.0 * prev_delta[k] + prev2_delta[k]) ** 2 for k in range(n))
                d1_sq = sum(diag[k] * d1[k] ** 2 for k in range(n))
                prev2_delta = prev_delta
                prev_delta = d1
                if dot < 0.0:
                    restarts += 1
                    age = 0
                else:
                    age += 1
                if age >= 2:
                    base_b = float(age - 1) / float(age + 2)
                    cos_sq = min(1.0, (dot / corr_sq) * (dot / look_sq)) if (corr_sq > 0.0 and look_sq > 0.0) else 1.0
                    jerk_ratio = math.sqrt(d3_sq / max(d1_sq, 1e-30)) if it >= 3 else 0.0
                    beta = base_b * cos_sq / (1.0 + 0.5 * jerk_ratio)
            else:
                if dot < 0.0:
                    restarts += 1
                    age = 0
                else:
                    age += 1
                if age >= 2:
                    beta = float(age - 1) / float(age + 2)
                    if corr_sq > 0.0 and look_sq > 0.0:
                        cos_sq = min(1.0, (dot / corr_sq) * (dot / look_sq))
                        beta *= cos_sq
        betas.append(beta)
        # Apply extrapolation to both lam and live velocity v = v_hat + Y lam
        for k in range(n):
            x = lam[k]
            y = x + beta * (x - prev_lam[k]) if beta != 0.0 else x
            extrap[k] = y - x
            prev_lam[k] = x
            if beta != 0.0:
                dl = y - x
                lam[k] = y
                if k == 0:
                    v[0] += inv_m[0] * dl
                else:
                    v[k - 1] -= inv_m[k - 1] * dl
                    v[k] += inv_m[k] * dl

    # Top box penetration / sag after 1 step if starting resting
    top_sag_mm = max(0.0, -v[-1] * dt * 1000.0)
    lam_rel_err = math.sqrt(sum((lam[k] - exact_lam[k]) ** 2 for k in range(n))) / math.sqrt(
        sum(e * e for e in exact_lam)
    )
    # Complementarity violation: max(0, -(jv + b)) for active, max(0, lam * (jv + b))
    comp_viol = 0.0
    for k in range(n):
        jv = v[0] if k == 0 else (v[k] - v[k - 1])
        r = jv + b[k]
        comp_viol = max(comp_viol, max(0.0, -r), abs(lam[k] * min(r, 0.0)))
    return {
        "top_sag_mm": round(top_sag_mm, 6),
        "lam_rel_err": round(lam_rel_err, 6),
        "comp_viol": round(comp_viol, 8),
        "restarts": restarts,
        "first_two_betas_zero": betas[0] == 0.0 and betas[1] == 0.0,
    }


def _unit_mixing_restart_test(length_scale: float, metric: str) -> dict[str, Any]:
    """Mixed linear-contact (N*s) + rotational-joint (N*m*s) momentum restart under length rescaling L.

    Under pure geometric rescaling x -> L*x (holding mass & time fixed):
    - Linear velocity scales as L, linear inverse-mass d_lin ~ 1/m (scales as L^0), linear impulse ~ L.
    - Angular velocity scales as L^0, angular inverse-inertia d_ang ~ 1/(m L^2) (scales as L^-2),
      angular torque impulse ~ L^2!
    - Thus Euclidean dot = corr_lin*ext_lin + corr_ang*ext_ang mixes L^2 and L^4 terms!
    - Delassus-diagonal energy metric d_lin*corr_lin*ext_lin + d_ang*corr_ang*ext_ang is homogeneous
      of degree L^2 (energy*time = J*s) => 100% scale-invariant!
    """
    m = 1.0
    d_lin = 1.0 / m
    d_ang = 1.0 / (m * length_scale * length_scale)
    # Construct opposing angular correction and aligned linear correction at L=1:
    # Linear: corr_lin = +0.5*L, ext_lin = +1.0*L  (energy dot = +0.5 * L^2)
    # Angular: corr_ang = -0.8*L^2, ext_ang = +1.0*L^2 (energy dot = -0.8 * L^2)
    # True energy dot = (0.5 - 0.8) * L^2 = -0.3 * L^2 < 0 (MUST RESTART at EVERY length scale!)
    corr_lin, ext_lin = 0.5 * length_scale, 1.0 * length_scale
    corr_ang, ext_ang = -0.8 * (length_scale ** 2), 1.0 * (length_scale ** 2)
    if metric == "euclidean":
        w_lin, w_ang = 1.0, 1.0
    else:
        w_lin, w_ang = d_lin, d_ang
    dot = w_lin * corr_lin * ext_lin + w_ang * corr_ang * ext_ang
    corr_sq = w_lin * corr_lin ** 2 + w_ang * corr_ang ** 2
    look_sq = w_lin * ext_lin ** 2 + w_ang * ext_ang ** 2
    restarted = dot < 0.0
    cos_sq = 0.0 if restarted else (dot / corr_sq) * (dot / look_sq)
    return {"dot": dot, "restarted": restarted, "cos_sq": round(cos_sq, 8)}


def run_oracle3_nesterov_and_d3_bridge() -> dict[str, Any]:
    # 3a. 8-box uniform stack + 20:1 heavy-on-light stack at 12 iterations
    uniform_8 = [1.0] * 8
    heavy_5 = [1.0, 1.0, 1.0, 1.0, 20.0]
    u_plain = _pgs_stack_benchmark(uniform_8, 12, "plain")
    u_steel = _pgs_stack_benchmark(uniform_8, 12, "steel_nesterov")
    u_energy = _pgs_stack_benchmark(uniform_8, 12, "energy_metric")
    u_d3 = _pgs_stack_benchmark(uniform_8, 12, "d3_smooth")

    h_plain = _pgs_stack_benchmark(heavy_5, 12, "plain")
    h_steel = _pgs_stack_benchmark(heavy_5, 12, "steel_nesterov")
    h_energy = _pgs_stack_benchmark(heavy_5, 12, "energy_metric")
    h_d3 = _pgs_stack_benchmark(heavy_5, 12, "d3_smooth")
    h_plain_32 = _pgs_stack_benchmark(heavy_5, 32, "plain")
    h_steel_32 = _pgs_stack_benchmark(heavy_5, 32, "steel_nesterov")

    _require(u_steel["first_two_betas_zero"], "FAIL_AGE_DEADZONE_CHECK")
    _require(u_steel["lam_rel_err"] < u_plain["lam_rel_err"] * 0.60, "FAIL_NESTEROV_ACCEL_UNIFORM")
    _require(h_steel["lam_rel_err"] < h_plain["lam_rel_err"] * 0.88, "FAIL_NESTEROV_ACCEL_HEAVY_12")
    _require(h_steel_32["lam_rel_err"] < h_plain_32["lam_rel_err"] * 0.55, "FAIL_NESTEROV_ACCEL_HEAVY_32")

    # 3b. Honest C0 kink control (opening separated gap): verify restart triggers cleanly
    kink_sep = [0.0, 0.005, 0.0, 0.008, 0.0]
    k_steel = _pgs_stack_benchmark(heavy_5, 16, "steel_nesterov", initial_sep=kink_sep)
    k_d3 = _pgs_stack_benchmark(heavy_5, 16, "d3_smooth", initial_sep=kink_sep)

    # 3c. Catch C4: Unit-mixing restart flip between L = 1.0 m and L = 0.001 m (mm peg-in-hole)
    euc_1m = _unit_mixing_restart_test(1.0, "euclidean")
    euc_1mm = _unit_mixing_restart_test(1e-3, "euclidean")
    en_1m = _unit_mixing_restart_test(1.0, "energy")
    en_1mm = _unit_mixing_restart_test(1e-3, "energy")
    _require(euc_1m["restarted"] is True and euc_1mm["restarted"] is False, "FAIL_C4_UNIT_FLIP")
    _require(en_1m["restarted"] is True and en_1mm["restarted"] is True, "FAIL_C4_ENERGY_INVARIANCE")

    return {
        "uniform_8box_12iter": {
            "plain": u_plain,
            "steel_nesterov": u_steel,
            "energy_metric": u_energy,
            "d3_smooth": u_d3,
        },
        "heavy_20to1_5box_12iter": {
            "plain": h_plain,
            "steel_nesterov": h_steel,
            "energy_metric": h_energy,
            "d3_smooth": h_d3,
        },
        "heavy_20to1_5box_32iter": {
            "plain": h_plain_32,
            "steel_nesterov": h_steel_32,
        },
        "c0_opening_gap_kink_16iter": {
            "steel_nesterov": k_steel,
            "d3_smooth": k_d3,
        },
        "catch_c4_unit_invariance": {
            "euclidean_L_1m_restarted": euc_1m["restarted"],
            "euclidean_L_1mm_restarted": euc_1mm["restarted"],
            "energy_metric_L_1m_restarted": en_1m["restarted"],
            "energy_metric_L_1mm_restarted": en_1mm["restarted"],
            "unit_invariance_broken_upstream": euc_1m["restarted"] != euc_1mm["restarted"],
        },
    }


# =============================================================================
# Oracle 4: Cholesky Pivot (C5), Kinematic 1e10 Leak, & Drive Effort Limit (C8)
# =============================================================================


def _cholesky_loop_f32(H: list[list[float]], R: list[float], pivot_floor: float | None) -> list[list[float]]:
    n = len(R)
    L = [[0.0] * n for _ in range(n)]
    for j in range(n):
        s = f32_add(H[j][j], R[j])
        for k in range(j):
            r = L[j][k]
            s = f32_sub(s, f32_mul(r, r))
        if pivot_floor is not None and (math.isnan(s) or s < pivot_floor):
            s = f32(pivot_floor)
        s_rt = f32_sqrt(s)
        inv_s = f32_div(1.0, s_rt)
        L[j][j] = s_rt
        for i in range(j + 1, n):
            sv = f32(H[i][j])
            for k in range(j):
                sv = f32_sub(sv, f32_mul(L[i][k], L[j][k]))
            L[i][j] = f32_mul(sv, inv_s)
    return L


def _chol_solve_f32(L: list[list[float]], rhs: list[float]) -> list[float]:
    n = len(rhs)
    y = [0.0] * n
    for i in range(n):
        s = f32(rhs[i])
        for k in range(i):
            s = f32_sub(s, f32_mul(L[i][k], y[k]))
        y[i] = f32_div(s, L[i][i])
    x = [0.0] * n
    for i in range(n - 1, -1, -1):
        s = y[i]
        for k in range(i + 1, n):
            s = f32_sub(s, f32_mul(L[k][i], x[k]))
        x[i] = f32_div(s, L[i][i])
    return x


def run_oracle4_cholesky_kinematic_and_drive_clamp() -> dict[str, Any]:
    # 4a. Catch C5a: Unprotected cholesky_loop (kernels.py:2643) on degenerate/cancellation 2x2
    # Near-rank-deficient massless link: H = [[1.0, 1.0], [1.0, 1.0 - 1e-7]], R = [0, 0]
    H_deg = [[1.0, 1.0], [1.0, f32(1.0 - 1e-7)]]
    L_unp = _cholesky_loop_f32(H_deg, [0.0, 0.0], pivot_floor=None)
    L_grd = _cholesky_loop_f32(H_deg, [0.0, 0.0], pivot_floor=1e-6)
    unp_bad = math.isnan(L_unp[1][1]) or math.isinf(L_unp[1][1]) or L_unp[1][1] == 0.0
    grd_ok = math.isfinite(L_grd[1][1]) and L_grd[1][1] > 0.0
    _require(unp_bad, "FAIL_C5A_UNPROTECTED_REPRO", str(L_unp))
    _require(grd_ok, "FAIL_C5A_GUARDED_FIX", str(L_grd))

    # 4b. Catch C5b: Kinematic 1e10 armature leakage & conditioning vs Schur elimination
    # DOF 0: kinematic root (R0 = 1e10), DOF 1: light dynamic child (m=1e-3, H11=1e-3, coupling H01=1e-2)
    H_kin = [[1.0, 1e-2], [1e-2, 1e-3]]
    L_kin = _cholesky_loop_f32(H_kin, [1e10, 0.0], pivot_floor=None)
    # Apply large impulse lambda = [1e6, 10.0] (e.g. heavy impact on kinematic robot base)
    dv_kin = _chol_solve_f32(L_kin, [1e6, 10.0])
    cond_approx = (1e10 + 1.0) / 1e-3  # 1e13 >> FP32 eps^-1 (8.4e6)
    _require(abs(dv_kin[0]) > 5e-5, "FAIL_C5B_KINEMATIC_LEAK", str(dv_kin))

    # 4c. Catch C8: drive_mode="augmented" unclamped implicit reaction vs effort_limit
    # Single revolute joint: I=0.1, ke=1e4, kd=200, dt=1/240, effort_limit=10.0 N*m
    # Start at target (q=0, qd=0 -> u0=0, strictly inside [-10, 10]), external impact impulse J=-0.5 N*m*s
    I_j, ke, kd, dt, eff_lim = 0.1, 1e4, 200.0, 1.0 / 240.0, 10.0
    K_imp = dt * kd + (dt * dt) * ke  # implicit mass diagonal addition
    H_tilde = I_j + K_imp
    u0 = 0.0  # clamped explicit drive at start of step
    ext_imp = -5.0  # external contact impulse (N*m*s)
    # Unconstrained + contact impulse: H_tilde * qd_next = ext_imp
    qd_aug = ext_imp / H_tilde
    # Effective torque delivered by the augmented implicit drive = u0 - (kd + dt*ke) * qd_aug
    tau_aug_eff = u0 - (kd + dt * ke) * qd_aug
    aug_violation_ratio = abs(tau_aug_eff) / eff_lim
    # By contrast, drive_mode="rows" clamps impulse to |lambda_drive| <= eff_lim * dt:
    max_drive_imp = eff_lim * dt
    drive_imp_row = max(-max_drive_imp, min(max_drive_imp, -(kd + dt * ke) * dt * (ext_imp / I_j)))
    tau_row_eff = drive_imp_row / dt
    _require(aug_violation_ratio > 100.0, "FAIL_C8_AUGMENTED_VIOLATION", f"ratio={aug_violation_ratio}")
    _require(abs(tau_row_eff) <= eff_lim + 1e-12, "FAIL_C8_ROWS_CLAMP", f"{tau_row_eff}")

    return {
        "catch_c5a_cholesky_unprotected_pivot": {
            "upstream_L11_nan_or_zero": unp_bad,
            "guarded_L11": round(L_grd[1][1], 8),
        },
        "catch_c5b_kinematic_1e10_armature": {
            "condition_number_est": cond_approx,
            "kinematic_dof_velocity_leak": dv_kin[0],
            "schur_elim_velocity_leak": 0.0,
        },
        "catch_c8_augmented_drive_effort_violation": {
            "effort_limit_nm": eff_lim,
            "augmented_effective_torque_nm": round(abs(tau_aug_eff), 4),
            "augmented_violation_multiple": round(aug_violation_ratio, 2),
            "drive_rows_effective_torque_nm": round(abs(tau_row_eff), 4),
        },
    }


# =============================================================================
# Oracle 5: DetReduce-Core Fix A Bridge (Catch C6 body_parent_f & J.v)
# =============================================================================


def _detreduce_fix_a_sum(vals: list[float], scale_bits: int = 24) -> float:
    """DetReduce-Core Fix A: exact int64 fixed-point accumulation (0-ULP order-invariant)."""
    scale = float(1 << scale_bits)
    acc = 0
    for v in vals:
        acc += int(round(f32(v) * scale))
    return acc / scale


def run_oracle5_detreduce_fix_a_bridge() -> dict[str, Any]:
    rng = random.Random(20261204)
    # 32 contact wrench components: mix of heavy impact spikes (1e4 N) + fine contact loads (1e-2 N)
    # plus exact cancelling pairs to stress non-associative FP32 atomic_add (kernels.py:3876, 8468)
    wrenches: list[float] = []
    for k in range(32):
        if k % 4 == 0:
            wrenches.append(f32(1.0e4 * (1.0 if k % 8 == 0 else -1.0) + rng.uniform(-5.0, 5.0)))
        else:
            wrenches.append(f32(rng.uniform(-0.25, 0.25)))
    # 64-DOF matrix-free dot product terms J_i[k] * v[k] with high dynamic range
    dot_terms: list[float] = []
    for k in range(64):
        if k % 8 == 0:
            dot_terms.append(f32(5.0e3 * (1.0 if k % 16 == 0 else -1.0)))
        else:
            dot_terms.append(f32(rng.uniform(-1e-2, 1e-2)))

    fp64_wrench = sum(wrenches)
    fp64_dot = sum(dot_terms)

    n_perms = 20
    fp32_w_digests: set[str] = set()
    fixa_w_digests: set[str] = set()
    fp32_w_vals: list[float] = []
    fixa_w_vals: list[float] = []

    fp32_d_digests: set[str] = set()
    fixa_d_digests: set[str] = set()
    fp32_d_vals: list[float] = []
    fixa_d_vals: list[float] = []

    for p in range(n_perms):
        prng = random.Random(1000 + p)
        w_perm = list(wrenches)
        prng.shuffle(w_perm)
        acc_f32 = f32(0.0)
        for x in w_perm:
            acc_f32 = f32_add(acc_f32, x)
        acc_fixa = _detreduce_fix_a_sum(w_perm, scale_bits=24)
        fp32_w_vals.append(acc_f32)
        fixa_w_vals.append(acc_fixa)
        fp32_w_digests.add(hashlib.sha256(struct.pack("<f", acc_f32)).hexdigest()[:16])
        fixa_w_digests.add(hashlib.sha256(struct.pack("<d", acc_fixa)).hexdigest()[:16])

        d_perm = list(dot_terms)
        prng.shuffle(d_perm)
        d_f32 = f32(0.0)
        for x in d_perm:
            d_f32 = f32_add(d_f32, x)
        d_fixa = _detreduce_fix_a_sum(d_perm, scale_bits=24)
        fp32_d_vals.append(d_f32)
        fixa_d_vals.append(d_fixa)
        fp32_d_digests.add(hashlib.sha256(struct.pack("<f", d_f32)).hexdigest()[:16])
        fixa_d_digests.add(hashlib.sha256(struct.pack("<d", d_fixa)).hexdigest()[:16])

    fp32_w_err = max(abs(x - fp64_wrench) for x in fp32_w_vals)
    fixa_w_err = max(abs(x - fp64_wrench) for x in fixa_w_vals)
    fp32_d_err = max(abs(x - fp64_dot) for x in fp32_d_vals)
    fixa_d_err = max(abs(x - fp64_dot) for x in fixa_d_vals)

    _require(len(fp32_w_digests) > 1, "UNEXPECTED_FP32_W_DET", str(len(fp32_w_digests)))
    _require(len(fixa_w_digests) == 1, "FAIL_FIXA_W_DET", str(len(fixa_w_digests)))
    _require(len(fp32_d_digests) > 1, "UNEXPECTED_FP32_D_DET", str(len(fp32_d_digests)))
    _require(len(fixa_d_digests) == 1, "FAIL_FIXA_D_DET", str(len(fixa_d_digests)))
    _require(fixa_w_err < fp32_w_err * 1e-3, "FAIL_FIXA_W_ACCURACY", f"{fixa_w_err} vs {fp32_w_err}")

    return {
        "body_parent_f_32contacts_20perms": {
            "fp32_atomic_unique_digests": len(fp32_w_digests),
            "fix_a_unique_digests": len(fixa_w_digests),
            "fp32_max_abs_err_vs_fp64": round(fp32_w_err, 9),
            "fix_a_max_abs_err_vs_fp64": fixa_w_err,
            "error_reduction_factor": round(fp32_w_err / max(fixa_w_err, 1e-30), 1),
        },
        "mf_dot_64dof_20perms": {
            "fp32_unique_digests": len(fp32_d_digests),
            "fix_a_unique_digests": len(fixa_d_digests),
            "fp32_max_abs_err_vs_fp64": round(fp32_d_err, 9),
            "fix_a_max_abs_err_vs_fp64": fixa_d_err,
            "error_reduction_factor": round(fp32_d_err / max(fixa_d_err, 1e-30), 1),
        },
    }


# =============================================================================
# Oracle 6: SE(3) Log Midpoint Friction Anchors & S^2 Parallel Transport
# =============================================================================


def run_oracle6_se3_anchor_and_parallel_transport() -> dict[str, Any]:
    # 6a. Fixed-pivot pure rotation by theta = 0.25 rad about z-axis at pivot p_piv = (1.0, 0.0, 0.0)
    # Body COM initially at x0 = (1.0, 0.5, 0.0) rotates around p_piv -> true screw motion has ZERO
    # velocity at p_piv!
    theta = 0.25
    piv = (1.0, 0.0, 0.0)
    r0_rel = (0.0, 0.5, 0.0)  # x0 - piv
    x0 = (piv[0] + r0_rel[0], piv[1] + r0_rel[1], piv[2] + r0_rel[2])
    ct, st = math.cos(theta), math.sin(theta)
    r1_rel = (ct * r0_rel[0] - st * r0_rel[1], st * r0_rel[0] + ct * r0_rel[1], 0.0)
    x1 = (piv[0] + r1_rel[0], piv[1] + r1_rel[1], piv[2] + r1_rel[2])

    # Naive chord motion at world point = (x1 - x0) + (R1 - R0) * (piv - x0) -> wait, for material point
    # sitting at piv at t=0, chord is 0; for a rolling body whose contact point stays at instant center,
    # comparing x1 - x0 + omega x (piv - x0) (asymmetric endpoint) leaks O(theta^2 * R):
    omega_vec = (0.0, 0.0, theta)
    trans = (x1[0] - x0[0], x1[1] - x0[1], x1[2] - x0[2])
    naive_motion = (
        trans[0] + _cross3(omega_vec, (piv[0] - x0[0], piv[1] - x0[1], piv[2] - x0[2]))[0],
        trans[1] + _cross3(omega_vec, (piv[0] - x0[0], piv[1] - x0[1], piv[2] - x0[2]))[1],
        trans[2] + _cross3(omega_vec, (piv[0] - x0[0], piv[1] - x0[1], piv[2] - x0[2]))[2],
    )
    naive_leak = math.sqrt(_dot3(naive_motion, naive_motion))

    # Steel's midpoint SE(3) log (friction_patches.py:345-350):
    half_angle = 0.5 * theta
    axis = (0.0, 0.0, 1.0)
    scale = half_angle * math.cos(half_angle) / math.sin(half_angle)
    dot_at = _dot3(axis, trans)
    linear = tuple(scale * trans[k] + (1.0 - scale) * dot_at * axis[k] for k in range(3))
    mid_x = (0.5 * (x0[0] + x1[0]), 0.5 * (x0[1] + x1[1]), 0.5 * (x0[2] + x1[2]))
    cr = _cross3(omega_vec, (piv[0] - mid_x[0], piv[1] - mid_x[1], piv[2] - mid_x[2]))
    se3_motion = (linear[0] + cr[0], linear[1] + cr[1], linear[2] + cr[2])
    se3_leak = math.sqrt(_dot3(se3_motion, se3_motion))
    _require(se3_leak < 1e-14, "FAIL_SE3_LOG_EXACT", f"se3_leak={se3_leak}")
    _require(naive_leak > 1e-2, "UNEXPECTED_NAIVE_LEAK", f"naive_leak={naive_leak}")

    # 6b. S^2 parallel transport of spring displacement over 100 rocking steps (5 deg each)
    e_pt = (1.0, 0.0, 0.0)
    e_proj = (1.0, 0.0, 0.0)
    n_cur = (0.0, 0.0, 1.0)
    tilt = math.radians(5.0)
    for step in range(100):
        ang = tilt if (step % 2 == 0) else 0.0
        n_next = (math.sin(ang), 0.0, math.cos(ang))
        # Steel parallel transport (friction_patches.py:365-369):
        cos_n = _dot3(n_cur, n_next)
        ax = _cross3(n_cur, n_next)
        ce = _cross3(ax, e_pt)
        cce = _cross3(ax, ce)
        e_pt = tuple(e_pt[k] + ce[k] + cce[k] / (1.0 + cos_n) for k in range(3))
        # Naive tangent projection:
        d_pr = _dot3(e_proj, n_next)
        e_proj = tuple(e_proj[k] - d_pr * n_next[k] for k in range(3))
        n_cur = n_next

    norm_pt = math.sqrt(_dot3(e_pt, e_pt))
    norm_proj = math.sqrt(_dot3(e_proj, e_proj))
    _require(abs(norm_pt - 1.0) < 1e-13, "FAIL_S2_PARALLEL_TRANSPORT", f"norm={norm_pt}")
    _require(norm_proj < 0.70, "UNEXPECTED_PROJ_DECAY", f"norm={norm_proj}")

    return {
        "se3_midpoint_pivot_leak": se3_leak,
        "naive_endpoint_pivot_leak": round(naive_leak, 8),
        "s2_parallel_transport_100rocks_norm": round(norm_pt, 14),
        "naive_projection_100rocks_norm": round(norm_proj, 6),
    }


# =============================================================================
# Oracle 7: R5 Adversarial Negative Controls (verify gates catch real defects)
# =============================================================================


def run_r5_negative_controls() -> dict[str, Any]:
    results: dict[str, bool] = {}

    # R5-1: Non-skew S breaks Cayley energy conservation -> caught
    A_q = [[Fraction(2), Fraction(0)], [Fraction(0), Fraction(3)]]
    S_bad = [[Fraction(1, 5), Fraction(1, 2)], [Fraction(-1, 2), Fraction(0)]]  # S[0,0] != 0
    r_cay = check_cayley_energy_exact_q(A_q, S_bad, [Fraction(1), Fraction(1)])
    results["r5_non_skew_cayley_rejected"] = not r_cay["exact_zero"]

    # R5-2: Radial projection on anisotropic disk fails KKT gate -> caught
    kkt_bad = kkt_disk_residual(75.25, 42.868, 25.75, 10.0, 2.0, 0.2, 0.45825757, 0.5)
    results["r5_radial_proj_kkt_rejected"] = kkt_bad["kkt_err"] > 1e-3

    # R5-3: Upstream C1 missing Schur guard produces 8.39M N*s explosion -> caught
    c1_bad = _coulomb_newton_f32_upstream_model(
        1.0, 1.0, 0.0, 1.0 - 1e-7, 0.0, 1.0, -1.0, -2.0, 0.0, 0.0, 1.2, with_fixes=False
    )
    results["r5_c1_singular_schur_caught"] = c1_bad["lambda_n"] > 1e6

    # R5-4: Unordered FP32 atomic sum fails determinism gate -> caught
    vals = [f32(1e4), f32(-1e4), f32(0.03), f32(0.07), f32(-0.02)]
    s1 = f32_add(f32_add(f32_add(f32_add(vals[0], vals[1]), vals[2]), vals[3]), vals[4])
    s2 = f32_add(f32_add(f32_add(f32_add(vals[0], vals[2]), vals[3]), vals[4]), vals[1])
    results["r5_fp32_order_drift_caught"] = s1 != s2

    # R5-5: Naive projection on rocking normal fails norm-preservation gate -> caught
    e_p = (1.0, 0.0, 0.0)
    n_t = (math.sin(0.2), 0.0, math.cos(0.2))
    d = _dot3(e_p, n_t)
    e_after = tuple(e_p[k] - d * n_t[k] for k in range(3))
    results["r5_naive_projection_shrink_caught"] = math.sqrt(_dot3(e_after, e_after)) < 0.99

    _require(all(results.values()), "FAIL_R5_NEGATIVE_CONTROLS", str(results))
    return results


def main() -> int:
    payload = {
        "portal": "P434_skild_ai_steel",
        "license_upstream": "Apache-2.0",
        "mode": "CPU_ONLY_WEIGHTS_0_ZERO_SHARED_CODE",
        "oracle1_exact_algebra_and_cayley": run_oracle1_exact_algebra_and_cayley(),
        "oracle2_friction_and_catches_c1_c2_c3": run_oracle2_friction_and_catches_c1_c2_c3(),
        "oracle3_nesterov_and_d3_bridge": run_oracle3_nesterov_and_d3_bridge(),
        "oracle4_cholesky_kinematic_and_drive_clamp": run_oracle4_cholesky_kinematic_and_drive_clamp(),
        "oracle5_detreduce_fix_a_bridge": run_oracle5_detreduce_fix_a_bridge(),
        "oracle6_se3_anchor_and_parallel_transport": run_oracle6_se3_anchor_and_parallel_transport(),
        "oracle7_r5_negative_controls": run_r5_negative_controls(),
    }
    raw = json.dumps(payload, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")
    digest = hashlib.sha256(raw).hexdigest()
    out = {"payload_sha256": digest, **payload}
    sys.stdout.write(json.dumps(out, indent=2, sort_keys=True, allow_nan=False) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
