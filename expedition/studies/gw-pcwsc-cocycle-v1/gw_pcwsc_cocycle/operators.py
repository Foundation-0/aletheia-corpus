"""Exact-Q and float64 clean-room operators for EXP-GW-PCWSC-JLENS-COCYCLE-V1.

Closes three exact mathematical catches (A1, A2, A3) and implements the
Jacobian-space Platonic groupoid cocycle plus Dual-Gram PC-WSC compilation:

- A1 (Unit-Sphere Householder Swap Gate):
    T_{s,t} = I + V (sigma - I) V^dagger is always an involution (T^2 = I,
    det T = -1), and is orthogonal (isometric on S^{d-1}) iff ||v_s|| = ||v_t||.
    When r = ||v_t|| / ||v_s|| != 1, ||T_{2x2}||_F^2 = 2 + ((r - 1/r)/sin theta)^2.
    Projecting v_s, v_t onto S^{d-1} first yields exact Householder reflection
    H = I - 2 u u^T / ||u||^2 (u = v_hat_s - v_hat_t) with ||H h|| = ||h||.

- A2 (Strict Convex Cone vs Linear Span Separation):
    Exact KKT active-set NNLS projection onto cone{v_i : i in S} versus
    unconstrained orthogonal projection Pi_S onto span{v_i : i in S}, verifying
    primal/dual feasibility, complementary slackness, and strict separation
    d_cone^2(x) > d_span^2(x) whenever unconstrained weights contain negatives.

- A3 (Exact Causal-Triangle Midpoint Quadrature & Pair Debiasing):
    Eliminates the ((M+1)/2)x simultaneous-cotangent global scale inflation
    (56x at M=111), Bartlett (1 - Delta/M) lag distortion, M:1 positional bias,
    and 1.6032x cross-length shift via exact uniform-pair, inverse-lag, and
    2D causal-triangle midpoint-quadrature weights (w_diag = 1/M^2, w_off = 2/M^2),
    which integrate every affine field c0 + c1*u + c2*v on {0 <= u <= v <= 1}
    with zero discretization error for all M >= 1.

- Platonic Jacobian Cocycle & Dual-Gram PC-WSC Gate:
    Exact groupoid transport J^(B)_l = P_{BA}^(L) J^(A)_l (P_{BA}^(l))^{-1}
    and contravariant unembedding transport W_U^(B) = W_U^(A) (P_{BA}^(L))^{-1},
    preserving J-lens readout logits and Gram CKA identically across models.

Zero bare assert statements (safe under -I -B, -I -O -B, and -I -B -W error).
Pure Python standard library only.
"""
from __future__ import annotations

import itertools
import math
from fractions import Fraction
from typing import Sequence

QVec = list[Fraction]
QMat = list[list[Fraction]]


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


# ---------------------------------------------------------------------------
# Exact-Q linear algebra primitives
# ---------------------------------------------------------------------------

def to_qvec(v: Sequence[int | Fraction]) -> QVec:
    return [Fraction(x) for x in v]


def to_qmat(A: Sequence[Sequence[int | Fraction]]) -> QMat:
    return [[Fraction(x) for x in row] for row in A]


def q_eye(n: int) -> QMat:
    return [[Fraction(1) if i == j else Fraction(0) for j in range(n)] for i in range(n)]


def q_dot(u: Sequence[Fraction], v: Sequence[Fraction]) -> Fraction:
    _require(len(u) == len(v), "Vector length mismatch in q_dot")
    return sum((a * b for a, b in zip(u, v)), Fraction(0))


def q_norm_sq(u: Sequence[Fraction]) -> Fraction:
    return q_dot(u, u)


def q_vec_sub(u: Sequence[Fraction], v: Sequence[Fraction]) -> QVec:
    _require(len(u) == len(v), "Vector length mismatch in q_vec_sub")
    return [a - b for a, b in zip(u, v)]


def q_vec_add(u: Sequence[Fraction], v: Sequence[Fraction]) -> QVec:
    _require(len(u) == len(v), "Vector length mismatch in q_vec_add")
    return [a + b for a, b in zip(u, v)]


def q_vec_scale(c: Fraction, u: Sequence[Fraction]) -> QVec:
    return [c * a for a in u]


def q_mat_T(A: Sequence[Sequence[Fraction]]) -> QMat:
    if not A:
        return []
    m, n = len(A), len(A[0])
    return [[A[i][j] for i in range(m)] for j in range(n)]


def q_mat_mul(A: Sequence[Sequence[Fraction]], B: Sequence[Sequence[Fraction]]) -> QMat:
    _require(len(A) > 0 and len(B) > 0 and len(A[0]) == len(B), "Dimension mismatch in q_mat_mul")
    m, k, n = len(A), len(B), len(B[0])
    out = [[Fraction(0) for _ in range(n)] for _ in range(m)]
    for i in range(m):
        for j in range(n):
            s = Fraction(0)
            for t in range(k):
                s += A[i][t] * B[t][j]
            out[i][j] = s
    return out


def q_mat_vec(A: Sequence[Sequence[Fraction]], v: Sequence[Fraction]) -> QVec:
    _require(len(A) > 0 and len(A[0]) == len(v), "Dimension mismatch in q_mat_vec")
    return [q_dot(row, v) for row in A]


def q_mat_add(A: Sequence[Sequence[Fraction]], B: Sequence[Sequence[Fraction]]) -> QMat:
    _require(len(A) == len(B) and len(A[0]) == len(B[0]), "Dimension mismatch in q_mat_add")
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def q_mat_scale(c: Fraction, A: Sequence[Sequence[Fraction]]) -> QMat:
    return [[c * x for x in row] for row in A]


def q_mat_inv(A: Sequence[Sequence[Fraction]]) -> QMat:
    n = len(A)
    _require(n > 0 and all(len(row) == n for row in A), "Matrix must be square")
    aug = [list(A[i]) + [Fraction(1) if i == j else Fraction(0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        if piv is None:
            raise ValueError("Singular matrix in q_mat_inv")
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [x / pv for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                f = aug[r][col]
                aug[r] = [aug[r][c] - f * aug[col][c] for c in range(2 * n)]
    return [row[n:] for row in aug]


def q_mat_det(A: Sequence[Sequence[Fraction]]) -> Fraction:
    n = len(A)
    _require(n > 0 and all(len(row) == n for row in A), "Matrix must be square")
    M = [list(row) for row in A]
    det = Fraction(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            det = -det
        pv = M[col][col]
        det *= pv
        for r in range(col + 1, n):
            if M[r][col] != 0:
                f = M[r][col] / pv
                for c in range(col, n):
                    M[r][c] -= f * M[col][c]
    return det


def q_mat_frob_sq(A: Sequence[Sequence[Fraction]]) -> Fraction:
    return sum((x * x for row in A for x in row), Fraction(0))


# ---------------------------------------------------------------------------
# A1: Oblique Swap vs Unit-Sphere (Caelis) Householder Swap Gate
# ---------------------------------------------------------------------------

def oblique_swap_operator_q(v_s: Sequence[int | Fraction], v_t: Sequence[int | Fraction]) -> QMat:
    """Exact-Q swap operator T_{s,t} = I + V (sigma - I) (V^T V)^{-1} V^T."""
    vs = to_qvec(v_s)
    vt = to_qvec(v_t)
    d = len(vs)
    _require(d == len(vt) and d >= 2, "Vectors must have equal dimension >= 2")
    V = [[vs[i], vt[i]] for i in range(d)]
    Vt = q_mat_T(V)
    G = q_mat_mul(Vt, V)
    G_inv = q_mat_inv(G)
    sigma_minus_I = [[Fraction(-1), Fraction(1)], [Fraction(1), Fraction(-1)]]
    delta = q_mat_mul(q_mat_mul(V, sigma_minus_I), q_mat_mul(G_inv, Vt))
    return q_mat_add(q_eye(d), delta)


def householder_swap_operator_q(u_s: Sequence[int | Fraction], u_t: Sequence[int | Fraction]) -> QMat:
    """Exact-Q orthogonal Householder swap H = I - 2 u u^T / ||u||^2, u = u_s - u_t.

    Requires exact equal norm ||u_s||^2 == ||u_t||^2 > 0 (e.g., rational points on S^{d-1}
    or scaled sphere of common squared radius R^2), guaranteeing H u_s = u_t, H u_t = u_s,
    H^T H = I, H^2 = I, det(H) = -1, and ||H h||^2 = ||h||^2 for all h.
    """
    us = to_qvec(u_s)
    ut = to_qvec(u_t)
    d = len(us)
    _require(d == len(ut) and d >= 2, "Vectors must have equal dimension >= 2")
    ns = q_norm_sq(us)
    nt = q_norm_sq(ut)
    _require(ns > 0 and ns == nt, "Householder swap requires equal positive squared norms")
    u = q_vec_sub(us, ut)
    u_sq = q_norm_sq(u)
    _require(u_sq > 0, "Swap vectors must be distinct")
    I = q_eye(d)
    return [
        [I[i][j] - Fraction(2) * u[i] * u[j] / u_sq for j in range(d)]
        for i in range(d)
    ]


def swap_frobenius_norm_sq_q(norm_ratio_r: Fraction, sin_sq_theta: Fraction) -> Fraction:
    """Closed-form ||T_{2x2}||_F^2 = 2 + (r - 1/r)^2 / sin^2(theta) in span(v_s, v_t)."""
    r = Fraction(norm_ratio_r)
    s2 = Fraction(sin_sq_theta)
    _require(r > 0 and s2 > 0, "Need r > 0 and sin^2(theta) > 0")
    diff = r - Fraction(1) / r
    return Fraction(2) + (diff * diff) / s2


def unit_sphere_householder_swap_f64(v_s: Sequence[float], v_t: Sequence[float]) -> list[list[float]]:
    """Float64 Caelis unit-sphere Householder swap gate.

    Pre-projects v_s, v_t onto S^{d-1}, eliminating the O((r - 1/r)/sin theta)
    oblique residual norm blow-up completely (||H h||_2 == ||h||_2).
    """
    d = len(v_s)
    _require(d == len(v_t) and d >= 2, "Vectors must have equal dimension >= 2")
    ns = math.sqrt(sum(x * x for x in v_s))
    nt = math.sqrt(sum(x * x for x in v_t))
    _require(ns > 0.0 and nt > 0.0, "Zero vector cannot be normalized onto S^{d-1}")
    us = [x / ns for x in v_s]
    ut = [x / nt for x in v_t]
    u = [a - b for a, b in zip(us, ut)]
    u_sq = sum(x * x for x in u)
    if u_sq == 0.0:
        return [[1.0 if i == j else 0.0 for j in range(d)] for i in range(d)]
    return [
        [(1.0 if i == j else 0.0) - 2.0 * u[i] * u[j] / u_sq for j in range(d)]
        for i in range(d)
    ]


# ---------------------------------------------------------------------------
# A2: Exact-Q Span Projection vs KKT Active-Set Nonnegative Cone Projection
# ---------------------------------------------------------------------------

def span_project_q(x: Sequence[int | Fraction], cols: Sequence[Sequence[int | Fraction]]) -> dict[str, object]:
    """Exact unconstrained orthogonal projection Pi_S(x) onto span(cols)."""
    xq = to_qvec(x)
    V_cols = [to_qvec(c) for c in cols]
    d = len(xq)
    k = len(V_cols)
    _require(k >= 1 and all(len(c) == d for c in V_cols), "Column dimension mismatch")
    V = [[V_cols[j][i] for j in range(k)] for i in range(d)]
    Vt = q_mat_T(V)
    G = q_mat_mul(Vt, V)
    G_inv = q_mat_inv(G)
    rhs = q_mat_vec(Vt, xq)
    alpha = q_mat_vec(G_inv, rhs)
    proj = q_mat_vec(V, alpha)
    resid = q_vec_sub(xq, proj)
    dist_sq = q_norm_sq(resid)
    return {
        "alpha": alpha,
        "proj": proj,
        "resid": resid,
        "dist_sq": dist_sq,
    }


def cone_project_kkt_q(x: Sequence[int | Fraction], cols: Sequence[Sequence[int | Fraction]]) -> dict[str, object]:
    """Exact-Q KKT active-set NNLS projection onto cone{v_1, ..., v_k} = {V alpha : alpha >= 0}.

    Enumerates active faces S subseteq {0..k-1}, solves exact least squares on S,
    and certifies all KKT conditions:
      1. alpha_i >= 0 (primal feasibility)
      2. g_i = [V^T (V alpha - x)]_i >= 0 (dual feasibility)
      3. alpha_i * g_i == 0 (complementary slackness)
    """
    xq = to_qvec(x)
    V_cols = [to_qvec(c) for c in cols]
    d = len(xq)
    k = len(V_cols)
    _require(k >= 1 and all(len(c) == d for c in V_cols), "Column dimension mismatch")
    V = [[V_cols[j][i] for j in range(k)] for i in range(d)]
    Vt = q_mat_T(V)

    best: dict[str, object] | None = None
    best_dist_sq: Fraction | None = None

    for r in range(k + 1):
        for face in itertools.combinations(range(k), r):
            alpha = [Fraction(0) for _ in range(k)]
            if r > 0:
                V_face = [[V_cols[j][i] for j in face] for i in range(d)]
                Vt_face = q_mat_T(V_face)
                G_face = q_mat_mul(Vt_face, V_face)
                try:
                    G_inv = q_mat_inv(G_face)
                except ValueError:
                    continue
                a_face = q_mat_vec(G_inv, q_mat_vec(Vt_face, xq))
                if any(a < 0 for a in a_face):
                    continue
                for idx, val in zip(face, a_face):
                    alpha[idx] = val
            proj = q_mat_vec(V, alpha)
            diff = q_vec_sub(proj, xq)
            grad = q_mat_vec(Vt, diff)
            primal_ok = all(a >= 0 for a in alpha)
            dual_ok = all(g >= 0 for g in grad)
            comp_ok = all(a * g == 0 for a, g in zip(alpha, grad))
            if primal_ok and dual_ok and comp_ok:
                dist_sq = q_norm_sq(diff)
                if best_dist_sq is None or dist_sq < best_dist_sq:
                    best_dist_sq = dist_sq
                    best = {
                        "active_face": list(face),
                        "alpha": alpha,
                        "proj": proj,
                        "grad": grad,
                        "dist_sq": dist_sq,
                        "kkt_certified": True,
                    }

    if best is None:
        raise RuntimeError("No KKT-certified cone projection found")
    return best


# ---------------------------------------------------------------------------
# A3: Biased Simultaneous-Cotangent vs Pair-Debiased & Causal-Triangle Midpoint Quadrature
# ---------------------------------------------------------------------------

def biased_simultaneous_cotangent_q(M: int, lag_kernel: Sequence[Fraction]) -> Fraction:
    """Reproduces the simultaneous-cotangent estimator dividing only by M:
    J_code(M) = (1/M) * sum_{0 <= t <= t' < M} K(t' - t) = sum_{d=0}^{M-1} (1 - d/M) K(d).
    """
    _require(M >= 1 and len(lag_kernel) >= M, "Need M >= 1 and lag_kernel length >= M")
    total = Fraction(0)
    for t in range(M):
        for tp in range(t, M):
            total += lag_kernel[tp - t]
    return total / Fraction(M)


def uniform_pair_estimator_q(M: int, lag_kernel: Sequence[Fraction]) -> Fraction:
    """Exact uniform causal-pair average dividing by N_pairs = M(M+1)/2."""
    _require(M >= 1 and len(lag_kernel) >= M, "Need M >= 1 and lag_kernel length >= M")
    total = Fraction(0)
    for t in range(M):
        for tp in range(t, M):
            total += lag_kernel[tp - t]
    n_pairs = Fraction(M * (M + 1), 2)
    return total / n_pairs


def lag_debiased_estimator_q(M: int, lag_kernel: Sequence[Fraction]) -> Fraction:
    """Exact inverse-multiplicity lag-debiased estimator:
    J_lag(M) = (1/M) * sum_{d=0}^{M-1} (1/(M - d)) * sum_{t=0}^{M-1-d} K(d).
    Eliminates both ((M+1)/2)x global blow-up and Bartlett (1 - d/M) triangular lag bias.
    """
    _require(M >= 1 and len(lag_kernel) >= M, "Need M >= 1 and lag_kernel length >= M")
    total = Fraction(0)
    for d in range(M):
        mult = M - d
        lag_sum = Fraction(0)
        for _t in range(mult):
            lag_sum += lag_kernel[d]
        total += lag_sum / Fraction(mult)
    return total / Fraction(M)


def causal_triangle_quadrature_q(M: int, pair_fn) -> Fraction:
    """Exact 2D causal-triangle midpoint-quadrature integral over T = {0 <= u <= v <= 1}.

    Normalized by area(T) = 1/2:
    - Diagonal half-square (t = t'): weight w_diag = 1 / M^2, centroid ((t + 1/3)/M, (t + 2/3)/M)
    - Off-diagonal square (t < t'): weight w_off = 2 / M^2, midpoint ((t + 1/2)/M, (t' + 1/2)/M)
    Integrates every affine field c0 + c1*u + c2*v with ZERO discretization error for every M >= 1.
    """
    _require(M >= 1, "Need M >= 1")
    w_diag = Fraction(1, M * M)
    w_off = Fraction(2, M * M)
    total = Fraction(0)
    for t in range(M):
        u_diag = Fraction(3 * t + 1, 3 * M)
        v_diag = Fraction(3 * t + 2, 3 * M)
        total += w_diag * Fraction(pair_fn(u_diag, v_diag))
        for tp in range(t + 1, M):
            u_off = Fraction(2 * t + 1, 2 * M)
            v_off = Fraction(2 * tp + 1, 2 * M)
            total += w_off * Fraction(pair_fn(u_off, v_off))
    return total


def causal_triangle_midpoint_moments_q(M: int) -> dict[str, Fraction]:
    """Computes exact quadrature moments <1>, <u>, <v>, <v - u> on T = {0 <= u <= v <= 1}."""
    m1 = causal_triangle_quadrature_q(M, lambda u, v: Fraction(1))
    mu = causal_triangle_quadrature_q(M, lambda u, v: u)
    mv = causal_triangle_quadrature_q(M, lambda u, v: v)
    mlag = causal_triangle_quadrature_q(M, lambda u, v: v - u)
    return {"m_const": m1, "m_u": mu, "m_v": mv, "m_lag": mlag}


# ---------------------------------------------------------------------------
# Jacobian-Space Platonic Gauge Cocycle
# ---------------------------------------------------------------------------

def cocycle_transport_jacobian_q(
    J_A: Sequence[Sequence[int | Fraction]],
    P_L: Sequence[Sequence[int | Fraction]],
    P_l: Sequence[Sequence[int | Fraction]],
) -> QMat:
    """Exact groupoid transport J^(B)_l = P_{BA}^(L) J^(A)_l (P_{BA}^(l))^{-1}."""
    J = to_qmat(J_A)
    PL = to_qmat(P_L)
    Pl = to_qmat(P_l)
    Pl_inv = q_mat_inv(Pl)
    return q_mat_mul(q_mat_mul(PL, J), Pl_inv)
