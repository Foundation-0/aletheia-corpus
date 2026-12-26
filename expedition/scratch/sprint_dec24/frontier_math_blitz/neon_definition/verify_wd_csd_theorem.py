#!/usr/bin/env python3
"""
Independent Exact-Fraction Oracle for WdCsdMasterTheorem.lean.

Verifies every universal identity, inequality, exact optimality theorem,
certified zero-violation pruning bound, non-commuting SPD witness, and
planted-fault negative control using pure Python stdlib `int` and `Fraction`.

Strict constraints:
  - Zero floating-point literals or float operations (100% exact rational arithmetic).
  - Zero bare `assert` statements (explicit fail-closed `require` checks).
  - Strictly CPU-only, zero GPU / external imports, deterministic across Python modes.
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction
from typing import Callable


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"WD_CSD_VERIFICATION_FAILED: {msg}")


def frac_str(x: Fraction) -> str:
    return f"{x.numerator}/{x.denominator}" if x.denominator != 1 else f"{x.numerator}"


# =============================================================================
# Exact Rational Linear Algebra Helpers (Zero Floats)
# =============================================================================

Mat = list[list[Fraction]]
Vec = list[Fraction]


def dot(u: Vec, v: Vec) -> Fraction:
    require(len(u) == len(v), "dot length mismatch")
    return sum((a * b for a, b in zip(u, v)), Fraction(0))


def norm_sq(u: Vec) -> Fraction:
    return dot(u, u)


def vec_sub(u: Vec, v: Vec) -> Vec:
    require(len(u) == len(v), "vec_sub length mismatch")
    return [a - b for a, b in zip(u, v)]


def mat_T(A: Mat) -> Mat:
    rows, cols = len(A), len(A[0])
    return [[A[r][c] for r in range(rows)] for c in range(cols)]


def mat_vec(A: Mat, x: Vec) -> Vec:
    require(len(A[0]) == len(x), "mat_vec shape mismatch")
    return [dot(row, x) for row in A]


def mat_mul(A: Mat, B: Mat) -> Mat:
    rows, inner, cols = len(A), len(A[0]), len(B[0])
    require(inner == len(B), "mat_mul shape mismatch")
    return [
        [sum((A[i][k] * B[k][j] for k in range(inner)), Fraction(0)) for j in range(cols)]
        for i in range(rows)
    ]


def mat_eye(n: int) -> Mat:
    return [[Fraction(1) if i == j else Fraction(0) for j in range(n)] for i in range(n)]


def mat_trace(A: Mat) -> Fraction:
    require(len(A) == len(A[0]), "trace requires square matrix")
    return sum((A[i][i] for i in range(len(A))), Fraction(0))


def frob_inner(A: Mat, B: Mat) -> Fraction:
    require(len(A) == len(B) and len(A[0]) == len(B[0]), "frob_inner shape mismatch")
    return sum(
        (A[i][j] * B[i][j] for i in range(len(A)) for j in range(len(A[0]))),
        Fraction(0),
    )


def mat_inv_gauss(A: Mat) -> Mat:
    """Exact Gauss-Jordan inverse over Q; raises RuntimeError if singular."""
    n = len(A)
    require(all(len(row) == n for row in A), "inverse requires square matrix")
    aug = [list(A[i]) + [Fraction(1) if i == j else Fraction(0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        require(piv is not None, f"matrix is singular at column {col}")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        pval = aug[col][col]
        aug[col] = [x / pval for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][c] - fac * aug[col][c] for c in range(2 * n)]
    return [row[n:] for row in aug]


def is_spd_ldlt(A: Mat) -> bool:
    """Exact rational LDL^T check for strict symmetric positive definiteness."""
    n = len(A)
    if any(len(row) != n for row in A):
        return False
    for i in range(n):
        for j in range(i + 1, n):
            if A[i][j] != A[j][i]:
                return False
    M = [list(row) for row in A]
    for k in range(n):
        piv = M[k][k]
        if piv <= 0:
            return False
        for i in range(k + 1, n):
            fac = M[i][k] / piv
            for j in range(i, n):
                M[i][j] -= fac * M[k][j]
                M[j][i] = M[i][j]
        for i in range(k + 1, n):
            M[i][k] = Fraction(0)
            M[k][i] = Fraction(0)
    return True


def det_lcg_stream(seed: int) -> Callable[[int, int], Fraction]:
    state = [seed]

    def next_frac(num_bound: int, den: int) -> Fraction:
        state[0] = (1103515245 * state[0] + 12345) % (1 << 31)
        val = (state[0] % (2 * num_bound + 1)) - num_bound
        return Fraction(val, den)

    return next_frac


def make_unit_upper_and_diag(n: int, rng: Callable[[int, int], Fraction]) -> Mat:
    """Deterministic invertible n x n rational matrix (guaranteed nonsingular)."""
    L = mat_eye(n)
    U = mat_eye(n)
    for i in range(n):
        d = rng(3, 1)
        if d == 0:
            d = Fraction(2)
        U[i][i] = d
        for j in range(i + 1, n):
            U[i][j] = rng(2, 3)
            L[j][i] = rng(2, 3)
    return mat_mul(L, U)


# =============================================================================
# Independent Theorem Checks (12 Positive Suites)
# =============================================================================

def check_01_congruence_invariance() -> dict[str, object]:
    rng = det_lcg_stream(101)
    tested = 0
    for n in (2, 3, 4, 8):
        for _ in range(3):
            L = make_unit_upper_and_diag(n, rng)
            Linv = mat_inv_gauss(L)
            require(mat_mul(L, Linv) == mat_eye(n), f"L * Linv != I for n={n}")
            q = [rng(7, 5) for _ in range(n)]
            k = [rng(7, 5) for _ in range(n)]
            c = [rng(5, 4) for _ in range(n)]
            lhs = dot(mat_vec(mat_T(L), q), mat_vec(Linv, k))
            rhs = dot(q, k)
            require(lhs == rhs, f"congruence invariance failed for n={n}")
            dev_lhs = dot(q, k) - dot(q, c)
            dev_rhs = dot(mat_vec(mat_T(L), q), mat_vec(Linv, vec_sub(k, c)))
            require(dev_lhs == dev_rhs, f"residual congruence invariance failed for n={n}")
            tested += 1
    return {"dimensions": [2, 3, 4, 8], "pairs_verified": tested, "max_error": "0"}


def check_02_lagrange_cauchy_schwarz() -> dict[str, object]:
    rng = det_lcg_stream(202)
    tested = 0
    for n in (1, 2, 3, 5, 8):
        for _ in range(4):
            u = [rng(9, 4) for _ in range(n)]
            v = [rng(9, 4) for _ in range(n)]
            lhs = Fraction(2) * (norm_sq(u) * norm_sq(v) - dot(u, v) ** 2)
            rhs = sum(
                ((u[i] * v[j] - u[j] * v[i]) ** 2 for i in range(n) for j in range(n)),
                Fraction(0),
            )
            require(lhs == rhs and lhs >= 0, f"Lagrange identity failed for n={n}")
            tested += 1
    return {"dimensions": [1, 2, 3, 5, 8], "vectors_verified": tested}


def check_03_certified_pruning_and_minimax() -> dict[str, object]:
    # Multi-dimensional anisotropic cluster with exact rational congruence L* = diag(10, 1/4, 1/4, 1/4)
    L = [
        [Fraction(10), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1, 4), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1, 4), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(1, 4)],
    ]
    Linv = mat_inv_gauss(L)
    center = [Fraction(0), Fraction(2), Fraction(1), Fraction(-1)]
    keys: list[Vec] = []
    for s0 in (-1, 1):
        for s1 in (-1, 1):
            for s2 in (-1, 1):
                for s3 in (-1, 1):
                    keys.append([
                        center[0] + Fraction(10 * s0),
                        center[1] + Fraction(s1, 4),
                        center[2] + Fraction(s2, 4),
                        center[3] + Fraction(s3, 4),
                    ])
    r_raw_sq = max(norm_sq(vec_sub(k, center)) for k in keys)
    r_tilde_sq = max(norm_sq(mat_vec(Linv, vec_sub(k, center))) for k in keys)
    require(r_raw_sq == Fraction(1603, 16), f"unexpected r_raw_sq={r_raw_sq}")
    require(r_tilde_sq == Fraction(4), f"unexpected r_tilde_sq={r_tilde_sq}")

    queries: list[tuple[str, Vec, Fraction]] = [
        ("signal", [Fraction(0), Fraction(4), Fraction(2), Fraction(-2)], Fraction(20)),
        ("oblique", [Fraction(1, 10), Fraction(4), Fraction(2), Fraction(-2)], Fraction(20)),
        ("nuisance", [Fraction(1), Fraction(0), Fraction(0), Fraction(0)], Fraction(12)),
        ("tight_boundary", [Fraction(0), Fraction(4), Fraction(0), Fraction(0)], Fraction(10)),
    ]
    pruned_raw = 0
    pruned_cong = 0
    pruned_minimax = 0
    violations = 0
    for qname, q, tau in queries:
        q_tilde = mat_vec(mat_T(L), q)
        base = dot(q, center)
        margin = tau - base
        raw_slack_sq = norm_sq(q) * r_raw_sq
        cong_slack_sq = norm_sq(q_tilde) * r_tilde_sq
        min_slack_sq = min(raw_slack_sq, cong_slack_sq)
        require(min_slack_sq <= raw_slack_sq, f"minimax dominance failed on {qname}")
        can_raw = margin >= 0 and raw_slack_sq <= margin * margin
        can_cong = margin >= 0 and cong_slack_sq <= margin * margin
        can_min = margin >= 0 and min_slack_sq <= margin * margin
        if can_raw:
            pruned_raw += 1
        if can_cong:
            pruned_cong += 1
        if can_min:
            pruned_minimax += 1
        if can_min:
            for k in keys:
                if dot(q, k) > tau:
                    violations += 1
        # Also verify exact maximum deviation bound
        max_dev = max(dot(q, k) - base for k in keys)
        require(max_dev >= 0 and max_dev * max_dev <= min_slack_sq, f"enclosure failed on {qname}")
    require(violations == 0, f"pruning soundness violated {violations} times")
    require(pruned_minimax >= pruned_raw and pruned_minimax >= pruned_cong, "minimax must beat both")
    require(pruned_minimax == 4 and pruned_raw == 1, f"expected 4 vs 1 pruned, got {pruned_minimax} vs {pruned_raw}")
    return {
        "r_raw_sq": frac_str(r_raw_sq),
        "r_tilde_sq": frac_str(r_tilde_sq),
        "pruned_raw": pruned_raw,
        "pruned_cong": pruned_cong,
        "pruned_minimax": pruned_minimax,
        "soundness_violations": violations,
    }


def check_04_diag_kubo_ando_arbitrary_n() -> dict[str, object]:
    rng = det_lcg_stream(303)
    tested = 0
    for n in (1, 2, 3, 5, 8):
        a = [Fraction(abs(rng(5, 1).numerator) + 1, 3) for _ in range(n)]
        b = [Fraction(abs(rng(5, 1).numerator) + 1, 2) for _ in range(n)]
        inf_val = sum((ai * bi for ai, bi in zip(a, b)), Fraction(0)) ** 2
        # Check optimal m_i = t * (b_i / a_i) across multiple positive scales t
        for t in (Fraction(1, 7), Fraction(1), Fraction(13, 5)):
            m_opt = [t * (bi / ai) for ai, bi in zip(a, b)]
            obj = (
                sum((mi * ai * ai for mi, ai in zip(m_opt, a)), Fraction(0))
                * sum((bi * bi / mi for mi, bi in zip(m_opt, b)), Fraction(0))
            )
            require(obj == inf_val, f"diagonal attainment failed for n={n}, t={t}")
        # Check arbitrary non-optimal positive m_i via exact Lagrange identity
        for _ in range(3):
            m = [Fraction(abs(rng(7, 1).numerator) + 1, 4) for _ in range(n)]
            obj = (
                sum((mi * ai * ai for mi, ai in zip(m, a)), Fraction(0))
                * sum((bi * bi / mi for mi, bi in zip(m, b)), Fraction(0))
            )
            lag = sum(
                (
                    (m[i] * a[i] * b[j] - m[j] * a[j] * b[i]) ** 2 / (m[i] * m[j])
                    for i in range(n)
                    for j in range(n)
                ),
                Fraction(0),
            )
            require(Fraction(2) * (obj - inf_val) == lag and obj >= inf_val, f"diag Lagrange failed n={n}")
            is_prop = all(m[i] * a[i] * b[j] == m[j] * a[j] * b[i] for i in range(n) for j in range(n))
            require((obj == inf_val) == is_prop, f"diag equality iff failed n={n}")
            tested += 1
    return {"dimensions": [1, 2, 3, 5, 8], "random_metrics_verified": tested}


def check_05_grand10x_diagonal_witness() -> dict[str, object]:
    alpha = (Fraction(1, 100), Fraction(16))
    beta = (Fraction(100), Fraction(1, 4))

    def j_diag(m0: Fraction, m1: Fraction) -> Fraction:
        return (m0 * alpha[0] + m1 * alpha[1]) * (beta[0] / m0 + beta[1] / m1)

    j_raw = j_diag(Fraction(1), Fraction(1))
    j_key = j_diag(beta[0], beta[1])
    j_qry = j_diag(Fraction(1) / alpha[0], Fraction(1) / alpha[1])
    j_star = j_diag(Fraction(100), Fraction(1, 8))
    require(j_raw == Fraction(642001, 400), f"j_raw={j_raw}")
    require(j_key == Fraction(10) and j_qry == Fraction(10), f"j_key={j_key}, j_qry={j_qry}")
    require(j_star == Fraction(9), f"j_star={j_star}")
    require(j_star < j_key and j_star < j_qry and Fraction(178) * j_star < j_raw, "strict hierarchy failed")
    # Exact L* = diag(10, 1/4) pointwise shrink ratios
    r_raw_sq = Fraction(1601, 16)
    r_wh_sq = Fraction(2)
    sig_raw = Fraction(16) * r_raw_sq
    sig_wh = Fraction(1) * r_wh_sq
    require(sig_raw / sig_wh == Fraction(1601, 2) and sig_raw / sig_wh > Fraction(28 * 28), "signal shrink failed")
    obl_raw = (Fraction(1, 100) + Fraction(16)) * r_raw_sq
    obl_wh = (Fraction(1) + Fraction(1)) * r_wh_sq
    require(obl_raw / obl_wh > Fraction(20 * 20), "oblique shrink failed")
    return {
        "j_raw": frac_str(j_raw),
        "j_key": frac_str(j_key),
        "j_qry": frac_str(j_qry),
        "j_star": frac_str(j_star),
        "raw_over_star": frac_str(j_raw / j_star),
        "signal_shrink_sq": frac_str(sig_raw / sig_wh),
    }


def check_06_noncommuting_2x2_spd_witness() -> dict[str, object]:
    W_Q = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(2)]]
    R0 = [[Fraction(2), Fraction(1)], [Fraction(0), Fraction(1)]]
    R0inv = mat_inv_gauss(R0)
    G = mat_mul(R0, mat_T(R0))
    Sigma_Q = mat_mul(W_Q, mat_T(W_Q))
    W_K = mat_mul(G, W_Q)
    Sigma_K = mat_mul(W_K, mat_T(W_K))
    require(G == [[Fraction(5), Fraction(1)], [Fraction(1), Fraction(1)]], f"G={G}")
    require(Sigma_Q == [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(4)]], f"Sigma_Q={Sigma_Q}")
    require(Sigma_K == [[Fraction(29), Fraction(9)], [Fraction(9), Fraction(5)]], f"Sigma_K={Sigma_K}")
    require(is_spd_ldlt(G) and is_spd_ldlt(Sigma_Q) and is_spd_ldlt(Sigma_K), "SPD check failed")
    # Riccati equation G Sigma_Q G = Sigma_K and strict non-commutativity
    require(mat_mul(mat_mul(G, Sigma_Q), G) == Sigma_K, "Riccati equation failed")
    QK = mat_mul(Sigma_Q, Sigma_K)
    KQ = mat_mul(Sigma_K, Sigma_Q)
    require(QK != KQ and QK[0][1] == Fraction(9) and KQ[0][1] == Fraction(36), "non-commutativity failed")

    def obj(M: Mat) -> Fraction:
        return mat_trace(mat_mul(M, Sigma_Q)) * mat_trace(mat_mul(mat_inv_gauss(M), Sigma_K))

    j_star = obj(G)
    j_raw = obj(mat_eye(2))
    j_key = obj(Sigma_K)
    j_qry = obj(mat_inv_gauss(Sigma_Q))
    require(j_star == Fraction(81), f"j_star={j_star}")
    require(j_raw == Fraction(170), f"j_raw={j_raw}")
    require(j_key == Fraction(98) and j_qry == Fraction(98), f"j_key={j_key}, j_qry={j_qry}")
    # Verify scale invariance M = t * G
    for t in (Fraction(1, 5), Fraction(7, 3)):
        tG = [[t * x for x in row] for row in G]
        require(obj(tG) == Fraction(81), f"scale invariance failed at t={t}")
    # Verify strict dominance over ALL tested diagonal metrics AND SOS gap > 97
    rng = det_lcg_stream(404)
    for _ in range(15):
        d0 = Fraction(abs(rng(12, 1).numerator) + 1, 3)
        d1 = Fraction(abs(rng(12, 1).numerator) + 1, 3)
        j_d = (d0 + Fraction(4) * d1) * (Fraction(29) / d0 + Fraction(5) / d1)
        sos_lhs = (j_d - Fraction(97)) * (Fraction(5) * d0 * d1)
        sos_rhs = (Fraction(5) * d0 - Fraction(24) * d1) ** 2 + Fraction(4) * d1 * d1
        require(sos_lhs == sos_rhs and j_d > Fraction(97), "2x2 diagonal lower bound failed")
    # Verify global lower bound across 20 random invertible 2x2 matrices R
    for _ in range(20):
        R = make_unit_upper_and_diag(2, rng)
        M = mat_mul(R, mat_T(R))
        require(obj(M) >= Fraction(81), "2x2 global Kubo-Ando lower bound violated")
    return {
        "j_star": frac_str(j_star),
        "j_diag_inf_lower": ">97",
        "j_key": frac_str(j_key),
        "j_qry": frac_str(j_qry),
        "j_raw": frac_str(j_raw),
        "commutator_01": f"{frac_str(QK[0][1])} != {frac_str(KQ[0][1])}",
    }


def check_07_noncommuting_3x3_and_4x4_spd() -> dict[str, object]:
    """General arbitrary-n non-commuting SPD Kubo-Ando check for n=3 and n=4."""
    rng = det_lcg_stream(505)
    summary = {}
    for n in (3, 4):
        W_Q = make_unit_upper_and_diag(n, rng)
        R0 = make_unit_upper_and_diag(n, rng)
        G = mat_mul(R0, mat_T(R0))
        Sigma_Q = mat_mul(W_Q, mat_T(W_Q))
        W_K = mat_mul(G, W_Q)
        Sigma_K = mat_mul(W_K, mat_T(W_K))
        require(is_spd_ldlt(G) and is_spd_ldlt(Sigma_Q) and is_spd_ldlt(Sigma_K), f"n={n} SPD failed")
        require(mat_mul(mat_mul(G, Sigma_Q), G) == Sigma_K, f"n={n} Riccati failed")
        require(mat_mul(Sigma_Q, Sigma_K) != mat_mul(Sigma_K, Sigma_Q), f"n={n} must be non-commuting")
        tr_inf = mat_trace(mat_mul(G, Sigma_Q))
        inf_sq = tr_inf * tr_inf
        j_star = mat_trace(mat_mul(G, Sigma_Q)) * mat_trace(mat_mul(mat_inv_gauss(G), Sigma_K))
        j_raw = mat_trace(Sigma_Q) * mat_trace(Sigma_K)
        j_key = mat_trace(mat_mul(Sigma_K, Sigma_Q)) * Fraction(n)
        j_qry = Fraction(n) * mat_trace(mat_mul(Sigma_Q, Sigma_K))
        require(j_star == inf_sq, f"n={n} attainment failed")
        require(j_star < j_raw and j_star < j_key and j_star < j_qry, f"n={n} strict superiority failed")
        # Verify Frobenius invariance and lower bound across 10 random invertible R
        for _ in range(10):
            R = make_unit_upper_and_diag(n, rng)
            Rinv = mat_inv_gauss(R)
            A = mat_mul(mat_T(R), W_Q)
            B = mat_mul(Rinv, W_K)
            require(frob_inner(A, B) == tr_inf, f"n={n} Frobenius invariance failed")
            M = mat_mul(R, mat_T(R))
            Minv = mat_mul(mat_T(Rinv), Rinv)
            j_m = mat_trace(mat_mul(M, Sigma_Q)) * mat_trace(mat_mul(Minv, Sigma_K))
            require(j_m == frob_inner(A, A) * frob_inner(B, B), f"n={n} trace-Frob identity failed")
            require(j_m >= inf_sq, f"n={n} Kubo-Ando lower bound violated")
        summary[f"n{n}"] = {
            "j_star": frac_str(j_star),
            "j_key": frac_str(j_key),
            "j_raw": frac_str(j_raw),
        }
    return summary


def check_08_frob_cauchy_schwarz_and_rank_def() -> dict[str, object]:
    """Verify Frobenius Cauchy-Schwarz & Kubo-Ando optimality even for rectangular W_Q (n != d)."""
    rng = det_lcg_stream(606)
    n, d = 3, 5
    W_Q = [[rng(5, 3) for _ in range(d)] for _ in range(n)]
    R0 = make_unit_upper_and_diag(n, rng)
    G = mat_mul(R0, mat_T(R0))
    Sigma_Q = mat_mul(W_Q, mat_T(W_Q))
    W_K = mat_mul(G, W_Q)
    Sigma_K = mat_mul(W_K, mat_T(W_K))
    tr_inf = mat_trace(mat_mul(G, Sigma_Q))
    require(tr_inf > 0, "rectangular tr_inf should be positive")
    for _ in range(8):
        R = make_unit_upper_and_diag(n, rng)
        Rinv = mat_inv_gauss(R)
        A = mat_mul(mat_T(R), W_Q)
        B = mat_mul(Rinv, W_K)
        require(frob_inner(A, B) == tr_inf, "rectangular Frobenius invariance failed")
        require(frob_inner(A, B) ** 2 <= frob_inner(A, A) * frob_inner(B, B), "Frob CS failed")
    j_star = mat_trace(mat_mul(G, Sigma_Q)) * mat_trace(mat_mul(mat_inv_gauss(G), Sigma_K))
    require(j_star == tr_inf * tr_inf, "rectangular attainment failed")
    return {"shape": f"{n}x{d}", "tr_G_SigmaQ": frac_str(tr_inf), "j_star": frac_str(j_star)}


def check_09_rope_centralizer_bk_and_qknorm() -> dict[str, object]:
    """Verify RoPE 2x2 SO(2) centralizer commutativity, b_k bias decoupling, & Post-QK-Norm folding."""
    rng = det_lcg_stream(707)
    # 1. RoPE centralizer & arbitrary 2p-dim block-diagonal RoPE-WD-CSD invariance (p=4 -> d=8)
    for _ in range(10):
        a, b = rng(7, 5), rng(7, 5)
        c = Fraction(abs(rng(9, 1).numerator) + 1, 4)
        R = [[a, -b], [b, a]]
        S = [[c, Fraction(0)], [Fraction(0), c]]
        Sinv = [[Fraction(1) / c, Fraction(0)], [Fraction(0), Fraction(1) / c]]
        require(mat_mul(S, R) == mat_mul(R, S), "2x2 scalar gauge must commute with RoPE rotation")
        q = [rng(7, 3), rng(7, 3)]
        k = [rng(7, 3), rng(7, 3)]
        lhs = dot(mat_vec(R, mat_vec(S, q)), mat_vec(R, mat_vec(Sinv, k)))
        rhs = dot(mat_vec(R, q), mat_vec(R, k))
        require(lhs == rhs, "RoPE-WD-CSD dot invariance failed")
        # Post-QK-Norm gain folding invariance (arbitrary nq, nk != 0, gains gq, gk)
        nq = Fraction(abs(rng(5, 1).numerator) + 1, 2)
        nk = Fraction(abs(rng(5, 1).numerator) + 1, 2)
        gq = [rng(5, 3), rng(5, 3)]
        gk = [rng(5, 3), rng(5, 3)]
        u = [rng(7, 4), rng(7, 4)]
        v = [rng(7, 4), rng(7, 4)]
        qf = [(c * gq[i]) * (u[i] / nq) for i in range(2)]
        kf = [((Fraction(1) / c) * gk[i]) * (v[i] / nk) for i in range(2)]
        q0 = [gq[i] * (u[i] / nq) for i in range(2)]
        k0 = [gk[i] * (v[i] / nk) for i in range(2)]
        require(dot(mat_vec(R, qf), mat_vec(R, kf)) == dot(mat_vec(R, q0), mat_vec(R, k0)),
                "Post-QK-Norm gain folding invariance failed")
    # 2. b_k bias decoupling (n=6, huge b_k = 100x keys -> identically 0 deviation slack!)
    n = 6
    L = make_unit_upper_and_diag(n, rng)
    Linv = mat_inv_gauss(L)
    q = [rng(7, 3) for _ in range(n)]
    k = [rng(7, 3) for _ in range(n)]
    mu = [rng(7, 3) for _ in range(n)]
    bk = [Fraction(100) * rng(9, 1) for _ in range(n)]
    kb = [k[i] + bk[i] for i in range(n)]
    mub = [mu[i] + bk[i] for i in range(n)]
    d1 = dot(q, kb) - dot(q, mub)
    d2 = dot(q, vec_sub(k, mu))
    d3 = dot(mat_vec(mat_T(L), q), mat_vec(Linv, vec_sub(k, mu)))
    require(d1 == d2 == d3, "b_k bias decoupling failed")
    return {
        "rope_pairs_tested": 10,
        "qknorm_folding_error": "0",
        "bk_bias_decoupling_dim": n,
        "bk_slack_delta": "0",
    }


def check_10_approx_congruence_residual_bound() -> dict[str, object]:
    """Verify exact approximate-congruence residual bound ((L^T q).(Linv d) - q.d)^2 <= ||q||^2 ||E||_F^2 ||d||^2."""
    rng = det_lcg_stream(808)
    tested = 0
    for n in (2, 3, 5):
        L = make_unit_upper_and_diag(n, rng)
        Linv_exact = mat_inv_gauss(L)
        # Perturb Linv by tiny exact rational defect delta ~ 10^-6
        Linv_approx = [
            [Linv_exact[i][j] + Fraction(1, 1_000_000) * rng(3, 1) for j in range(n)]
            for i in range(n)
        ]
        prod = mat_mul(L, Linv_approx)
        I_n = mat_eye(n)
        E = [[prod[i][j] - I_n[i][j] for j in range(n)] for i in range(n)]
        e_frob_sq = frob_inner(E, E)
        require(e_frob_sq > 0, "perturbed inverse must have nonzero defect E")
        for _ in range(4):
            q = [rng(7, 3) for _ in range(n)]
            d = [rng(7, 3) for _ in range(n)]
            err = dot(mat_vec(mat_T(L), q), mat_vec(Linv_approx, d)) - dot(q, d)
            rhs = norm_sq(q) * e_frob_sq * norm_sq(d)
            require(err * err <= rhs, f"approx congruence residual bound failed for n={n}")
            tested += 1
    return {"dimensions": [2, 3, 5], "perturbed_pairs_verified": tested}


# =============================================================================
# Planted-Fault Adversarial Controls (9/9 MUST Fail Closed)
# =============================================================================

def run_planted_faults() -> dict[str, str]:
    faults: dict[str, Callable[[], None]] = {}

    def f1_non_inverse_breaks_congruence() -> None:
        L = [[Fraction(2), Fraction(1)], [Fraction(0), Fraction(1)]]
        L_bad = [[Fraction(1, 2), Fraction(0)], [Fraction(0), Fraction(1)]]  # missing -1/2
        q = [Fraction(3), Fraction(5)]
        k = [Fraction(7), Fraction(11)]
        require(dot(mat_vec(mat_T(L), q), mat_vec(L_bad, k)) == dot(q, k), "non-inverse congruence broke")

    def f2_untransposed_L_breaks_congruence() -> None:
        L = [[Fraction(2), Fraction(1)], [Fraction(0), Fraction(1)]]
        Linv = mat_inv_gauss(L)
        q = [Fraction(3), Fraction(5)]
        k = [Fraction(7), Fraction(11)]
        # Fault: using L q instead of L^T q
        require(dot(mat_vec(L, q), mat_vec(Linv, k)) == dot(q, k), "untransposed L broke congruence")

    def f3_singular_L_rejected() -> None:
        L_sing = [[Fraction(2), Fraction(4)], [Fraction(1), Fraction(2)]]
        _ = mat_inv_gauss(L_sing)

    def f4_margin_exceeded_causes_false_prune() -> None:
        # Key k=(10, 0), c=(0, 0), q=(1, 0), tau=9 < q.k=10: r_sq=100, margin=9 -> 100 <= 81 is FALSE!
        q = [Fraction(1), Fraction(0)]
        k = [Fraction(10), Fraction(0)]
        c = [Fraction(0), Fraction(0)]
        tau = Fraction(9)
        r_sq = norm_sq(vec_sub(k, c))
        margin = tau - dot(q, c)
        require(norm_sq(q) * r_sq <= margin * margin, "certificate rejected unsafe prune")

    def f5_negative_margin_blocked() -> None:
        # Even though (tau - q.c)^2 = (-100)^2 = 10000 >= ||q||^2 r^2 = 1, margin < 0 MUST be blocked!
        q = [Fraction(1), Fraction(0)]
        k = [Fraction(1), Fraction(0)]
        c = [Fraction(0), Fraction(0)]
        tau = Fraction(-100)
        margin = tau - dot(q, c)
        require(margin >= 0 and dot(q, k) <= tau, "negative margin guard caught invalid sign")

    def f6_non_optimal_diag_misses_infimum() -> None:
        # alpha=(1/100, 16), beta=(100, 1/4), infimum=9; perturbing m_1 from 1/8 to 1/4 gives > 9
        j_pert = (Fraction(100) * Fraction(1, 100) + Fraction(1, 4) * Fraction(16)) * (
            Fraction(100) / Fraction(100) + Fraction(1, 4) / Fraction(1, 4)
        )
        require(j_pert == Fraction(9), f"perturbed diagonal j={j_pert} != 9")

    def f7_diagonal_cannot_beat_97_on_noncommuting_2x2() -> None:
        # Closest rational point to sqrt(29/1) / sqrt(5/4): d0 = 24, d1 = 5 -> ratio = 24/5
        d0, d1 = Fraction(24), Fraction(5)
        j_d = (d0 + Fraction(4) * d1) * (Fraction(29) / d0 + Fraction(5) / d1)
        require(j_d <= Fraction(97), f"diagonal metric j={j_d} > 97 cannot match non-commuting 81")

    def f8_wrong_riccati_factor_breaks_optimality() -> None:
        # Non-symmetric/wrong G_bad != G breaks G Sigma_Q G = Sigma_K
        W_Q = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(2)]]
        Sigma_Q = mat_mul(W_Q, mat_T(W_Q))
        G_true = [[Fraction(5), Fraction(1)], [Fraction(1), Fraction(1)]]
        Sigma_K = mat_mul(mat_mul(G_true, Sigma_Q), G_true)
        G_bad = [[Fraction(5), Fraction(2)], [Fraction(1), Fraction(1)]]
        require(mat_mul(mat_mul(G_bad, Sigma_Q), G_bad) == Sigma_K, "wrong Riccati factor caught")

    def f9_pre_qknorm_folding_breaks_invariance() -> None:
        # Folding non-uniform scale (c0=10, c1=1/10) BEFORE RMS norm breaks invariance!
        u = [Fraction(1), Fraction(1)]
        v = [Fraction(1), Fraction(2)]
        # Unfolded normalized: u / rms(u), v / rms(v); compare squared dot ratios without sqrt:
        # (u.v)^2 / (||u||^2 ||v||^2) vs ((c u).(c^{-1} v))^2 / (||c u||^2 ||c^{-1} v||^2)
        c = [Fraction(10), Fraction(1, 10)]
        cu = [c[0] * u[0], c[1] * u[1]]
        cv = [v[0] / c[0], v[1] / c[1]]
        raw_cos_sq = (dot(u, v) ** 2) / (norm_sq(u) * norm_sq(v))
        pre_cos_sq = (dot(cu, cv) ** 2) / (norm_sq(cu) * norm_sq(cv))
        require(pre_cos_sq == raw_cos_sq, "pre-QK-Norm non-uniform folding broke invariance")

    faults["F1_non_inverse_congruence"] = f1_non_inverse_breaks_congruence
    faults["F2_untransposed_L"] = f2_untransposed_L_breaks_congruence
    faults["F3_singular_L_inverse"] = f3_singular_L_rejected
    faults["F4_unsafe_margin_prune"] = f4_margin_exceeded_causes_false_prune
    faults["F5_negative_margin_sign"] = f5_negative_margin_blocked
    faults["F6_non_optimal_diag"] = f6_non_optimal_diag_misses_infimum
    faults["F7_diag_vs_noncommuting_2x2"] = f7_diagonal_cannot_beat_97_on_noncommuting_2x2
    faults["F8_wrong_riccati_factor"] = f8_wrong_riccati_factor_breaks_optimality
    faults["F9_pre_qknorm_folding_broken"] = f9_pre_qknorm_folding_breaks_invariance

    results: dict[str, str] = {}
    for name, fn in faults.items():
        caught = False
        try:
            fn()
        except RuntimeError:
            caught = True
        require(caught, f"Planted fault {name} was NOT caught!")
        results[name] = "CAUGHT"
    return results


def main() -> int:
    checks = {
        "C01_congruence_invariance": check_01_congruence_invariance(),
        "C02_lagrange_cauchy_schwarz": check_02_lagrange_cauchy_schwarz(),
        "C03_certified_pruning_minimax": check_03_certified_pruning_and_minimax(),
        "C04_diag_kubo_ando_arbitrary_n": check_04_diag_kubo_ando_arbitrary_n(),
        "C05_grand10x_diagonal_witness": check_05_grand10x_diagonal_witness(),
        "C06_noncommuting_2x2_spd": check_06_noncommuting_2x2_spd_witness(),
        "C07_noncommuting_3x3_4x4_spd": check_07_noncommuting_3x3_and_4x4_spd(),
        "C08_rectangular_frob_kubo_ando": check_08_frob_cauchy_schwarz_and_rank_def(),
        "C09_rope_centralizer_bk_qknorm": check_09_rope_centralizer_bk_and_qknorm(),
        "C10_approx_congruence_residual": check_10_approx_congruence_residual_bound(),
    }
    faults = run_planted_faults()
    report = {
        "oracle": "verify_wd_csd_theorem.py",
        "arithmetic": "exact_int_Fraction_zero_floats",
        "checks_passed": f"{len(checks)}/{len(checks)}",
        "planted_faults_caught": f"{len(faults)}/{len(faults)}",
        "checks": checks,
        "planted_faults": faults,
    }
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
