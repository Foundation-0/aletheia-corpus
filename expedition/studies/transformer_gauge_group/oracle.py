"""Zero-shared-code exact-Q algebraic oracle for EXP-TRANSFORMER-GAUGE-GROUP.

Strictly exact rational arithmetic over Python `int`, `fractions.Fraction`, and
`math.{gcd, isqrt}` ONLY:
  - Zero `float`, zero `numpy`, zero `ast.Div` (`/`), zero `pow` (`**`), zero `json`
    imports inside the oracle module.
  - Zero shared code with `bench_gauge.py`.
  - Independently verifies all 4 theorem families, exact group closure (`id`, `comp`, `inv`),
    exact `U_64 = (1/2) H_4 (x) (1/4) H_16` (Sylvester Hadamard) orthogonality, all minimal
    exact-Q obstruction witnesses, and closed-form `D^*` strict dominance over `O(d_h)`.
"""

from __future__ import annotations

from fractions import Fraction
import math
import sys
from typing import Any, Callable, Sequence


class OracleError(RuntimeError):
    """Fail-closed exact-Q oracle error carrying a structured diagnostic code."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message


def require_ok(cond: bool, code: str, message: str) -> None:
    """Fail-closed invariant check (zero bare asserts)."""
    if type(cond) is not bool or not cond:
        raise OracleError(code, message)


def validate_strict_int(value: Any, name: str) -> int:
    """Accept exact Python int only (rejecting bool and float)."""
    require_ok(type(value) is int, "ORACLE_STRICT_INT", f"{name} must be exact int")
    return value


def q_int(n: int) -> Fraction:
    validate_strict_int(n, "n")
    return Fraction(n, 1)


def q_make(num: int, den: int) -> Fraction:
    validate_strict_int(num, "num")
    validate_strict_int(den, "den")
    require_ok(den > 0, "ORACLE_DEN_POS", f"denominator must be > 0, got {den}")
    g = math.gcd(abs(num), den)
    return Fraction(num // g, den // g)


def q_mul(a: Fraction, b: Fraction) -> Fraction:
    return Fraction(a.numerator * b.numerator, a.denominator * b.denominator)


def q_inv(a: Fraction) -> Fraction:
    require_ok(a.numerator != 0, "ORACLE_ZERO_INV", "cannot invert zero Fraction")
    if a.numerator > 0:
        return Fraction(a.denominator, a.numerator)
    return Fraction(-a.denominator, -a.numerator)


def q_div(a: Fraction, b: Fraction) -> Fraction:
    return q_mul(a, q_inv(b))


def q_sq(a: Fraction) -> Fraction:
    return q_mul(a, a)


def q_abs(a: Fraction) -> Fraction:
    return -a if a.numerator < 0 else a


def q_str(a: Fraction) -> str:
    return f"{a.numerator}/{a.denominator}"


Q0 = Fraction(0, 1)
Q1 = Fraction(1, 1)


def eye_q(n: int) -> list[list[Fraction]]:
    validate_strict_int(n, "n")
    require_ok(n > 0, "ORACLE_DIM_POS", "dimension must be > 0")
    return [[Q1 if i == j else Q0 for j in range(n)] for i in range(n)]


def diag_q(vals: Sequence[Fraction]) -> list[list[Fraction]]:
    n = len(vals)
    require_ok(n > 0, "ORACLE_EMPTY_DIAG", "diagonal must be non-empty")
    return [[vals[i] if i == j else Q0 for j in range(n)] for i in range(n)]


def transpose_q(a: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
    m = len(a)
    require_ok(m > 0, "ORACLE_EMPTY_MAT", "matrix must be non-empty")
    n = len(a[0])
    require_ok(n > 0, "ORACLE_EMPTY_ROW", "matrix row must be non-empty")
    return [[a[i][j] for i in range(m)] for j in range(n)]


def matmul_q(
    a: Sequence[Sequence[Fraction]],
    b: Sequence[Sequence[Fraction]],
) -> list[list[Fraction]]:
    m = len(a)
    k = len(a[0])
    require_ok(len(b) == k, "ORACLE_SHAPE_MISMATCH", "matmul inner dimension mismatch")
    n = len(b[0])
    out: list[list[Fraction]] = []
    for i in range(m):
        row: list[Fraction] = []
        for j in range(n):
            acc = Q0
            for t in range(k):
                acc = acc + q_mul(a[i][t], b[t][j])
            row.append(acc)
        out.append(row)
    return out


def matvec_q(a: Sequence[Sequence[Fraction]], x: Sequence[Fraction]) -> list[Fraction]:
    k = len(a[0])
    require_ok(len(x) == k, "ORACLE_SHAPE_MISMATCH", "matvec dimension mismatch")
    out: list[Fraction] = []
    for row in a:
        acc = Q0
        for r_val, x_val in zip(row, x):
            acc = acc + q_mul(r_val, x_val)
        out.append(acc)
    return out


def dot_q(u: Sequence[Fraction], v: Sequence[Fraction]) -> Fraction:
    require_ok(len(u) == len(v), "ORACLE_SHAPE_MISMATCH", "dot dimension mismatch")
    acc = Q0
    for a_val, b_val in zip(u, v):
        acc = acc + q_mul(a_val, b_val)
    return acc


def vec_max_abs_diff_q(u: Sequence[Fraction], v: Sequence[Fraction]) -> Fraction:
    require_ok(len(u) == len(v), "ORACLE_SHAPE_MISMATCH", "vec diff dimension mismatch")
    best = Q0
    for a_val, b_val in zip(u, v):
        d = q_abs(a_val - b_val)
        if d > best:
            best = d
    return best


def mat_max_abs_diff_q(
    a: Sequence[Sequence[Fraction]],
    b: Sequence[Sequence[Fraction]],
) -> Fraction:
    require_ok(len(a) == len(b), "ORACLE_SHAPE_MISMATCH", "mat diff row mismatch")
    best = Q0
    for r_a, r_b in zip(a, b):
        d = vec_max_abs_diff_q(r_a, r_b)
        if d > best:
            best = d
    return best


def det_q(mat: Sequence[Sequence[Fraction]]) -> Fraction:
    """Exact rational (Fraction) Gaussian elimination determinant for square rational matrices."""
    n = len(mat)
    require_ok(n > 0 and all(len(r) == n for r in mat), "ORACLE_NON_SQUARE", "det requires square matrix")
    a = [list(row) for row in mat]
    sign = Q1
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if a[r][col] != Q0:
                piv = r
                break
        if piv < 0:
            return Q0
        if piv != col:
            a[col], a[piv] = a[piv], a[col]
            sign = -sign
        piv_val = a[col][col]
        for r in range(col + 1, n):
            if a[r][col] != Q0:
                factor = q_div(a[r][col], piv_val)
                for c in range(col, n):
                    a[r][c] = a[r][c] - q_mul(factor, a[col][c])
    det = sign
    for i in range(n):
        det = q_mul(det, a[i][i])
    return det


def build_h4_int() -> list[list[int]]:
    return [
        [1, 1, 1, 1],
        [1, -1, 1, -1],
        [1, 1, -1, -1],
        [1, -1, -1, 1],
    ]


def build_sylvester_h16_int() -> list[list[int]]:
    """Exact 16x16 Sylvester Hadamard matrix H_16 (Had_{16.1}, verified H^T H = 16 I)."""
    h2 = [[1, 1], [1, -1]]
    h4 = [[h2[i >> 1][j >> 1] * h2[i & 1][j & 1] for j in range(4)] for i in range(4)]
    h8 = [[h2[i >> 2][j >> 2] * h4[i & 3][j & 3] for j in range(8)] for i in range(8)]
    h16 = [[h2[i >> 3][j >> 3] * h8[i & 7][j & 7] for j in range(16)] for i in range(16)]
    return h16


def build_u64_q() -> list[list[Fraction]]:
    """Exact rational U_64 = (1/2) H_4 (x) (1/4) H_16 (Sylvester) satisfying U_64^T U_64 = I_64."""
    h4 = build_h4_int()
    h16 = build_sylvester_h16_int()
    out: list[list[Fraction]] = []
    for i4 in range(4):
        for i16 in range(16):
            row: list[Fraction] = []
            for j4 in range(4):
                for j16 in range(16):
                    row.append(q_make(h4[i4][j4] * h16[i16][j16], 8))
            out.append(row)
    return out


def verify_family1_gqa_vo() -> dict[str, Any]:
    """Theorem Family 1: GQA V -> O Full GL(d_h) invariance, non-orthogonality, & rigidity."""
    d_model = 6
    d_h = 4
    seq = 3
    kv_of = (0, 0, 1, 1)
    n_q = len(kv_of)
    n_kv = 2

    # Construct exact rational U_4 = (1/2) H_4 and non-orthogonal M_h = U_4 * D_h^{-1}
    h4 = build_h4_int()
    u4 = [[q_make(h4[i][j], 2) for j in range(4)] for i in range(4)]
    require_ok(
        mat_max_abs_diff_q(matmul_q(transpose_q(u4), u4), eye_q(4)) == Q0,
        "F1_U4_NOT_ORTH",
        "U_4^T U_4 != I_4",
    )

    # Also verify exact 64x64 U_64 orthogonality in Q
    u64 = build_u64_q()
    u64_err = mat_max_abs_diff_q(matmul_q(transpose_q(u64), u64), eye_q(64))
    require_ok(u64_err == Q0, "F1_U64_NOT_ORTH", f"U_64^T U_64 != I_64: {u64_err}")

    d_scales = [
        [q_make(2, 1), q_make(1, 3), q_make(5, 2), q_make(1, 4)],
        [q_make(3, 2), q_make(4, 1), q_make(1, 5), q_make(7, 3)],
    ]
    m_list: list[list[list[Fraction]]] = []
    minv_list: list[list[list[Fraction]]] = []
    for h in range(n_kv):
        d_mat = diag_q(d_scales[h])
        d_inv_mat = diag_q([q_inv(v) for v in d_scales[h]])
        m_h = matmul_q(u4, d_inv_mat)
        minv_h = matmul_q(d_mat, transpose_q(u4))
        require_ok(
            mat_max_abs_diff_q(matmul_q(minv_h, m_h), eye_q(d_h)) == Q0,
            "F1_LEFT_INV_FAIL",
            f"M_inv * M != I on kv head {h}",
        )
        require_ok(
            mat_max_abs_diff_q(matmul_q(m_h, minv_h), eye_q(d_h)) == Q0,
            "F1_RIGHT_INV_FAIL",
            f"M * M_inv != I on kv head {h}",
        )
        orth_gap = mat_max_abs_diff_q(matmul_q(transpose_q(m_h), m_h), eye_q(d_h))
        require_ok(
            orth_gap > Q0,
            "F1_ACCIDENTALLY_ORTH",
            f"M_{h} should be strictly non-orthogonal",
        )
        m_list.append(m_h)
        minv_list.append(minv_h)

    # Deterministic exact rational GQA weights, attention weights, and input sequence
    w_v = [
        [[q_make(((h + 1) * (i + 2) - 3 * (j + 1)), 5) for j in range(d_model)] for i in range(d_h)]
        for h in range(n_kv)
    ]
    w_o = [
        [[q_make(((r + 2) * (j + 1) - 2 * i + 1), 7) for j in range(d_h)] for i in range(d_model)]
        for r in range(n_q)
    ]
    alpha = [
        [q_make(1 + r + t, 3 + 2 * r + 3 * t) for t in range(seq)]
        for r in range(n_q)
    ]
    x_seq = [
        [q_make((t + 1) * (j - 2) + 3, 4) for j in range(d_model)]
        for t in range(seq)
    ]

    def gqa_forward(
        wv_in: Sequence[Sequence[Sequence[Fraction]]],
        wo_in: Sequence[Sequence[Sequence[Fraction]]],
    ) -> list[Fraction]:
        total = [Q0 for _ in range(d_model)]
        for r in range(n_q):
            h = kv_of[r]
            ctx = [Q0 for _ in range(d_h)]
            for t in range(seq):
                vt = matvec_q(wv_in[h], x_seq[t])
                for j in range(d_h):
                    ctx[j] = ctx[j] + q_mul(alpha[r][t], vt[j])
            head_out = matvec_q(wo_in[r], ctx)
            for i in range(d_model):
                total[i] = total[i] + head_out[i]
        return total

    base_out = gqa_forward(w_v, w_o)
    wv_tx = [matmul_q(m_list[h], w_v[h]) for h in range(n_kv)]
    wo_tx = [matmul_q(w_o[r], minv_list[kv_of[r]]) for r in range(n_q)]
    tx_out = gqa_forward(wv_tx, wo_tx)
    inv_residual = vec_max_abs_diff_q(base_out, tx_out)
    require_ok(inv_residual == Q0, "F1_GQA_INV_FAIL", f"GQA GL(d_h) residual {inv_residual} != 0")

    # Broadcast rigidity obstruction: query head 1 uses identity instead of minv_list[0]
    wo_bad = [wo_tx[0], w_o[1], wo_tx[2], wo_tx[3]]
    bad_out = gqa_forward(wv_tx, wo_bad)
    rigidity_err = vec_max_abs_diff_q(base_out, bad_out)
    require_ok(rigidity_err > Q0, "F1_RIGIDITY_NOT_OBSTRUCTED", "mismatched GQA heads gave zero error")

    return {
        "u4_orth_residual": q_str(Q0),
        "u64_orth_residual": q_str(u64_err),
        "non_orthogonal_gap_kv0": q_str(
            mat_max_abs_diff_q(matmul_q(transpose_q(m_list[0]), m_list[0]), eye_q(d_h))
        ),
        "gqa_gl_invariance_residual": q_str(inv_residual),
        "gqa_broadcast_obstruction_err": q_str(rigidity_err),
        "pass": True,
    }


def _rot2_q(c: Fraction, s: Fraction) -> list[list[Fraction]]:
    return [[c, -s], [s, c]]


def _cstar_q(a: Fraction, b: Fraction) -> list[list[Fraction]]:
    return [[a, -b], [b, a]]


def _cstar_tinv_q(a: Fraction, b: Fraction) -> list[list[Fraction]]:
    nsq = q_sq(a) + q_sq(b)
    inv_n = q_inv(nsq)
    return _cstar_q(q_mul(inv_n, a), q_mul(inv_n, b))


def _rot_pow_q(c: Fraction, s: Fraction, k: int) -> tuple[Fraction, Fraction]:
    """Exact integer power of unit-circle rotation (c + i*s)^k over Q."""
    validate_strict_int(k, "k")
    require_ok(k >= 0, "ORACLE_NEG_POW", "rotation power k must be >= 0")
    rc, rs = Q1, Q0
    for _ in range(k):
        rc, rs = q_mul(rc, c) - q_mul(rs, s), q_mul(rc, s) + q_mul(rs, c)
    return rc, rs


def verify_family2_rope_and_qknorm() -> dict[str, Any]:
    """Theorem Family 2: RoPE (C^*)^{d_h/2} centralizer, Sylvester obstruction, & QK-Norm."""
    # 3 distinct exact rational unit-circle Pythagorean plane frequencies
    freqs = [
        (q_make(3, 5), q_make(4, 5)),
        (q_make(5, 13), q_make(12, 13)),
        (q_make(8, 17), q_make(15, 17)),
    ]
    for idx, (c, s) in enumerate(freqs):
        require_ok(q_sq(c) + q_sq(s) == Q1, "F2_NOT_UNIT", f"freq {idx} not on unit circle")

    # Non-orthogonal C^* elements per plane (norms 5, 13, 17 != 1)
    ab_list = [
        (q_make(2, 1), q_make(1, 1)),
        (q_make(3, 1), q_make(-2, 1)),
        (q_make(1, 1), q_make(4, 1)),
    ]
    q_planes = [
        [q_make(3, 2), q_make(-5, 3)],
        [q_make(7, 4), q_make(1, 2)],
        [q_make(-2, 5), q_make(9, 4)],
    ]
    k_planes = [
        [q_make(-4, 3), q_make(2, 5)],
        [q_make(3, 7), q_make(-6, 5)],
        [q_make(5, 2), q_make(3, 8)],
    ]

    # Check exact invariance across ALL 16 (m, n) in {0,1,2,3}^2
    max_rope_res = Q0
    for m_pos in range(4):
        for n_pos in range(4):
            score_orig = Q0
            score_tx = Q0
            for p in range(3):
                c_p, s_p = freqs[p]
                cm, sm = _rot_pow_q(c_p, s_p, m_pos)
                cn, sn = _rot_pow_q(c_p, s_p, n_pos)
                rm = _rot2_q(cm, sm)
                rn = _rot2_q(cn, sn)
                m_p = _cstar_q(ab_list[p][0], ab_list[p][1])
                n_p = _cstar_tinv_q(ab_list[p][0], ab_list[p][1])
                score_orig = score_orig + dot_q(matvec_q(rm, q_planes[p]), matvec_q(rn, k_planes[p]))
                score_tx = score_tx + dot_q(
                    matvec_q(rm, matvec_q(m_p, q_planes[p])),
                    matvec_q(rn, matvec_q(n_p, k_planes[p])),
                )
            diff = q_abs(score_orig - score_tx)
            if diff > max_rope_res:
                max_rope_res = diff
    require_ok(max_rope_res == Q0, "F2_ROPE_CSTAR_FAIL", f"RoPE C^* residual {max_rope_res} != 0")

    # Non-C^* diagonal obstruction: exact at m == n, strictly broken at Delta = pi/2 (J)
    m_diag = [[q_int(2), Q0], [Q0, Q1]]
    n_diag = [[q_make(1, 2), Q0], [Q0, Q1]]
    j_mat = [[Q0, -Q1], [Q1, Q0]]
    q_w = [Q1, Q1]
    k_w = [Q1, Q1]
    same_pos_err = q_abs(dot_q(matvec_q(m_diag, q_w), matvec_q(n_diag, k_w)) - dot_q(q_w, k_w))
    rel_pos_err = q_abs(
        dot_q(matvec_q(m_diag, q_w), matvec_q(j_mat, matvec_q(n_diag, k_w)))
        - dot_q(q_w, matvec_q(j_mat, k_w))
    )
    require_ok(same_pos_err == Q0, "F2_SAME_POS_FAIL", "diag(2,1) should preserve m==n")
    require_ok(rel_pos_err > Q0, "F2_REL_POS_NOT_OBSTRUCTED", "diag(2,1) must break m!=n")

    # Cross-plane Sylvester 4x4 operator determinant for R(3/5,4/5) B - B R(5/13,12/13) = 0
    c1, s1 = freqs[0]
    c2, s2 = freqs[1]
    r1 = _rot2_q(c1, s1)
    r2 = _rot2_q(c2, s2)
    # Vectorize B = [b00, b01, b10, b11]; build 4x4 linear operator L(B) = R1 B - B R2
    sylv_cols: list[list[Fraction]] = []
    for basis_idx in range(4):
        b_mat = [[Q1 if (2 * r + c == basis_idx) else Q0 for c in range(2)] for r in range(2)]
        r1b = matmul_q(r1, b_mat)
        br2 = matmul_q(b_mat, r2)
        col = [r1b[r][c] - br2[r][c] for r in range(2) for c in range(2)]
        sylv_cols.append(col)
    sylv_op = transpose_q(sylv_cols)
    sylv_det = det_q(sylv_op)
    expected_sylv_det = q_mul(q_int(4), q_sq(c1 - c2))
    require_ok(
        sylv_det == expected_sylv_det and sylv_det > Q0,
        "F2_SYLVESTER_DET_FAIL",
        f"Sylvester det={sylv_det} != 4(c1-c2)^2={expected_sylv_det}",
    )

    # QK-Norm obstruction 1: non-orthogonal C^* scale imbalance breaks ||M q||^2 / ||q||^2
    m1_ns = _cstar_q(q_int(2), Q0)
    m2_ns = _cstar_q(Q1, Q0)
    qa1, qa2 = [Q1, Q0], [Q0, Q0]
    qb1, qb2 = [Q0, Q0], [Q1, Q0]
    na_tx = dot_q(matvec_q(m1_ns, qa1), matvec_q(m1_ns, qa1)) + dot_q(matvec_q(m2_ns, qa2), matvec_q(m2_ns, qa2))
    na_orig = dot_q(qa1, qa1) + dot_q(qa2, qa2)
    nb_tx = dot_q(matvec_q(m1_ns, qb1), matvec_q(m1_ns, qb1)) + dot_q(matvec_q(m2_ns, qb2), matvec_q(m2_ns, qb2))
    nb_orig = dot_q(qb1, qb1) + dot_q(qb2, qb2)
    norm_ratio_gap = q_abs(q_mul(na_tx, nb_orig) - q_mul(nb_tx, na_orig))
    require_ok(norm_ratio_gap > Q0, "F2_QKNORM_SCALE_NOT_OBSTRUCTED", "non-orthogonal C^* norm gap == 0")

    # QK-Norm obstruction 2: non-uniform gamma breaks SO(2) commutation
    g_nonunif = diag_q([q_int(2), Q1])
    so2_rot = _rot2_q(q_make(3, 5), q_make(4, 5))
    comm_err = mat_max_abs_diff_q(matmul_q(g_nonunif, so2_rot), matmul_q(so2_rot, g_nonunif))
    require_ok(comm_err > Q0, "F2_QKNORM_GAMMA_NOT_OBSTRUCTED", "non-uniform gamma commuted with SO(2)")

    # QK-Norm obstruction 3: eps = 0 scalar exact vs eps > 0 scalar obstructed
    lam = q_int(3)
    q_vec = [q_int(2), q_int(-1), q_int(4), q_int(1)]
    ms_orig = q_div(dot_q(q_vec, q_vec), q_int(4))
    q_lam = [q_mul(lam, v) for v in q_vec]
    ms_lam = q_div(dot_q(q_lam, q_lam), q_int(4))
    eps0_diff = q_abs(q_div(q_sq(q_lam[0]), ms_lam) - q_div(q_sq(q_vec[0]), ms_orig))
    eps_pos = q_make(1, 100)
    eps_pos_diff = q_abs(
        q_div(q_sq(q_lam[0]), ms_lam + eps_pos) - q_div(q_sq(q_vec[0]), ms_orig + eps_pos)
    )
    require_ok(eps0_diff == Q0, "F2_EPS0_SCALAR_FAIL", "eps=0 scalar invariance failed")
    require_ok(eps_pos_diff > Q0, "F2_EPSPOS_NOT_OBSTRUCTED", "eps>0 scalar obstruction failed")

    # QK-Norm residual symmetry: pair-uniform gamma + plane-wise SO(2) exact for ALL eps >= 0
    so2_planes = [_rot2_q(q_make(3, 5), q_make(4, 5)), _rot2_q(q_make(5, 13), q_make(12, 13)), _rot2_q(q_make(8, 17), q_make(15, 17))]
    gq_pair = [q_make(3, 2), q_make(5, 4), q_make(7, 3)]
    gk_pair = [q_make(2, 3), q_make(9, 5), q_make(4, 7)]
    norm_q_orig = sum((dot_q(q_planes[p], q_planes[p]) for p in range(3)), Q0)
    norm_q_rot = sum((dot_q(matvec_q(so2_planes[p], q_planes[p]), matvec_q(so2_planes[p], q_planes[p])) for p in range(3)), Q0)
    require_ok(norm_q_orig == norm_q_rot, "F2_PAIR_UNIF_NORM_FAIL", "SO(2) changed Q norm")
    pair_logit_orig = Q0
    pair_logit_rot = Q0
    for p in range(3):
        c_p, s_p = freqs[p]
        rm = _rot2_q(*_rot_pow_q(c_p, s_p, 2))
        rn = _rot2_q(*_rot_pow_q(c_p, s_p, 5))
        dq = diag_q([gq_pair[p], gq_pair[p]])
        dk = diag_q([gk_pair[p], gk_pair[p]])
        pair_logit_orig = pair_logit_orig + dot_q(
            matvec_q(rm, matvec_q(dq, q_planes[p])),
            matvec_q(rn, matvec_q(dk, k_planes[p])),
        )
        pair_logit_rot = pair_logit_rot + dot_q(
            matvec_q(rm, matvec_q(dq, matvec_q(so2_planes[p], q_planes[p]))),
            matvec_q(rn, matvec_q(dk, matvec_q(so2_planes[p], k_planes[p]))),
        )
    pair_res = q_abs(pair_logit_orig - pair_logit_rot)
    require_ok(pair_res == Q0, "F2_PAIR_UNIF_LOGIT_FAIL", f"pair-uniform SO(2) residual {pair_res}")

    # Sign flips exact even for non-uniform gamma
    sgn_mats = [diag_q([-Q1, -Q1]), diag_q([Q1, Q1]), diag_q([-Q1, -Q1])]
    gq_non = [diag_q([q_int(2), q_int(5)]), diag_q([q_int(3), q_int(1)]), diag_q([q_int(7), q_int(2)])]
    gk_non = [diag_q([q_int(4), q_int(3)]), diag_q([q_int(2), q_int(9)]), diag_q([q_int(5), q_int(6)])]
    sgn_orig = Q0
    sgn_tx = Q0
    for p in range(3):
        c_p, s_p = freqs[p]
        rm = _rot2_q(*_rot_pow_q(c_p, s_p, 1))
        rn = _rot2_q(*_rot_pow_q(c_p, s_p, 3))
        sgn_orig = sgn_orig + dot_q(
            matvec_q(rm, matvec_q(gq_non[p], q_planes[p])),
            matvec_q(rn, matvec_q(gk_non[p], k_planes[p])),
        )
        sgn_tx = sgn_tx + dot_q(
            matvec_q(rm, matvec_q(gq_non[p], matvec_q(sgn_mats[p], q_planes[p]))),
            matvec_q(rn, matvec_q(gk_non[p], matvec_q(sgn_mats[p], k_planes[p]))),
        )
    sgn_res = q_abs(sgn_orig - sgn_tx)
    require_ok(sgn_res == Q0, "F2_SIGN_FLIP_FAIL", f"sign flip residual {sgn_res}")

    return {
        "rope_multiplane_cstar_max_residual": q_str(max_rope_res),
        "non_cstar_same_pos_residual": q_str(same_pos_err),
        "non_cstar_rel_pos_obstruction_err": q_str(rel_pos_err),
        "sylvester_4x4_det": q_str(sylv_det),
        "qknorm_non_orth_ratio_gap": q_str(norm_ratio_gap),
        "qknorm_nonuniform_gamma_so2_comm_err": q_str(comm_err),
        "qknorm_eps0_scalar_residual": q_str(eps0_diff),
        "qknorm_eps_pos_scalar_obstruction_err": q_str(eps_pos_diff),
        "qknorm_pair_uniform_so2_residual": q_str(pair_res),
        "qknorm_sign_flip_residual": q_str(sgn_res),
        "pass": True,
    }


def rat_sigmoid_q(z: Fraction) -> Fraction:
    return q_mul(q_make(1, 2), Q1 + q_div(z, Q1 + q_abs(z)))


def rat_silu_q(z: Fraction) -> Fraction:
    return q_mul(z, rat_sigmoid_q(z))


def verify_family3_swiglu_and_preln() -> dict[str, Any]:
    """Theorem Family 3: SwiGLU up->down Diag, non-diag/SiLU gate obstructions, & Pre-LN."""
    d_model = 5
    d_ff = 4
    w_gate = [[q_make((i + 1) * (j - 2) + 1, 3) for j in range(d_model)] for i in range(d_ff)]
    w_up = [[q_make((2 * i - j + 3), 5) for j in range(d_model)] for i in range(d_ff)]
    w_down = [[q_make((i - 2 * j + 4), 7) for j in range(d_ff)] for i in range(d_model)]
    x = [q_make(3, 2), q_make(-1, 3), q_make(5, 4), q_make(-2, 1), q_make(1, 5)]

    def swiglu_eval(wg: Any, wu: Any, wd: Any, xin: Sequence[Fraction]) -> list[Fraction]:
        g_vec = [rat_silu_q(v) for v in matvec_q(wg, xin)]
        u_vec = matvec_q(wu, xin)
        hid = [q_mul(g_vec[j], u_vec[j]) for j in range(len(u_vec))]
        return matvec_q(wd, hid)

    d_ff_scales = [q_make(3, 1), q_make(1, 2), q_make(5, 3), q_make(2, 7)]
    d_mat = diag_q(d_ff_scales)
    d_inv_mat = diag_q([q_inv(v) for v in d_ff_scales])
    out_orig = swiglu_eval(w_gate, w_up, w_down, x)
    out_tx = swiglu_eval(w_gate, matmul_q(d_inv_mat, w_up), matmul_q(w_down, d_mat), x)
    swiglu_res = vec_max_abs_diff_q(out_orig, out_tx)
    require_ok(swiglu_res == Q0, "F3_SWIGLU_DIAG_FAIL", f"SwiGLU diag residual {swiglu_res}")

    # Non-diagonal shear obstruction on SwiGLU up -> down
    shear = [[Q1, Q1, Q0, Q0], [Q0, Q1, Q0, Q0], [Q0, Q0, Q1, Q0], [Q0, Q0, Q0, Q1]]
    shear_inv = [[Q1, -Q1, Q0, Q0], [Q0, Q1, Q0, Q0], [Q0, Q0, Q1, Q0], [Q0, Q0, Q0, Q1]]
    require_ok(
        mat_max_abs_diff_q(matmul_q(shear_inv, shear), eye_q(4)) == Q0,
        "F3_SHEAR_INV_FAIL",
        "shear inverse invalid",
    )
    out_shear = swiglu_eval(w_gate, matmul_q(shear, w_up), matmul_q(w_down, shear_inv), x)
    nondiag_err = vec_max_abs_diff_q(out_orig, out_shear)
    require_ok(nondiag_err > Q0, "F3_NONDIAG_NOT_OBSTRUCTED", "non-diagonal shear gave zero error")

    # SiLU gate non-homogeneity obstruction across all nontrivial scales and nonzero z
    min_gate_gap: Fraction | None = None
    for lam in (q_make(1, 2), q_int(2), q_int(3), -Q1):
        for z in (Q1, q_int(-2), q_make(3, 2)):
            gap = q_abs(rat_silu_q(q_mul(lam, z)) - q_mul(lam, rat_silu_q(z)))
            require_ok(gap > Q0, "F3_SILU_GATE_NOT_OBSTRUCTED", f"SiLU homogeneous at lam={lam}, z={z}")
            if min_gate_gap is None or gap < min_gate_gap:
                min_gate_gap = gap
    require_ok(min_gate_gap is not None and min_gate_gap > Q0, "F3_SILU_GAP_NONE", "missing gate gap")

    # Shared Pre-LN absorption across 3 branches + branch rigidity + Pareto conflict
    gamma = [q_make(2, 1), q_make(3, 2), q_make(5, 4), q_make(7, 3), q_make(1, 2)]
    s_in = [q_make(4, 1), q_make(1, 3), q_make(2, 5), q_make(3, 2), q_make(5, 1)]
    s_in_inv = [q_inv(v) for v in s_in]
    xhat = [q_make(1, 2), q_make(-3, 4), q_make(2, 3), q_make(5, 6), q_make(-1, 5)]
    branches = [w_gate, w_up, [[q_make(i + j + 1, 4) for j in range(d_model)] for i in range(3)]]
    preln_max_res = Q0
    for w_b in branches:
        y_orig = matvec_q(w_b, [q_mul(gamma[j], xhat[j]) for j in range(d_model)])
        y_tx = matvec_q(
            matmul_q(w_b, diag_q(s_in)),
            [q_mul(q_mul(s_in_inv[j], gamma[j]), xhat[j]) for j in range(d_model)],
        )
        d_b = vec_max_abs_diff_q(y_orig, y_tx)
        if d_b > preln_max_res:
            preln_max_res = d_b
    require_ok(preln_max_res == Q0, "F3_PRELN_FAIL", f"Pre-LN shared residual {preln_max_res}")

    # Mismatched branch diagonal obstruction
    s_wrong = [q_make(1, 1), q_make(1, 3), q_make(2, 5), q_make(3, 2), q_make(5, 1)]
    y_b0_orig = matvec_q(branches[0], [q_mul(gamma[j], xhat[j]) for j in range(d_model)])
    y_b0_bad = matvec_q(
        matmul_q(branches[0], diag_q(s_wrong)),
        [q_mul(q_mul(s_in_inv[j], gamma[j]), xhat[j]) for j in range(d_model)],
    )
    preln_rigidity_err = vec_max_abs_diff_q(y_b0_orig, y_b0_bad)
    require_ok(preln_rigidity_err > Q0, "F3_PRELN_RIGIDITY_FAIL", "mismatched Pre-LN diag gave zero err")

    # Exact 2-branch Pareto conflict: w1=(16,1), w2=(1,16), sigma=(1,1) => decoupled=50, shared>=68
    def phi_2ch(w_pair: tuple[Fraction, Fraction], d_pair: tuple[Fraction, Fraction]) -> Fraction:
        s_inv_sq = q_inv(q_sq(d_pair[0])) + q_inv(q_sq(d_pair[1]))
        w_d_sq = q_mul(w_pair[0], q_sq(d_pair[0])) + q_mul(w_pair[1], q_sq(d_pair[1]))
        return q_mul(s_inv_sq, w_d_sq)

    w1_p = (q_int(16), Q1)
    w2_p = (Q1, q_int(16))
    decoupled_opt = phi_2ch(w1_p, (q_make(1, 2), Q1)) + phi_2ch(w2_p, (q_int(2), Q1))
    require_ok(decoupled_opt == q_int(50), "F3_PARETO_DEC_FAIL", f"decoupled={decoupled_opt} != 50")
    min_shared: Fraction | None = None
    for d0_try in (q_make(1, 4), q_make(1, 2), Q1, q_int(2), q_int(4)):
        val = phi_2ch(w1_p, (d0_try, Q1)) + phi_2ch(w2_p, (d0_try, Q1))
        require_ok(val >= q_int(68), "F3_PARETO_BOUND_FAIL", f"shared={val} < 68 at d0={d0_try}")
        if min_shared is None or val < min_shared:
            min_shared = val
    require_ok(min_shared == q_int(68), "F3_PARETO_MIN_FAIL", f"min_shared={min_shared} != 68")

    return {
        "swiglu_diag_invariance_residual": q_str(swiglu_res),
        "swiglu_nondiag_obstruction_err": q_str(nondiag_err),
        "silu_gate_min_obstruction_gap": q_str(min_gate_gap),
        "preln_shared_3branch_residual": q_str(preln_max_res),
        "preln_branch_rigidity_err": q_str(preln_rigidity_err),
        "preln_pareto_decoupled_opt": q_str(decoupled_opt),
        "preln_pareto_shared_min": q_str(min_shared),
        "pass": True,
    }


def _apply_rows_mat2_q(
    mat2: Sequence[Sequence[Fraction]],
    w_rows: Sequence[Sequence[Fraction]],
) -> list[list[Fraction]]:
    return matmul_q(mat2, w_rows)


def _vo_distortion_q(
    a: Sequence[Fraction],
    b: Sequence[Fraction],
    d: Sequence[Fraction],
) -> Fraction:
    s1 = sum((q_div(q_sq(a[j]), q_sq(d[j])) for j in range(len(a))), Q0)
    s2 = sum((q_mul(q_sq(b[k]), q_sq(d[k])) for k in range(len(b))), Q0)
    return q_mul(s1, s2)


def _vo_lagrange_rhs_q(
    a: Sequence[Fraction],
    b: Sequence[Fraction],
    d: Sequence[Fraction],
) -> Fraction:
    n = len(a)
    acc = Q0
    for j in range(n):
        uj = q_div(a[j], d[j])
        vj = q_mul(b[j], d[j])
        for k in range(n):
            uk = q_div(a[k], d[k])
            vk = q_mul(b[k], d[k])
            acc = acc + q_sq(q_mul(uj, vk) - q_mul(uk, vj))
    return acc


def verify_family4_joint_block_and_dstar() -> dict[str, Any]:
    """Theorem Family 4: Full block composition, group laws (id/comp/inv), & D^* dominance."""
    d_model = 4
    n_q = 2
    n_kv = 1
    p_planes = 2
    d_h = 4
    d_ff = 4
    seq = 2
    kv_of = (0, 0)

    def make_block() -> dict[str, Any]:
        return {
            "gamma1": [q_make(2, 1), q_make(3, 2), q_make(5, 4), q_make(7, 5)],
            "W_Q": [
                [
                    [[q_make((r + 1) * (p + 2) + row - j, 5) for j in range(d_model)] for row in range(2)]
                    for p in range(p_planes)
                ]
                for r in range(n_q)
            ],
            "W_K": [
                [
                    [[q_make((h + 2) * (p + 1) - 2 * row + j, 7) for j in range(d_model)] for row in range(2)]
                    for p in range(p_planes)
                ]
                for h in range(n_kv)
            ],
            "W_V": [
                [[q_make((h + 1) * (i + 3) - j, 4) for j in range(d_model)] for i in range(d_h)]
                for h in range(n_kv)
            ],
            "W_O": [
                [[q_make((r + 2) * (j + 1) - i + 1, 6) for j in range(d_h)] for i in range(d_model)]
                for r in range(n_q)
            ],
            "gamma2": [q_make(3, 2), q_make(4, 3), q_make(1, 2), q_make(5, 3)],
            "W_gate": [[q_make(i - 2 * j + 3, 5) for j in range(d_model)] for i in range(d_ff)],
            "W_up": [[q_make(2 * i + j - 1, 4) for j in range(d_model)] for i in range(d_ff)],
            "W_down": [[q_make(i + 3 * j - 2, 7) for j in range(d_ff)] for i in range(d_model)],
        }

    def make_gauge(tag: int) -> dict[str, Any]:
        h4 = build_h4_int()
        u4 = [[q_make(h4[i][j], 2) for j in range(4)] for i in range(4)]
        if tag == 0:  # identity
            return {
                "s1": [Q1] * d_model,
                "M_vo": [eye_q(d_h)],
                "M_vo_inv": [eye_q(d_h)],
                "ab_qk": [[(Q1, Q0) for _ in range(p_planes)]],
                "s2": [Q1] * d_model,
                "d_ff": [Q1] * d_ff,
            }
        if tag == 1:
            d_vo = [q_make(2, 1), q_make(1, 3), q_make(3, 2), q_make(1, 2)]
            return {
                "s1": [q_make(2, 1), q_make(1, 3), q_make(5, 2), q_make(3, 4)],
                "M_vo": [matmul_q(u4, diag_q([q_inv(v) for v in d_vo]))],
                "M_vo_inv": [matmul_q(diag_q(d_vo), transpose_q(u4))],
                "ab_qk": [[(q_int(2), q_int(1)), (q_int(3), q_int(-1))]],
                "s2": [q_make(3, 2), q_make(2, 1), q_make(1, 4), q_make(5, 3)],
                "d_ff": [q_make(2, 1), q_make(1, 5), q_make(4, 3), q_make(3, 2)],
            }
        d_vo2 = [q_make(3, 2), q_make(2, 1), q_make(1, 4), q_make(5, 2)]
        return {
            "s1": [q_make(1, 2), q_make(4, 1), q_make(2, 3), q_make(7, 5)],
            "M_vo": [matmul_q(u4, diag_q([q_inv(v) for v in d_vo2]))],
            "M_vo_inv": [matmul_q(diag_q(d_vo2), transpose_q(u4))],
            "ab_qk": [[(q_int(1), q_int(-3)), (q_int(2), q_int(5))]],
            "s2": [q_make(1, 3), q_make(5, 2), q_make(3, 1), q_make(2, 7)],
            "d_ff": [q_make(1, 3), q_make(3, 2), q_make(2, 5), q_make(4, 1)],
        }

    def gauge_inv(g: dict[str, Any]) -> dict[str, Any]:
        ab_inv = []
        for h in range(n_kv):
            row_ab = []
            for a, b in g["ab_qk"][h]:
                nsq = q_sq(a) + q_sq(b)
                inv_n = q_inv(nsq)
                row_ab.append((q_mul(inv_n, a), -q_mul(inv_n, b)))
            ab_inv.append(row_ab)
        return {
            "s1": [q_inv(v) for v in g["s1"]],
            "M_vo": g["M_vo_inv"],
            "M_vo_inv": g["M_vo"],
            "ab_qk": ab_inv,
            "s2": [q_inv(v) for v in g["s2"]],
            "d_ff": [q_inv(v) for v in g["d_ff"]],
        }

    def gauge_comp(g2: dict[str, Any], g1: dict[str, Any]) -> dict[str, Any]:
        ab_c = []
        for h in range(n_kv):
            row_ab = []
            for (a2, b2), (a1, b1) in zip(g2["ab_qk"][h], g1["ab_qk"][h]):
                row_ab.append((q_mul(a2, a1) - q_mul(b2, b1), q_mul(a2, b1) + q_mul(b2, a1)))
            ab_c.append(row_ab)
        return {
            "s1": [q_mul(g1["s1"][j], g2["s1"][j]) for j in range(d_model)],
            "M_vo": [matmul_q(g2["M_vo"][h], g1["M_vo"][h]) for h in range(n_kv)],
            "M_vo_inv": [matmul_q(g1["M_vo_inv"][h], g2["M_vo_inv"][h]) for h in range(n_kv)],
            "ab_qk": ab_c,
            "s2": [q_mul(g1["s2"][j], g2["s2"][j]) for j in range(d_model)],
            "d_ff": [q_mul(g1["d_ff"][j], g2["d_ff"][j]) for j in range(d_ff)],
        }

    def apply_gauge(g: dict[str, Any], blk: dict[str, Any]) -> dict[str, Any]:
        s1_d = diag_q(g["s1"])
        s2_d = diag_q(g["s2"])
        dff_d = diag_q(g["d_ff"])
        dff_inv_d = diag_q([q_inv(v) for v in g["d_ff"]])
        return {
            "gamma1": [q_mul(q_inv(g["s1"][j]), blk["gamma1"][j]) for j in range(d_model)],
            "W_Q": [
                [
                    _apply_rows_mat2_q(_cstar_q(*g["ab_qk"][kv_of[r]][p]), matmul_q(blk["W_Q"][r][p], s1_d))
                    for p in range(p_planes)
                ]
                for r in range(n_q)
            ],
            "W_K": [
                [
                    _apply_rows_mat2_q(_cstar_tinv_q(*g["ab_qk"][h][p]), matmul_q(blk["W_K"][h][p], s1_d))
                    for p in range(p_planes)
                ]
                for h in range(n_kv)
            ],
            "W_V": [matmul_q(g["M_vo"][h], matmul_q(blk["W_V"][h], s1_d)) for h in range(n_kv)],
            "W_O": [matmul_q(blk["W_O"][r], g["M_vo_inv"][kv_of[r]]) for r in range(n_q)],
            "gamma2": [q_mul(q_inv(g["s2"][j]), blk["gamma2"][j]) for j in range(d_model)],
            "W_gate": matmul_q(blk["W_gate"], s2_d),
            "W_up": matmul_q(dff_inv_d, matmul_q(blk["W_up"], s2_d)),
            "W_down": matmul_q(blk["W_down"], dff_d),
        }

    def block_max_diff(b1: dict[str, Any], b2: dict[str, Any]) -> Fraction:
        best = max(
            vec_max_abs_diff_q(b1["gamma1"], b2["gamma1"]),
            vec_max_abs_diff_q(b1["gamma2"], b2["gamma2"]),
            mat_max_abs_diff_q(b1["W_gate"], b2["W_gate"]),
            mat_max_abs_diff_q(b1["W_up"], b2["W_up"]),
            mat_max_abs_diff_q(b1["W_down"], b2["W_down"]),
        )
        for r in range(n_q):
            best = max(best, mat_max_abs_diff_q(b1["W_O"][r], b2["W_O"][r]))
            for p in range(p_planes):
                best = max(best, mat_max_abs_diff_q(b1["W_Q"][r][p], b2["W_Q"][r][p]))
        for h in range(n_kv):
            best = max(best, mat_max_abs_diff_q(b1["W_V"][h], b2["W_V"][h]))
            for p in range(p_planes):
                best = max(best, mat_max_abs_diff_q(b1["W_K"][h][p], b2["W_K"][h][p]))
        return best

    def rat_norm_fn(v: Sequence[Fraction]) -> list[Fraction]:
        """Congruent exact-Q proxy norm v / (1 + ||v||^2) matching Lean's abstract normFn."""
        denom = Q1 + dot_q(v, v)
        return [q_div(x, denom) for x in v]

    def eval_block_all(
        blk: dict[str, Any],
        x_resid: Sequence[Sequence[Fraction]],
        x_norm1: Sequence[Sequence[Fraction]],
        alpha: Sequence[Sequence[Fraction]],
    ) -> tuple[list[Fraction], list[Fraction]]:
        freqs = [(q_make(3, 5), q_make(4, 5)), (q_make(5, 13), q_make(12, 13))]
        x1 = [[q_mul(blk["gamma1"][j], x_norm1[t][j]) for j in range(d_model)] for t in range(seq)]
        # Collect all RoPE attention logits across heads and (m, n)
        scores: list[Fraction] = []
        for r in range(n_q):
            h = kv_of[r]
            for m_pos in range(seq):
                for n_pos in range(seq):
                    sc = Q0
                    for p in range(p_planes):
                        rm = _rot2_q(*_rot_pow_q(freqs[p][0], freqs[p][1], m_pos))
                        rn = _rot2_q(*_rot_pow_q(freqs[p][0], freqs[p][1], n_pos))
                        qv = matvec_q(blk["W_Q"][r][p], x1[m_pos])
                        kv = matvec_q(blk["W_K"][h][p], x1[n_pos])
                        sc = sc + dot_q(matvec_q(rm, qv), matvec_q(rn, kv))
                    scores.append(sc)
        # Attention + O + Residual + Pre-MLP Norm + SwiGLU + Residual at cur=1
        attn = [Q0 for _ in range(d_model)]
        for r in range(n_q):
            h = kv_of[r]
            ctx = [Q0 for _ in range(d_h)]
            for t in range(seq):
                vt = matvec_q(blk["W_V"][h], x1[t])
                for j in range(d_h):
                    ctx[j] = ctx[j] + q_mul(alpha[r][t], vt[j])
            ho = matvec_q(blk["W_O"][r], ctx)
            for i in range(d_model):
                attn[i] = attn[i] + ho[i]
        h1 = [x_resid[1][i] + attn[i] for i in range(d_model)]
        h1n = rat_norm_fn(h1)
        mlp_in = [q_mul(blk["gamma2"][j], h1n[j]) for j in range(d_model)]
        g_act = [rat_silu_q(v) for v in matvec_q(blk["W_gate"], mlp_in)]
        u_act = matvec_q(blk["W_up"], mlp_in)
        mlp_out = matvec_q(blk["W_down"], [q_mul(g_act[j], u_act[j]) for j in range(d_ff)])
        y_out = [h1[i] + mlp_out[i] for i in range(d_model)]
        return scores, y_out

    blk0 = make_block()
    g_id = make_gauge(0)
    g1 = make_gauge(1)
    g2 = make_gauge(2)

    x_resid = [[q_make(t + j + 1, 3) for j in range(d_model)] for t in range(seq)]
    x_norm1 = [[q_make((t + 2) * (j - 1) + 1, 5) for j in range(d_model)] for t in range(seq)]
    alpha = [[q_make(1, 3), q_make(2, 3)], [q_make(3, 5), q_make(2, 5)]]

    sc0, y0 = eval_block_all(blk0, x_resid, x_norm1, alpha)
    blk1 = apply_gauge(g1, blk0)
    sc1, y1 = eval_block_all(blk1, x_resid, x_norm1, alpha)
    full_score_res = vec_max_abs_diff_q(sc0, sc1)
    full_out_res = vec_max_abs_diff_q(y0, y1)
    require_ok(full_score_res == Q0, "F4_FULL_SCORE_FAIL", f"full block score diff {full_score_res}")
    require_ok(full_out_res == Q0, "F4_FULL_OUT_FAIL", f"full block output diff {full_out_res}")

    # Group laws: id, inv, comp
    id_err = block_max_diff(apply_gauge(g_id, blk0), blk0)
    inv_err = block_max_diff(apply_gauge(gauge_inv(g1), blk1), blk0)
    comp_err = block_max_diff(apply_gauge(g2, blk1), apply_gauge(gauge_comp(g2, g1), blk0))
    require_ok(id_err == Q0, "F4_GROUP_ID_FAIL", f"id law err {id_err}")
    require_ok(inv_err == Q0, "F4_GROUP_INV_FAIL", f"inv law err {inv_err}")
    require_ok(comp_err == Q0, "F4_GROUP_COMP_FAIL", f"comp law err {comp_err}")

    # Exact closed-form D^* strict dominance witnesses + Lagrange identity
    # 1) Minimal 2-channel witness: sigma=(16,1), w_O=(1,16) => Phi(d^*)=64 < 289=Phi(1)
    a2 = [q_int(4), Q1]
    b2 = [Q1, q_int(4)]
    dstar2 = [q_int(2), q_make(1, 2)]
    d1_2 = [Q1, Q1]
    phi_dstar_2 = _vo_distortion_q(a2, b2, dstar2)
    phi_r2_2 = _vo_distortion_q(a2, b2, d1_2)
    cmin_2 = q_sq(dot_q(a2, b2))
    require_ok(phi_dstar_2 == q_int(64) and phi_dstar_2 == cmin_2, "F4_DSTAR2_FAIL", f"got {phi_dstar_2}")
    require_ok(phi_r2_2 == q_int(289) and phi_dstar_2 < phi_r2_2, "F4_R2_2_FAIL", f"got {phi_r2_2}")
    lag_r2_2 = _vo_lagrange_rhs_q(a2, b2, d1_2)
    require_ok(q_mul(q_int(2), phi_r2_2 - cmin_2) == lag_r2_2, "F4_LAG2_FAIL", "Lagrange 2ch mismatch")

    # 2) 4-channel heavy-tailed witness: sigma=(10000,625,81,1), w_O=(1,16,81,256)
    #    a=(100,25,9,1), b=(1,4,9,16), d^*=(10, 5/2, 1, 1/4)
    a4 = [q_int(100), q_int(25), q_int(9), Q1]
    b4 = [Q1, q_int(4), q_int(9), q_int(16)]
    dstar4 = [q_int(10), q_make(5, 2), Q1, q_make(1, 4)]
    d1_4 = [Q1, Q1, Q1, Q1]
    d_overshoot4 = [q_int(100), q_int(25), q_int(9), Q1]  # Sigma^{1/2} overshoot!
    phi_dstar_4 = _vo_distortion_q(a4, b4, dstar4)
    phi_r2_4 = _vo_distortion_q(a4, b4, d1_4)
    phi_over_4 = _vo_distortion_q(a4, b4, d_overshoot4)
    cmin_4 = q_sq(dot_q(a4, b4))
    require_ok(phi_dstar_4 == cmin_4, "F4_DSTAR4_FAIL", f"4ch dstar={phi_dstar_4} != min={cmin_4}")
    require_ok(phi_dstar_4 < phi_r2_4, "F4_R2_4_FAIL", "4ch dstar did not beat R_2")
    require_ok(phi_dstar_4 < phi_over_4, "F4_OVER4_FAIL", "4ch dstar did not beat Sigma^{1/2}")
    for tag_d, d_try, p_val in (("dstar", dstar4, phi_dstar_4), ("r2", d1_4, phi_r2_4), ("overshoot", d_overshoot4, phi_over_4)):
        rhs = _vo_lagrange_rhs_q(a4, b4, d_try)
        require_ok(q_mul(q_int(2), p_val - cmin_4) == rhs, "F4_LAG4_FAIL", f"4ch Lagrange failed on {tag_d}")

    # Verify exact integer square root sanity (uses math.isqrt cleanly)
    require_ok(math.isqrt(phi_dstar_2.numerator) == 8 and math.isqrt(phi_r2_2.numerator) == 17, "F4_ISQRT_FAIL", "isqrt mismatch")

    return {
        "full_block_score_residual": q_str(full_score_res),
        "full_block_output_residual": q_str(full_out_res),
        "group_id_residual": q_str(id_err),
        "group_inv_residual": q_str(inv_err),
        "group_comp_residual": q_str(comp_err),
        "vo_2ch_phi_dstar": q_str(phi_dstar_2),
        "vo_2ch_phi_r2": q_str(phi_r2_2),
        "vo_2ch_ratio_dstar_over_r2": q_str(q_div(phi_dstar_2, phi_r2_2)),
        "vo_4ch_phi_dstar": q_str(phi_dstar_4),
        "vo_4ch_phi_r2": q_str(phi_r2_4),
        "vo_4ch_phi_sigma_half_overshoot": q_str(phi_over_4),
        "pass": True,
    }


def run_all_exact_oracle_checks() -> dict[str, Any]:
    """Run all 4 theorem-family exact-Q oracle suites and return structured verdict."""
    f1 = verify_family1_gqa_vo()
    f2 = verify_family2_rope_and_qknorm()
    f3 = verify_family3_swiglu_and_preln()
    f4 = verify_family4_joint_block_and_dstar()
    all_pass = bool(f1["pass"] and f2["pass"] and f3["pass"] and f4["pass"])
    require_ok(all_pass, "ORACLE_OVERALL_FAIL", "one or more exact-Q families failed")
    return {
        "schema": "transformer_gauge_oracle_q.v1",
        "exact_q_only": True,
        "float_ops": 0,
        "family1_gqa_vo": f1,
        "family2_rope_qknorm": f2,
        "family3_swiglu_preln": f3,
        "family4_joint_dstar": f4,
        "overall_pass": all_pass,
    }


def _escape_json_str(s: str) -> str:
    out: list[str] = ['"']
    for ch in s:
        if ch == '"':
            out.append('\\"')
        elif ch == "\\":
            out.append("\\\\")
        elif ch == "\n":
            out.append("\\n")
        else:
            out.append(ch)
    out.append('"')
    return "".join(out)


def to_canonical_json(obj: Any) -> str:
    """Deterministic zero-json-import canonical serializer for exact-Q oracle output."""
    if obj is None:
        return "null"
    if type(obj) is bool:
        return "true" if obj else "false"
    if type(obj) is int:
        return str(obj)
    if type(obj) is str:
        return _escape_json_str(obj)
    if type(obj) is list or type(obj) is tuple:
        return "[" + ",".join(to_canonical_json(v) for v in obj) + "]"
    if type(obj) is dict:
        keys = sorted(obj.keys())
        for k in keys:
            require_ok(type(k) is str, "ORACLE_JSON_KEY", "dict keys must be str")
        items = [f"{_escape_json_str(k)}:{to_canonical_json(obj[k])}" for k in keys]
        return "{" + ",".join(items) + "}"
    raise OracleError("ORACLE_JSON_TYPE", f"unsupported JSON type: {type(obj).__name__}")


def main(argv: Sequence[str] | None = None) -> int:
    _ = argv
    res = run_all_exact_oracle_checks()
    sys.stdout.write(to_canonical_json(res) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
