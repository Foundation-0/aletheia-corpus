#!/usr/bin/env python3
"""
Exact Depth-k Schatten-Nuclear Obstruction Theorem for anthropics/FlashProve@9e2bdd8f
`ScaledGramIteration` vs. Reduced Bareiss Division-Free Integer PSD Certifier (AUDIT-027).

Cross-Lab Mathematical Bridge (`R3-P02`, #219):
  In `anthropics/FlashProve@9e2bdd8f` (`lean/IntegerModel/Bounds/ScaledGramIteration.lean`),
  operator-norm stretch bounds `||M v||_2 <= s ||v||_2` (equivalently `s^2 I - M M^T >= 0`)
  are certified via finite-depth `scaledChainFits(m, levels, M M^T, s^2)`, where each level
  replaces `G` by `c * A + E` with `||E||_F <= t`, `c*b + t <= limit`, and recurses on
  `A^T A` with limit `b^2`, terminating at `||G_final||_F <= limit_final`.

  THEOREM (Exact Depth-k Nuclear-Norm Obstruction — proved by induction on depth k >= 0):
    For ANY integer matrix M in Z^{m x n} (m >= 2), ANY finite level list `levels` of
    length k >= 0 (with arbitrary non-symmetric A_j, scales c_j >= 0, errors t_j >= 0,
    bounds b_j >= 0), if `scaledGramIterationFitsOf(M, m, n, levels, s)` holds, then
    the nuclear norm ||M M^T||_{S_1} = ||M||_F^2 satisfies:
        ||M||_F^2 <= m^{1 - 2^{-(k+1)}} * s^2
    Equivalently, in pure exact arbitrary-precision integers (ZERO floats):
        (||M||_F^2)^{2^{k+1}} <= m^{2^{k+1} - 1} * (s^2)^{2^{k+1}}.

  COROLLARY (Permanent Sharpness Separation):
    Whenever M has ||M||_F^2 = m * sigma_max(M)^2 (e.g. ANY Sylvester-Hadamard matrix H_m,
    scaled orthogonal block, or s_0 I_m with m >= 2), `FlashProve`'s `ScaledGramIteration`
    PROVABLY REJECTS the exact integer stretch bound s = sigma_max(M) at EVERY finite depth
    k >= 0 (forcing s_FP(k) >= s_exact + 1), whereas our Reduced Bareiss Division-Free
    Integer PSD Certifier (AUDIT-027) certifies `s^2 I - M M^T >= 0` at `s = sigma_max(M)`
    with EXACT ZERO SLACK in a single pass!

Pure Python 3 stdlib, zero floats, zero bare asserts, 4-mode isolated (-I) R4 clean.
"""

from __future__ import annotations

from fractions import Fraction
import json
import math
from typing import Any


def mat_mul_int(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    rows = len(A)
    inner = len(B)
    cols = len(B[0]) if B else 0
    out = [[0] * cols for _ in range(rows)]
    for i in range(rows):
        row_a = A[i]
        row_out = out[i]
        for k in range(inner):
            aik = row_a[k]
            if aik:
                row_b = B[k]
                for j in range(cols):
                    row_out[j] += aik * row_b[j]
    return out


def mat_transpose_int(A: list[list[int]]) -> list[list[int]]:
    if not A:
        return []
    rows, cols = len(A), len(A[0])
    return [[A[r][c] for r in range(rows)] for c in range(cols)]


def gram_mmt_int(M: list[list[int]]) -> list[list[int]]:
    """Compute G = M M^T (matching FlashProve `gramMatrixOf` on row side)."""
    return mat_mul_int(M, mat_transpose_int(M))


def frob_sq_int(A: list[list[int]]) -> int:
    """Exact integer sum of squares of entries (`sumSquaresOfEntries`)."""
    return sum(v * v for row in A for v in row)


def flashprove_scaled_chain_fits(
    computed: list[list[int]],
    levels: list[dict[str, Any]],
    limit: int,
) -> bool:
    """
    Exact Python transcription of `anthropics/FlashProve@9e2bdd8f`
    `IntegerModel/Bounds/ScaledGramIteration.lean`: `scaledChainFits`.
    """
    if limit < 0:
        return False
    m = len(computed)
    if not levels:
        return frob_sq_int(computed) <= limit * limit

    lvl = levels[0]
    A: list[list[int]] = lvl["matrix"]
    c: int = lvl["scale"]
    t: int = lvl["error"]
    b: int = lvl["bound"]
    if c < 0 or t < 0 or b < 0:
        return False
    if c * b + t > limit:
        return False
    if len(A) != m or any(len(r) != m for r in A):
        return False

    diff_sq = 0
    for i in range(m):
        for j in range(m):
            d = computed[i][j] - c * A[i][j]
            diff_sq += d * d
    if diff_sq > t * t:
        return False

    ata = mat_mul_int(mat_transpose_int(A), A)
    return flashprove_scaled_chain_fits(ata, levels[1:], b * b)


def flashprove_unscaled_gram_fits(M: list[list[int]], depth: int, stretch: int) -> bool:
    """Exact transcription of `gramIterationFitsOf` (c=1, t=0, exact squaring depth `depth`)."""
    if stretch < 0:
        return False
    G = gram_mmt_int(M)
    lim = stretch * stretch
    for _ in range(depth):
        G = mat_mul_int(mat_transpose_int(G), G)
        lim = lim * lim
    return frob_sq_int(G) <= lim * lim


def exact_nuclear_obstruction_blocks(m: int, frob_sq: int, depth_k: int, stretch_s: int) -> dict[str, Any]:
    """
    Evaluate the exact BigInt Nuclear-Norm Obstruction Theorem inequality:
        (frob_sq)^{2^{k+1}} <= m^{2^{k+1} - 1} * (s^2)^{2^{k+1}}.
    If LHS > RHS, NO `ScaledGramIteration` level sequence of length k can certify `stretch_s`!
    """
    if m < 1 or frob_sq < 0 or depth_k < 0 or stretch_s < 0:
        raise ValueError("invalid parameters for nuclear obstruction")
    exp = 1 << (depth_k + 1)
    lhs = pow(frob_sq, exp)
    rhs = pow(m, exp - 1) * pow(stretch_s * stretch_s, exp)
    blocked = lhs > rhs
    # Also compute exact integer lower bound s_min(k) = min s >= 0 satisfying lhs <= rhs
    s_min = math.isqrt((frob_sq + m - 1) // m)
    while pow(frob_sq, exp) > pow(m, exp - 1) * pow(s_min * s_min, exp):
        s_min += 1
    return {
        "m": m,
        "frob_sq": frob_sq,
        "depth_k": depth_k,
        "tested_stretch_s": stretch_s,
        "blocked_for_all_levels": blocked,
        "min_certifiable_integer_stretch": s_min,
    }


def bareiss_integer_psd_certify(A: list[list[int]]) -> dict[str, Any]:
    """
    Division-free Reduced Bareiss exact integer PSD certifier (from AUDIT-027)
    for symmetric integer matrices A = s^2 I - M M^T.

    Handles BOTH positive-definite AND positive-semidefinite (rank-deficient /
    exact-equality boundary!) matrices via symmetric diagonal pivoting + exact
    Bareiss division (zero floats, zero Fraction overhead in pivots).
    Returns `{"is_psd": bool, "rank": int, "negative_witness": bool, "max_pivot_bits": int}`.
    """
    n = len(A)
    for i in range(n):
        if len(A[i]) != n:
            raise ValueError("matrix must be square")
        for j in range(i + 1, n):
            if A[i][j] != A[j][i]:
                raise ValueError("matrix must be symmetric")

    # Work on a fresh integer copy with symmetric pivoting
    M = [row[:] for row in A]
    prev_pivot = 1
    rank = 0
    max_pivot_bits = 0

    for k in range(n):
        # Check for any negative diagonal entry -> immediate non-PSD witness!
        for i in range(k, n):
            if M[i][i] < 0:
                return {
                    "is_psd": False,
                    "rank": rank,
                    "negative_witness": True,
                    "max_pivot_bits": max_pivot_bits,
                }

        # Find largest positive diagonal pivot in trailing block
        piv_idx = -1
        piv_val = 0
        for i in range(k, n):
            if M[i][i] > piv_val:
                piv_val = M[i][i]
                piv_idx = i

        if piv_idx == -1:
            # All remaining diagonals are 0: PSD iff entire trailing block is identically 0!
            for i in range(k, n):
                for j in range(k, n):
                    if M[i][j] != 0:
                        return {
                            "is_psd": False,
                            "rank": rank,
                            "negative_witness": True,
                            "max_pivot_bits": max_pivot_bits,
                        }
            return {
                "is_psd": True,
                "rank": rank,
                "negative_witness": False,
                "max_pivot_bits": max_pivot_bits,
            }

        # Symmetric swap of row/col k and piv_idx
        if piv_idx != k:
            M[k], M[piv_idx] = M[piv_idx], M[k]
            for r in range(n):
                M[r][k], M[r][piv_idx] = M[r][piv_idx], M[r][k]

        pivot = M[k][k]
        rank += 1
        bits = pivot.bit_length()
        if bits > max_pivot_bits:
            max_pivot_bits = bits

        # Exact Bareiss elimination on trailing (k+1..n-1) block (exact divisibility by Sylvester's identity)
        for i in range(k + 1, n):
            for j in range(i, n):
                val = (pivot * M[i][j] - M[i][k] * M[k][j]) // prev_pivot
                M[i][j] = val
                M[j][i] = val
        prev_pivot = pivot

    return {
        "is_psd": True,
        "rank": rank,
        "negative_witness": False,
        "max_pivot_bits": max_pivot_bits,
    }


def bareiss_certify_stretch(M: list[list[int]], stretch_s: int) -> dict[str, Any]:
    """Certify exact operator norm bound ||M v||_2 <= stretch_s ||v||_2 via s^2 I - M M^T >= 0."""
    if stretch_s < 0:
        return {"certified": False, "is_psd": False, "rank": 0, "max_pivot_bits": 0}
    G = gram_mmt_int(M)
    m = len(G)
    s2 = stretch_s * stretch_s
    S = [[(s2 if i == j else 0) - G[i][j] for j in range(m)] for i in range(m)]
    cert = bareiss_integer_psd_certify(S)
    return {
        "certified": cert["is_psd"],
        "slack_rank": cert["rank"],
        "nullity_at_s": m - cert["rank"],
        "max_pivot_bits": cert["max_pivot_bits"],
    }


def sylvester_hadamard(k: int) -> list[list[int]]:
    """Construct exact 2^k x 2^k Sylvester-Hadamard matrix with entries in {-1, +1}."""
    H = [[1]]
    for _ in range(k):
        top = [row + row for row in H]
        bot = [row + [-x for x in row] for row in H]
        H = top + bot
    return H


def run_flashprove_vs_bareiss_benchmark() -> dict[str, Any]:
    """
    Exact zero-float benchmark proving the Nuclear-Norm Obstruction separation
    between anthropics/FlashProve@9e2bdd8f `ScaledGramIteration` and Reduced Bareiss PSD.
    """
    # 1. H_4 (4x4 Sylvester-Hadamard): H_4 H_4^T = 4 I_4, exact stretch = 2
    H4 = sylvester_hadamard(2)
    h4_bareiss_s2 = bareiss_certify_stretch(H4, 2)
    h4_bareiss_s1 = bareiss_certify_stretch(H4, 1)
    h4_fp_depths = {
        f"k={k}": {
            "unscaled_fits_s2": flashprove_unscaled_gram_fits(H4, k, 2),
            "unscaled_fits_s3": flashprove_unscaled_gram_fits(H4, k, 3),
            **exact_nuclear_obstruction_blocks(4, frob_sq_int(H4), k, 2),
        }
        for k in range(6)
    }

    # 2. H_16 (16x16 Sylvester-Hadamard): H_16 H_16^T = 16 I_16, exact stretch = 4
    H16 = sylvester_hadamard(4)
    h16_bareiss_s4 = bareiss_certify_stretch(H16, 4)
    h16_bareiss_s3 = bareiss_certify_stretch(H16, 3)
    h16_fp_k0 = exact_nuclear_obstruction_blocks(16, frob_sq_int(H16), 0, 4)
    h16_fp_k3 = exact_nuclear_obstruction_blocks(16, frob_sq_int(H16), 3, 4)

    # 3. Non-diagonal coupled integer block M_coupled with exact integer sigma_max = 5
    #    M = [[3, 4, 0, 0], [-4, 3, 0, 0], [0, 0, 3, 4], [0, 0, -4, 3]] -> M M^T = 25 I_4
    M_rot = [
        [3, 4, 0, 0],
        [-4, 3, 0, 0],
        [0, 0, 3, 4],
        [0, 0, -4, 3],
    ]
    rot_bareiss_s5 = bareiss_certify_stretch(M_rot, 5)
    rot_bareiss_s4 = bareiss_certify_stretch(M_rot, 4)
    rot_fp_k0 = exact_nuclear_obstruction_blocks(4, frob_sq_int(M_rot), 0, 5)
    rot_fp_k4 = exact_nuclear_obstruction_blocks(4, frob_sq_int(M_rot), 4, 5)

    # 4. Non-scalar dense symmetric-coupled integer matrix (multiplicity-1 top singular value,
    #    NOT equal eigenvalues!) where k=0..2 GramIteration STILL fails exact ceil(sigma_max)!
    #    M_dense = [[4, 1, 1, 0], [1, 4, 0, 1], [1, 0, 4, 1], [0, 1, 1, 4]]
    #    Eigenvalues of M_dense are {6, 4, 4, 2}, so sigma_max = 6 exact, ||M||_F^2 = 72.
    M_dense = [
        [4, 1, 1, 0],
        [1, 4, 0, 1],
        [1, 0, 4, 1],
        [0, 1, 1, 4],
    ]
    dense_bareiss_s6 = bareiss_certify_stretch(M_dense, 6)
    dense_bareiss_s5 = bareiss_certify_stretch(M_dense, 5)
    dense_fp_fits = {
        f"k={k}": {
            "unscaled_fits_s6": flashprove_unscaled_gram_fits(M_dense, k, 6),
            "unscaled_fits_s7": flashprove_unscaled_gram_fits(M_dense, k, 7),
        }
        for k in range(3)
    }

    # 5. FlashProve model-scale width m = 5120 (`ScaledGramIteration.lean:28`), M = 10 * I_5120
    #    Exact stretch = 10; exact BigInt nuclear obstruction at k = 0..5:
    scale_5120 = {
        f"k={k}": exact_nuclear_obstruction_blocks(5120, 5120 * 100, k, 10)
        for k in range(6)
    }

    # 6. Beyond-Language / Zero-Numerology Coordinate-Free Invariance & Isotropy-Spike Duality:
    #    Verify exact invariance of BOTH the BigInt obstruction ratio O_k and Reduced Bareiss
    #    inertia under:
    #      (a) exact scaled-Hadamard orthogonal conjugation (M -> H_4 M H_4^T, s -> 4 s),
    #      (b) signed permutation conjugation (P M Q^T, s),
    #      (c) positive integer rescaling (alpha * M, alpha * s) for alpha in (1, 3, 7).
    #    Also contrast the two spectral poles:
    #      - Isotropic flat frame H_4: Wave-1 R_opt = (tr G)^2 / ||G||_F^2 = 4 (SHARP!),
    #        FlashProve O_k = 4 > 1 (PERMANENTLY BLOCKED for all k!), Bareiss = exact 0-slack.
    #      - Rank-1 spike M_spike = [[1,1,1,1],[1,1,1,1],[1,1,1,1],[1,1,1,1]] (sigma_max = 4):
    #        Wave-1 R_opt = 1, FlashProve k=0 certifies s=4 (O_0 = 1/4 < 1), Bareiss = exact 0-slack.
    def _obstruction_ratio_k(mat: list[list[int]], s_val: int, depth_k: int) -> Fraction:
        m_dim = len(mat)
        exp = 1 << (depth_k + 1)
        return Fraction(pow(frob_sq_int(mat), exp), pow(m_dim, exp - 1) * pow(s_val * s_val, exp))

    def _wave1_r_opt(mat: list[list[int]]) -> Fraction:
        G = gram_mmt_int(mat)
        tr_g = sum(G[i][i] for i in range(len(G)))
        frob2_g = frob_sq_int(G)
        return Fraction(tr_g * tr_g, frob2_g)

    # Signed permutation P (orthog, P^T P = I_4)
    P_signed = [
        [0, -1, 0, 0],
        [0, 0, 0, 1],
        [1, 0, 0, 0],
        [0, 0, -1, 0],
    ]
    M_conj_perm = mat_mul_int(mat_mul_int(P_signed, M_dense), mat_transpose_int(P_signed))
    # Exact scaled-Hadamard orthogonal conjugation: (H_4 / 2) is in O(4), so H_4 M_dense H_4^T scales spectrum by 4
    M_conj_had = mat_mul_int(mat_mul_int(H4, M_dense), mat_transpose_int(H4))
    base_ratio_k0 = _obstruction_ratio_k(M_dense, 6, 0)
    base_ropt = _wave1_r_opt(M_dense)
    base_cert = bareiss_certify_stretch(M_dense, 6)
    invariance_checks = {
        "signed_permutation_ratio_invariant": _obstruction_ratio_k(M_conj_perm, 6, 0) == base_ratio_k0,
        "signed_permutation_ropt_invariant": _wave1_r_opt(M_conj_perm) == base_ropt,
        "signed_permutation_bareiss_invariant": (
            bareiss_certify_stretch(M_conj_perm, 6)["certified"] == base_cert["certified"]
            and bareiss_certify_stretch(M_conj_perm, 6)["nullity_at_s"] == base_cert["nullity_at_s"]
        ),
        "hadamard_orthogonal_basis_ratio_invariant": _obstruction_ratio_k(M_conj_had, 24, 0) == base_ratio_k0,
        "hadamard_orthogonal_basis_ropt_invariant": _wave1_r_opt(M_conj_had) == base_ropt,
        "hadamard_orthogonal_basis_bareiss_invariant": (
            bareiss_certify_stretch(M_conj_had, 24)["certified"] == base_cert["certified"]
            and bareiss_certify_stretch(M_conj_had, 24)["nullity_at_s"] == base_cert["nullity_at_s"]
            and not bareiss_certify_stretch(M_conj_had, 23)["certified"]
        ),
        "positive_scale_invariance_alpha_1_3_7": all(
            _obstruction_ratio_k([[a * v for v in r] for r in H4], a * 2, 2) == Fraction(4, 1)
            and bareiss_certify_stretch([[a * v for v in r] for r in H4], a * 2)["certified"]
            and not bareiss_certify_stretch([[a * v for v in r] for r in H4], a * 2 - 1)["certified"]
            for a in (1, 3, 7)
        ),
    }

    M_spike = [[1, 1, 1, 1] for _ in range(4)]
    isotropy_spike_duality = {
        "isotropic_H4": {
            "wave1_R_opt_exact": str(_wave1_r_opt(H4)),
            "flashprove_O_k0_exact": str(_obstruction_ratio_k(H4, 2, 0)),
            "flashprove_O_k5_exact": str(_obstruction_ratio_k(H4, 2, 5)),
            "flashprove_k0_fits_exact_s2": flashprove_unscaled_gram_fits(H4, 0, 2),
            "bareiss_certifies_exact_s2": bareiss_certify_stretch(H4, 2)["certified"],
        },
        "rank1_spike": {
            "wave1_R_opt_exact": str(_wave1_r_opt(M_spike)),
            "flashprove_O_k0_exact": str(_obstruction_ratio_k(M_spike, 4, 0)),
            "flashprove_k0_fits_exact_s4": flashprove_unscaled_gram_fits(M_spike, 0, 4),
            "bareiss_certifies_exact_s4": bareiss_certify_stretch(M_spike, 4)["certified"],
            "bareiss_rejects_s3": not bareiss_certify_stretch(M_spike, 3)["certified"],
        },
    }

    return {
        "theorem": "FlashProve ScaledGramIteration Depth-k Nuclear-Norm Obstruction & Isotropy-Spike Duality",
        "exact_inequality": "(||M||_F^2)^(2^(k+1)) <= m^(2^(k+1) - 1) * (s^2)^(2^(k+1))",
        "H4_exact_s2": {
            "bareiss_s2": h4_bareiss_s2,
            "bareiss_s1_neg_control": h4_bareiss_s1,
            "flashprove_depths": h4_fp_depths,
        },
        "H16_exact_s4": {
            "bareiss_s4": h16_bareiss_s4,
            "bareiss_s3_neg_control": h16_bareiss_s3,
            "flashprove_k0": h16_fp_k0,
            "flashprove_k3": h16_fp_k3,
        },
        "M_rot_exact_s5": {
            "bareiss_s5": rot_bareiss_s5,
            "bareiss_s4_neg_control": rot_bareiss_s4,
            "flashprove_k0": rot_fp_k0,
            "flashprove_k4": rot_fp_k4,
        },
        "M_dense_nonscalar_exact_s6": {
            "bareiss_s6": dense_bareiss_s6,
            "bareiss_s5_neg_control": dense_bareiss_s5,
            "flashprove_unscaled": dense_fp_fits,
        },
        "flashprove_width_5120_s10": scale_5120,
        "coordinate_free_invariance_gate": invariance_checks,
        "isotropy_spike_duality": isotropy_spike_duality,
    }


if __name__ == "__main__":
    print(json.dumps(run_flashprove_vs_bareiss_benchmark(), indent=2, sort_keys=True))
