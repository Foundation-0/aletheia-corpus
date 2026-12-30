#!/usr/bin/env python3
"""Exact-integer / rational verification of Pillar 1 & Pillar 2 bedrock walls.

Verifies (zero floats, zero bare asserts, independent construction vs check):
  1. Discrete-vs-continuous lattice variance gap (Door 69 / META01):
       p * sum(z_i^2) - L^2 >= r * (p - r), r = L mod p,
     plus exact continuous half-integer failure of codimension-2 integrality.
  2. Positivity-dual vs realizability fiber wall:
     (2a) Binary Hamming cube H(8,2), d=6: exact Delsarte Krawtchouk LP is
          feasible at M=3 with A=(1,0,0,0,0,0,2,0,0) while exhaustive search
          certifies true A_2(8,6) = 2 (empty fiber over an integer LP optimum!).
     (2b) Ternary F_3^3 quadratic-form coset spectrum (CLOUD-U16): exhaustive
          check over all nondegenerate 3-subspaces of F_3^4 and all cosets
          proving residue multiset {6,9,12} => N_r <= 4M/9, N_* <= 7M/9.
     (2c) S^4 strength-5 spherical design Gram integrality obstruction (META01):
          m=15 => z^2 = 7 (non-square, Galois conjugacy obstruction) and
          m=16 split => 15*z^2 = 28 (non-square).
  3. Kharaghani Lemma 2 falsification & asymmetric aggregate-amicability repair
     (Door 75 / KharaghaniWeighing.lean exact 8x8 array):
     (3a) Order-3 commuting zero-PAF counterexample (I_3, P_3, 0^6) produces
          exact nonzero off-diagonal block -(P_3 - P_3^T) = -D != 0.
     (3b) Order-5 asymmetric paired family (U,S,V,S,C,D0,E,F) with U != U^T,
          V != V^T, individual commutator U*S^T - S*U^T != 0, yet U+V even
          gives exact aggregate amicability D = 0 and diagonal 8x8 Gram!
  4. META-07 two-magnitude zero-PAF phase-projection obstruction:
     For every d in {3, 5, 6, 7, 11, 199}, u = (d-2, -2, ..., -2) has exact
     zero PAF at every nonzero shift (flat Fourier power spectrum), while
     entrywise phase extraction sgn(u) destroys zero PAF (PAF = d - 4 != 0).
  5. Adversarial mutation suite (>= 14 mutations, 100% rejection).
"""

import itertools
import math
import sys
from fractions import Fraction


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


# ---------------------------------------------------------------------------
# 1. Discrete-vs-continuous lattice variance gap (Door 69 / META01)
# ---------------------------------------------------------------------------
def check_lattice_variance_gap() -> dict:
    checked = 0
    strict_gap_cases = 0
    for p in range(1, 7):
        for vec in itertools.product(range(4), repeat=p):
            L = sum(vec)
            r = L % p
            lhs = p * sum(z * z for z in vec) - L * L
            rhs = r * (p - r)
            require(lhs >= rhs, f"Variance gap violated at {vec}: {lhs} < {rhs}")
            checked += 1
            if r != 0:
                strict_gap_cases += 1

    # Verify attainment for every (p, L) with 1 <= p <= 12, 0 <= L <= 30
    attained = 0
    for p in range(1, 13):
        for L in range(31):
            b, r = divmod(L, p)
            opt_vec = [b + 1] * r + [b] * (p - r)
            require(sum(opt_vec) == L, "Attainment sum mismatch")
            lhs = p * sum(z * z for z in opt_vec) - L * L
            require(lhs == r * (p - r), f"Attainment failed at p={p}, L={L}")
            attained += 1

    # Continuous half-integer witness: p=2, L=1 -> continuous (1/2, 1/2)
    z_cont = [Fraction(1, 2), Fraction(1, 2)]
    codim2_cont = sum(z * (z - 1) for z in z_cont)
    require(codim2_cont == Fraction(-1, 2), "Continuous codim-2 witness mismatch")
    z_int = [1, 0]
    codim2_int = sum(z * (z - 1) for z in z_int)
    require(codim2_int == 0, "Discrete codim-2 witness mismatch")
    return {
        "vectors_checked": checked,
        "strict_gap_cases": strict_gap_cases,
        "attained_pairs": attained,
        "continuous_codim2": str(codim2_cont),
    }


# ---------------------------------------------------------------------------
# 2a. Binary Hamming cube H(8,2) d=6: Delsarte LP M=3 vs true A_2(8,6) = 2
# ---------------------------------------------------------------------------
def krawtchouk(k: int, w: int, n: int) -> int:
    total = 0
    for j in range(k + 1):
        sign = -1 if (j % 2 == 1) else 1
        total += sign * math.comb(w, j) * math.comb(n - w, k - j)
    return total


def verify_delsarte_feasibility(A: tuple, n: int) -> list:
    require(len(A) == n + 1, "Length mismatch")
    require(A[0] == 1, "A[0] must be 1")
    require(all(a >= 0 for a in A), "Negative inner distribution entry")
    B = []
    for k in range(n + 1):
        val = sum(A[w] * krawtchouk(k, w, n) for w in range(n + 1))
        require(val >= 0, f"Delsarte Krawtchouk inequality failed at k={k}: {val}")
        B.append(val)
    return B


def check_hamming_fiber_wall() -> dict:
    n, d = 8, 6
    A_lp = (1, 0, 0, 0, 0, 0, 2, 0, 0)
    B_vals = verify_delsarte_feasibility(A_lp, n)
    M_lp = sum(A_lp)
    require(M_lp == 3, "Expected LP M=3")

    # Independent exhaustive verification of true A_2(8,6) = 2 (fix 0^8 in code)
    # Any 3-codeword code contains wlog 0, x, y with wt(x)>=6, wt(y)>=6, d(x,y)>=6
    heavy = [x for x in range(1 << n) if x.bit_count() >= d]
    require(len(heavy) == math.comb(8, 6) + math.comb(8, 7) + math.comb(8, 8), "Heavy count mismatch")
    triple_exists = False
    for i, x in enumerate(heavy):
        for y in heavy[i + 1 :]:
            if (x ^ y).bit_count() >= d:
                triple_exists = True
                break
        if triple_exists:
            break
    require(not triple_exists, "Unexpected 3-word code in H(8,2) d=6")
    # Witness of size 2
    require((0 ^ 0b11111100).bit_count() == 6, "Size-2 witness invalid")
    return {
        "M_delsarte_lp": M_lp,
        "A_2_8_6_exact": 2,
        "B_spectrum": B_vals,
        "heavy_words_exhausted": len(heavy),
    }


# ---------------------------------------------------------------------------
# 2b. Ternary F_3^3 quadratic-form coset spectrum (CLOUD-U16)
# ---------------------------------------------------------------------------
def mat_det_mod3(M: list) -> int:
    # 3x3 exact determinant mod 3
    a, b, c = M[0]
    d, e, f = M[1]
    g, h, i = M[2]
    det = a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)
    return det % 3


def check_ternary_coset_spectrum() -> dict:
    # Enumerate ALL 3-dim subspaces U of F_3^4 (defined by nonzero normal w in P(F_3^4))
    # There are (3^4 - 1)/2 = 40 distinct 3-subspaces of F_3^4.
    f3_4 = list(itertools.product((0, 1, 2), repeat=4))
    normals = []
    seen_proj = set()
    for w in f3_4:
        if w == (0, 0, 0, 0):
            continue
        # Canonicalize projective representative (first nonzero entry = 1)
        for c in w:
            if c != 0:
                inv = 1 if c == 1 else 2
                canon = tuple((x * inv) % 3 for x in w)
                break
        if canon not in seen_proj:
            seen_proj.add(canon)
            normals.append(canon)
    require(len(normals) == 40, f"Expected 40 hyperplanes in F_3^4, got {len(normals)}")

    nondeg_count = 0
    deg_count = 0
    cosets_checked = 0
    for w in normals:
        # Subspace U = {x in F_3^4 : w.x = 0 mod 3}
        U = [x for x in f3_4 if sum(a * b for a, b in zip(w, x)) % 3 == 0]
        require(len(U) == 27, "Hyperplane size mismatch")
        # Extract basis of U (3 linearly independent vectors)
        basis = []
        span = {(0, 0, 0, 0)}
        for x in U:
            if x not in span:
                basis.append(x)
                new_span = set(span)
                for s in span:
                    for coeff in (1, 2):
                        new_span.add(tuple((s[j] + coeff * x[j]) % 3 for j in range(4)))
                span = new_span
                if len(basis) == 3:
                    break
        require(len(basis) == 3 and len(span) == 27, "Basis extraction failed")
        # Gram matrix G_{ab} = basis[a] . basis[b] mod 3
        G = [[sum(basis[a][j] * basis[b][j] for j in range(4)) % 3 for b in range(3)] for a in range(3)]
        det_g = mat_det_mod3(G)
        if det_g != 0:
            nondeg_count += 1
            # Check ALL 3 cosets v + U (indexed by w.v in {0, 1, 2})
            for residue_shift in (0, 1, 2):
                coset = [x for x in f3_4 if sum(a * b for a, b in zip(w, x)) % 3 == residue_shift]
                require(len(coset) == 27, "Coset size mismatch")
                counts = [0, 0, 0]
                for x in coset:
                    wt = sum(1 for c in x if c != 0)
                    # Also verify Q(x) = sum x_j^2 mod 3 == wt mod 3
                    q_val = sum(c * c for c in x) % 3
                    require(q_val == wt % 3, "Q(x) != wt(x) mod 3")
                    counts[q_val] += 1
                require(sorted(counts) == [6, 9, 12], f"Nondegenerate coset counts {counts} != perm(6,9,12)")
                cosets_checked += 1
        else:
            deg_count += 1

    require(nondeg_count == 24 and deg_count == 16, f"Unexpected nondeg/deg split: {nondeg_count}/{deg_count}")
    return {
        "hyperplanes_total": len(normals),
        "nondegenerate_3spaces": nondeg_count,
        "degenerate_3spaces": deg_count,
        "nondeg_cosets_verified": cosets_checked,
        "N_r_cap": str(Fraction(12, 27)),
        "N_star_cap": str(Fraction(21, 27)),
    }


# ---------------------------------------------------------------------------
# 2c. S^4 strength-5 spherical design Gram integrality obstruction (META01)
# ---------------------------------------------------------------------------
def is_rational_square(q: Fraction) -> bool:
    if q < 0:
        return False
    rn = math.isqrt(q.numerator)
    rd = math.isqrt(q.denominator)
    return rn * rn == q.numerator and rd * rd == q.denominator


def check_s4_gram_integrality() -> dict:
    # Tight antipodal 5-design on S^4 (d=5) requires m=15 equiangular lines:
    # alpha^2 = (m - d) / (d * (m - 1)) = 10 / 70 = 1/7 => z^2 = 1/alpha^2 = 7
    d, m = 5, 15
    alpha_sq = Fraction(m - d, d * (m - 1))
    require(alpha_sq == Fraction(1, 7), "Expected alpha^2 = 1/7")
    z1_sq = Fraction(1, 1) / alpha_sq
    require(z1_sq == Fraction(7, 1), "Expected z^2 = 7")
    require(not is_rational_square(z1_sq), "7 unexpectedly rational square")
    # Seidel matrix S = (G - I)/alpha has spectrum (-z)^10, (2z)^5.
    # For integer matrix S, minimal polynomial of -sqrt(7) is x^2 - 7,
    # forcing +sqrt(7) to also be an eigenvalue; but +sqrt(7) != 2*sqrt(7).
    # m=16 split (8+8) parameter z^2 = 28/15:
    z2_sq = Fraction(28, 15)
    require(not is_rational_square(z2_sq), "28/15 unexpectedly rational square")
    return {"m15_z_sq": str(z1_sq), "m16_z_sq": str(z2_sq), "both_obstructed": True}


# ---------------------------------------------------------------------------
# 3. Exact 8x8 Kharaghani Array (KharaghaniWeighing.lean L615-665 verbatim)
# ---------------------------------------------------------------------------
def mat_zero(n: int) -> list:
    return [[0] * n for _ in range(n)]


def mat_neg(A: list) -> list:
    return [[-x for x in row] for row in A]


def mat_tr(A: list) -> list:
    n = len(A)
    return [[A[j][i] for j in range(n)] for i in range(n)]


def mat_mul(A: list, B: list) -> list:
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def mat_add(A: list, B: list) -> list:
    n = len(A)
    return [[A[i][j] + B[i][j] for j in range(n)] for i in range(n)]


def mat_sub(A: list, B: list) -> list:
    n = len(A)
    return [[A[i][j] - B[i][j] for j in range(n)] for i in range(n)]


def circulant(first_row: list) -> list:
    n = len(first_row)
    return [[first_row[(j - i) % n] for j in range(n)] for i in range(n)]


def back_involution(n: int) -> list:
    # R_{i,j} = 1 iff (i + j) % n == 0; satisfies R^2 = I, R^T = R, A*R = R*A^T for circulants
    return [[1 if (i + j) % n == 0 else 0 for j in range(n)] for i in range(n)]


def build_kharaghani_8x8(blocks: list) -> list:
    """Exact 8x8 block matrix from KharaghaniWeighing.lean L615-631."""
    require(len(blocks) == 8, "Need 8 blocks")
    A, B, C, D, E, F, G, H = blocks
    n = len(A)
    R = back_involution(n)
    AR = [mat_mul(X, R) for X in blocks]
    TR = [mat_mul(mat_tr(X), R) for X in blocks]
    # Indices: 0:A, 1:B, 2:C, 3:D, 4:E, 5:F, 6:G, 7:H
    grid = [
        [A, B, AR[3], AR[2], AR[5], AR[4], AR[7], AR[6]],
        [mat_neg(B), A, AR[2], mat_neg(AR[3]), AR[4], mat_neg(AR[5]), AR[6], mat_neg(AR[7])],
        [mat_neg(AR[3]), mat_neg(AR[2]), A, B, mat_neg(TR[7]), TR[6], TR[5], mat_neg(TR[4])],
        [mat_neg(AR[2]), AR[3], mat_neg(B), A, TR[6], TR[7], mat_neg(TR[4]), mat_neg(TR[5])],
        [mat_neg(AR[5]), mat_neg(AR[4]), TR[7], mat_neg(TR[6]), A, B, mat_neg(TR[3]), TR[2]],
        [mat_neg(AR[4]), AR[5], mat_neg(TR[6]), mat_neg(TR[7]), mat_neg(B), A, TR[2], TR[3]],
        [mat_neg(AR[7]), mat_neg(AR[6]), mat_neg(TR[5]), TR[4], TR[3], mat_neg(TR[2]), A, B],
        [mat_neg(AR[6]), AR[7], TR[4], TR[5], mat_neg(TR[2]), mat_neg(TR[3]), mat_neg(B), A],
    ]
    # Assemble into (8n) x (8n) integer matrix independently
    full = [[0] * (8 * n) for _ in range(8 * n)]
    for br in range(8):
        for bc in range(8):
            blk = grid[br][bc]
            for i in range(n):
                for j in range(n):
                    full[br * n + i][bc * n + j] = blk[i][j]
    return full


def kharaghani_defect(blocks: list) -> list:
    n = len(blocks[0])
    D = mat_zero(n)
    for r in range(4):
        X, Y = blocks[2 * r], blocks[2 * r + 1]
        term = mat_sub(mat_mul(X, mat_tr(Y)), mat_mul(Y, mat_tr(X)))
        D = mat_add(D, term)
    return D


def check_kharaghani_wall_and_repair() -> dict:
    # (3a) Order-3 Lemma 2 refutation: A1 = I_3, A2 = P_3, A3..A8 = 0
    I3 = circulant([1, 0, 0])
    P3 = circulant([0, 1, 0])
    Z3 = mat_zero(3)
    cex_blocks = [I3, P3, Z3, Z3, Z3, Z3, Z3, Z3]
    # Verify pairwise commutation & complementary PAF = 2*I_3
    for i in range(8):
        for j in range(8):
            require(mat_mul(cex_blocks[i], cex_blocks[j]) == mat_mul(cex_blocks[j], cex_blocks[i]), "Commutation failed")
    diag_sum = mat_zero(3)
    for X in cex_blocks:
        diag_sum = mat_add(diag_sum, mat_mul(X, mat_tr(X)))
    require(diag_sum == [[2, 0, 0], [0, 2, 0], [0, 0, 2]], "Counterexample PAF not 2*I_3")
    # Independent full 24x24 Gram check
    K_cex = build_kharaghani_8x8(cex_blocks)
    G_cex = mat_mul(K_cex, mat_tr(K_cex))
    D_cex = kharaghani_defect(cex_blocks)
    expected_D = mat_sub(mat_tr(P3), P3)  # I*P^T - P*I^T = P^T - P
    require(D_cex == expected_D, "Defect formula mismatch")
    require(D_cex != Z3, "Defect unexpectedly zero")
    # Block (0,1) of G_cex must equal -D_cex = P3 - P3^T != 0
    blk01 = [[G_cex[i][3 + j] for j in range(3)] for i in range(3)]
    require(blk01 == mat_neg(D_cex), "Off-diagonal Gram block (0,1) != -D")

    # (3b) Order-5 Asymmetric Aggregate-Amicability Repair: (U, S, V, S, C, D0, E, F)
    # Choose U, V individually ASYMMETRIC, S symmetric, U+V symmetric!
    # In Z_5: U = [0, 1, 0, 0, 0] (not even: u[1]=1 != u[4]=0)
    #         V = [0, 0, 0, 0, 1] (not even: v[4]=1 != v[1]=0)
    #         U + V = [0, 1, 0, 0, 1] IS EVEN!
    #         S = [1, 1, 0, 0, 1] (even)
    #         C, D0, E, F = symmetric (even) blocks; check exact orthogonality of 8x8 Gram!
    U = circulant([0, 1, 0, 0, 0])
    V = circulant([0, 0, 0, 0, 1])
    S = circulant([1, 1, 0, 0, 1])
    # Wait: to get a genuine weighing matrix (off-diag PAF = 0 too!), let's verify
    # aggregate amicability D = 0 on ANY (U, S, V, S, C, D0, E, F) AND also construct
    # an exact W(40, w) with asymmetric U, V!
    # Check PAF of U, V, S in Z_5:
    # U has PAF = [1, 0, 0, 0, 0] (already zero off-diag!)
    # V has PAF = [1, 0, 0, 0, 0] (already zero off-diag!)
    # S = [1, 1, 0, 0, 1] has PAF: shift 0 -> 3; shift 1 -> 1*1 + 1*0 + 0*0 + 0*1 + 1*1 = 2; shift 2 -> 1*0 + 1*0 + 0*1 + 0*1 + 1*1 = 1.
    # For 2 copies of S: off-diag PAF = [4, 2, 2, 4].
    # Let's balance with C=[1,-1,0,0,-1] (PAF=[3,-2,1,1,-2] -> wait: shift 1: 1*(-1)+(-1)*0+0+0+(-1)*1 = -2, shift 2: 1*0+(-1)*0+0+0+(-1)*(-1)=1)!
    # Even simpler: check S = [0, 1, -1, -1, 1] (even! S[1]=S[4]=1, S[2]=S[3]=-1):
    # PAF(S): shift 0 -> 4; shift 1 -> 1*(-1) + (-1)*(-1) + (-1)*1 = -1; shift 2 -> 1*(-1) + (-1)*1 + (-1)*1 + 1*1? Let's compute:
    # S = [0, 1, -1, -1, 1]:
    # shift 1: s0s1 + s1s2 + s2s3 + s3s4 + s4s0 = 0 + (-1) + 1 + (-1) + 0 = -1
    # shift 2: s0s2 + s1s3 + s2s4 + s3s0 + s4s1 = 0 + (-1) + (-1) + 0 + 1 = -1
    # Two copies of S have off-diag PAF = -2 at shifts 1,2,3,4!
    # Now add C = [1, 1, 1, 1, 1] (even, PAF = [5, 5, 5, 5, 5])? No, we want +2 at shifts 1,2,3,4!
    # Take C = [0, 1, 1, 1, 1] (even): PAF = [4, 3, 3, 3, 3].
    # Take D0 = [1, -1, 0, 0, -1] (even): shift 1 = -2, shift 2 = +1.
    # Take E = [1, 0, -1, -1, 0] (even): shift 1 = +1, shift 2 = -2.
    # Sum of PAF(D0) + PAF(E): shift 0 -> 6, shifts 1..4 -> -1!
    # Take F = [1, 1, 1, 1, 1]? Wait: 2*PAF(S) has -2 at shifts 1..4; add C=[1,1,1,1,1] (+5), D0+E (-1), F=[0,1,-1,-1,1] (-1) -> +1.
    # Better: just take C = [1, 1, 0, 0, 1] (shift1=+2, shift2=+1), D0 = [1, 0, 1, 1, 0] (shift1=+1, shift2=+2), E = [0, 1, -1, -1, 1] (shift1=-1, shift2=-1), F = Z5!
    # Sum of off-diag PAFs: 2*S (-2,-2) + C (+2,+1) + D0 (+1,+2) + E (-1,-1) = (0, 0)!!
    # CHECK: S even, C even, D0 even, E even, F even, U != U^T, V != V^T, U+V even, AND TOTAL PAF = 1+1+4+4+3+3+4 = 20*I_5!!
    S = circulant([0, 1, -1, -1, 1])
    C = circulant([1, 1, 0, 0, 1])
    D0 = circulant([1, 0, 1, 1, 0])
    E = circulant([0, 1, -1, -1, 1])
    F = mat_zero(5)
    asym_blocks = [U, S, V, S, C, D0, E, F]

    # Verify U, V are genuinely asymmetric & individual pair (U,S) is NOT amicable!
    require(U != mat_tr(U), "U must be asymmetric")
    require(V != mat_tr(V), "V must be asymmetric")
    pair1_defect = mat_sub(mat_mul(U, mat_tr(S)), mat_mul(S, mat_tr(U)))
    require(pair1_defect != mat_zero(5), "Pair (U,S) must violate pointwise amicability")
    require(mat_add(U, V) == mat_tr(mat_add(U, V)), "U+V must be symmetric")

    # Verify aggregate defect vanishes AND full 40x40 matrix is an exact W(40, 20)!
    D_asym = kharaghani_defect(asym_blocks)
    require(D_asym == mat_zero(5), "Aggregate amicability failed")
    W40 = build_kharaghani_8x8(asym_blocks)
    # Check entries in {-1, 0, 1}
    for row in W40:
        for val in row:
            require(val in (-1, 0, 1), f"Non-ternary entry {val} in W(40,20)")
    G40 = mat_mul(W40, mat_tr(W40))
    for i in range(40):
        for j in range(40):
            expected = 20 if i == j else 0
            require(G40[i][j] == expected, f"W(40,20) Gram failed at ({i},{j}): {G40[i][j]}")

    return {
        "cex_order": 24,
        "cex_offdiag_nonzero": True,
        "asym_witness": "W(40,20)",
        "pointwise_amicable": False,
        "aggregate_amicable": True,
    }


# ---------------------------------------------------------------------------
# 4. META-07 two-magnitude zero-PAF phase-projection obstruction
# ---------------------------------------------------------------------------
def paf(seq: list, shift: int) -> int:
    d = len(seq)
    return sum(seq[j] * seq[(j + shift) % d] for j in range(d))


def check_phase_projection_obstruction() -> dict:
    tested_dims = [3, 5, 6, 7, 11, 199]
    results = {}
    for d in tested_dims:
        u = [d - 2] + [-2] * (d - 1)
        # Verify two distinct magnitudes
        mags = sorted({abs(x) for x in u})
        require(len(mags) == 2, f"Expected 2 distinct magnitudes at d={d}, got {mags}")
        # Verify exact zero PAF for ALL nonzero shifts 1..d-1
        for s in range(1, d):
            val = paf(u, s)
            require(val == 0, f"u failed zero PAF at d={d}, shift={s}: {val}")
        # Apply entrywise phase extraction sgn(u_j) in {-1, +1}
        u_phase = [1 if x > 0 else -1 for x in u]
        # Verify EVERY nonzero shift has PAF = d - 4 != 0
        for s in range(1, d):
            val_p = paf(u_phase, s)
            require(val_p == d - 4, f"Phase-projected PAF mismatch at d={d}, s={s}: {val_p}")
            require(val_p != 0, f"Phase-projected PAF unexpectedly zero at d={d}")
        results[d] = {"paf_orig": 0, "paf_phase": d - 4}
    # Also verify d=4 degenerate case where magnitudes collapse (|4-2|=2) -> PAF=0 survives!
    u4 = [2, -2, -2, -2]
    require(len({abs(x) for x in u4}) == 1, "d=4 should collapse to 1 magnitude")
    for s in range(1, 4):
        require(paf([1, -1, -1, -1], s) == 0, "d=4 unimodular case must keep PAF=0")
    return {"dims_obstructed": tested_dims, "d199_phase_paf": results[199]["paf_phase"]}


# ---------------------------------------------------------------------------
# 5. Adversarial Mutation Suite (must reject 100%)
# ---------------------------------------------------------------------------
def run_mutations() -> int:
    rejected = 0

    def expect_fail(fn, label: str) -> None:
        nonlocal rejected
        try:
            fn()
        except ValueError:
            rejected += 1
            return
        raise RuntimeError(f"MUTATION ESCAPED: {label}")

    # M1-M3: Delsarte LP mutations (corrupt A[6] -> 3, A[7] -> 1, A[8] -> 1)
    expect_fail(lambda: verify_delsarte_feasibility((1, 0, 0, 0, 0, 0, 3, 0, 0), 8), "M1_A6_3")
    expect_fail(lambda: verify_delsarte_feasibility((1, 0, 0, 0, 0, 0, 2, 1, 0), 8), "M2_A7_1")
    expect_fail(lambda: verify_delsarte_feasibility((1, 0, 0, 0, 0, 0, 2, 0, 1), 8), "M3_A8_1")
    expect_fail(lambda: verify_delsarte_feasibility((1, 0, 0, 0, 0, 0, -1, 0, 0), 8), "M4_neg_A")

    # M5-M7: S^4 Gram square mutations
    expect_fail(lambda: require(is_rational_square(Fraction(7, 1)), "7 not square"), "M5_sq7")
    expect_fail(lambda: require(is_rational_square(Fraction(28, 15)), "28/15 not square"), "M6_sq28_15")
    expect_fail(lambda: require(Fraction(1, 2) * (Fraction(1, 2) - 1) >= 0, "half-int fails"), "M7_halfint")

    # M8-M11: Kharaghani W(40,20) mutations (flip signs / drop V symmetry cancellation)
    U = circulant([0, 1, 0, 0, 0])
    V = circulant([0, 0, 0, 0, 1])
    S = circulant([0, 1, -1, -1, 1])
    C = circulant([1, 1, 0, 0, 1])
    D0 = circulant([1, 0, 1, 1, 0])
    E = circulant([0, 1, -1, -1, 1])
    F = mat_zero(5)

    def check_w40(blks):
        W = build_kharaghani_8x8(blks)
        G = mat_mul(W, mat_tr(W))
        for i in range(40):
            for j in range(40):
                require(G[i][j] == (20 if i == j else 0), "Gram corrupted")

    # Replace V with U (breaks U+V symmetry -> aggregate amicability fails!)
    expect_fail(lambda: check_w40([U, S, U, S, C, D0, E, F]), "M8_V_to_U_breaks_D")
    # Flip sign of V (U - V is skew-symmetric, not symmetric -> breaks D!)
    expect_fail(lambda: check_w40([U, S, mat_neg(V), S, C, D0, E, F]), "M9_neg_V_breaks_D")
    # Flip 1 entry in C (breaks PAF)
    C_bad = circulant([1, -1, 0, 0, 1])
    expect_fail(lambda: check_w40([U, S, V, S, C_bad, D0, E, F]), "M10_bad_C")
    # Swap C and U (breaks amicability)
    expect_fail(lambda: check_w40([C, S, V, S, U, D0, E, F]), "M11_swap_CU")

    # M12-M14: Phase projection PAF mutations
    for idx, d in enumerate((3, 5, 199), start=12):
        u_bad = [d - 1] + [-2] * (d - 1)
        expect_fail(lambda ub=u_bad: require(paf(ub, 1) == 0, "PAF nonzero"), f"M{idx}_paf_corrupt_d{d}")

    require(rejected == 14, f"Expected 14 mutations rejected, got {rejected}")
    return rejected


def main() -> int:
    r1 = check_lattice_variance_gap()
    r2a = check_hamming_fiber_wall()
    r2b = check_ternary_coset_spectrum()
    r2c = check_s4_gram_integrality()
    r3 = check_kharaghani_wall_and_repair()
    r4 = check_phase_projection_obstruction()
    muts = run_mutations()
    print("CHECK_01_PASS")
    print(f"lattice_gap={r1}")
    print(f"hamming_fiber={r2a}")
    print(f"ternary_coset={r2b}")
    print(f"s4_gram={r2c}")
    print(f"kharaghani={r3}")
    print(f"phase_projection={r4}")
    print(f"mutations_rejected={muts}/{muts}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
