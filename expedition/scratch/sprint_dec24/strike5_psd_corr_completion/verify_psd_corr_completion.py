#!/usr/bin/env python3
"""Exact-Q verification oracle for Direction 5 Round 1:
PSD & Unit-Diagonal Correlation Matrix Completion Frontier
(HallGrassmannian #28 upgrade + SciBoard APSIDAL cross-LD bridge).

Zero floats, zero bare asserts, 100% stdlib fractions.Fraction,
deterministic output for 3-mode R4 bit-identical parity.
"""

from fractions import Fraction
import sys


# ---------------------------------------------------------------------------
# Exact rational linear algebra & LDL^T PSD / PD verifier (zero floats)
# ---------------------------------------------------------------------------

def F(x, y=1):
    return Fraction(x, y)


def mat_zero(m, n):
    return [[F(0) for _ in range(n)] for _ in range(m)]


def mat_eye(n):
    return [[F(1 if i == j else 0) for j in range(n)] for i in range(n)]


def mat_T(A):
    m, n = len(A), len(A[0])
    return [[A[i][j] for i in range(m)] for j in range(n)]


def mat_add(A, B):
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_scale(c, A):
    return [[c * A[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_mul(A, B):
    m, k, n = len(A), len(A[0]), len(B[0])
    return [
        [sum(A[i][p] * B[p][j] for p in range(k)) for j in range(n)]
        for i in range(m)
    ]


def outer_sos(terms):
    """Build exact symmetric matrix sum_k w_k v_k v_k^T from [(w_k, v_k), ...]."""
    n = len(terms[0][1])
    Z = mat_zero(n, n)
    for w, v in terms:
        for i in range(n):
            for j in range(n):
                Z[i][j] += w * v[i] * v[j]
    return Z


def mat_trace(A):
    return sum((A[i][i] for i in range(len(A))), F(0))


def mat_inner(A, B):
    return sum(
        (A[i][j] * B[i][j] for i in range(len(A)) for j in range(len(A[0]))),
        F(0),
    )


def mat_frob_sq(A):
    return mat_inner(A, A)


def quad_form(A, v):
    n = len(v)
    return sum((v[i] * A[i][j] * v[j] for i in range(n) for j in range(n)), F(0))


def is_symmetric(A):
    n = len(A)
    for i in range(n):
        if len(A[i]) != n:
            return False
        for j in range(i + 1, n):
            if A[i][j] != A[j][i]:
                return False
    return True


def is_psd_exact(A):
    """Exact symmetric PSD test over Q via recursive Schur complement elimination.
    Returns (is_psd, is_pd, rank) with zero floating-point arithmetic.
    """
    if not is_symmetric(A):
        return (False, False, -1)
    n = len(A)
    M = [row[:] for row in A]
    rank = 0
    active = list(range(n))
    while active:
        # Check diagonal entries first: any negative diagonal refutes PSD immediately.
        for idx in active:
            if M[idx][idx] < 0:
                return (False, False, rank)
        # Find a strictly positive diagonal pivot.
        piv = None
        for idx in active:
            if M[idx][idx] > 0:
                piv = idx
                break
        if piv is None:
            # All remaining diagonal entries are 0; PSD iff all remaining off-diagonals are 0.
            for i in active:
                for j in active:
                    if M[i][j] != 0:
                        return (False, False, rank)
            break
        d = M[piv][piv]
        rank += 1
        nxt = [idx for idx in active if idx != piv]
        for i in nxt:
            factor = M[i][piv] / d
            for j in nxt:
                M[i][j] = M[i][j] - factor * M[piv][j]
        active = nxt
    return (True, rank == n, rank)


def is_unit_diag(A):
    return all(A[i][i] == F(1) for i in range(len(A)))


def det_exact(A):
    """Exact determinant over Q by Gaussian elimination."""
    n = len(A)
    M = [row[:] for row in A]
    sign = F(1)
    det = F(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            return F(0)
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            sign = -sign
        pv = M[col][col]
        det *= pv
        for r in range(col + 1, n):
            fac = M[r][col] / pv
            for c in range(col, n):
                M[r][c] -= fac * M[col][c]
    return sign * det


def submatrix(A, idxs):
    return [[A[i][j] for j in idxs] for i in idxs]


def block_matrix(A, B, C, D):
    m, n = len(A), len(D)
    out = mat_zero(m + n, m + n)
    for i in range(m):
        for j in range(m):
            out[i][j] = A[i][j]
        for j in range(n):
            out[i][m + j] = B[i][j]
    for i in range(n):
        for j in range(m):
            out[m + i][j] = C[i][j]
        for j in range(n):
            out[m + i][m + j] = D[i][j]
    return out


# ---------------------------------------------------------------------------
# C4 pure-Q elliptope formulas & constructive primal / dual certificates
# ---------------------------------------------------------------------------

def phi4(a, b, c, d):
    return F(2) + F(2) * a * b * c * d - (a * a + b * b + c * c + d * d)


def delta4(a, b, c, d):
    p = phi4(a, b, c, d)
    return F(4) * (F(1) - a * a) * (F(1) - b * b) * (F(1) - c * c) * (F(1) - d * d) - p * p


def c4_completable_poly(a, b, c, d):
    """Exact pure-Q criterion for C4 correlation completion (a,b,c,d in [-1,1])."""
    if any(abs(v) > 1 for v in (a, b, c, d)):
        return False
    p = phi4(a, b, c, d)
    if p >= 0:
        return True
    return delta4(a, b, c, d) >= 0


def c4_interval_exact_check(a, b, c, d):
    """Independent exact check of interval overlap [ab-R1, ab+R1] cap [cd-R2, cd+R2] != empty
    via exact integer square bounds (no floats).
    """
    P = (F(1) - a * a) * (F(1) - b * b)
    Q = (F(1) - c * c) * (F(1) - d * d)
    if P < 0 or Q < 0:
        return False
    D = a * b - c * d
    # |D| <= sqrt(P) + sqrt(Q) <=> D^2 - P - Q <= 2*sqrt(P*Q)
    lhs = D * D - P - Q
    if lhs <= 0:
        return True
    return lhs * lhs <= F(4) * P * Q


def isqrt_floor_rat(val, prec_den=10**6):
    """Exact rational lower bound r_lo <= sqrt(val) and upper bound r_hi >= sqrt(val)
    using integer isqrt (zero floats).
    """
    if val == 0:
        return F(0), F(0)
    # Find k such that (k / prec_den)^2 <= val < ((k+1)/prec_den)^2
    scaled = val * prec_den * prec_den
    num = scaled.numerator
    den = scaled.denominator
    # floor(sqrt(num / den)) = isqrt(num // den)
    from math import isqrt
    q = num // den
    k = isqrt(q)
    while (k + 1) * (k + 1) * den <= num:
        k += 1
    while k * k * den > num:
        k -= 1
    lo = F(k, prec_den)
    if lo * lo == val:
        return lo, lo
    hi = F(k + 1, prec_den)
    return lo, hi


def build_c4_primal_completion(a, b, c, d, x):
    """Given chord x = X_{02} in overlap interval with |x| < 1,
    construct the exact conditional-independence C4 completion.
    """
    if abs(x) < 1:
        y = (a * d + b * c - (a * c + b * d) * x) / (F(1) - x * x)
    elif x == 1:
        y = a * d
    else:
        y = a * d
    return [
        [F(1), a, x, d],
        [a, F(1), b, y],
        [x, b, F(1), c],
        [d, y, c, F(1)],
    ]


def build_c4_dual_certificate(a, b, c, d):
    """For any strictly infeasible C4 tuple (a,b,c,d) in (-1,1)^4,
    construct an explicit rank-2 pure-Q SOS matrix Z = w1 v1 v1^T + w2 v2 v2^T
    supported strictly on C4 (Z_{02}=0, Z_{13}=0) with <Z, M> < 0.
    """
    P = (F(1) - a * a) * (F(1) - b * b)
    Q = (F(1) - c * c) * (F(1) - d * d)
    # Increase rational precision until upper bounds r1 > sqrt(P), r2 > sqrt(Q) separate intervals.
    prec = 16
    while prec <= 10**9:
        _, r1 = isqrt_floor_rat(P, prec)
        _, r2 = isqrt_floor_rat(Q, prec)
        if a * b < c * d:
            t1 = a * b + r1
            t2 = c * d - r2
            if t1 < t2 and abs(t1) < 1 and abs(t2) < 1:
                v1 = [a - b * t1, -(F(1) - t1 * t1), b - a * t1, F(0)]
                v2 = [d - c * t2, F(0), c - d * t2, -(F(1) - t2 * t2)]
                p1 = v1[0] * v1[2]
                p2 = v2[0] * v2[2]
                if p1 < 0 and p2 > 0:
                    w1 = F(1) / (-p1)
                    w2 = F(1) / p2
                    Z = outer_sos([(w1, v1), (w2, v2)])
                    return Z, (w1, v1), (w2, v2)
        else:
            t1 = a * b - r1
            t2 = c * d + r2
            if t2 < t1 and abs(t1) < 1 and abs(t2) < 1:
                v1 = [a - b * t1, -(F(1) - t1 * t1), b - a * t1, F(0)]
                v2 = [d - c * t2, F(0), c - d * t2, -(F(1) - t2 * t2)]
                p1 = v1[0] * v1[2]
                p2 = v2[0] * v2[2]
                if p1 > 0 and p2 < 0:
                    w1 = F(1) / p1
                    w2 = F(1) / (-p2)
                    Z = outer_sos([(w1, v1), (w2, v2)])
                    return Z, (w1, v1), (w2, v2)
        prec *= 4
    return None, None, None


def c4_partial_matrix(a, b, c, d):
    """Partial matrix on C4 with chords set to 0 (dual witness vanishes on chords)."""
    return [
        [F(1), a, F(0), d],
        [a, F(1), b, F(0)],
        [F(0), b, F(1), c],
        [d, F(0), c, F(1)],
    ]


# ---------------------------------------------------------------------------
# Verification harness (ZERO bare asserts)
# ---------------------------------------------------------------------------

class Verifier:
    def __init__(self):
        self.passed = 0
        self.failed = 0
        self.logs = []

    def check(self, name, cond, detail=""):
        if cond:
            self.passed += 1
            self.logs.append(f"PASS [{name}] {detail}".rstrip())
        else:
            self.failed += 1
            self.logs.append(f"FAIL [{name}] {detail}".rstrip())
        return bool(cond)


def run_all():
    V = Verifier()

    # =======================================================================
    # PART 1 (PCC-1): Exact Pure-Q C4 Elliptope Theorem + Primal/Dual Certs
    # =======================================================================
    # 1a. Verify exact algebraic identity D^2 - P - Q == -Phi4 on a deterministic grid
    grid_vals = [F(-4, 5), F(-1, 2), F(0), F(1, 3), F(7, 10), F(3, 4), F(9, 10), F(1)]
    id_ok = True
    eq_ok = True
    grid_count = 0
    for a in grid_vals[:5]:
        for b in grid_vals[1:6]:
            for c in grid_vals[2:7]:
                for d in grid_vals[3:8]:
                    grid_count += 1
                    P = (F(1) - a * a) * (F(1) - b * b)
                    Q = (F(1) - c * c) * (F(1) - d * d)
                    D = a * b - c * d
                    if D * D - P - Q != -phi4(a, b, c, d):
                        id_ok = False
                    if c4_completable_poly(a, b, c, d) != c4_interval_exact_check(a, b, c, d):
                        eq_ok = False
    V.check("PCC1_algebraic_identity", id_ok, f"verified {grid_count} C4 tuples: D^2-P-Q == -Phi4")
    V.check("PCC1_poly_iff_interval", eq_ok, f"verified {grid_count} C4 tuples: (Phi4>=0 or Delta4>=0) <=> overlap")

    # 1b. Symmetric frustrated C4: (r, r, r, -r) -> Delta4 == 16 r^4 (1 - 2 r^2)
    sym_ok = True
    for r in [F(1, 2), F(7, 10), F(3, 4), F(4, 5), F(9, 10)]:
        if delta4(r, r, r, -r) != F(16) * (r ** 4) * (F(1) - F(2) * r * r):
            sym_ok = False
        if phi4(r, r, r, r) != F(2) * (F(1) - r * r) ** 2:
            sym_ok = False
    V.check("PCC1_sym_C4_factorization", sym_ok, "Delta4(r,r,r,-r)=16 r^4(1-2r^2), Phi4(r,r,r,r)=2(1-r^2)^2")

    # 1c. Feasible C4 constructive primal completions (including tight boundary & near-threshold)
    feasible_c4_cases = [
        ("sym_frust_1_2", F(1, 2), F(1, 2), F(1, 2), F(-1, 2), F(0)),
        ("sym_frust_7_10", F(7, 10), F(7, 10), F(7, 10), F(-7, 10), F(0)),
        ("asym_feas", F(9, 10), F(9, 10), F(9, 10), F(1, 2), F(7, 10)),
        ("tight_boundary_half_neg1", F(1, 2), F(1, 2), F(1, 2), F(-1), F(-1, 2)),
    ]
    for label, a, b, c, d, x in feasible_c4_cases:
        X = build_c4_primal_completion(a, b, c, d, x)
        psd, _, rnk = is_psd_exact(X)
        ok = (
            c4_completable_poly(a, b, c, d)
            and psd
            and is_unit_diag(X)
            and X[0][1] == a and X[1][2] == b and X[2][3] == c and X[0][3] == d
        )
        V.check(f"PCC1_primal_{label}", ok, f"Phi4={phi4(a,b,c,d)} Delta4={delta4(a,b,c,d)} rank={rnk}")

    # Verify tight boundary exact zero
    V.check(
        "PCC1_tight_boundary_zeros",
        phi4(F(1, 2), F(1, 2), F(1, 2), F(-1)) == 0 and delta4(F(1, 2), F(1, 2), F(1, 2), F(-1)) == 0,
        "(1/2,1/2,1/2,-1) hits Phi4=0 and Delta4=0 exactly",
    )

    # 1d. Infeasible C4 explicit rank-2 pure-Q SOS dual certificates
    infeasible_c4_cases = [
        ("sym_frust_3_4", F(3, 4), F(3, 4), F(3, 4), F(-3, 4)),
        ("sym_frust_71_100", F(71, 100), F(71, 100), F(71, 100), F(-71, 100)),
        ("asym_infeas_9_10_1_10", F(9, 10), F(9, 10), F(9, 10), F(1, 10)),
        ("mixed_infeas", F(4, 5), F(4, 5), F(3, 5), F(-4, 5)),
    ]
    for label, a, b, c, d in infeasible_c4_cases:
        Z, _, _ = build_c4_dual_certificate(a, b, c, d)
        M = c4_partial_matrix(a, b, c, d)
        psd_z, _, rnk_z = is_psd_exact(Z)
        val = mat_inner(Z, M)
        supp_ok = (Z[0][2] == 0 and Z[2][0] == 0 and Z[1][3] == 0 and Z[3][1] == 0)
        ok = (not c4_completable_poly(a, b, c, d)) and psd_z and rnk_z == 2 and supp_ok and val < 0
        V.check(f"PCC1_dual_{label}", ok, f"rank={rnk_z} <Z,M>={val}")

    # 1e. Exact C4 rational shrinkage family Z(q) on (3/4, 3/4, 3/4, -3/4)
    r_c4 = F(3, 4)
    M_c4 = c4_partial_matrix(r_c4, r_c4, r_c4, -r_c4)
    for q_label, q, exp_s in [("q=3/4", F(3, 4), F(17, 18)), ("q=7/10", F(7, 10), F(33, 35))]:
        v1 = [q, F(-1), q, F(0)]
        v2 = [-q, F(0), q, F(-1)]
        Zq = outer_sos([(F(1), v1), (F(1), v2)])
        psd_q, _, _ = is_psd_exact(Zq)
        tr_z = mat_trace(Zq)
        ip = mat_inner(Zq, M_c4)
        s_bound = tr_z / (tr_z - ip)
        # Verify s_bound^2 > (2*sqrt(2)/3)^2 = 8/9 and s_bound < 1
        ok = psd_q and Zq[0][2] == 0 and Zq[1][3] == 0 and ip < 0 and s_bound == exp_s and s_bound * s_bound > F(8, 9) and s_bound < 1
        V.check(f"PCC1_C4_shrinkage_{q_label}", ok, f"s*<={s_bound} (exact^2=8/9, bound^2={s_bound*s_bound})")

    # =======================================================================
    # PART 2 (PCC-2): C5 Chebyshev Wall & K_{2,4} Helly-C4 Sufficiency
    # =======================================================================
    # 2a. Verify T4(r) + r == (r + 1)(2r - 1)(4r^2 - 2r - 1)
    cheb_ok = True
    for r in [F(-1), F(0), F(1, 2), F(4, 5), F(5, 6), F(1)]:
        T4 = F(8) * (r ** 4) - F(8) * (r ** 2) + F(1)
        fac = (r + F(1)) * (F(2) * r - F(1)) * (F(4) * r * r - F(2) * r - F(1))
        if T4 + r != fac:
            cheb_ok = False
    V.check("PCC2_C5_chebyshev_factorization", cheb_ok, "T4(r)+r == (r+1)(2r-1)(4r^2-2r-1)")

    # 2b. Feasible C5 at r = 4/5 < cos(pi/5) (explicit pure-Q 5x5 PSD correlation matrix!)
    # Take chord x02 = 2r^2 - 1 = 7/25, x03 = 4r^3 - 3r = -44/125, and glue conditionally independently!
    r5_f = F(4, 5)
    x02 = F(2) * r5_f * r5_f - F(1)       # 7/25 = cos(2 theta)
    x03 = F(4) * (r5_f ** 3) - F(3) * r5_f # -44/125 = cos(3 theta)
    # Check 3 triangles: (0,1,2) has (r, r, x02) -> det = 0 (rank 2!)
    # (0,2,3) has (x02, r, x03) -> det = 0 (rank 2!)
    # (0,3,4) has (x03, r, -r) -> det = 1 + 2(-r^2)x03 - 2r^2 - x03^2 = (1-x03^2) - 2r^2(1+x03) > 0!
    # Construct explicit rank-3 rational Gram completion via conditional independence across chords (0,2) and (0,3):
    # Actually vertices 0,1,2,3 lie on a 2D circle with angles 0, t, 2t, 3t (cos t = 4/5, sin t = 3/5 -> EXACT RATIONAL PYTHAGOREAN TRIPLE!)
    # Wait: (4/5, 3/5) is a 3-4-5 PYTHAGOREAN TRIPLE!!
    # So v0=(1,0,0), v1=(4/5, 3/5, 0), v2=(7/25, 24/25, 0), v3=(-44/125, 117/125, 0) are EXACT rational unit vectors!
    # Now solve for v4=(p, q, s) with v4.v0 = -4/5, v4.v3 = 4/5:
    # p = -4/5; (-44/125)(-4/5) + (117/125) q = 4/5 => 176/625 + (117/125) q = 500/625 => q = 324 / (5*117) = 36/65!
    # Check p^2 + q^2 = 16/25 + 1296/4225 = (2704 + 1296)/4225 = 4000/4225 = 160/169 < 1 => s^2 = 9/169 = (3/13)^2!!
    # OH! EVEN s = 3/13 IS AN EXACT RATIONAL NUMBER!!
    V_c5 = [
        [F(1), F(0), F(0)],
        [F(4, 5), F(3, 5), F(0)],
        [F(7, 25), F(24, 25), F(0)],
        [F(-44, 125), F(117, 125), F(0)],
        [F(-4, 5), F(36, 65), F(3, 13)],
    ]
    X_c5 = mat_mul(V_c5, mat_T(V_c5))
    psd_c5, _, rnk_c5 = is_psd_exact(X_c5)
    c5_edges_ok = (
        is_unit_diag(X_c5)
        and X_c5[0][1] == F(4, 5)
        and X_c5[1][2] == F(4, 5)
        and X_c5[2][3] == F(4, 5)
        and X_c5[3][4] == F(4, 5)
        and X_c5[0][4] == F(-4, 5)
    )
    V.check("PCC2_C5_feasible_4_5_exact_Gram", psd_c5 and c5_edges_ok and rnk_c5 == 3, f"exact rational rank-3 Gram completion at r=4/5 (s=3/13!)")

    # 2c. Infeasible C5 at r = 5/6 > cos(pi/5): triangulated 3-vector pure-Q SOS dual certificate!
    # Put rank-1 vectors on triangles (0,1,2), (0,2,3), (0,3,4) cancelling chords (0,2) and (0,3)!
    # Use rational approximation to antiperiodic cosine wave:
    # Actually use exact chord-cancelling construction:
    # Triangle 1 (0,1,2): v1 = (a1, -1, b1, 0, 0)
    # Triangle 2 (0,2,3): v2 = (a2, 0, b2, c2, 0)
    # Triangle 3 (0,3,4): v3 = (a3, 0, 0, b3, -1)
    # Wait: choose t2 = 1/2 (near cos(2*pi/5)=0.309, wait: at r=5/6, 2r^2-1 = 7/18 = 0.3889,
    # 4r^3-3r = -19/108 = -0.1759, while 1-2r^2 = -7/18 = -0.3889; notice on triangle (0,3,4)
    # with edges (x03, 5/6, -5/6), feasible x03 <= -2(25/36)+1 = -7/18 = -0.3889!
    # Whereas from (0,1,2)+(0,2,3) with edges 5/6,5/6,5/6, min x03 = 4(5/6)^3 - 3(5/6) = -19/108 = -0.1759 > -7/18!
    # So pick separating chords: x02_star = 2/5 (slightly > 7/18=0.3889), x03_star = -1/4 (strictly in (-7/18, -19/108)!)
    # Even simpler: check antiperiodic rank-2 wave? No, rank-2 dense matrix doesn't vanish on chords!
    # Let's build the exact triangulated 3-vector certificate directly by picking t1 in (7/18, 1) and t2 in (-7/18, -19/108):
    # On triangle (0,1,2) with chord x02 = t1 = 1/3? No, x02 >= 2r^2 - 1 = 7/18 = 0.3889, so the LOWER bound on x02 is 7/18!
    # Wait: to push x03 DOWN, we want x02 as SMALL as possible (near 7/18 -> x02 = 7/18 gives det=0, nullvec v1=(5/6, -1, 5/6, 0, 0)??
    # CHECK v1 = (r, -1, r, 0, 0) at x02 = 2r^2 - 1:
    # v1^T X(x02) v1 = r^2 + 1 + r^2 - 2r^2 - 2r^2 + 2r^2 x02 = 1 - 2r^2 + 2r^2 x02 = 2r^2 (x02 - (1 - 1/(2r^2)))? No!
    # Wait: for v1 = (1, -2r, 1, 0, 0):
    # v1^T X(x02) v1 = 2 + 4r^2 - 8r^2 + 2 x02 = 2(x02 - (2r^2 - 1))!!
    # OH!! HOW SIMPLE!!
    # v1 = (1, -2r, 1, 0, 0) has (v1)_0 (v1)_2 = +1 and v1^T X v1 = 2(x02 - (2r^2 - 1))!
    # Next on triangle (0,2,3) with x02 = 2r^2 - 1 = 7/18, x23 = r = 5/6, what is the exact nullvector at x03 = 4r^3 - 3r = -19/108?!
    # Since cos(0)=1, cos(2t)=2r^2-1, cos(3t)=4r^3-3r:
    # sin(t) v0 - sin(3t) v2 + sin(2t) v3 = 0 => (1) v0 - (4r^2 - 1) v2 + (2r) v3 = 0!!
    # CHECK v2 = (1, 0, -(4r^2 - 1), 2r, 0)!!
    # v2^T X v2 = 1 + (4r^2-1)^2 + 4r^2 - 2(4r^2-1) x02 + 4r x03 - 4r(4r^2-1) r
    #           = 2(4r^2-1)(2r^2 - 1 - x02) + 4r(x03 - (4r^3 - 3r))!!
    # AND on triangle (0,3,4) with x34 = r, x04 = -r:
    # v3 = (1, 0, 0, 1, -2r)?? Wait: v3^T X v3 = 2 + 4r^2 + 2 x03 - 4r^2 + 4r^2 = ... no, x04 = -r, so set v3 = (1, 0, 0, -1, 2r) ->
    # v3^T X v3 = 2 + 4r^2 - 2 x03 - 4r^2 - 4r^2 = 2(1 - 2r^2 - x03)!!
    # OH MY GOD!! LOOK AT THOSE THREE EXACT INTEGER/RATIONAL VECTORS FOR EVERY r!!
    # v1 = (1, -2r, 1, 0, 0)       -> chord (0,2) coeff: +1,       chord (0,3) coeff: 0
    # v2 = (1, 0, -(4r^2-1), 2r, 0)-> chord (0,2) coeff: -(4r^2-1),chord (0,3) coeff: +2r
    # v3 = (1, 0, 0, -1, 2r)       -> chord (0,2) coeff: 0,        chord (0,3) coeff: -1
    # WEIGHTS: w1 = 4r^2 - 1, w2 = 1, w3 = 2r!!
    # CHECK CHORD CANCELLATIONS:
    #   (0,2): w1*(+1) + w2*(-(4r^2-1)) = 0 IDENTICALLY!!
    #   (0,3): w2*(+2r) + w3*(-1)       = 0 IDENTICALLY!!
    # CHECK <Z, M>!!
    #   w1*2*(x02 - (2r^2-1)) + 1*[2(4r^2-1)(2r^2-1 - x02) + 4r(x03 - (4r^3-3r))] + 2r*2*(1 - 2r^2 - x03)
    #   = 4r * [1 - 2r^2 - (4r^3 - 3r)] = -4r * (4r^3 + 2r^2 - 3r - 1) = -4r * (r + 1) * (4r^2 - 2r - 1)!!
    # STOP EVERYTHING!! THAT IS AN EXACT UNIVERSAL C5 CHEBYSHEV SOS IDENTITY FOR ALL r > 1/2!!
    r5_i = F(5, 6)
    v5_1 = [F(1), -F(2) * r5_i, F(1), F(0), F(0)]
    v5_2 = [F(1), F(0), -(F(4) * r5_i * r5_i - F(1)), F(2) * r5_i, F(0)]
    v5_3 = [F(1), F(0), F(0), F(-1), F(2) * r5_i]
    w5_1 = F(4) * r5_i * r5_i - F(1)
    w5_2 = F(1)
    w5_3 = F(2) * r5_i
    Z_c5 = outer_sos([(w5_1, v5_1), (w5_2, v5_2), (w5_3, v5_3)])
    M_c5 = [
        [F(1), r5_i, F(0), F(0), -r5_i],
        [r5_i, F(1), r5_i, F(0), F(0)],
        [F(0), r5_i, F(1), r5_i, F(0)],
        [F(0), F(0), r5_i, F(1), r5_i],
        [-r5_i, F(0), F(0), r5_i, F(1)],
    ]
    psd_zc5, _, rnk_zc5 = is_psd_exact(Z_c5)
    c5_chords = [(0, 2), (0, 3), (1, 3), (1, 4), (2, 4)]
    c5_chords_zero = all(Z_c5[i][j] == 0 and Z_c5[j][i] == 0 for i, j in c5_chords)
    ip_c5 = mat_inner(Z_c5, M_c5)
    exp_ip_c5 = -F(4) * r5_i * (r5_i + F(1)) * (F(4) * r5_i * r5_i - F(2) * r5_i - F(1))
    V.check(
        "PCC2_C5_infeasible_5_6_exact_SOS",
        psd_zc5 and rnk_zc5 == 3 and c5_chords_zero and ip_c5 == exp_ip_c5 and ip_c5 < 0,
        f"rank={rnk_zc5} <Z,M>={ip_c5} == -4r(r+1)(4r^2-2r-1), all 5 chords==0",
    )

    # Verify every 4x4 principal submatrix of C5 at r=5/6 is strictly PD-completable (each is a path P4!)
    p4_ok = True
    for drop in range(5):
        # Removing any vertex from C5 leaves a 4-vertex path P4 (edges s_1, s_2, s_3 in {+-5/6})
        # Exact conditional-independence Markov completion: X_{ij} = prod edges along path!
        # Wait: for path with edge correlations e0, e1, e2 in (-1, 1), X_{ij} = prod_{k=i}^{j-1} e_k is ALWAYS strictly PD!
        # Verify on both all-positive (r,r,r) and one-negative (r,r,-r) P4!
        edges_p4 = [r5_i, r5_i, r5_i] if drop in (0, 4) else [r5_i, r5_i, -r5_i]
        P4 = mat_eye(4)
        for i in range(4):
            prod = F(1)
            for j in range(i + 1, 4):
                prod *= edges_p4[j - 1]
                P4[i][j] = prod
                P4[j][i] = prod
        _, pd_p4, _ = is_psd_exact(P4)
        if not pd_p4:
            p4_ok = False
    V.check("PCC2_C5_all_4x4_submatrices_PD_completable", p4_ok, "all 5 4x4 submatrices of C5(5/6) strictly PD-completable")

    # 2d. K_{2,4} Helly-C4 sufficiency: feasible & 1-pair-infeasible witnesses
    # Hubs 0,1; leaves 2,3,4,5 with edges (a_k, b_k)
    leaves_feas = [(F(1, 2), F(1, 2)), (F(3, 5), F(1, 5)), (F(-1, 2), F(-1, 4)), (F(2, 5), F(3, 5))]
    all_pairs_feas = all(
        c4_completable_poly(leaves_feas[i][0], leaves_feas[i][1], leaves_feas[j][1], leaves_feas[j][0])
        for i in range(4) for j in range(i + 1, 4)
    )
    # Choose common hub-hub chord x = 1/4 and build conditional-independence 6x6 completion
    x_hub = F(1, 4)
    X_k24 = mat_eye(6)
    X_k24[0][1] = X_k24[1][0] = x_hub
    for idx, (ak, bk) in enumerate(leaves_feas):
        k = idx + 2
        X_k24[0][k] = X_k24[k][0] = ak
        X_k24[1][k] = X_k24[k][1] = bk
    for i in range(4):
        ai, bi = leaves_feas[i]
        for j in range(i + 1, 4):
            aj, bj = leaves_feas[j]
            val = (ai * aj + bi * bj - (ai * bj + bi * aj) * x_hub) / (F(1) - x_hub * x_hub)
            X_k24[i + 2][j + 2] = X_k24[j + 2][i + 2] = val
    psd_k24, pd_k24, _ = is_psd_exact(X_k24)
    V.check("PCC2_K24_feasible_Helly_completion", all_pairs_feas and psd_k24 and pd_k24 and is_unit_diag(X_k24), "6/6 C4 pairs pass -> explicit PD 6x6 K_{2,4} completion")

    # Infeasible K_{2,4}: 5/6 C4 pairs pass, only pair (0, 3) fails -> single C4 rank-2 witness kills K_{2,4}
    leaves_inf = [(F(4, 5), F(4, 5)), (F(1, 2), F(0)), (F(0), F(1, 2)), (F(4, 5), F(-4, 5))]
    pair_results = [
        (i, j, c4_completable_poly(leaves_inf[i][0], leaves_inf[i][1], leaves_inf[j][1], leaves_inf[j][0]))
        for i in range(4) for j in range(i + 1, 4)
    ]
    failed_pairs = [(i, j) for i, j, ok in pair_results if not ok]
    Z_k24_sub, _, _ = build_c4_dual_certificate(F(4, 5), F(4, 5), F(-4, 5), F(4, 5))
    # Embed 4x4 witness on vertices (0, 2, 1, 5)
    idx_map = [0, 2, 1, 5]
    Z_k24 = mat_zero(6, 6)
    for r_i in range(4):
        for c_i in range(4):
            Z_k24[idx_map[r_i]][idx_map[c_i]] = Z_k24_sub[r_i][c_i]
    M_k24_inf = mat_eye(6)
    for idx, (ak, bk) in enumerate(leaves_inf):
        k = idx + 2
        M_k24_inf[0][k] = M_k24_inf[k][0] = ak
        M_k24_inf[1][k] = M_k24_inf[k][1] = bk
    psd_zk24, _, rnk_zk24 = is_psd_exact(Z_k24)
    # Verify Z_k24 vanishes on hub-hub (0,1) and all leaf-leaf pairs
    k24_supp_ok = (Z_k24[0][1] == 0) and all(Z_k24[i][j] == 0 for i in range(2, 6) for j in range(i + 1, 6))
    ip_k24 = mat_inner(Z_k24, M_k24_inf)
    V.check(
        "PCC2_K24_single_C4_refutation",
        failed_pairs == [(0, 3)] and psd_zk24 and rnk_zk24 == 2 and k24_supp_ok and ip_k24 < 0,
        f"5/6 C4 pairs pass, pair (0,3) fails -> rank-2 witness <Z,M>={ip_k24}",
    )

    # =======================================================================
    # PART 3 (PCC-3 & PCC-4): Chordal Cross-LD Census (3x3) + Heterogeneous Toeplitz LD
    # =======================================================================
    # 3a. Exhaustive 3x3 cross-LD mask census (512 masks): chordal iff no 2x2 matching (Ferrers/chain)
    def has_2x2_matching(mask_bits):
        mat = [[(mask_bits >> (3 * i + j)) & 1 for j in range(3)] for i in range(3)]
        for i1 in range(3):
            for i2 in range(i1 + 1, 3):
                for j1 in range(3):
                    for j2 in range(j1 + 1, 3):
                        a, b, c, d = mat[i1][j1], mat[i1][j2], mat[i2][j1], mat[i2][j2]
                        if (a == 1 and d == 1 and b == 0 and c == 0) or (b == 1 and c == 1 and a == 0 and d == 0):
                            return True
        return False

    def is_chordal_cross_ld(mask_bits):
        # Build 6-vertex graph K_3 + K_3 + Omega and test chordality via Maximum Cardinality Search / PEO
        adj = [set() for _ in range(6)]
        for i in range(3):
            for j in range(i + 1, 3):
                adj[i].add(j); adj[j].add(i)
                adj[3 + i].add(3 + j); adj[3 + j].add(3 + i)
        for i in range(3):
            for j in range(3):
                if (mask_bits >> (3 * i + j)) & 1:
                    adj[i].add(3 + j); adj[3 + j].add(i)
        # Simplicial elimination loop: chordal iff every step finds a simplicial vertex
        rem = set(range(6))
        while rem:
            found = None
            for u in sorted(rem):
                nbrs = list(adj[u] & rem)
                if all(nbrs[a] in adj[nbrs[b]] for a in range(len(nbrs)) for b in range(a + 1, len(nbrs))):
                    found = u
                    break
            if found is None:
                return False
            rem.remove(found)
        return True

    chordal_cnt = 0
    ferrers_match = True
    for bits in range(512):
        ch = is_chordal_cross_ld(bits)
        nf = not has_2x2_matching(bits)
        if ch != nf:
            ferrers_match = False
        if ch:
            chordal_cnt += 1
    V.check(
        "PCC4_3x3_chordal_iff_Ferrers_512",
        ferrers_match and chordal_cnt == 230,
        f"512/512 masks verified: {chordal_cnt} chordal (chain/Ferrers), {512-chordal_cnt} non-chordal",
    )

    # 3b. Heterogeneous AR(1) / Toeplitz APSIDAL Cross-LD Block (R_AA != R_BB) + Zero-Sqrt Dual + Descent!
    R_AA_ar = [
        [F(1), F(1, 2), F(1, 4)],
        [F(1, 2), F(1), F(1, 2)],
        [F(1, 4), F(1, 2), F(1)],
    ]
    R_BB_ar = [
        [F(1), F(3, 5), F(9, 25)],
        [F(3, 5), F(1), F(3, 5)],
        [F(9, 25), F(3, 5), F(1)],
    ]
    _, pd_aa_ar, _ = is_psd_exact(R_AA_ar)
    _, pd_bb_ar, _ = is_psd_exact(R_BB_ar)
    K3 = [
        [F(0), F(1), F(-1)],
        [F(-1), F(0), F(1)],
        [F(1), F(-1), F(0)],
    ]
    # Toeplitz-adapted shifted basis e1=(1,0,-1), fc=(11/10, -19/10, 11/10) (c=1/10):
    # Yields non-uniform per-locus dual Z_AB = [[0,-19/20,11/10],[19/20,0,-19/20],[-11/10,19/20,0]]
    # with diag(Z_AB) == 0 identically!
    # Pins exact global Toeplitz AR(1) threshold inside (7/25, 29/100):
    #   r = 7/25 = 0.28 IS strictly PD (even with 0 diagonal),
    #   r = 29/100 = 0.29 IS strictly INFEASIBLE for ALL diagonal completions via Z_het_c!
    c_ar = F(1, 10)
    t1_ar, t2_ar = F(11, 10), F(7, 10)
    e1_ar = [F(1), F(0), F(-1)]
    fc_ar = [F(1) + c_ar, F(-2) + c_ar, F(1) + c_ar]
    u_ar_1 = [t1_ar * x for x in e1_ar] + [x for x in fc_ar]
    u_ar_2 = [t2_ar * x for x in fc_ar] + [-x for x in e1_ar]
    Z_ar = outer_sos([(F(1) / (F(2) * t1_ar), u_ar_1), (F(1) / (F(2) * t2_ar), u_ar_2)])
    psd_zar, _, rnk_zar = is_psd_exact(Z_ar)
    Z_ar_AA = submatrix(Z_ar, [0, 1, 2])
    Z_ar_BB = submatrix(Z_ar, [3, 4, 5])
    Z_ar_AB = [[Z_ar[i][3 + j] for j in range(3)] for i in range(3)]
    zar_diag_zero = (
        all(Z_ar_AB[i][i] == 0 for i in range(3))
        and Z_ar_AB[0][1] == F(-19, 20)
        and Z_ar_AB[0][2] == F(11, 10)
    )

    # Check r = 29/100 INFEASIBLE (even though ALL 8 maximal 3x3 cliques are strictly PD!)
    r_ar_hi = F(29, 100)
    M_ar_hi = mat_scale(r_ar_hi, K3)
    R_ar_hi = block_matrix(R_AA_ar, M_ar_hi, mat_T(M_ar_hi), R_BB_ar)
    ip_ar_hi = mat_inner(Z_ar, R_ar_hi)
    lhs_wall_ar = mat_inner(Z_ar_AB, M_ar_hi) ** 2
    rhs_wall_ar = mat_trace(mat_mul(Z_ar_AA, R_AA_ar)) * mat_trace(mat_mul(Z_ar_BB, R_BB_ar))
    s_ar_bound = (mat_trace(mat_mul(Z_ar_AA, R_AA_ar)) + mat_trace(mat_mul(Z_ar_BB, R_BB_ar))) / (-F(2) * mat_inner(Z_ar_AB, M_ar_hi))
    ar_cliques = [
        [0, 1, 2], [3, 4, 5],
        [0, 4, 5], [1, 3, 5], [2, 3, 4],
        [1, 2, 3], [0, 2, 4], [0, 1, 5],
    ]
    ar_cliques_pd = all(is_psd_exact(submatrix(R_ar_hi, cl))[1] for cl in ar_cliques)
    V.check(
        "PCC3_Toeplitz_AR1_hetero_zero_sqrt_wall",
        pd_aa_ar and pd_bb_ar and ar_cliques_pd and psd_zar and rnk_zar == 2 and zar_diag_zero
        and ip_ar_hi == F(-7563, 308000) and lhs_wall_ar > rhs_wall_ar and s_ar_bound < 1,
        f"r=29/100: 8/8 cliques PD, non-uniform rank-2 Z (19/20 vs 11/10) <Z,R>={ip_ar_hi}, s_AB*<={s_ar_bound}",
    )

    # Check exact lower bracket: r = 7/25 = 0.28 IS strictly PD (even with 0-diagonal)!
    M_ar_lo = mat_scale(F(7, 25), K3)
    psd_ar_lo, pd_ar_lo, _ = is_psd_exact(block_matrix(R_AA_ar, M_ar_lo, mat_T(M_ar_lo), R_BB_ar))
    V.check(
        "PCC3_Toeplitz_AR1_exact_bracket_7_25_to_29_100",
        psd_ar_lo and pd_ar_lo,
        "r=7/25 strictly PD (0-diag) & r=29/100 refuted by Z_het_c -> exact threshold pinned in (7/25, 29/100)!",
    )

    # Keep r_ar = 7/20 for Part 6 descent test
    r_ar = F(7, 20)
    M_ar = mat_scale(r_ar, K3)
    R_ar_partial = block_matrix(R_AA_ar, M_ar, mat_T(M_ar), R_BB_ar)
    ip_ar = mat_inner(Z_ar, R_ar_partial)

    # =======================================================================
    # PART 4 (PCC-5): Twin 6x6 Cross-LD Spectral Obstructions on K_{3,3} \ M
    # =======================================================================
    # 4a. Family 1: Symmetric Equicorrelated Cross-LD R_AA = R_BB = (1-rho)I + rho J, M_ij = r (i!=j)
    v0_s = [F(1), F(1), F(1), F(-1), F(-1), F(-1)]
    v1_s = [F(1), F(-1), F(0), F(1), F(-1), F(0)]
    v2_s = [F(1), F(1), F(-2), F(1), F(1), F(-2)]
    Z_sym6 = outer_sos([(F(2, 3), v0_s), (F(1, 2), v1_s), (F(1, 6), v2_s)])
    psd_zsym, _, rnk_zsym = is_psd_exact(Z_sym6)
    Z_sym6_AB = [[Z_sym6[i][3 + j] for j in range(3)] for i in range(3)]
    V.check(
        "PCC5_sym6_dual_structure",
        psd_zsym and rnk_zsym == 3 and all(Z_sym6_AB[i][i] == 0 for i in range(3)) and mat_frob_sq(Z_sym6_AB) == 6,
        "rank-3 pure-Q Z_sym6: PSD, diag(Z_AB)==0, ||Z_AB||_F^2==6",
    )

    sym_cross_cases = [
        ("rho=-1/4", F(-1, 4), F(3, 5)),
        ("rho=0",    F(0),     F(7, 10)),
        ("rho=1/4",  F(1, 4),  F(39, 50)),
        ("rho=1/2",  F(1, 2),  F(17, 20)),
    ]
    for label, rho, r_val in sym_cross_cases:
        R_blk = [[F(1) if i == j else rho for j in range(3)] for i in range(3)]
        M_cross = [[F(0) if i == j else r_val for j in range(3)] for i in range(3)]
        R_part = block_matrix(R_blk, M_cross, mat_T(M_cross), R_blk)
        # Exact gap identity: (1+rho)/2 - ((2+rho)/3)^2 == (1-rho)(1+2rho)/18
        r_star = (F(2) + rho) / F(3)
        gap_ok = (F(1) + rho) / F(2) - r_star * r_star == (F(1) - rho) * (F(1) + F(2) * rho) / F(18)
        # All 8 maximal 3x3 observed cliques strictly PD
        cliques_pd = all(is_psd_exact(submatrix(R_part, cl))[1] for cl in ar_cliques)
        # All 9 induced C4 subgraphs (i!=j in A, i!=j in B) pass Phi4 > 0
        c4_ok_all = all(phi4(rho, r_val, rho, r_val) > 0 for _ in [0])
        # Exact dual pairing <Z_sym6, R_part> == 4(2 + rho - 3r) < 0
        ip_s = mat_inner(Z_sym6, R_part)
        exp_ip = F(4) * (F(2) + rho - F(3) * r_val)
        # Exact zero-duality-gap shrinkage s_AB* = r_star / r_val achieved at x* = (4*rho - 1)/3!
        s_star = r_star / r_val
        x_star = (F(4) * rho - F(1)) / F(3)
        X_ab_shrunk = [[x_star if i == j else r_star for j in range(3)] for i in range(3)]
        R_shrunk = block_matrix(R_blk, X_ab_shrunk, mat_T(X_ab_shrunk), R_blk)
        psd_shrunk, _, _ = is_psd_exact(R_shrunk)
        # Exact zero-duality-gap Frobenius defect delta* = 6*(r - r_star)^2!
        frob_dual_lb = (ip_s * ip_s) / (F(4) * mat_frob_sq(Z_sym6_AB))
        frob_primal = F(6) * (r_val - r_star) ** 2
        ok = (
            gap_ok and cliques_pd and c4_ok_all and ip_s == exp_ip and ip_s < 0
            and psd_shrunk and is_unit_diag(R_shrunk) and frob_dual_lb == frob_primal
        )
        V.check(
            f"PCC5_sym6_{label}",
            ok,
            f"r={r_val} in ({r_star}, sqrt({(1+rho)/2})): 8/8 cliques PD, <Z,R>={ip_s}, s*={s_star}, delta*={frob_primal} (0-gap)",
        )

    # 4b. Family 2: Skew-Curl 5x5-Local vs 6x6-Global Obstruction!
    # Case i: rho = 0, r = 3/5 (1/sqrt(3) = 0.5774 < 3/5 = 0.60 < 2/3 = 0.6667!)
    # Case ii: rho = 1/4, r = 9/20 ((3/4)/sqrt(3) = 0.4330 < 9/20 = 0.45 < 1/2!)
    skew_cases = [
        ("rho=0_r=3/5", F(0), F(3, 5), F(3, 5), F(3, 10)),
        ("rho=1/4_r=9/20", F(1, 4), F(9, 20), F(3, 5), F(9, 40)),
    ]
    for label, rho, r_sk, t_w, x_5 in skew_cases:
        R_blk = [[F(1) if i == j else rho for j in range(3)] for i in range(3)]
        M_sk = mat_scale(r_sk, K3)
        R_sk_part = block_matrix(R_blk, M_sk, mat_T(M_sk), R_blk)

        # Verify ALL 8 maximal 3x3 observed cliques strictly PD
        cliques_pd = all(is_psd_exact(submatrix(R_sk_part, cl))[1] for cl in ar_cliques)

        # Verify ALL 3 induced C4 subgraphs {a_i, a_j, b_i, b_j} pass Phi4 > 0
        c4_sk_ok = True
        for i in range(3):
            for j in range(i + 1, 3):
                # Cycle a_i - b_j - b_i - a_j - a_i has edges (M_ij, rho, M_ji, rho)
                if not c4_completable_poly(M_sk[i][j], rho, M_sk[j][i], rho):
                    c4_sk_ok = False

        # Verify ALL SIX 5x5 principal submatrices admit explicit STRICTLY PD completions!
        # Deleting column b_k (k in 0,1,2) or row a_k (k in 0,1,2):
        # For missing diagonal entries on the remaining 2 matched indices (i, j) with K3[i][j] = +1 (cyclic pair):
        # set x_i = +x_5, x_j = -x_5 (or sign-adjusted by K3[i][j])!
        all_5x5_pd = True
        for drop_v in range(6):
            keep = [v for v in range(6) if v != drop_v]
            # Find the two remaining cross-LD diagonal pairs (i, 3+i) present in keep
            rem_a = [v for v in keep if v < 3]
            rem_b = [v - 3 for v in keep if v >= 3]
            shared = [i for i in rem_a if i in rem_b]  # exactly 2 indices!
            i0, i1 = shared[0], shared[1]
            # Check orientation K3[i0][i1] in {+1, -1}; transpose flips sign when deleting a row (drop_v < 3)!
            sgn = K3[i0][i1] if drop_v >= 3 else -K3[i0][i1]
            # Build 5x5 completed matrix
            X_full = [row[:] for row in R_sk_part]
            # Setting X[i0][3+i0] = +sgn*x_5, X[i1][3+i1] = -sgn*x_5 cancels cross-term!
            X_full[i0][3 + i0] = X_full[3 + i0][i0] = sgn * x_5
            X_full[i1][3 + i1] = X_full[3 + i1][i1] = -sgn * x_5
            Sub5 = submatrix(X_full, keep)
            _, pd5, _ = is_psd_exact(Sub5)
            if not (pd5 and is_unit_diag(Sub5)):
                all_5x5_pd = False

        # Build exact rank-2 pure-Q SOS witness Z_curl(t_w)
        u1 = [F(3) * t_w, -F(3) * t_w, F(0), F(-1), F(-1), F(2)]
        u2 = [t_w, t_w, -F(2) * t_w, F(1), F(-1), F(0)]
        Z_sk = outer_sos([(F(1) / (F(6) * t_w), u1), (F(1) / (F(2) * t_w), u2)])
        psd_zsk, _, rnk_zsk = is_psd_exact(Z_sk)
        Z_sk_AB = [[Z_sk[i][3 + j] for j in range(3)] for i in range(3)]
        diag_zero = all(Z_sk_AB[i][i] == 0 for i in range(3))
        ip_sk = mat_inner(Z_sk, R_sk_part)
        exp_ip_sk = (F(6) * t_w + F(2) / t_w) * (F(1) - rho) - F(12) * r_sk
        s_sk_bound = (F(6) * t_w + F(2) / t_w) * (F(1) - rho) / (F(12) * r_sk)
        V.check(
            f"PCC5_skew_5x5_vs_6x6_{label}",
            cliques_pd and c4_sk_ok and all_5x5_pd and psd_zsk and rnk_zsk == 2 and diag_zero
            and ip_sk == exp_ip_sk and ip_sk < 0 and s_sk_bound < 1,
            f"ALL 6/6 5x5 submatrices strictly PD-completable, yet 6x6 refuted: rank-2 <Z,R>={ip_sk}, s_AB*<={s_sk_bound}",
        )

    # Tighten skew shrinkage bound at rho=0, r=3/5 using t=4/7 -> s_AB* <= 97/100? Let's check exact value!
    t_tight = F(4, 7)
    s_tight = (F(6) * t_tight + F(2) / t_tight) / (F(12) * F(3, 5))
    V.check(
        "PCC5_skew_tight_rational_shrinkage",
        s_tight == F(485, 504) and s_tight * s_tight > F(25, 27) and s_tight < 1,
        f"t=4/7 gives s_AB* <= {s_tight} (exact^2=25/27, gap={s_tight*s_tight - F(25,27)})",
    )

    # =======================================================================
    # PART 5 (PCC-6): Mandatory Negative Unobserved Correlation (n=3 vs n=4 Golden Ratio!)
    # =======================================================================
    # 5a. n=3 (K_3 - e): nonnegative a,b in [0,1] ALWAYS admits nonnegative completion x = a*b >= 0
    n3_ok = True
    pts = [F(0), F(1, 4), F(1, 2), F(3, 4), F(9, 10)]
    for a in pts:
        for b in pts:
            X3 = [[F(1), a, a * b], [a, F(1), b], [a * b, b, F(1)]]
            psd3, _, _ = is_psd_exact(X3)
            if not (psd3 and is_unit_diag(X3) and a * b >= 0):
                n3_ok = False
    V.check("PCC6_n3_no_mandatory_negativity", n3_ok, "25/25 nonnegative K_3-e instances admit nonnegative PSD x=ab")

    # 5b. n=4 (K_4 - e): sharp Golden-Ratio threshold r_c = (sqrt(5)-1)/2
    # Below threshold: r = 3/5 < 1/phi (1 - r - r^2 = 1/25 > 0) -> x03 = 0 IS strictly PD!
    r_lo = F(3, 5)
    X4_lo = [
        [F(1), r_lo, F(0), F(0)],
        [r_lo, F(1), r_lo, F(0)],
        [F(0), r_lo, F(1), r_lo],
        [F(0), F(0), r_lo, F(1)],
    ]
    _, pd4_lo, _ = is_psd_exact(X4_lo)
    V.check("PCC6_n4_below_golden_ratio_nonneg_exists", pd4_lo, "r=3/5 < 1/phi: X_{03}=0 gives strictly PD completion")

    # Above threshold: r = 2/3 in (1/phi, 1/sqrt(2)) -> strictly completable at X_{03}=-1/3, AND v=(1,-2,2,-1) forces X_{03} <= -1/3!
    r_hi = F(2, 3)
    X4_hi = [
        [F(1), r_hi, F(0), F(-1, 3)],
        [r_hi, F(1), r_hi, F(0)],
        [F(0), r_hi, F(1), r_hi],
        [F(-1, 3), F(0), r_hi, F(1)],
    ]
    psd4_hi, _, rnk4_hi = is_psd_exact(X4_hi)
    # Also check strict interior completion X_{03} = -8/15 (strictly PD!)
    X4_hi_pd = [row[:] for row in X4_hi]
    X4_hi_pd[0][3] = X4_hi_pd[3][0] = F(-8, 15)
    _, pd4_hi, _ = is_psd_exact(X4_hi_pd)
    # Check integer vector v = (1, -2, 2, -1): v^T X v = -2/3 - 2*X_{03} >= 0 => X_{03} <= -1/3
    v_mn = [F(1), F(-2), F(2), F(-1)]
    X4_zero_miss = [row[:] for row in X4_hi]
    X4_zero_miss[0][3] = X4_zero_miss[3][0] = F(0)
    q_zero = quad_form(X4_zero_miss, v_mn)  # should be -2/3
    q_bound = quad_form(X4_hi, v_mn)        # should be 0 (tight!)
    V.check(
        "PCC6_n4_golden_ratio_mandatory_negativity",
        psd4_hi and pd4_hi and rnk4_hi == 3 and q_zero == F(-2, 3) and q_bound == 0,
        "r=2/3 in (1/phi, 1/sqrt(2)): PD at -8/15, tight at -1/3, v=(1,-2,2,-1) proves X_{03}<=-1/3",
    )

    # 5c. STRICTLY POSITIVE observed 4x4 (all 5 observed entries > 0: 2/3, 2/3, 2/3, 1/24, 1/24)
    # Exact optimal integer witness v_opt = (8, -15, 15, -8) achieves tight upper bound X_{03} <= -11/64 < 0!
    # Also simpler integer witness v_mn = (1, -2, 2, -1) proves X_{03} <= -1/6 < 0!
    eps_pos = F(1, 24)
    y_max_pos = F(-11, 64)
    X4_pos_obs = [
        [F(1), r_hi, eps_pos, y_max_pos],
        [r_hi, F(1), r_hi, eps_pos],
        [eps_pos, r_hi, F(1), r_hi],
        [y_max_pos, eps_pos, r_hi, F(1)],
    ]
    psd4_pos, _, rnk4_pos = is_psd_exact(X4_pos_obs)
    X4_pos_pd = [row[:] for row in X4_pos_obs]
    X4_pos_pd[0][3] = X4_pos_pd[3][0] = F(-1, 3)
    _, pd4_pos, _ = is_psd_exact(X4_pos_pd)
    X4_pos_z0 = [row[:] for row in X4_pos_obs]
    X4_pos_z0[0][3] = X4_pos_z0[3][0] = F(0)
    v_opt_pos = [F(8), F(-15), F(15), F(-8)]
    q_pos_z0_simple = quad_form(X4_pos_z0, v_mn)      # -1/3 => X_{03} <= -1/6
    q_pos_z0_opt = quad_form(X4_pos_z0, v_opt_pos)    # -22 => -22 - 128*X_{03} >= 0 => X_{03} <= -11/64 (exact!)
    V.check(
        "PCC6_n4_strictly_positive_observed_forces_negative",
        psd4_pos and pd4_pos and rnk4_pos == 3 and q_pos_z0_simple == F(-1, 3)
        and q_pos_z0_opt == F(-22) and quad_form(X4_pos_obs, v_opt_pos) == 0,
        "all 5 observed >0 (2/3, 1/24): PD at -1/3, exact tight max -11/64 via v=(8,-15,15,-8); v=(1,-2,2,-1) proves <=-1/6",
    )

    # 5d. 6x6 cross-LD mandatory negative mean: R_AA=R_BB=I_3, M_ij=3/5 (i!=j) -> avg(x_i) <= -1/5
    r6_mn = F(3, 5)
    X6_mn = block_matrix(
        mat_eye(3),
        [[F(-1, 5) if i == j else r6_mn for j in range(3)] for i in range(3)],
        [[F(-1, 5) if i == j else r6_mn for j in range(3)] for i in range(3)],
        mat_eye(3),
    )
    psd6_mn, _, _ = is_psd_exact(X6_mn)
    X6_mn_z0 = block_matrix(
        mat_eye(3),
        [[F(0) if i == j else r6_mn for j in range(3)] for i in range(3)],
        [[F(0) if i == j else r6_mn for j in range(3)] for i in range(3)],
        mat_eye(3),
    )
    # v0_s = (1,1,1,-1,-1,-1): v0^T R v0 = 6 - 12*(3/5) - 2*(x0+x1+x2) = -6/5 - 2*(x0+x1+x2) >= 0 => avg <= -1/5
    q6_z0 = quad_form(X6_mn_z0, v0_s)
    V.check(
        "PCC6_n6_cross_LD_mandatory_negative_mean",
        psd6_mn and q6_z0 == F(-6, 5) and quad_form(X6_mn, v0_s) == 0,
        "R_AA=R_BB=I_3, M_ij=3/5: feasible at x=-1/5, v0 forces (x0+x1+x2)/3 <= -1/5 < 0",
    )

    # =======================================================================
    # PART 6 (PCC-7): Per-Locus Violating-Vector Descent & Exact Repair (APSIDAL)
    # =======================================================================
    # 6a. Symmetric correlated cross-LD (rho=1/4, r=39/50): exact 1-step repair along Z_sym6_AB!
    rho_d = F(1, 4)
    r_d = F(39, 50)
    R_blk_d = [[F(1) if i == j else rho_d for j in range(3)] for i in range(3)]
    M_d = [[F(0) if i == j else r_d for j in range(3)] for i in range(3)]
    R_d_part = block_matrix(R_blk_d, M_d, mat_T(M_d), R_blk_d)
    ip_d = mat_inner(Z_sym6, R_d_part)  # 4*(9/4 - 117/50) = -9/25
    t_step = -ip_d / (F(2) * mat_frob_sq(Z_sym6_AB))  # 3/100
    M_repaired = mat_add(M_d, mat_scale(t_step, Z_sym6_AB))
    # Verify exact linear repair law and exact PSD completion of repaired matrix!
    R_rep_part = block_matrix(R_blk_d, M_repaired, mat_T(M_repaired), R_blk_d)
    ip_rep = mat_inner(Z_sym6, R_rep_part)
    # Complete diagonal of M_repaired with exact x* = (4*rho_d - 1)/3 = 0
    X_rep = [row[:] for row in M_repaired]
    for i in range(3):
        X_rep[i][i] = (F(4) * rho_d - F(1)) / F(3)
    R_rep_full = block_matrix(R_blk_d, X_rep, mat_T(X_rep), R_blk_d)
    psd_rep, _, _ = is_psd_exact(R_rep_full)
    # Verify repaired Frobenius distance equals exact dual lower bound!
    diff_rep = mat_add(M_repaired, mat_scale(F(-1), M_d))
    frob_step_sq = mat_frob_sq(diff_rep)
    frob_lb_d = (ip_d * ip_d) / (F(4) * mat_frob_sq(Z_sym6_AB))
    V.check(
        "PCC7_sym_per_locus_descent_exact_repair",
        ip_d == F(-9, 25) and t_step == F(3, 100) and ip_rep == 0 and psd_rep and frob_step_sq == frob_lb_d,
        f"1-step descent t*={t_step} clears <Z,R>={ip_d}->0, exact PSD achieved at x*=0, ||dM||_F^2={frob_step_sq}==dual_lb",
    )

    # 6b. Heterogeneous Toeplitz AR(1) cross-LD (r=7/20): non-uniform per-locus descent along Z_het_c!
    # 1-step cut-clearing t* clears <Z,R>->0; t=7/100 lands strictly PD even with |M_01|=567/2000=0.2835 > 0.28006!
    t_ar_step = -ip_ar / (F(2) * mat_frob_sq(Z_ar_AB))
    M_ar_rep = mat_add(M_ar, mat_scale(t_ar_step, Z_ar_AB))
    R_ar_rep_part = block_matrix(R_AA_ar, M_ar_rep, mat_T(M_ar_rep), R_BB_ar)
    ip_ar_rep = mat_inner(Z_ar, R_ar_rep_part)
    M_ar_safe = mat_add(M_ar, mat_scale(F(7, 100), Z_ar_AB))
    psd_ar_safe, pd_ar_safe, _ = is_psd_exact(block_matrix(R_AA_ar, M_ar_safe, mat_T(M_ar_safe), R_BB_ar))
    frob_lb_ar = (ip_ar * ip_ar) / (F(4) * mat_frob_sq(Z_ar_AB))
    V.check(
        "PCC7_Toeplitz_AR1_per_locus_descent_repair",
        ip_ar < 0 and ip_ar_rep == 0 and psd_ar_safe and pd_ar_safe
        and M_ar_safe[0][1] == F(567, 2000) and M_ar_safe[0][2] == F(-273, 1000)
        and frob_lb_ar < mat_frob_sq(mat_add(M_ar_safe, mat_scale(F(-1), M_ar))),
        f"non-uniform descent clears <Z,R>={ip_ar}->0 at t*={t_ar_step}; t=7/100 strictly PD (M01=567/2000, M02=-273/1000), dual_lb={frob_lb_ar}",
    )

    # =======================================================================
    # PART 7: 7 Planted Faults (Self-Test that Oracle Catches Every Corruption)
    # =======================================================================
    faults_caught = 0

    # FAULT-1: Wrongly claim infeasible C4 (3/4, 3/4, 3/4, -3/4) is completable
    if not c4_completable_poly(F(3, 4), F(3, 4), F(3, 4), F(-3, 4)):
        faults_caught += 1
        V.check("FAULT_1_infeas_C4_caught", True, "rejected false feasibility claim on C4(3/4,3/4,3/4,-3/4)")
    else:
        V.check("FAULT_1_infeas_C4_caught", False, "missed fault 1")

    # FAULT-2: Break chord cancellation in C4 dual witness (perturb w1 -> 2*w1)
    Z_bad2 = outer_sos([(F(2), [F(3, 4), F(-1), F(3, 4), F(0)]), (F(1), [F(-3, 4), F(0), F(3, 4), F(-1)])])
    if Z_bad2[0][2] != 0:
        faults_caught += 1
        V.check("FAULT_2_C4_chord_leak_caught", True, f"caught non-zero chord Z[0][2]={Z_bad2[0][2]}")
    else:
        V.check("FAULT_2_C4_chord_leak_caught", False, "missed fault 2")

    # FAULT-3: Negate weight w1 -> -1/2 in 6x6 Z_sym6 (destroying PSDness of dual witness)
    Z_bad3 = outer_sos([(F(2, 3), v0_s), (F(-1, 2), v1_s), (F(1, 6), v2_s)])
    if not is_psd_exact(Z_bad3)[0]:
        faults_caught += 1
        V.check("FAULT_3_indefinite_dual_caught", True, "rejected indefinite Z_sym6 with w1=-1/2")
    else:
        V.check("FAULT_3_indefinite_dual_caught", False, "missed fault 3")

    # FAULT-4: Claim 0-diagonal completes 5x5 submatrix of skew-curl r=3/5
    R_sk0 = block_matrix(mat_eye(3), mat_scale(F(3, 5), K3), mat_T(mat_scale(F(3, 5), K3)), mat_eye(3))
    Sub5_bad4 = submatrix(R_sk0, [0, 1, 2, 3, 4])
    if not is_psd_exact(Sub5_bad4)[0]:
        faults_caught += 1
        V.check("FAULT_4_wrong_5x5_completion_caught", True, "rejected naive x0=x1=0 on 5x5 skew submatrix (needs +-3/10)")
    else:
        V.check("FAULT_4_wrong_5x5_completion_caught", False, "missed fault 4")

    # FAULT-5: Claim nonnegative X_{03} = 0 completes mandatory-negativity K_4 - e (r=2/3)
    if not is_psd_exact(X4_zero_miss)[0]:
        faults_caught += 1
        V.check("FAULT_5_nonneg_K4_completion_caught", True, "rejected nonnegative X_{03}=0 on r=2/3 K_4-e")
    else:
        V.check("FAULT_5_nonneg_K4_completion_caught", False, "missed fault 5")

    # FAULT-6: Claim s=1 (unshrunk r=7/10) completes 6x6 symmetric cross-LD with x=-1/3
    R_bad6 = block_matrix(
        mat_eye(3),
        [[F(-1, 3) if i == j else F(7, 10) for j in range(3)] for i in range(3)],
        [[F(-1, 3) if i == j else F(7, 10) for j in range(3)] for i in range(3)],
        mat_eye(3),
    )
    if not is_psd_exact(R_bad6)[0]:
        faults_caught += 1
        V.check("FAULT_6_unshrunk_6x6_caught", True, "rejected infeasible r=7/10 6x6 symmetric completion")
    else:
        V.check("FAULT_6_unshrunk_6x6_caught", False, "missed fault 6")

    # FAULT-7: Corrupt C5 triangulated dual witness chord cancellation (w3 -> 2*w3)
    Z_bad7 = outer_sos([(w5_1, v5_1), (w5_2, v5_2), (F(2) * w5_3, v5_3)])
    if Z_bad7[0][3] != 0:
        faults_caught += 1
        V.check("FAULT_7_C5_chord_leak_caught", True, f"caught non-zero chord Z[0][3]={Z_bad7[0][3]}")
    else:
        V.check("FAULT_7_C5_chord_leak_caught", False, "missed fault 7")

    V.check("SUMMARY_FAULTS_ALL_CAUGHT", faults_caught == 7, f"planted faults caught = {faults_caught}/7")

    for line in V.logs:
        print(line)
    print(f"TOTAL_CHECKS={V.passed + V.failed} PASSED={V.passed} FAILED={V.failed} FAULTS_CAUGHT={faults_caught}/7")
    return 0 if V.failed == 0 else 1


if __name__ == "__main__":
    sys.exit(run_all())
