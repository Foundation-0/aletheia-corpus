#!/usr/bin/env python3
"""Exact-Z/Q adversarial falsification probe for LPI-188 / SOP-27.

Self-contained, zero-float, zero-bare-assert verification of:
  1. Motzkin quartic AM-GM nonnegativity vs exact non-SOS Gram obstruction,
     contrasted with exact degree-2 square completion.
  2. Jordan-von Neumann parallelogram identity ONLY for L^2, exact failures
     for L^1, L^4, L^inf.
  3. Fritz John cube/ball distortion sqrt(d) (squared ratio d) for d=1..20,
     plus exact L^2 vs L^inf separation under the CRT split
     Z/222 = Z/6 x Z/37 with c=(1,6,36).
  4. Bruhat-Tits p-adic trees (p=2,3,5): strong 4-point tree condition and
     exact CAT(0) midpoint inequality with strict negative-curvature excess.
  5. NS(E x E) Gram G=[[0,1,1],[1,0,1],[1,1,0]]: signature (1,2)
     indefiniteness globally, and strict positivity of -Q on H^perp.

Exact rational arithmetic only (fractions.Fraction and integer arithmetic).
Every check raises RuntimeError on failure; no `assert`, no floats, no math.
"""

from fractions import Fraction
from itertools import combinations

_STATE = {"checks": 0}


def check(cond, label):
    if not cond:
        raise RuntimeError("FAILED: " + label)
    _STATE["checks"] += 1


def isqrt_int(n):
    """Exact nonnegative integer square root via integer Newton iteration."""
    if n < 0:
        raise RuntimeError("isqrt of negative")
    if n == 0:
        return 0
    x = n
    y = (x + 1) // 2
    while y < x:
        x = y
        y = (x + n // x) // 2
    return x


def sqrt_frac(q):
    """Return exact rational sqrt(q) if it exists, else None."""
    if q < 0:
        return None
    rn = isqrt_int(q.numerator)
    rd = isqrt_int(q.denominator)
    if rn * rn == q.numerator and rd * rd == q.denominator:
        return Fraction(rn, rd)
    return None


# ==========================================================================
# Test 1 -- Motzkin nonnegativity, non-SOS Gram elimination, degree-2 SOS
# ==========================================================================

def motzkin(x, y):
    return x ** 4 * y ** 2 + x ** 2 * y ** 4 + 1 - 3 * x ** 2 * y ** 2


def solve_linear_exact(A, b):
    """Unique-solution Gaussian elimination over Q; returns solution list."""
    n = len(A)
    m = len(A[0])
    aug = [list(A[i]) + [b[i]] for i in range(n)]
    pivots = []
    row = 0
    for col in range(m):
        piv = None
        for r in range(row, n):
            if aug[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        aug[row], aug[piv] = aug[piv], aug[row]
        pv = aug[row][col]
        aug[row] = [v / pv for v in aug[row]]
        for r in range(n):
            if r != row and aug[r][col] != 0:
                f = aug[r][col]
                aug[r] = [aug[r][c] - f * aug[row][c] for c in range(m + 1)]
        pivots.append(col)
        row += 1
        if row == n:
            break
    if len(pivots) != m or row != n:
        raise RuntimeError("linear system not uniquely solvable")
    sol = [Fraction(0)] * m
    for r, col in enumerate(pivots):
        sol[col] = aug[r][m]
    # Verify the reduced system is consistent (residual zero on every row).
    for r in range(n):
        if aug[r][m] != 0 and all(aug[r][c] == 0 for c in range(m)):
            raise RuntimeError("inconsistent linear system")
    return sol


def test1_motzkin_degree2():
    print("TEST 1: Motzkin quartic nonnegativity vs exact non-SOS; degree-2 SOS")
    # 1a. Exact rational grid x,y in [-3,3] step 1/2.
    grid = [Fraction(k, 2) for k in range(-6, 7)]
    check(len(grid) == 13, "grid has 13 rational points per axis")
    zeros = []
    mn = None
    for x in grid:
        for y in grid:
            val = motzkin(x, y)
            check(val >= 0, "Motzkin >= 0 on rational grid")
            if mn is None or val < mn:
                mn = val
            if val == 0:
                zeros.append((x, y))
    check(mn == 0, "exact grid minimum of Motzkin is 0")
    check(sorted(zeros) == sorted([
        (Fraction(1), Fraction(1)), (Fraction(1), Fraction(-1)),
        (Fraction(-1), Fraction(1)), (Fraction(-1), Fraction(-1)),
    ]), "Motzkin grid zeros exactly at (+-1,+-1), AM-GM equality locus")
    print("  grid 13x13 exact: min=0; zeros=4 at (+-1,+-1) (AM-GM equality)")

    # 1b. Newton-polytope half support: 2a in conv{(0,0),(4,2),(2,4)}.
    # Interior inequalities: 2Y >= X, 2X >= Y, X+Y <= 6.
    def in_half_newton(a, b):
        X, Y = 2 * a, 2 * b
        return (2 * Y >= X) and (2 * X >= Y) and (X + Y <= 6)

    all_monos = [(a, b) for a in range(4) for b in range(4) if a + b <= 3]
    half = sorted(m for m in all_monos if in_half_newton(*m))
    check(half == [(0, 0), (1, 1), (1, 2), (2, 1)],
          "half Newton polytope lattice points = {1, xy, xy^2, x^2y}")
    print("  half-Newton support = {1, xy, x^2y, xy^2} (4 monomials)")

    # Symmetric Gram matrix G on basis m0=1,m1=xy,m2=x^2y,m3=xy^2.
    basis = [(0, 0), (1, 1), (2, 1), (1, 2)]
    unknown_pairs = [(i, j) for i in range(4) for j in range(i, 4)]
    monomials = sorted(set((basis[i][0] + basis[j][0], basis[i][1] + basis[j][1])
                           for i, j in unknown_pairs))
    check(len(monomials) == 10 and len(unknown_pairs) == 10,
          "square Gram system is 10x10 in product monomials")

    target = {(0, 0): Fraction(1), (2, 2): Fraction(-3),
              (4, 2): Fraction(1), (2, 4): Fraction(1)}
    A = []
    bvec = []
    for gamma in monomials:
        row = []
        for (i, j) in unknown_pairs:
            e = (basis[i][0] + basis[j][0], basis[i][1] + basis[j][1])
            coeff = Fraction(0)
            if e == gamma:
                coeff = Fraction(1) if i == j else Fraction(2)
            row.append(coeff)
        A.append(row)
        bvec.append(target.get(gamma, Fraction(0)))
    sol = solve_linear_exact(A, bvec)
    G = [[Fraction(0)] * 4 for _ in range(4)]
    for (i, j), val in zip(unknown_pairs, sol):
        G[i][j] = val
        G[j][i] = val
    check(G[0][0] == 1 and G[1][1] == -3 and G[2][2] == 1 and G[3][3] == 1,
          "coefficient elimination forces diagonal Gram (1,-3,1,1)")
    for i in range(4):
        for j in range(4):
            if i != j:
                check(G[i][j] == 0, "coefficient elimination forces zero off-diagonal")
    check(G[1][1] < 0,
          "unique Gram diagonal entry for (xy)^2 is -3 < 0, impossible for SOS")
    # For SOS, G = sum_k c_k c_k^T, hence G_11 = sum_k c_{k,1}^2 >= 0.
    print("  coefficient elimination: unique Gram = diag(1,-3,1,1);")
    print("  SOS requires G[xy,xy] = sum c_k^2 >= 0, contradiction with -3")

    # 1c. Degree-2 exact square completion contrast: 2x^2+3xy+5y^2.
    # 2(x + 3/4 y)^2 + 31/8 y^2 = 2x^2 + 3xy + 5y^2 exactly over Q.
    c_x2 = Fraction(2)
    c_xy = 2 * 2 * Fraction(3, 4)
    c_y2 = 2 * Fraction(3, 4) ** 2 + Fraction(31, 8)
    check(c_x2 == 2 and c_xy == 3 and c_y2 == 5,
          "exact degree-2 square completion 2(x+3y/4)^2 + 31y^2/8")
    check(4 * 2 * 5 - 3 * 3 == 31 and 31 > 0,
          "degree-2 discriminant 4ac-b^2 = 31 > 0 certifies positive definiteness")
    print("  degree-2 exact SOS: 2x^2+3xy+5y^2 = 2(x+3y/4)^2 + 31y^2/8")


# ==========================================================================
# Test 2 -- Exact parallelogram defects for L^1, L^2, L^4, L^inf
# ==========================================================================

class QSqrt2:
    """Exact element a + b*sqrt(2) with a,b in Q."""
    __slots__ = ("a", "b")

    def __init__(self, a, b):
        self.a = Fraction(a)
        self.b = Fraction(b)

    def __add__(self, o):
        return QSqrt2(self.a + o.a, self.b + o.b)

    def __sub__(self, o):
        return QSqrt2(self.a - o.a, self.b - o.b)

    def __mul__(self, o):
        return QSqrt2(self.a * o.a + 2 * self.b * o.b,
                      self.a * o.b + self.b * o.a)

    def __eq__(self, o):
        return self.a == o.a and self.b == o.b

    def is_zero(self):
        return self.a == 0 and self.b == 0

    def sign(self):
        a, b = self.a, self.b
        if a == 0 and b == 0:
            return 0
        if a >= 0 and b >= 0:
            return 1
        if a <= 0 and b <= 0:
            return -1
        if a > 0 and b < 0:
            # a - |b|sqrt2
            if a * a == 2 * b * b:
                return 0
            return 1 if a * a > 2 * b * b else -1
        # a < 0, b > 0
        if 2 * b * b == a * a:
            return 0
        return 1 if 2 * b * b > a * a else -1

    def text(self):
        return "(" + str(self.a) + ")+(" + str(self.b) + ")*sqrt(2)"


def norm2_lp(p, v):
    if p == 1:
        s = sum(abs(x) for x in v)
        return s * s
    if p == 2:
        return sum(x * x for x in v)
    if p == "inf":
        m = max(abs(x) for x in v)
        return m * m
    if p == 4:
        S = sum(x ** 4 for x in v)
        r = sqrt_frac(S)
        if r is not None:
            return QSqrt2(r, Fraction(0))
        r2 = sqrt_frac(S / 2)
        if r2 is not None:
            return QSqrt2(Fraction(0), r2)
        raise RuntimeError("L4 norm^2 not in Q(sqrt2) for chosen vector")
    raise RuntimeError("unknown p")


def vadd(v, w):
    return [a + b for a, b in zip(v, w)]


def vsub(v, w):
    return [a - b for a, b in zip(v, w)]


def defect(p, v, w):
    up = vadd(v, w)
    um = vsub(v, w)
    if p == 4:
        return (norm2_lp(4, up) + norm2_lp(4, um)
                - QSqrt2(2, 0) * (norm2_lp(4, v) + norm2_lp(4, w)))
    return norm2_lp(p, up) + norm2_lp(p, um) - 2 * (norm2_lp(p, v) + norm2_lp(p, w))


def test2_parallelogram():
    print("TEST 2: Jordan-von Neumann parallelogram defects (exact)")
    Q = Fraction
    e1 = [Q(1), Q(0)]
    e2 = [Q(0), Q(1)]
    d1 = [Q(1), Q(1)]
    d2 = [Q(1), Q(-1)]

    # Orthogonal basis pair (e1,e2).
    for p in (1, 2, "inf"):
        val = defect(p, e1, e2)
        if p == 2:
            check(val == 0, "L2 orth parallelogram defect = 0")
            tag = "0"
        else:
            check(val != 0, "L^p orth parallelogram defect nonzero")
            tag = str(val)
        print("  orth (e1,e2) p=%s defect=%s" % (str(p), tag))
    val4_orth = defect(4, e1, e2)
    check(not val4_orth.is_zero(), "L4 orth defect nonzero")
    check(val4_orth.sign() < 0, "L4 orth defect strictly negative")
    check(val4_orth == QSqrt2(-4, 2), "L4 orth defect = -4 + 2*sqrt(2)")
    print("  orth (e1,e2) p=4 defect=" + val4_orth.text())

    # Diagonal pair ((1,1),(1,-1)).
    for p in (1, 2, "inf"):
        val = defect(p, d1, d2)
        if p == 2:
            check(val == 0, "L2 diagonal parallelogram defect = 0")
            tag = "0"
        else:
            check(val != 0, "L^p diagonal parallelogram defect nonzero")
            tag = str(val)
        print("  diag ((1,1),(1,-1)) p=%s defect=%s" % (str(p), tag))
    val4_diag = defect(4, d1, d2)
    check(not val4_diag.is_zero(), "L4 diagonal defect nonzero")
    check(val4_diag.sign() > 0, "L4 diagonal defect strictly positive")
    check(val4_diag == QSqrt2(8, -4), "L4 diagonal defect = 8 - 4*sqrt(2)")
    print("  diag ((1,1),(1,-1)) p=4 defect=" + val4_diag.text())

    # Rational L4 diagonal-type witness in Q^6 (all four norms rational).
    x6 = [Q(0), Q(-2), Q(-2), Q(-2), Q(-2), Q(0)]
    y6 = [Q(1), Q(-2), Q(-2), Q(2), Q(2), Q(-2)]
    n_x = norm2_lp(4, x6)
    n_y = norm2_lp(4, y6)
    n_p = norm2_lp(4, vadd(x6, y6))
    n_m = norm2_lp(4, vsub(x6, y6))
    check(n_x == QSqrt2(8, 0), "L4 rational witness ||x||^2 = 8")
    check(n_y == QSqrt2(9, 0), "L4 rational witness ||y||^2 = 9")
    check(n_p == QSqrt2(23, 0), "L4 rational witness ||x+y||^2 = 23")
    check(n_m == QSqrt2(23, 0), "L4 rational witness ||x-y||^2 = 23")
    val6 = defect(4, x6, y6)
    check(val6 == QSqrt2(12, 0), "L4 Q^6 rational defect = 12")
    print("  L4 Q^6 rational pair defect=12 (norms^2: 8,9,23,23)")

    # Extra L2 covariance sample (parallelogram holds identically in L2).
    extra_pairs = [
        ([Q(1), Q(2), Q(-1)], [Q(3), Q(-1), Q(2)]),
        ([Q(1, 2), Q(-3, 4)], [Q(2, 3), Q(5, 6)]),
    ]
    for a, b in extra_pairs:
        check(defect(2, a, b) == 0, "L2 parallelogram identity on rational pair")
    print("  L2 identity additionally verified on generic rational pairs")


# ==========================================================================
# Test 3 -- Fritz John cube distortion d=1..20 and CRT L2/Linf separation
# ==========================================================================

def cnorm(x, n):
    x = x % n
    return x if x <= n - x else n - x


def lam_inf_cyclic(vec, n):
    best = n
    for j in range(1, n):
        mx = 0
        for ci in vec:
            v = cnorm(j * ci, n)
            if v > mx:
                mx = v
        if mx < best:
            best = mx
    return best


def test3_fritz_john_crt():
    print("TEST 3: Fritz John cube/ball distortion and CRT split (222=6*37)")
    for d in range(1, 21):
        ones = [Fraction(1)] * d
        e1 = [Fraction(1)] + [Fraction(0)] * (d - 1)
        n2_ones = sum(x * x for x in ones)
        ninf_ones = max(abs(x) for x in ones)
        n2_e1 = sum(x * x for x in e1)
        ninf_e1 = max(abs(x) for x in e1)
        check(n2_ones == Fraction(d), "cube vertex (1,...,1) has ||.||_2^2 = d")
        check(ninf_ones == 1, "cube vertex has ||.||_inf = 1")
        check(n2_e1 == 1 and ninf_e1 == 1, "axis point has squared ratio 1")
        ratio_sq = n2_ones / (ninf_ones * ninf_ones)
        check(ratio_sq == Fraction(d), "squared distortion ratio = d")
        # Family of k-coordinate unit vectors gives ratio exactly k in [1,d].
        for k in range(1, d + 1):
            v = [Fraction(1)] * k + [Fraction(0)] * (d - k)
            r = sum(x * x for x in v) / (max(abs(x) for x in v) ** 2)
            check(r == Fraction(k) and 1 <= r <= d,
                  "coordinate-subset vector ratio k in [1,d]")
    print("  d=1..20: exact squared distortion d (ratio sqrt(d)); endpoints 1,d")

    # CRT: Z/222 isomorphic to Z/6 x Z/37.
    check(222 == 6 * 37 and 222 == 6 * (6 * 6 + 1),
          "222 = 6*37 = m*(m^2+1) with m=6")
    pairs = set()
    for r in range(222):
        pairs.add((r % 6, r % 37))
    check(len(pairs) == 222, "CRT map Z/222 -> Z/6 x Z/37 is bijective")
    c = (1, 6, 36)
    check(tuple(x % 6 for x in c) == (1, 0, 0), "c mod 6 = (1,0,0)")
    check(tuple(x % 37 for x in c) == (1, 6, 36), "c mod 37 = (1,6,36)")
    check((36 + 1) % 37 == 0, "36 = -1 mod 37")

    cyc_lam = lam_inf_cyclic(c, 222)
    check(cyc_lam == 36, "cyclic L^inf Davenport value lambda_inf(c mod 222)=36")
    lam6 = lam_inf_cyclic((1, 0, 0), 6)
    lam37 = lam_inf_cyclic((1, 6, 36), 37)
    check(lam6 == 1 and lam37 == 6,
          "factor L^inf values: lambda(6)=1, lambda(37)=6")

    # Factorwise product-ring coordinate max (same j via CRT, allowing the
    # multiplier j to vanish on one factor, e.g. j=37).
    best_prod_inf = 222
    restricted_prod_inf = 222
    for j in range(1, 222):
        mx = 0
        for ci in c:
            v = cnorm(j * ci, 6)
            if v > mx:
                mx = v
            v = cnorm(j * ci, 37)
            if v > mx:
                mx = v
        if mx < best_prod_inf:
            best_prod_inf = mx
        if j % 6 != 0 and j % 37 != 0:
            if mx < restricted_prod_inf:
                restricted_prod_inf = mx
    check(best_prod_inf == 1,
          "product-ring L^inf threshold = 1 (j=37 kills mod-37 factor)")
    check(restricted_prod_inf == 6 and restricted_prod_inf == max(lam6, lam37),
          "nonzero-on-both-factors product L^inf threshold = 6")

    cyc_min_l2sq = min(
        sum(cnorm(j * ci, 222) ** 2 for ci in c) for j in range(1, 222)
    )
    prod_min_l2sq = min(
        sum(cnorm(j * ci, 6) ** 2 + cnorm(j * ci, 37) ** 2 for ci in c)
        for j in range(1, 222)
    )
    restricted_prod_l2sq = min(
        sum(cnorm(j * ci, 6) ** 2 + cnorm(j * ci, 37) ** 2 for ci in c)
        for j in range(1, 222) if j % 6 != 0 and j % 37 != 0
    )
    check(cyc_min_l2sq == 1333, "cyclic min_j ||j c||_2^2 = 1333")
    check(prod_min_l2sq == 1, "product-factor min_j ||j c||_2^2 = 1 (j=37)")
    check(restricted_prod_l2sq == 39,
          "nonzero-on-both-factors product min L2^2 = 39")
    check(cyc_lam > best_prod_inf and cyc_lam > restricted_prod_inf and
          cyc_min_l2sq > prod_min_l2sq and cyc_min_l2sq > restricted_prod_l2sq,
          "exact L2/Linf separation: cyclic 36 vs product 1 or 6; 1333 vs 1 or 39")
    # Cyclic witness sphere/cube distortion comparison: 36^2 <= 1333 <= 3*36^2.
    check(36 * 36 < 1333 and 1333 <= 3 * 36 * 36,
          "cube/sphere bracket 36^2 <= ||c||_2^2=1333 <= 3*36^2")
    print("  cyclic lambda_inf=36 vs CRT-product lambda_inf=1 (restricted: 6)")
    print("  cyclic min ||j c||_2^2=1333 vs CRT-product min L2^2=1 (restricted: 39)")
    print("  centered witness c: 36^2=1296 <= 1333 <= 3888=3*36^2")


# ==========================================================================
# Test 4 -- p-adic Bruhat-Tits tree: 4-point + CAT(0) midpoint inequality
# ==========================================================================

def vp_int(n, p):
    n = abs(n)
    if n == 0:
        raise RuntimeError("p-adic valuation of zero")
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def vp_frac(q, p):
    return vp_int(q.numerator, p) - vp_int(q.denominator, p)


def padic_dist(x, y, p):
    d = x - y
    if d == 0:
        return Fraction(0)
    k = vp_frac(d, p)
    if k >= 0:
        return Fraction(1, p ** k)
    return Fraction(p ** (-k), 1)


def test4_padic_cat0():
    print("TEST 4: Bruhat-Tits p-adic tree CAT(0) 4-point and midpoint")
    for p in (2, 3, 5):
        cand = [
            Fraction(0), Fraction(1), Fraction(-1),
            Fraction(p), Fraction(-p),
            Fraction(1, p), Fraction(-1, p),
            Fraction(1, p * p), Fraction(-1, p * p),
            Fraction(2, p), Fraction(-2, p),
            Fraction(1, p + 1), Fraction(p + 1, p),
            Fraction(1, 2 * p), Fraction(7),
        ]
        pts = sorted(set(cand))
        check(len(pts) >= 10, "p-adic point set has enough distinct rationals")
        dist = {}
        for i in range(len(pts)):
            for j in range(i + 1, len(pts)):
                d = padic_dist(pts[i], pts[j], p)
                check(d > 0, "distinct rational points have positive p-adic distance")
                dist[(i, j)] = d
                dist[(j, i)] = d

        def D(i, j):
            if i == j:
                return Fraction(0)
            return dist[(i, j)]

        # Strong 4-point tree condition on all distinct quadruples.
        quad_count = 0
        max_twice = 0
        for idx in combinations(range(len(pts)), 4):
            x, y, z, w = idx
            s1 = D(x, y) + D(z, w)
            s2 = D(x, z) + D(y, w)
            s3 = D(x, w) + D(y, z)
            check(s1 <= max(s2, s3), "4-point tree inequality s1 <= max(s2,s3)")
            check(s2 <= max(s1, s3), "4-point tree inequality s2 <= max(s1,s3)")
            check(s3 <= max(s1, s2), "4-point tree inequality s3 <= max(s1,s2)")
            vals = sorted([s1, s2, s3])
            check(vals[2] == vals[1], "strong tree 4-point equality: max twice")
            quad_count += 1
            if vals[2] == vals[1]:
                max_twice += 1
        check(quad_count > 0 and max_twice == quad_count,
              "all quadruples satisfy strong 4-point condition")

        # Exact CAT(0) midpoint inequality on all triples.
        tri_count = 0
        strict_count = 0
        min_excess = None
        max_excess = None
        for x, y, z in combinations(range(len(pts)), 3):
            a = D(x, y)
            b = D(x, z)
            c = D(y, z)
            check(a > 0 and b > 0 and c > 0, "triple distances positive")
            # Midpoint of geodesic x-y in the R-tree:
            # d(m,z) = (b+c-a)/2 + |c-b|/2 = max(b,c) - a/2.
            d_mz = max(b, c) - a / 2
            check(d_mz >= 0, "midpoint distance nonnegative")
            lhs = d_mz * d_mz
            rhs = (b * b + c * c) / 2 - (a * a) / 4
            excess = rhs - lhs
            check(excess >= 0, "CAT(0) midpoint inequality")
            if excess > 0:
                strict_count += 1
            if min_excess is None or excess < min_excess:
                min_excess = excess
            if max_excess is None or excess > max_excess:
                max_excess = excess
            tri_count += 1
        check(strict_count == tri_count and min_excess > 0,
              "strict negative-curvature midpoint excess for every triple")
        print("  p=%d points=%d quadruples=%d triples=%d" %
              (p, len(pts), quad_count, tri_count))
        print("    strong 4-point: all pass (max attained twice %d/%d)" %
              (max_twice, quad_count))
        print("    CAT(0) midpoint excess: strict %d/%d, min=%s max=%s" %
              (strict_count, tri_count, str(min_excess), str(max_excess)))


# ==========================================================================
# Test 5 -- Lorentzian signature (1,2) and H^perp positivity on NS(E x E)
# ==========================================================================

def gmat_vec(G, v):
    return [sum(G[i][j] * v[j] for j in range(len(v))) for i in range(len(G))]


def bilin(G, u, v):
    return sum(u[i] * G[i][j] * v[j]
               for i in range(len(u)) for j in range(len(v)))


def quad(G, v):
    return bilin(G, v, v)


def test5_lorentzian_hodge():
    print("TEST 5: NS(E x E) signature (1,2) and H^perp positivity")
    G = [[0, 1, 1],
         [1, 0, 1],
         [1, 1, 0]]
    one = [Fraction(1), Fraction(1), Fraction(1)]
    v1 = [Fraction(1), Fraction(-1), Fraction(0)]
    v2 = [Fraction(1), Fraction(1), Fraction(-2)]
    check(quad(G, one) == 6, "Q(1,1,1)=6 > 0")
    check(quad(G, v1) == -2, "Q(1,-1,0)=-2 < 0")
    check(quad(G, [Fraction(1), Fraction(0), Fraction(0)]) == 0,
          "Q(e1)=0 isotropic vector")
    print("  G=[[0,1,1],[1,0,1],[1,1,0]]: Q(1,1,1)=6, Q(1,-1,0)=-2, Q(e1)=0")

    # Exact diagonalization: G=J-I, eigen 2 on span(ones), -1 on sum-zero.
    check(gmat_vec(G, one) == [2, 2, 2], "G*ones = 2*ones")
    check(gmat_vec(G, v1) == [-1, 1, 0], "G*u = -u for u=(1,-1,0)")
    check(gmat_vec(G, v2) == [-1, -1, 2], "G*v = -v for v=(1,1,-2)")
    check(bilin(G, one, v1) == 0 and bilin(G, one, v2) == 0,
          "ones is B-orthogonal to sum-zero plane")
    check(bilin(G, v1, v2) == 0, "u and v are B-orthogonal")
    check(quad(G, v1) == -2 and quad(G, v2) == -6,
          "sum-zero eigenvalues Q(u)=-2, Q(v)=-6")
    # Characteristic polynomial lambda^3 - 3 lambda - 2 = (lambda-2)(lambda+1)^2.
    trace = sum(G[i][i] for i in range(3))
    detG = (G[0][0] * (G[1][1] * G[2][2] - G[1][2] * G[2][1])
            - G[0][1] * (G[1][0] * G[2][2] - G[1][2] * G[2][0])
            + G[0][2] * (G[1][0] * G[2][1] - G[1][1] * G[2][0]))
    check(trace == 0 and detG == 2, "trace=0, det=2 match eigenvalues 2,-1,-1")
    check(trace == 2 + (-1) + (-1) and detG == 2 * (-1) * (-1),
          "signature (1,2) = (1, rho-1) with rho=3")
    print("  exact spectrum {2,-1,-1} via G=J-I; signature (1,2)")

    # H^perp with H=(1,1,0), orthogonality under intersection pairing B.
    H1 = [Fraction(1), Fraction(1), Fraction(0)]
    check(quad(G, H1) == 2, "Q(H1)=2>0")
    b1 = [Fraction(1), Fraction(-1), Fraction(0)]
    b2 = [Fraction(-2), Fraction(0), Fraction(1)]
    check(bilin(G, b1, H1) == 0 and bilin(G, b2, H1) == 0,
          "basis of H1^perp is intersection-orthogonal to H1")
    check(bilin(G, b1, b2) == 2, "B(b1,b2)=2")
    m00 = -quad(G, b1)
    m01 = -bilin(G, b1, b2)
    m11 = -quad(G, b2)
    check(m00 == 2 and m01 == -2 and m11 == 4,
          "-Q Gram on H1^perp basis = [[2,-2],[-2,4]]")
    check(m00 > 0 and m00 * m11 - m01 * m01 == 4 and
          m00 * m11 - m01 * m01 > 0,
          "Sylvester: -Q|H1^perp is strictly positive definite")
    # Explicit SOS: for v=a*b1+b*b2, -Q(v)=2((a-b)^2+b^2)>0 away from 0.
    for a in range(-2, 3):
        for b in range(-2, 3):
            if a == 0 and b == 0:
                continue
            v = [a * b1[i] + b * b2[i] for i in range(3)]
            negq = -quad(G, v)
            check(negq == 2 * ((a - b) ** 2 + b ** 2) and negq > 0,
                  "explicit SOS positivity -Q(v)=2((a-b)^2+b^2) on H1^perp")
    print("  H1=(1,1,0): -Q on H1^perp = [[2,-2],[-2,4]], det=4, pos-def")
    print("  identity: -Q(v)=2((a-b)^2+b^2) > 0 for v=a(1,-1,0)+b(-2,0,1)")

    # H^perp with H2=(1,1,1): sum-zero plane, -Q = ||v||_2^2.
    H2 = one
    check(quad(G, H2) == 6, "Q(H2)=6>0")
    check(bilin(G, b1, H2) == 0 and bilin(G, v2, H2) == 0,
          "u,v basis of H2^perp (sum-zero) orthogonal to H2")
    check(quad(G, b1) == -2 and quad(G, v2) == -6 and bilin(G, b1, v2) == 0,
          "-Q on H2^perp diagonal with entries 2,6")
    check((-quad(G, b1)) > 0 and (-quad(G, v2)) > 0,
          "Sylvester: -Q|H2^perp strictly positive definite")
    print("  H2=(1,1,1): -Q on H2^perp = diag(2,6), strictly positive definite")


def main():
    test1_motzkin_degree2()
    test2_parallelogram()
    test3_fritz_john_crt()
    test4_padic_cat0()
    test5_lorentzian_hodge()
    print("ALL CHECKS PASSED: %d exact Z/Q checks" % _STATE["checks"])


if __name__ == "__main__":
    main()
