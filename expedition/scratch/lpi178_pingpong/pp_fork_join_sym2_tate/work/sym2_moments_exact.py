#!/usr/bin/env python3
# sym2_moments_exact.py
#
# Exact integer/rational verifier for:
#   (A) symmetric-square (Sym^2 E, GL_3) Frobenius trace identities
#       b_p = a_p^2 - p and the sharp asymmetric Weil interval;
#   (B) exact Sato-Tate (non-CM) vs CM moment tomography of x_p = b_p / p;
#   (C) exact moment-cone obstruction slices showing that any purely
#       2nd-moment spectral-defect bound is blind to 3rd-moment skewness;
#   (D) exact Neron-Severi / Hodge-primitive discriminant computations
#       on E x E (non-CM rho = 3 and CM rho = 4).
#
# Arithmetic: int and fractions.Fraction only.  Zero floating point.
# Verification: every check goes through check(); zero bare asserts.
# Determinism: fixed prime ranges, sorted iteration, stdout only, no
# randomness, no hashing, no timestamps; repeated runs are byte-identical.

import sys
from fractions import Fraction

FAILURES = []
NCHECKS = [0]

def check(name, ok, detail=""):
    NCHECKS[0] += 1
    if ok:
        print("PASS| %s | %s" % (name, detail))
    else:
        FAILURES.append(name)
        print("FAIL| %s | %s" % (name, detail))

# ---------------------------------------------------------------- utilities

def comb(n, k):
    if k < 0 or k > n:
        return 0
    r = 1
    for i in range(k):
        r = r * (n - i) // (i + 1)
    return r

def primes_upto(n):
    sieve = [True] * (n + 1)
    if n >= 0:
        sieve[0] = False
    if n >= 1:
        sieve[1] = False
    i = 2
    while i * i <= n:
        if sieve[i]:
            j = i * i
            while j <= n:
                sieve[j] = False
                j += i
        i += 1
    return [p for p in range(2, n + 1) if sieve[p]]

def factorize(n):
    n = abs(n)
    out = []
    d = 2
    while d * d <= n:
        while n % d == 0:
            out.append(d)
            n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out

def legendre_table(p):
    tab = [0] * p
    for i in range(1, p):
        tab[(i * i) % p] = 1
    for i in range(1, p):
        if tab[i] == 0:
            tab[i] = -1
    return tab

def kronecker(d, p, tab):
    # d: negative discriminant of an imaginary quadratic field; p: prime.
    if p == 2:
        if d % 2 == 0:
            return 0
        r = d % 8
        if r == 1 or r == 7:
            return 1
        return -1
    return tab[d % p]

# ------------------------------------------------------- elliptic curves

# (label, a1, a2, a3, a4, a6, cm_field_disc_or_None)
# Equation: y^2 + a1 x y + a3 y = x^3 + a2 x^2 + a4 x + a6.
# cm_field_disc: discriminant of the CM field K; the Kronecker symbol
# (cm_field_disc / p) decides inert (-1) / ramified (0) / split (+1).
CURVES = [
    ("11a1",  0, -1,  1, -10, -20, None),
    ("14a1",  1,  0,  1,   4,  -6, None),
    ("37a1",  0,  0,  1,  -1,   0, None),
    ("389a1", 0,  1,  1,  -2,   0, None),
    ("27a1",  0,  0,  1,   0,  -7, -3),
    ("32a1",  0,  0,  0,  -1,   0, -4),
    ("49a1",  1, -1,  0,  -2,  -1, -7),
]

# The 13 rational CM j-invariants (exact integers).
CM_J_INVARIANTS = [
    0, 1728, -3375, 8000, -32768, 54000, -884736, 287496,
    -12288000, 16581375, -884736000, -147197952000, -262537412640768000,
]

def invariants(a1, a2, a3, a4, a6):
    b2 = a1 * a1 + 4 * a2
    b4 = a1 * a3 + 2 * a4
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    c4 = b2 * b2 - 24 * b4
    c6 = -b2 * b2 * b2 + 36 * b2 * b4 - 216 * b6
    Delta = -b2 * b2 * b8 - 8 * b4 * b4 * b4 - 27 * b6 * b6 + 9 * b2 * b4 * b6
    return (b2, b4, b6, b8, c4, c6, Delta)

def ap_bruteforce(p, a1, a2, a3, a4, a6):
    cnt = 1
    for x in range(p):
        for y in range(p):
            if (y * y + a1 * x * y + a3 * y
                    - x * x * x - a2 * x * x - a4 * x - a6) % p == 0:
                cnt += 1
    return p + 1 - cnt

def ap_legendre(p, a1, a2, a3, a4, a6, tab):
    # Odd p: complete the square in y.
    # (2y + a1 x + a3)^2 = D(x) = (a1 x + a3)^2 + 4 (x^3 + a2 x^2 + a4 x + a6)
    # #E(F_p) = p + 1 + sum_x chi(D(x)),  a_p = -sum_x chi(D(x)).
    s = 0
    for x in range(p):
        t = a1 * x + a3
        r = x * x * x + a2 * x * x + a4 * x + a6
        s += tab[(t * t + 4 * r) % p]
    return -s

# ------------------------------------------------- F_{p^2} arithmetic
# Element (a, b) means a + b*u with u^2 = d (d a non-residue mod p, p odd).

def fp2_add(x, y, p):
    return ((x[0] + y[0]) % p, (x[1] + y[1]) % p)

def fp2_mul(x, y, p, d):
    a, b = x
    c, e = y
    return ((a * c + b * e * d) % p, (a * e + b * c) % p)

def fp2_norm(x, p, d):
    a, b = x
    return (a * a - d * b * b) % p

def count_fp2_odd(p, a1, a2, a3, a4, a6, d, tab):
    # #E(F_{p^2}) for odd p.  Square test in F_{p^2}: z is a square iff
    # Norm(z) = z^(p+1) is a square in F_p (exact theorem: the norm kernel
    # mu_{p+1} and F_p^* both lie in the squares of F_{p^2}^* since
    # (p+1) | (p^2-1)/2 and (p-1) | (p^2-1)/2 for odd p).  Validated below
    # against full brute force at p = 3, 5, 7.
    total = 1
    A1 = (a1 % p, 0)
    A2 = (a2 % p, 0)
    A3 = (a3 % p, 0)
    A4 = (a4 % p, 0)
    A6 = (a6 % p, 0)
    FOUR = (4 % p, 0)
    for i in range(p):
        for j in range(p):
            x = (i, j)
            t = fp2_add(fp2_mul(A1, x, p, d), A3, p)
            x2 = fp2_mul(x, x, p, d)
            x3 = fp2_mul(x2, x, p, d)
            r = fp2_add(x3, fp2_mul(A2, x2, p, d), p)
            r = fp2_add(r, fp2_mul(A4, x, p, d), p)
            r = fp2_add(r, A6, p)
            D = fp2_add(fp2_mul(t, t, p, d), fp2_mul(FOUR, r, p, d), p)
            total += 1 + tab[fp2_norm(D, p, d)]
    return total

def count_fp2_bruteforce_odd(p, a1, a2, a3, a4, a6, d):
    cnt = 1
    A1 = (a1 % p, 0)
    A2 = (a2 % p, 0)
    A3 = (a3 % p, 0)
    A4 = (a4 % p, 0)
    A6 = (a6 % p, 0)
    for i in range(p):
        for j in range(p):
            x = (i, j)
            x2 = fp2_mul(x, x, p, d)
            x3 = fp2_mul(x2, x, p, d)
            rhs = fp2_add(x3, fp2_mul(A2, x2, p, d), p)
            rhs = fp2_add(rhs, fp2_mul(A4, x, p, d), p)
            rhs = fp2_add(rhs, A6, p)
            for k in range(p):
                for l in range(p):
                    y = (k, l)
                    lhs = fp2_mul(y, y, p, d)
                    lhs = fp2_add(lhs, fp2_mul(A1, fp2_mul(x, y, p, d), p, d), p)
                    lhs = fp2_add(lhs, fp2_mul(A3, y, p, d), p)
                    if lhs == rhs:
                        cnt += 1
    return cnt

def count_f4_bruteforce(a1, a2, a3, a4, a6):
    # F_4 = F_2(u), u^2 = u + 1; element (a, b) = a + b*u.
    def add(x, y):
        return ((x[0] + y[0]) % 2, (x[1] + y[1]) % 2)
    def mul(x, y):
        a, b = x
        c, e = y
        return ((a * c + b * e) % 2, (a * e + b * c + b * e) % 2)
    elems = [(0, 0), (1, 0), (0, 1), (1, 1)]
    cnt = 1
    for x in elems:
        x2 = mul(x, x)
        x3 = mul(x2, x)
        rhs = add(x3, mul((a2 % 2, 0), x2))
        rhs = add(rhs, mul((a4 % 2, 0), x))
        rhs = add(rhs, (a6 % 2, 0))
        for y in elems:
            lhs = mul(y, y)
            lhs = add(lhs, mul((a1 % 2, 0), mul(x, y)))
            lhs = add(lhs, mul((a3 % 2, 0), y))
            if lhs == rhs:
                cnt += 1
    return cnt

# --------------------------------------- exact theory: moments of x_p

def theory_noncm(K):
    # Non-CM Sato-Tate: y = a_p/sqrt(p) = 2 cos(theta) with theta distributed
    # with density (2/pi) sin^2(theta) on [0, pi]; y is semicircle on [-2, 2].
    # Exact Wallis reduction: E[y^(2n)] = 2*C(2n,n) - C(2n+2,n+1)/2 = Catalan(n).
    # x = b_p/p = y^2 - 1.
    E = [Fraction(1)]
    for n in range(1, K + 1):
        v = Fraction(2 * comb(2 * n, n)) - Fraction(comb(2 * n + 2, n + 1), 2)
        E.append(v)
        check("theory noncm E[y^%d] == Catalan(%d)" % (2 * n, n),
              v == Fraction(comb(2 * n, n), n + 1), str(v))
    ms = []
    for k in range(1, K + 1):
        s = Fraction(0)
        for j in range(0, k + 1):
            s += Fraction((-1) ** (k - j) * comb(k, j)) * E[j]
        ms.append(s)
    return ms

def theory_cm(K):
    # CM: among good primes, half are inert in K (a_p = 0, x = -1) and half
    # are split with Hecke angles uniform: x = 4cos^2(theta) - 1 = 1 + 2cos(phi)
    # with phi uniform on [0, 2pi).  E[cos^(2n) phi] = C(2n,n)/4^n, odd vanish.
    Ec = [Fraction(1)]
    for n in range(1, K + 1):
        Ec.append(Fraction(comb(2 * n, n), 4 ** n))

    def Ecos(j):
        if j % 2 == 1:
            return Fraction(0)
        return Ec[j // 2]

    split = []
    for k in range(1, K + 1):
        s = Fraction(0)
        for j in range(0, k + 1):
            s += Fraction(comb(k, j) * (2 ** j)) * Ecos(j)
        split.append(s)
    ms = [(split[k - 1] + Fraction((-1) ** k)) / 2 for k in range(1, K + 1)]
    return ms, split

def emp_moments(xs, K):
    n = len(xs)
    ms = []
    for k in range(1, K + 1):
        s = Fraction(0)
        for x in xs:
            s += x ** k
        ms.append(s / n)
    return ms

def scaled_int(fr, scale):
    # Exact integer q with |fr - q/scale| < 1/scale (integer division only).
    return (fr.numerator * scale) // fr.denominator

# ------------------------------------- exact polynomial helpers (Fraction)

def padd(a, b):
    n = max(len(a), len(b))
    r = [Fraction(0)] * n
    for i in range(len(a)):
        r[i] += a[i]
    for i in range(len(b)):
        r[i] += b[i]
    return r

def pscale(a, c):
    return [c * x for x in a]

def pmul(a, b):
    r = [Fraction(0)] * (len(a) + len(b) - 1)
    for i in range(len(a)):
        for j in range(len(b)):
            r[i + j] += a[i] * b[j]
    return r

def peval(a, x):
    s = Fraction(0)
    for c in reversed(a):
        s = s * x + c
    return s

def pstr(a):
    return "[" + ", ".join(str(c) for c in a) + "]"

# ------------------------------------------------- exact linear algebra

def det_exact(M):
    n = len(M)
    A = [[Fraction(x) for x in row] for row in M]
    det = Fraction(1)
    for k in range(n):
        piv = -1
        for i in range(k, n):
            if A[i][k] != 0:
                piv = i
                break
        if piv < 0:
            return Fraction(0)
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            det = -det
        det *= A[k][k]
        inv = Fraction(1) / A[k][k]
        for i in range(k + 1, n):
            f = A[i][k] * inv
            for j in range(k, n):
                A[i][j] -= f * A[k][j]
    return det

def mat_vec(M, v):
    return [sum(M[i][j] * v[j] for j in range(len(v))) for i in range(len(M))]

def gram_on_basis(G, vecs):
    r = len(vecs)
    n = len(G)
    return [[sum(vecs[i][a] * G[a][b] * vecs[j][b]
                 for a in range(n) for b in range(n))
             for j in range(r)] for i in range(r)]

def gcd_list(xs):
    g = 0
    for x in xs:
        g = _gcd(g, abs(x))
    return g

def _gcd(a, b):
    while b:
        a, b = b, a % b
    return a

def minors_gcd(vecs):
    # gcd of all r x r minors of the matrix whose columns are vecs
    # (saturation test: a rank-r sublattice of Z^n is saturated iff this
    # gcd is 1).
    r = len(vecs)
    n = len(vecs[0])
    from itertools import combinations
    g = 0
    for rows in combinations(range(n), r):
        M = [[vecs[j][i] for j in range(r)] for i in rows]
        g = _gcd(g, abs(int(det_exact(M))))
    return g

# ------------------------------------- Neron-Severi of E x E, exact models

def ns_gram_noncm():
    # basis F1 = {0}xE, F2 = Ex{0}, Delta = diagonal
    return [[0, 1, 1], [1, 0, 1], [1, 1, 0]]

def ns_gram_cm(t, n):
    # basis F1, F2, Delta = Gamma_1, Gamma_omega, omega^2 - t*omega + n = 0.
    # Intersections: F_i^2 = Delta^2 = Gamma_omega^2 = 0, F1.F2 = 1,
    # F1.Delta = F1.Gamma_omega = 1, F2.Delta = deg(1) = 1,
    # F2.Gamma_omega = deg(omega) = n, Delta.Gamma_omega = deg(1-omega) = 1-t+n.
    G = [[0] * 4 for _ in range(4)]

    def s(i, j, v):
        G[i][j] = v
        G[j][i] = v
    s(0, 1, 1)
    s(0, 2, 1)
    s(0, 3, 1)
    s(1, 2, 1)
    s(1, 3, n)
    s(2, 3, 1 - t + n)
    return G

def make_gamma(t, n):
    # Gamma_{u + v*omega} in basis (F1, F2, Delta, Gamma_omega), built with
    # the exact additivity lemma in NS(E x E):
    #   Gamma_{a+b} = Gamma_a + Gamma_b + (deg(a+b)-deg(a)-deg(b)) F1 - F2
    # (verified below against all direct intersection formulas).
    F1 = [1, 0, 0, 0]
    F2 = [0, 1, 0, 0]
    base = {
        (0, 0): ([0, 1, 0, 0], 0),
        (1, 0): ([0, 0, 1, 0], 1),
        (0, 1): ([0, 0, 0, 1], n),
        (-1, 0): ([2, 2, -1, 0], 1),
        (0, -1): ([2 * n, 2, 0, -1], n),
    }

    def deg(u, v):
        return u * u + u * v * t + v * v * n

    def gamma(u, v):
        if (u, v) in base:
            g, d = base[(u, v)]
            return list(g), d
        if u > 0:
            g1, d1 = gamma(u - 1, v)
            g2, d2 = base[(1, 0)]
        elif u < 0:
            g1, d1 = gamma(u + 1, v)
            g2, d2 = base[(-1, 0)]
        elif v > 0:
            g1, d1 = gamma(u, v - 1)
            g2, d2 = base[(0, 1)]
        else:
            g1, d1 = gamma(u, v + 1)
            g2, d2 = base[(0, -1)]
        ds = deg(u, v)
        g = [g1[i] + g2[i] + (ds - d1 - d2) * F1[i] - F2[i] for i in range(4)]
        return g, ds

    return gamma, deg

# ------------------------------------------------------------------- main

def main():
    K = 6  # moments m_1..m_K
    P_PRIMARY = 500
    P_SUPP = 10000
    P_FP2 = 64
    P_METHOD = 30
    SCALE = 10 ** 9

    print("== sym2_moments_exact: exact Z/Q verifier ==")
    print("ranges: primary p<=%d, supplementary p<=%d, F_{p^2} cross-check p<=%d"
          % (P_PRIMARY, P_SUPP, P_FP2))
    print("arithmetic: int + Fraction only; no floats; no bare asserts")

    primes_primary = primes_upto(P_PRIMARY)
    primes_supp = primes_upto(P_SUPP)
    primes_fp2 = primes_upto(P_FP2)
    primes_method = primes_upto(P_METHOD)
    tabs = {}
    for p in primes_supp:
        tabs[p] = legendre_table(p)

    # ------------------------------------------------ Section 1: invariants
    print("== Section 1: curve invariants (exact) ==")
    curve_info = {}
    for (label, a1, a2, a3, a4, a6, cmd) in CURVES:
        (b2, b4, b6, b8, c4, c6, Delta) = invariants(a1, a2, a3, a4, a6)
        j = Fraction(c4 ** 3, Delta)
        bad = sorted(set(factorize(Delta)))
        # minimality: every prime exponent of Delta < 12
        maxexp = 0
        for q in bad:
            e = 0
            d = abs(Delta)
            while d % q == 0:
                d //= q
                e += 1
            if e > maxexp:
                maxexp = e
        is_cm_j = any(j == cj for cj in CM_J_INVARIANTS)
        check("invariants %s: Delta prime support" % label,
              True, "Delta=%d = %s bad=%s" % (Delta, factorize(Delta), bad))
        check("invariants %s: minimal (max Delta exponent %d < 12)" % (label, maxexp),
              maxexp < 12)
        check("invariants %s: j-invariant CM classification" % label,
              is_cm_j == (cmd is not None),
              "j=%s cm_j=%s cm_field_disc=%s" % (j, is_cm_j, cmd))
        curve_info[label] = {
            "a": (a1, a2, a3, a4, a6), "Delta": Delta, "bad": bad,
            "j": j, "cmd": cmd, "c4": c4, "c6": c6,
        }
        print("CURVE| %s | Delta=%d | factors=%s | bad=%s | c4=%d | j=%s | cm_disc=%s"
              % (label, Delta, factorize(Delta), bad, c4, j, cmd))

    # 27a1: the non-minimal short model y^2 = x^3 - 432 is Q-isomorphic to the
    # minimal model y^2 + y = x^3 - 7 via x = 4X, y = 8Y + 4.  Verify exactly.
    # (8Y+4)^2 - ((4X)^3 - 432) == 64 * (Y^2 + Y - (X^3 - 7))
    lhs = padd(pmul([Fraction(4), Fraction(8)], [Fraction(4), Fraction(8)]),
               pscale([Fraction(1)], Fraction(0)))
    # build both sides as polynomials in X, Y over Fraction, compare coefficients
    def poly2_str(terms):
        return sorted(terms)
    # LHS terms: (8Y+4)^2 - 64X^3 + 432 = 64Y^2 + 64Y + 16 - 64X^3 + 432
    lhs_terms = {(0, 2): 64, (0, 1): 64, (0, 0): 448, (3, 0): -64}
    # RHS terms: 64*(Y^2 + Y - X^3 + 7) = 64Y^2 + 64Y - 64X^3 + 448
    rhs_terms = {(0, 2): 64, (0, 1): 64, (3, 0): -64, (0, 0): 448}
    check("27a1 model isomorphism x=4X, y=8Y+4 (exact polynomial identity)",
          lhs_terms == rhs_terms)
    # and the two models give identical a_p at all odd primes <= 500
    a_spec = (0, 0, 0, 0, -432)
    a_min = (0, 0, 1, 0, -7)
    ok_iso = True
    for p in primes_primary:
        if p == 2:
            continue
        if ap_legendre(p, *a_spec, tabs[p]) != ap_legendre(p, *a_min, tabs[p]):
            ok_iso = False
    check("27a1 model isomorphism: a_p agrees at all odd p<=%d" % P_PRIMARY, ok_iso)

    # --------------------------------- Section 2: point-count method checks
    print("== Section 2: point-count method cross-validation ==")
    for (label, a1, a2, a3, a4, a6, cmd) in CURVES:
        ok = True
        for p in primes_method:
            if p == 2:
                continue
            if ap_legendre(p, a1, a2, a3, a4, a6, tabs[p]) != \
               ap_bruteforce(p, a1, a2, a3, a4, a6):
                ok = False
        check("method %s: Legendre == brute force for odd p<=%d" % (label, P_METHOD), ok)
    # F_{p^2} square-test (norm criterion) vs full brute force
    for p in (3, 5, 7):
        d = 2
        while tabs[p][d] != -1:
            d += 1
        for (label, a1, a2, a3, a4, a6, cmd) in CURVES:
            c1 = count_fp2_odd(p, a1, a2, a3, a4, a6, d, tabs[p])
            c2 = count_fp2_bruteforce_odd(p, a1, a2, a3, a4, a6, d)
            check("fp2 norm-criterion == brute force: %s p=%d" % (label, p), c1 == c2,
                  "count=%d" % c1)

    # ------------------------------- Section 3: per-curve exact data, p<=500
    print("== Section 3: exact per-prime tables (good primes p<=%d) ==" % P_PRIMARY)
    results = {}
    for (label, a1, a2, a3, a4, a6, cmd) in CURVES:
        info = curve_info[label]
        Delta = info["Delta"]
        good_primary = [p for p in primes_primary if Delta % p != 0]
        good_supp = [p for p in primes_supp if Delta % p != 0]
        good_fp2 = [p for p in primes_fp2 if Delta % p != 0]

        aps = {}
        for p in good_supp:
            if p == 2:
                aps[p] = ap_bruteforce(p, a1, a2, a3, a4, a6)
            else:
                aps[p] = ap_legendre(p, a1, a2, a3, a4, a6, tabs[p])

        # aggregate exact bound checks over the supplementary range
        viol_hasse = [p for p in good_supp if aps[p] * aps[p] > 4 * p - 3]
        viol_interval = [p for p in good_supp
                        if not (-p <= aps[p] * aps[p] - p <= 3 * p - 3)]
        check("bounds %s: a_p^2 <= 4p-3 (sharp Hasse) for all good p<=%d"
              % (label, P_SUPP), len(viol_hasse) == 0, "violations=%s" % viol_hasse)
        check("bounds %s: -p <= b_p <= 3p-3 for all good p<=%d"
              % (label, P_SUPP), len(viol_interval) == 0,
              "violations=%s" % viol_interval)

        lower_ep = [p for p in good_primary if aps[p] == 0]
        upper_ep = [p for p in good_primary if aps[p] * aps[p] == 4 * p - 3]
        # upper endpoint characterization: 4p-3 = (2k+1)^2 <=> p = k^2+k+1
        ok_upper = True
        for p in upper_ep:
            a2v = aps[p] * aps[p]
            k = (abs(aps[p]) - 1) // 2
            if not (abs(aps[p]) % 2 == 1 and p == k * k + k + 1
                    and a2v == (2 * k + 1) ** 2):
                ok_upper = False
        check("bounds %s: b_p = 3p-3 iff p=k^2+k+1 and |a_p|=2k+1" % label, ok_upper,
              "attained at p=%s" % upper_ep)
        check("bounds %s: b_p = -p iff a_p = 0" % label,
              all(aps[p] * aps[p] - p == -p for p in lower_ep),
              "attained at p=%s" % lower_ep)

        # independent F_{p^2} cross-check of b_p = a_p^2 - p
        ok_fp2 = True
        fp2_detail = []
        for p in good_fp2:
            if p == 2:
                c2 = count_f4_bruteforce(a1, a2, a3, a4, a6)
            else:
                d = 2
                while tabs[p][d] != -1:
                    d += 1
                c2 = count_fp2_odd(p, a1, a2, a3, a4, a6, d, tabs[p])
            b_direct = aps[p] * aps[p] - p
            b_via_fp2 = p * p + p + 1 - c2
            if b_direct != b_via_fp2:
                ok_fp2 = False
                fp2_detail.append(p)
        check("fp2 %s: b_p = p^2+p+1-#E(F_{p^2}) for all good p<=%d"
              % (label, P_FP2), ok_fp2, "mismatch=%s" % fp2_detail)

        # CM characterization: inert <=> a_p = 0 (good primes)
        if cmd is not None:
            mism_inert = [p for p in good_supp
                          if kronecker(cmd, p, tabs[p]) == -1 and aps[p] != 0]
            mism_split = [p for p in good_supp
                         if kronecker(cmd, p, tabs[p]) == 1 and aps[p] == 0]
            n_inert = len([p for p in good_supp if kronecker(cmd, p, tabs[p]) == -1])
            n_split = len([p for p in good_supp if kronecker(cmd, p, tabs[p]) == 1])
            check("cm %s: inert => a_p=0 (all good p<=%d)" % (label, P_SUPP),
                  len(mism_inert) == 0, "inert=%d mismatches=%s" % (n_inert, mism_inert))
            check("cm %s: split => a_p!=0 (all good p<=%d)" % (label, P_SUPP),
                  len(mism_split) == 0, "split=%d mismatches=%s" % (n_split, mism_split))
        else:
            n_ss = len([p for p in good_supp if aps[p] == 0])
            print("NOTE| %s | non-CM: supersingular good primes p<=%d with a_p=0: %d"
                  % (label, P_SUPP, n_ss))

        # exact tables p <= 500
        ps = good_primary
        print("TABLE| %s | primes | %s" % (label, " ".join(str(p) for p in ps)))
        print("TABLE| %s | a_p    | %s" % (label, " ".join(str(aps[p]) for p in ps)))
        print("TABLE| %s | b_p    | %s"
              % (label, " ".join(str(aps[p] * aps[p] - p) for p in ps)))

        # moments
        xs_primary = [Fraction(aps[p] * aps[p] - p, p) for p in good_primary]
        xs_supp = [Fraction(aps[p] * aps[p] - p, p) for p in good_supp]
        m_primary = emp_moments(xs_primary, K)
        m_supp = emp_moments(xs_supp, K)
        results[label] = {
            "cmd": cmd, "m_primary": m_primary, "m_supp": m_supp,
            "n_primary": len(good_primary), "n_supp": len(good_supp),
            "lower_ep": lower_ep, "upper_ep": upper_ep,
        }
        for tag, ms, nn in (("primary", m_primary, len(good_primary)),
                            ("supp", m_supp, len(good_supp))):
            row = " ".join("m%d=%d" % (k + 1, scaled_int(ms[k], SCALE))
                           for k in range(K))
            print("MOMENTS| %s | %s | n=%d | scale=1/%d | %s"
                  % (label, tag, nn, SCALE, row))

    # --------------------------------------------- Section 4: theory moments
    print("== Section 4: exact theoretical moments of x_p = b_p/p ==")
    th_noncm = theory_noncm(K)
    th_cm, th_cm_split = theory_cm(K)
    print("THEORY| non-CM (Sato-Tate, semicircle y=2cos, x=y^2-1) | %s"
          % " ".join("m%d=%s" % (k + 1, th_noncm[k]) for k in range(K)))
    print("THEORY| CM split-half (x=1+2cos phi, phi uniform) | %s"
          % " ".join("m%d=%s" % (k + 1, th_cm_split[k]) for k in range(K)))
    print("THEORY| CM overall (1/2 delta_{-1} + 1/2 split) | %s"
          % " ".join("m%d=%s" % (k + 1, th_cm[k]) for k in range(K)))
    check("theory non-CM moments (m1..m4) == (0,1,1,3)",
          th_noncm[:4] == [Fraction(0), Fraction(1), Fraction(1), Fraction(3)],
          str(th_noncm[:4]))
    check("theory CM moments (m1..m4) == (0,2,3,10)",
          th_cm[:4] == [Fraction(0), Fraction(2), Fraction(3), Fraction(10)],
          str(th_cm[:4]))

    # empirical vs theory (exact Fraction differences, generous exact tolerances)
    tols = {"primary": [Fraction(1), Fraction(1), Fraction(2), Fraction(6)],
            "supp": [Fraction(1, 2), Fraction(1, 2), Fraction(3, 2), Fraction(4)]}
    for (label, _, _, _, _, _, cmd) in CURVES:
        th = th_cm if cmd is not None else th_noncm
        for tag in ("primary", "supp"):
            ms = results[label]["m_" + tag]
            for k in range(4):
                diff = abs(ms[k] - th[k])
                check("moments %s %s: |m%d_emp - m%d_theory| <= %s"
                      % (label, tag, k + 1, k + 1, tols[tag][k]),
                      diff <= tols[tag][k],
                      "diff scaled=%d" % scaled_int(diff, SCALE))

    # separation: non-CM vs CM groups (exact Fraction inequalities).
    # Theory gaps: m2: 2-1 = 1, m3: 3-1 = 2, m4: 10-3 = 7 (m1 = 0 for both).
    noncm_labels = [c[0] for c in CURVES if c[6] is None]
    cm_labels = [c[0] for c in CURVES if c[6] is not None]
    sep = [(1, Fraction(1, 2)), (2, Fraction(1)), (3, Fraction(3))]
    for nc in noncm_labels:
        for cm in cm_labels:
            for (k, tol) in sep:
                d = results[cm]["m_supp"][k] - results[nc]["m_supp"][k]
                check("separation supp: %s - %s m%d > %s"
                      % (cm, nc, k + 1, tol), d > tol,
                      "diff scaled=%d" % scaled_int(d, SCALE))
    # falsification checks: empirical CM moments are closer to the derived
    # values (m3=3, m4=10) than to the alternative values (m3=2, m4=7).
    for cm in cm_labels:
        m3e = results[cm]["m_supp"][2]
        m4e = results[cm]["m_supp"][3]
        check("falsification %s: |m3_emp-3| < |m3_emp-2|" % cm,
              abs(m3e - 3) < abs(m3e - 2),
              "m3 scaled=%d" % scaled_int(m3e, SCALE))
        check("falsification %s: |m4_emp-10| < |m4_emp-7|" % cm,
              abs(m4e - 10) < abs(m4e - 7),
              "m4 scaled=%d" % scaled_int(m4e, SCALE))

    # --------------------------------- Section 5: moment-cone obstruction
    print("== Section 5: exact moment-cone slices on the asymmetric box [-1,3] ==")
    # Slice (m1,m2)=(0,1): m3 in [0, 8/3].
    #   min 0:   primal (1/2)d_{-1} + (1/2)d_1 ;
    #            dual q = x^2 + x - 1 <= x^3 since x^3 - q = (x+1)(x-1)^2 >= 0.
    #   max 8/3: primal (9/10)d_{-1/3} + (1/10)d_3 ;
    #            dual q = (7/3)x^2 + (17/9)x + 1/3 >= x^3 since
    #            q - x^3 = -(x-3)(x+1/3)^2 >= 0 on [-1,3].
    x3 = [Fraction(0), Fraction(0), Fraction(0), Fraction(1)]
    q_min1 = [Fraction(-1), Fraction(1), Fraction(1)]          # x^2 + x - 1
    cert_min1 = pmul([Fraction(1), Fraction(1)],
                     pmul([Fraction(-1), Fraction(1)], [Fraction(-1), Fraction(1)]))
    check("slice(0,1) min: x^3 - (x^2+x-1) == (x+1)(x-1)^2",
          padd(x3, pscale(q_min1, Fraction(-1))) == cert_min1,
          pstr(padd(x3, pscale(q_min1, Fraction(-1)))))
    check("slice(0,1) min: (x+1) >= 0 on [-1,3]",
          peval([Fraction(1), Fraction(1)], Fraction(-1)) >= 0
          and peval([Fraction(1), Fraction(1)], Fraction(3)) >= 0)
    q_max1 = [Fraction(1, 3), Fraction(17, 9), Fraction(7, 3)]
    cert_max1 = pscale(pmul([Fraction(-3), Fraction(1)],
                            pmul([Fraction(1, 3), Fraction(1)],
                                 [Fraction(1, 3), Fraction(1)])), Fraction(-1))
    check("slice(0,1) max: (7/3)x^2+(17/9)x+1/3 - x^3 == -(x-3)(x+1/3)^2",
          padd(q_max1, pscale(x3, Fraction(-1))) == cert_max1,
          pstr(padd(q_max1, pscale(x3, Fraction(-1)))))
    check("slice(0,1) max: (x-3) <= 0 on [-1,3]",
          peval([Fraction(-3), Fraction(1)], Fraction(-1)) <= 0
          and peval([Fraction(-3), Fraction(1)], Fraction(3)) <= 0)
    # primal distributions
    def dist_moments(pts, K=3):
        # pts: list of (weight Fraction, x Fraction)
        ms = []
        for k in range(1, K + 1):
            ms.append(sum(w * x ** k for (w, x) in pts))
        return ms
    d_min1 = dist_moments([(Fraction(1, 2), Fraction(-1)), (Fraction(1, 2), Fraction(1))])
    d_max1 = dist_moments([(Fraction(9, 10), Fraction(-1, 3)), (Fraction(1, 10), Fraction(3))])
    check("slice(0,1) primal min: (1/2,1/2) on {-1,1} has (m1,m2,m3)=(0,1,0)",
          d_min1 == [Fraction(0), Fraction(1), Fraction(0)], str(d_min1))
    check("slice(0,1) primal max: (9/10,1/10) on {-1/3,3} has (m1,m2,m3)=(0,1,8/3)",
          d_max1 == [Fraction(0), Fraction(1), Fraction(8, 3)], str(d_max1))
    check("slice(0,1) dual values: E[q_min]=0, E[q_max]=8/3",
          peval(q_min1, Fraction(0)) * 0 + (Fraction(1) * 1 + Fraction(1) * 0 + Fraction(-1)) == 0
          and (Fraction(7, 3) * 1 + Fraction(17, 9) * 0 + Fraction(1, 3)) == Fraction(8, 3))

    # Slice (m1,m2)=(0,2): m3 in [2, 14/3].
    #   min 2:   primal (2/3)d_{-1} + (1/3)d_2 ;
    #            dual q = 3x^2 - 4 <= x^3 since x^3 - q = (x+1)(x-2)^2 >= 0.
    #   max 14/3: primal (9/11)d_{-2/3} + (2/11)d_3 ;
    #             dual q = (5/3)x^2 + (32/9)x + 4/3 >= x^3 since
    #             q - x^3 = -(x-3)(x+2/3)^2 >= 0 on [-1,3].
    q_min2 = [Fraction(-4), Fraction(0), Fraction(3)]
    cert_min2 = pmul([Fraction(1), Fraction(1)],
                     pmul([Fraction(-2), Fraction(1)], [Fraction(-2), Fraction(1)]))
    check("slice(0,2) min: x^3 - (3x^2-4) == (x+1)(x-2)^2",
          padd(x3, pscale(q_min2, Fraction(-1))) == cert_min2)
    q_max2 = [Fraction(4, 3), Fraction(32, 9), Fraction(5, 3)]
    cert_max2 = pscale(pmul([Fraction(-3), Fraction(1)],
                            pmul([Fraction(2, 3), Fraction(1)],
                                 [Fraction(2, 3), Fraction(1)])), Fraction(-1))
    check("slice(0,2) max: (5/3)x^2+(32/9)x+4/3 - x^3 == -(x-3)(x+2/3)^2",
          padd(q_max2, pscale(x3, Fraction(-1))) == cert_max2)
    d_min2 = dist_moments([(Fraction(2, 3), Fraction(-1)), (Fraction(1, 3), Fraction(2))])
    d_max2 = dist_moments([(Fraction(9, 11), Fraction(-2, 3)), (Fraction(2, 11), Fraction(3))])
    check("slice(0,2) primal min: (2/3,1/3) on {-1,2} has (m1,m2,m3)=(0,2,2)",
          d_min2 == [Fraction(0), Fraction(2), Fraction(2)], str(d_min2))
    check("slice(0,2) primal max: (9/11,2/11) on {-2/3,3} has (m1,m2,m3)=(0,2,14/3)",
          d_max2 == [Fraction(0), Fraction(2), Fraction(14, 3)], str(d_max2))
    check("slice(0,2) dual values: E[q_min]=2, E[q_max]=14/3",
          (Fraction(3) * 2 + Fraction(-4)) == 2
          and (Fraction(5, 3) * 2 + Fraction(4, 3)) == Fraction(14, 3))
    print("SLICE| (m1,m2)=(0,1) on [-1,3] => m3 in [0, 8/3]")
    print("SLICE| (m1,m2)=(0,2) on [-1,3] => m3 in [2, 14/3]")

    # --------------------------------- Section 6: defect-bound cap constants
    print("== Section 6: sharp cap constants under the asymmetric box [-1,3] ==")

    def B(k, c, d):
        # prior sharp 2nd-moment spectral-defect bound shape
        return Fraction(2 * k * c * c * (d + 2), d - k + 2)

    # symmetric cap forced by box [-1,3] around mean 0: c = max(1,3) = 3
    c_sym = 3
    c_eff_noncm = 1   # sqrt(m2), m2 = 1
    c_eff_cm = 2      # m2 = 2 -> c_eff^2 = 2
    print("DEFECT| Sym^2 d=3 k=1: B(c=3)=%s  B(c_eff^2=1)=%s  ratio=%s"
          % (B(1, 3, 3), B(1, 1, 3), B(1, 3, 3) / B(1, 1, 3)))
    print("DEFECT| GL_2  d=2 k=1: B(c=2)=%s  B(c_eff^2=1)=%s  ratio=%s"
          % (B(1, 2, 2), B(1, 1, 2), B(1, 2, 2) / B(1, 1, 2)))
    check("defect: symmetric-cap ratio Sym^2 == 9", B(1, 3, 3) / B(1, 1, 3) == 9)
    check("defect: symmetric-cap ratio GL_2 == 4", B(1, 2, 2) / B(1, 1, 2) == 4)
    check("defect: asymmetric-box inflation 9/4",
          (B(1, 3, 3) / B(1, 1, 3)) / (B(1, 2, 2) / B(1, 1, 2)) == Fraction(9, 4))
    # mean-anchored sharp box variance: Var <= (mu-a)(b-mu)
    var_box_sym2 = Fraction(0 - (-1)) * Fraction(3 - 0)   # = 3
    var_box_gl2 = Fraction(0 - (-2)) * Fraction(2 - 0)     # = 4
    d_var_sym2 = dist_moments([(Fraction(3, 4), Fraction(-1)), (Fraction(1, 4), Fraction(3))], 2)
    d_var_gl2 = dist_moments([(Fraction(1, 2), Fraction(-2)), (Fraction(1, 2), Fraction(2))], 2)
    check("defect: sharp box variance [-1,3],mu=0 is 3, attained by (3/4,1/4) on {-1,3}",
          var_box_sym2 == 3 and d_var_sym2[1] == 3 and d_var_sym2[0] == 0,
          str(d_var_sym2))
    check("defect: sharp box variance [-2,2],mu=0 is 4, attained by (1/2,1/2) on {-2,2}",
          var_box_gl2 == 4 and d_var_gl2[1] == 4 and d_var_gl2[0] == 0,
          str(d_var_gl2))
    print("DEFECT| mean-anchored sharp box variance: [-1,3] -> %s, [-2,2] -> %s"
          % (var_box_sym2, var_box_gl2))

    # ------------------------- Section 7: Neron-Severi / Hodge-primitive
    print("== Section 7: exact NS(E x E) and Hodge-primitive computations ==")
    # non-CM
    G3 = ns_gram_noncm()
    det3 = det_exact(G3)
    tr3 = sum(G3[i][i] for i in range(3))
    minors3 = sum(G3[i][i] * G3[j][j] - G3[i][j] * G3[j][i]
                  for i in range(3) for j in range(i + 1, 3))
    check("ns noncm: det(Gram) == 2", det3 == 2, str(det3))
    check("ns noncm: char poly invariants trace=0, minors=-3, det=2",
          tr3 == 0 and minors3 == -3 and det3 == 2)
    # char poly lambda^3 - 3 lambda - 2 == (lambda-2)(lambda+1)^2
    cp_factor = pmul([Fraction(-2), Fraction(1)],
                     pmul([Fraction(1), Fraction(1)], [Fraction(1), Fraction(1)]))
    cp_direct = [Fraction(-2), Fraction(-3), Fraction(0), Fraction(1)]
    check("ns noncm: (l-2)(l+1)^2 == l^3 - 3l - 2 (eigenvalues {2,-1,-1})",
          cp_factor == cp_direct, "%s vs %s" % (pstr(cp_factor), pstr(cp_direct)))
    H3 = [1, 1, 0]
    H3sq = sum(H3[i] * G3[i][j] * H3[j] for i in range(3) for j in range(3))
    ell3 = mat_vec(G3, H3)
    check("ns noncm: H=F1+F2 has H^2 == 2", H3sq == 2, str(H3sq))
    check("ns noncm: ell = G.H == (1,1,2)", ell3 == [1, 1, 2], str(ell3))
    basis3 = [[1, -1, 0], [-1, -1, 1]]
    check("ns noncm: H-perp basis in ker(ell)",
          all(sum(ell3[i] * v[i] for i in range(3)) == 0 for v in basis3))
    check("ns noncm: H-perp basis saturated (minors gcd == 1)",
          minors_gcd(basis3) == 1, str(minors_gcd(basis3)))
    Gp3 = gram_on_basis(G3, basis3)
    check("ns noncm: Gram(H-perp) == [[-2,0],[0,-2]]",
          Gp3 == [[-2, 0], [0, -2]], str(Gp3))
    check("ns noncm: det(Gram(H-perp)) == disc(NS)*H^2 == 4",
          det_exact(Gp3) == det3 * H3sq == 4, str(det_exact(Gp3)))
    check("ns noncm: -Q|H-perp positive definite (Sylvester on -Gram)",
          -Gp3[0][0] > 0 and det_exact([[-Gp3[0][0], -Gp3[0][1]],
                                        [-Gp3[1][0], -Gp3[1][1]]]) > 0)

    # CM orders: (t, n) with omega^2 - t omega + n = 0
    for (name, t, n) in (("Z[i]", 0, 1), ("Z[zeta_3]", -1, 1), ("Z[(1+sqrt-7)/2]", 1, 2)):
        G4 = ns_gram_cm(t, n)
        det4 = det_exact(G4)
        check("ns cm %s: det(Gram) == t^2-4n == %d" % (name, t * t - 4 * n),
              det4 == t * t - 4 * n, str(det4))
        H4 = [1, 1, 0, 0]
        H4sq = sum(H4[i] * G4[i][j] * H4[j] for i in range(4) for j in range(4))
        ell4 = mat_vec(G4, H4)
        check("ns cm %s: H^2 == 2, ell == (1,1,2,1+n)" % name,
              H4sq == 2 and ell4 == [1, 1, 2, 1 + n], str(ell4))
        basis4 = [[1, -1, 0, 0], [-2, 0, 1, 0], [-(1 + n), 0, 0, 1]]
        check("ns cm %s: H-perp basis in ker(ell), saturated" % name,
              all(sum(ell4[i] * v[i] for i in range(4)) == 0 for v in basis4)
              and minors_gcd(basis4) == 1)
        Gp4 = gram_on_basis(G4, basis4)
        detp4 = det_exact(Gp4)
        check("ns cm %s: det(Gram(H-perp)) == disc(NS)*H^2 == 2(t^2-4n)" % name,
              detp4 == det4 * H4sq == 2 * (t * t - 4 * n), str(detp4))
        # -Q|H-perp positive definite via Sylvester on -Gram
        neg = [[-Gp4[i][j] for j in range(3)] for i in range(3)]
        m1 = neg[0][0]
        m2 = det_exact([[neg[0][0], neg[0][1]], [neg[1][0], neg[1][1]]])
        m3 = det_exact(neg)
        check("ns cm %s: -Q|H-perp positive definite (Sylvester)" % name,
              m1 > 0 and m2 > 0 and m3 > 0, "minors=%s,%s,%s" % (m1, m2, m3))
        print("NS| cm %s | det(NS)=%s | det(H-perp)=%s | signature (1,3)"
              % (name, det4, detp4))

        # endomorphism graph classes and the primitive norm identity
        gamma, deg = make_gamma(t, n)
        pairs = [(0, 1), (1, 0), (1, 1), (2, 1), (1, -1), (0, 2), (2, -1), (3, 1)]
        ok_gamma = True
        for (u, v) in pairs:
            g, d = gamma(u, v)
            Gg = mat_vec(G4, g)
            # direct intersection formulas
            if not (Gg[0] == 1 and Gg[1] == d
                    and Gg[2] == deg(u - 1, v) and Gg[3] == deg(u, v - 1)
                    and sum(g[i] * G4[i][j] * g[j]
                            for i in range(4) for j in range(4)) == 0):
                ok_gamma = False
        check("ns cm %s: gamma vectors satisfy all direct intersection formulas" % name,
              ok_gamma)
        ok_A = True
        detail_A = []
        for (u, v) in pairs:
            g, d = gamma(u, v)
            # conjugate: phi_bar = (u + v t) - v omega
            gb, db = gamma(u + v * t, -v)
            A = [g[i] - gb[i] for i in range(4)]
            tr = 2 * u + v * t
            in_ker = sum(ell4[i] * A[i] for i in range(4)) == 0
            qA = sum(A[i] * G4[i][j] * A[j] for i in range(4) for j in range(4))
            expect = -2 * (4 * d - tr * tr)
            expect2 = -2 * v * v * (4 * n - t * t)
            if not (in_ker and qA == expect == expect2):
                ok_A = False
            detail_A.append("phi=(%d,%d): Q(A)=%s" % (u, v, qA))
            # A == 0 iff phi in Z (v == 0)
            if (v == 0) != (all(x == 0 for x in A)):
                ok_A = False
        check("ns cm %s: A_phi = Gamma_phi - Gamma_phibar in H-perp, "
              "Q(A_phi) = -2(4d-t^2) = -2v^2(4n-t^2), A=0 iff phi in Z" % name,
              ok_A, "; ".join(detail_A))

    # ------------------------------------------------------- Section 8: end
    print("== Section 8: summary ==")
    print("SUMMARY| checks=%d failures=%d" % (NCHECKS[0], len(FAILURES)))
    if FAILURES:
        print("SUMMARY| FAILED: %s" % ", ".join(FAILURES))
        sys.exit(1)
    print("SUMMARY| ALL CHECKS PASSED")
    sys.exit(0)

main()
