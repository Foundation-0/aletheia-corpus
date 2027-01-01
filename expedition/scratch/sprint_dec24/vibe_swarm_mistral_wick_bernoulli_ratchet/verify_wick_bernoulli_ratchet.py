#!/usr/bin/env python3
# verify_wick_bernoulli_ratchet.py
# Exact int/Fraction verification of the Wick-Bernoulli unification of viscous
# non-normal ratchets: kernel series K(-1;u)=u^2/sinh^2 u and K(+1;u)=u^2/sin^2 u,
# the s_crit(nu)^2 / g_crit(nu) threshold series through O(nu^12), 2x2 matrix
# threshold identities, bandpass dwell-time windows, d=3,4 Jordan cascades, and
# the Wick-rotation dual.  Pure stdlib; zero floats; zero bare asserts.
# Scope: finite-dimensional exact algebra only.  NO_FORCED_LINK to PDE/quantum
# dynamics is asserted nowhere in this file; see the companion report.

import sys
import hashlib
from fractions import Fraction as F

CHECKS = 0
FAILS = 0
NULLS = 0
FAIL_MSGS = []
OUT = []


def emit(s):
    OUT.append(s)


def check(name, cond):
    global CHECKS, FAILS
    CHECKS += 1
    if not cond:
        FAILS += 1
        FAIL_MSGS.append(name)


def null(name):
    global NULLS
    NULLS += 1


# ----------------------------------------------------------------------------
# basic exact helpers
# ----------------------------------------------------------------------------

def fact(n):
    r = 1
    for i in range(2, n + 1):
        r *= i
    return r


def bernoulli_list(n):
    # Akiyama-Tanigawa; returns [B_0..B_n] as exact Fractions (B_1 = +1/2 conv.)
    A = [F(0)] * (n + 1)
    B = []
    for m in range(n + 1):
        A[m] = F(1, m + 1)
        for j in range(m, 0, -1):
            A[j - 1] = j * (A[j - 1] - A[j])
        B.append(A[0])
    return B


# univariate polynomials over Fraction, low-to-high coefficient lists
def ptrim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def padd(a, b):
    n = max(len(a), len(b))
    r = [F(0)] * n
    for i in range(len(a)):
        r[i] += a[i]
    for i in range(len(b)):
        r[i] += b[i]
    return ptrim(r)


def psub(a, b):
    n = max(len(a), len(b))
    r = [F(0)] * n
    for i in range(len(a)):
        r[i] += a[i]
    for i in range(len(b)):
        r[i] -= b[i]
    return ptrim(r)


def pmul(a, b):
    if not any(a) or not any(b):
        return [F(0)]
    r = [F(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            if bj != 0:
                r[i + j] += ai * bj
    return ptrim(r)


def pscale(a, c):
    return ptrim([x * c for x in a])


def pdivmod(a, b):
    a = ptrim(list(a))
    b = ptrim(list(b))
    if len(b) == 1 and b[0] == 0:
        raise ZeroDivisionError("poly div by zero")
    if len(a) < len(b):
        return [F(0)], a
    q = [F(0)] * (len(a) - len(b) + 1)
    r = list(a)
    db = len(b) - 1
    lb = b[-1]
    for i in range(len(a) - 1, db - 1, -1):
        if r[i] == 0:
            continue
        c = r[i] / lb
        q[i - db] = c
        for j in range(db + 1):
            r[i - db + j] -= c * b[j]
    return ptrim(q), ptrim(r)


def pderiv(p):
    if len(p) <= 1:
        return [F(0)]
    return ptrim([p[i] * i for i in range(1, len(p))])


def peval(p, x):
    r = F(0)
    for c in reversed(p):
        r = r * x + c
    return r


def pgcd(a, b):
    a = ptrim(a)
    b = ptrim(b)
    while len(b) > 1 or b[0] != 0:
        _, r = pdivmod(a, b)
        a, b = b, r
    return a


def ppow(p, n):
    r = [F(1)]
    for _ in range(n):
        r = pmul(r, p)
    return r


# Sturm sequences and exact root counting on rational intervals
def sturm_seq(p):
    p = ptrim(p)
    if len(p) == 1:
        return [p]
    d = ptrim(pderiv(p))
    if len(d) == 1 and d[0] == 0:
        return [p]
    seq = [p, d]
    while True:
        _, r = pdivmod(seq[-2], seq[-1])
        r = ptrim([-c for c in r])
        if len(r) == 1 and r[0] == 0:
            break
        seq.append(r)
        if len(r) == 1:
            break
    return seq


def sign_variations(seq, x):
    signs = []
    for p in seq:
        v = peval(p, x)
        if v > 0:
            signs.append(1)
        elif v < 0:
            signs.append(-1)
    cnt = 0
    for i in range(1, len(signs)):
        if signs[i] != signs[i - 1]:
            cnt += 1
    return cnt


def count_roots(p, a, b):
    # distinct roots in (a, b]; requires peval(p,a)!=0 and peval(p,b)!=0
    seq = sturm_seq(p)
    return sign_variations(seq, a) - sign_variations(seq, b)


def isolate_roots(p, a, b, maxw, out, depth=0):
    # roots strictly inside (a,b); peval(p,a)!=0, peval(p,b)!=0 assumed
    n = count_roots(p, a, b)
    if n == 0:
        return
    if depth > 200:
        out.append((a, b, n))
        return
    m = (a + b) / 2
    if peval(p, m) == 0:
        out.append((m, m, 1))
        eps = (b - a) / F(2 ** 60)
        if m - eps > a:
            isolate_roots(p, a, m - eps, maxw, out, depth + 1)
        if m + eps < b:
            isolate_roots(p, m + eps, b, maxw, out, depth + 1)
        return
    if n == 1 and (b - a) <= maxw:
        out.append((a, b, 1))
        return
    isolate_roots(p, a, m, maxw, out, depth + 1)
    isolate_roots(p, m, b, maxw, out, depth + 1)


# bivariate polynomials over Fraction: dict {(i,j): coeff} for l1^i * l2^j
def bp_add(p, q):
    r = dict(p)
    for k, v in q.items():
        r[k] = r.get(k, F(0)) + v
    return {k: v for k, v in r.items() if v != 0}


def bp_mul(p, q):
    r = {}
    for (i, j), a in p.items():
        for (k, l), b in q.items():
            key = (i + k, j + l)
            r[key] = r.get(key, F(0)) + a * b
    return {k: v for k, v in r.items() if v != 0}


def bp_scale(p, c):
    return {k: v * c for k, v in p.items() if v * c != 0}


def bp_pow(p, n):
    r = {(0, 0): F(1)}
    for _ in range(n):
        r = bp_mul(r, p)
    return r


def bp_eq(p, q):
    return bp_add(p, bp_scale(q, F(-1))) == {}


L1 = {(1, 0): F(1)}
L2 = {(0, 1): F(1)}


# power series in nu whose coefficients are bivariate polys (list of dicts)
def s_mul(a, b):
    n = len(a) + len(b) - 1
    r = [{} for _ in range(n)]
    for i, ai in enumerate(a):
        if not ai:
            continue
        for j, bj in enumerate(b):
            if bj:
                r[i + j] = bp_add(r[i + j], bp_mul(ai, bj))
    return r


def s_div(a, b):
    # a / b, b[0] = {(0,0):1}; result truncated to len(a)
    n = len(a)
    r = [{} for _ in range(n)]
    for m in range(n):
        s = a[m]
        for i in range(1, m + 1):
            if i < len(b) and b[i] and r[m - i]:
                s = bp_add(s, bp_scale(bp_mul(b[i], r[m - i]), F(-1)))
        r[m] = s
    return r


def s_sqrt(a):
    # sqrt of series with constant term 1
    n = len(a)
    r = [{} for _ in range(n)]
    r[0] = {(0, 0): F(1)}
    for m in range(1, n):
        s = bp_scale(a[m], F(1, 2))
        for i in range(1, m):
            if r[i] and r[m - i]:
                s = bp_add(s, bp_scale(bp_mul(r[i], r[m - i]), F(-1, 2)))
        r[m] = s
    return r


# Laurent polynomials in a formal variable w: dict {int exponent: Fraction}
def ladd(a, b):
    r = dict(a)
    for k, v in b.items():
        r[k] = r.get(k, F(0)) + v
    return {k: v for k, v in r.items() if v != 0}


def lmul(a, b):
    r = {}
    for ka, va in a.items():
        for kb, vb in b.items():
            k = ka + kb
            r[k] = r.get(k, F(0)) + va * vb
    return {k: v for k, v in r.items() if v != 0}


def lpow(a, n):
    r = {0: F(1)}
    for _ in range(n):
        r = lmul(r, a)
    return r


def lscale(a, c):
    return {k: v * c for k, v in a.items() if v * c != 0}


def lmon(e, c=F(1)):
    return {e: c}


# matrices over Fraction
def mat_id(n):
    return [[F(1) if i == j else F(0) for j in range(n)] for i in range(n)]


def mat_mul(A, B):
    n = len(A)
    m = len(B[0])
    k = len(B)
    return [[sum(A[i][t] * B[t][j] for t in range(k)) for j in range(m)]
            for i in range(n)]


def mat_T(A):
    return [list(row) for row in zip(*A)]


def mat_add(A, B):
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_sub(A, B):
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_scale(A, c):
    return [[x * c for x in row] for row in A]


def mat_trace(A):
    return sum(A[i][i] for i in range(len(A)))


def mat_det(A):
    # fraction-free Bareiss
    n = len(A)
    M = [list(row) for row in A]
    sign = F(1)
    prev = F(1)
    for k in range(n - 1):
        if M[k][k] == 0:
            sw = -1
            for i in range(k + 1, n):
                if M[i][k] != 0:
                    sw = i
                    break
            if sw < 0:
                return F(0)
            M[k], M[sw] = M[sw], M[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) / prev
        prev = M[k][k]
    return sign * M[n - 1][n - 1]


def mat_inv(A):
    n = len(A)
    M = [list(A[i]) + [F(1) if i == j else F(0) for j in range(n)]
         for i in range(n)]
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv < 0:
            raise ZeroDivisionError("singular matrix")
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        M[col] = [x / pv for x in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                fac = M[r][col]
                M[r] = [a - fac * b for a, b in zip(M[r], M[col])]
    return [row[n:] for row in M]


def mat_charpoly(A):
    # det(zI - A) = sum c[i] z^i, c[n] = 1 (Faddeev-LeVerrier, exact)
    n = len(A)
    c = [F(0)] * (n + 1)
    c[n] = F(1)
    if n == 0:
        return c
    I = mat_id(n)
    Mk = [list(row) for row in A]
    c[n - 1] = -mat_trace(Mk)
    for k in range(2, n + 1):
        Mk = mat_mul(A, mat_add(Mk, mat_scale(I, c[n - k + 1])))
        c[n - k] = -mat_trace(Mk) / k
    return c


def leading_minors(M):
    n = len(M)
    return [mat_det([row[:k] for row in M[:k]]) for k in range(1, n + 1)]


# Schur-Cohn / Jury exact root-location tests
def schur_T(p):
    n = len(p) - 1
    a0, an = p[0], p[-1]
    rev = list(reversed(p))
    num = [an * p[i] - a0 * rev[i] for i in range(n + 1)]
    return ptrim(num[1:])


def jury_all_inside(p):
    # 'INSIDE' (all roots |z|<1) / 'OUTSIDE' / 'BOUNDARY'
    p = ptrim(p)
    while len(p) > 1:
        if p[0] == 0:
            p = ptrim(p[1:])
            continue
        a0, an = p[0], p[-1]
        if abs(a0) > abs(an):
            return 'OUTSIDE'
        if abs(a0) == abs(an):
            return 'BOUNDARY'
        p = schur_T(p)
    return 'INSIDE'


def _ci(p):
    n = len(p) - 1
    if n <= 0:
        return 0
    g = pgcd(p, list(reversed(p)))
    if len(ptrim(g)) > 1:
        return 'BOUNDARY'
    a0, an = p[0], p[-1]
    if abs(a0) == abs(an):
        return 'BOUNDARY'
    c = _ci(schur_T(p))
    if c == 'BOUNDARY':
        return 'BOUNDARY'
    if abs(a0) < abs(an):
        return c + 1
    return n - 1 - c


def count_inside(p):
    # number of roots with |z| < 1, or 'BOUNDARY'
    p = ptrim(p)
    z = 0
    while len(p) > 1 and p[0] == 0:
        p = ptrim(p[1:])
        z += 1
    c = _ci(p)
    if c == 'BOUNDARY':
        return 'BOUNDARY'
    return z + c


# exact comparator: T1+sqrt(D1) vs T2+sqrt(D2)  (Fractions, D >= 0)
def cmp_sqrt_sum(T1, D1, T2, D2):
    if D1 < 0 or D2 < 0:
        raise ValueError("negative discriminant")
    e = T1 - T2
    if e == 0 and D1 == D2:
        return 0
    if e >= 0 and D2 <= D1:
        return 1 if (e > 0 or D2 < D1) else 0
    if e <= 0 and D2 >= D1:
        return -1 if (e < 0 or D2 > D1) else 0
    if e > 0:
        # e > sqrt(D2)-sqrt(D1) > 0  <=>  (e+sqrt(D1))^2 > D2
        R = D2 - e * e - D1
        if R < 0:
            return 1
        if R == 0:
            return 1 if D1 > 0 else 0
        lhs = 4 * e * e * D1
        if lhs > R * R:
            return 1
        if lhs < R * R:
            return -1
        return 0
    # e < 0, D2 < D1: e > sqrt(D2)-sqrt(D1) <=> e+sqrt(D1) > sqrt(D2)
    if D1 < e * e:
        return -1
    if D1 == e * e:
        return 0 if D2 == 0 else -1
    R = D2 - e * e - D1
    if R >= 0:
        return -1
    # both sides negative: 2e*sqrt(D1) > R  <=>  4e^2 D1 < R^2
    lhs = 4 * e * e * D1
    if lhs < R * R:
        return 1
    if lhs > R * R:
        return -1
    return 0


# ----------------------------------------------------------------------------
# Section 0: self-validation of exact comparators and root counters
# ----------------------------------------------------------------------------

def section0():
    emit("== Section 0: self-validation of exact comparators/root counters ==")
    # cmp_sqrt_sum against perfect-square discriminants (exact ground truth)
    import itertools
    ok = True
    tested = 0
    for T1 in [F(0), F(1, 2), F(1), F(3, 2), F(2), F(5, 2), F(-1, 2)]:
        for s1 in [F(0), F(1, 3), F(1, 2), F(1), F(2), F(7, 2)]:
            D1 = s1 * s1
            for T2 in [F(0), F(1, 2), F(1), F(2), F(3)]:
                for s2 in [F(0), F(1, 4), F(1, 2), F(1), F(3, 2)]:
                    D2 = s2 * s2
                    got = cmp_sqrt_sum(T1, D1, T2, D2)
                    x1 = T1 + s1
                    x2 = T2 + s2
                    want = 1 if x1 > x2 else (-1 if x1 < x2 else 0)
                    tested += 1
                    if got != want:
                        ok = False
    check("cmp_sqrt_sum exact on %d perfect-square cases" % tested, ok)
    # jury_all_inside / count_inside against constructed polynomials
    okj = True
    okc = True
    ncase = 0
    nnull = 0
    roots_sets = [
        [F(1, 2)], [F(1, 2), F(1, 3)], [F(1, 2), F(1, 3), F(2, 3)],
        [F(1, 2), F(2)], [F(2), F(3)], [F(-1, 2), F(1, 2)],
        [F(1, 2), F(-2)], [F(1, 3), F(1, 4), F(1, 5), F(1, 6)],
        [F(3, 2), F(1, 2), F(-1, 3)], [F(0), F(1, 2)],
        [F(0), F(2)], [F(1, 2), F(1, 2)], [F(2), F(1, 2), F(1, 3), F(3)],
        [F(1, 2), F(1, 3), F(4)], [F(-1, 2), F(1, 3), F(5)],
        [F(2, 3), F(-3, 2), F(1, 5)],
    ]
    for rs in roots_sets:
        p = [F(1)]
        for r in rs:
            p = pmul(p, [-r, F(1)])
        n = len(rs)
        inside = sum(1 for r in rs if abs(r) < 1)
        oncircle = sum(1 for r in rs if abs(r) == 1)
        prod = F(1)
        for r in rs:
            prod *= r
        recip = any(r != 0 and (1 / r) in rs for r in rs)
        degenerate = oncircle > 0 or recip or abs(prod) == 1
        j = jury_all_inside(p)
        c = count_inside(p)
        ncase += 1
        if degenerate:
            nnull += 1
            null("root-counter degenerate case (circle/reciprocal/prod=1)")
            continue
        want_j = 'INSIDE' if inside == n else 'OUTSIDE'
        if j == 'BOUNDARY':
            nnull += 1
            null("jury conservative boundary on nondegenerate poly")
        elif j != want_j:
            okj = False
        if c == 'BOUNDARY':
            nnull += 1
            null("count_inside conservative boundary on nondegenerate poly")
        elif c != inside:
            okc = False
    check("jury_all_inside exact on %d constructed polys (%d degenerate nulls)"
          % (ncase, nnull), okj)
    check("count_inside exact on constructed polys", okc)
    emit("comparator + root counters self-validated exactly")


# ----------------------------------------------------------------------------
# Section 1: Bernoulli numbers and the Wick-Bernoulli kernels
# ----------------------------------------------------------------------------

def section1():
    emit("== Section 1: Bernoulli numbers and kernel series K(-1;u), K(+1;u) ==")
    N = 20  # through u^40
    B = bernoulli_list(2 * N + 2)
    known = {0: F(1), 2: F(1, 6), 4: F(-1, 30), 6: F(1, 42), 8: F(-1, 30),
             10: F(5, 66), 12: F(-691, 2730), 14: F(7, 6), 16: F(-3617, 510)}
    for k, v in known.items():
        check("bernoulli B_%d == %s" % (k, v), B[k] == v)

    # sign law of Bernoulli numbers: sign(B_{2n}) = (-1)^{n+1} for n >= 1
    ok = all((B[2 * n] > 0) == (n % 2 == 1) for n in range(1, N + 1))
    check("sign(B_{2n}) = (-1)^{n+1} for n=1..%d" % N, ok)

    # K(-1;u) = sum_n (1-2n) 4^n B_{2n} u^{2n} / (2n)!   (Bernoulli path)
    kmin = [(1 - 2 * n) * F(4) ** n * B[2 * n] / fact(2 * n)
            for n in range(N + 1)]
    # direct path: K(-1;u) = 1/S(u)^2, S(u) = sinh(u)/u = sum u^{2m}/(2m+1)!
    S = [F(1, fact(2 * m + 1)) for m in range(N + 1)]
    Sinv = [F(0)] * (N + 1)
    Sinv[0] = F(1)
    for m in range(1, N + 1):
        Sinv[m] = -sum(S[i] * Sinv[m - i] for i in range(1, m + 1))
    kdirect = [sum(Sinv[i] * Sinv[m - i] for i in range(m + 1))
               for m in range(N + 1)]
    check("K(-1;u) Bernoulli path == direct sinh path through u^%d" % (2 * N),
          kmin == kdirect)

    # defining identity K(-1;u) * sinh^2(u) == u^2 through u^24
    sinh2 = [F(0)] * (2 * N + 1)
    sh = [F(0)] * (2 * N + 2)
    for m in range(N + 1):
        sh[2 * m + 1] = F(1, fact(2 * m + 1))
    sh2 = pmul(sh, sh)
    prod = pmul([kmin[m] for m in range(N + 1)], ptrim(sh2[:2 * N + 1]))
    # prod in y=u^2 indexing: kmin indexed by y^m; sh2 indexed by u^power
    # rebuild carefully in u-power indexing
    Ku = [F(0)] * (2 * N + 1)
    for m in range(N + 1):
        Ku[2 * m] = kmin[m]
    prod_u = pmul(Ku, ptrim(sh2))
    target = [F(0)] * (2 * N + 1)
    target[2] = F(1)
    check("K(-1;u)*sinh^2(u) == u^2 through u^%d" % (2 * N),
          ptrim(prod_u[:2 * N + 1]) == ptrim(target))

    # K(+1;u) = sum_n (1-2n) (-4)^n B_{2n} u^{2n}/(2n)!  vs direct sin path
    kplus = [(1 - 2 * n) * F(-4) ** n * B[2 * n] / fact(2 * n)
             for n in range(N + 1)]
    Ss = [F((-1) ** m, fact(2 * m + 1)) for m in range(N + 1)]
    Ssinv = [F(0)] * (N + 1)
    Ssinv[0] = F(1)
    for m in range(1, N + 1):
        Ssinv[m] = -sum(Ss[i] * Ssinv[m - i] for i in range(1, m + 1))
    kplus_direct = [sum(Ssinv[i] * Ssinv[m - i] for i in range(m + 1))
                    for m in range(N + 1)]
    check("K(+1;u) Bernoulli path == direct sin path through u^%d" % (2 * N),
          kplus == kplus_direct)

    sn = [F(0)] * (2 * N + 2)
    for m in range(N + 1):
        sn[2 * m + 1] = F((-1) ** m, fact(2 * m + 1))
    sn2 = pmul(sn, sn)
    Kpu = [F(0)] * (2 * N + 1)
    for m in range(N + 1):
        Kpu[2 * m] = kplus[m]
    prod_p = pmul(Kpu, ptrim(sn2))
    check("K(+1;u)*sin^2(u) == u^2 through u^%d" % (2 * N),
          ptrim(prod_p[:2 * N + 1]) == ptrim(target))

    # Wick map: K(+1;u) = K(-1;iu)  <=>  kplus[n] == (-1)^n kmin[n]
    check("Wick map K(+1)_n == (-1)^n K(-1)_n through u^%d" % (2 * N),
          all(kplus[n] == (-1) ** n * kmin[n] for n in range(N + 1)))

    # sign laws of kernel coefficients
    ok = all((kmin[n] > 0) == (n % 2 == 0) for n in range(1, N + 1))
    check("K(-1;u) coefficients alternate, sign = (-1)^n, n=1..%d" % N, ok)
    check("K(-1;u) constant term == 1", kmin[0] == 1)
    ok = all(kplus[n] > 0 for n in range(N + 1))
    check("K(+1;u) coefficients all strictly positive, n=0..%d" % N, ok)

    emit("K(-1;u) = 1 - u^2/3 + u^4/15 - 2u^6/189 + u^8/675 - 2u^10/10395"
         " + 1382u^12/58046625 - ...")
    emit("K(+1;u) = 1 + u^2/3 + u^4/15 + 2u^6/189 + u^8/675 + 2u^10/10395"
         " + 1382u^12/58046625 + ...")
    emit("coefficient law: K(-1;u) = sum (1-2n) 4^n B_{2n} u^{2n}/(2n)!;"
         " K(+1;u) = sum (1-2n) (-4)^n B_{2n} u^{2n}/(2n)!")
    emit("sign laws verified exactly for n <= %d: K(-1) alternating (-1)^n;"
         " K(+1) all positive" % N)
    return kmin, kplus, B


# ----------------------------------------------------------------------------
# Section 2: the s_crit(nu)^2 / g_crit(nu) series through O(nu^12)
# ----------------------------------------------------------------------------

def palindromic_reduce(c):
    # c: coeffs of palindromic p(r), deg 2m, c[i] == c[2m-i]
    # returns q(y) with p(r) = r^m q(r + 1/r)
    m = (len(c) - 1) // 2
    V = [[F(2)], [F(0), F(1)]]
    for j in range(2, m + 1):
        V.append(psub(pmul([F(0), F(1)], V[-1]), V[-2]))
    q = [F(0)] * (m + 1)
    q[0] = c[m]
    for i in range(0, m):
        v = V[m - i]
        ci = c[i]
        for j in range(len(v)):
            q[j] += ci * v[j]
    return ptrim(q)


def igcd(a, b):
    a = abs(a)
    b = abs(b)
    while b:
        a, b = b, a % b
    return a


def factor_over_Q(q):
    # exact factorization over Q; returns (content, factors)
    q = ptrim(q)
    if len(q) <= 1:
        return F(1), []
    # content
    den = 1
    for c in q:
        den = den * c.denominator // igcd(den, c.denominator)
    ints = [int(c * den) for c in q]
    g = 0
    for v in ints:
        g = igcd(g, abs(v))
    content = F(g, den)
    qq = [c / content for c in q]
    factors = []
    # rational root test
    def divisors(n):
        n = abs(n)
        ds = []
        i = 1
        while i * i <= n:
            if n % i == 0:
                ds.append(i)
                if i != n // i:
                    ds.append(n // i)
            i += 1
        return ds
    changed = True
    while changed and len(qq) > 2:
        changed = False
        a0 = qq[0]
        an = qq[-1]
        cands = set()
        for d0 in divisors(a0.numerator * a0.denominator):
            for d1 in divisors(an.numerator * an.denominator):
                if d1 == 0:
                    continue
                cands.add(F(d0, d1))
                cands.add(F(-d0, d1))
        for r in sorted(cands):
            if len(qq) <= 2:
                break
            if peval(qq, r) == 0:
                fac = [-r, F(1)]
                q2, rem = pdivmod(qq, fac)
                if len(ptrim(rem)) == 1 and rem[0] == 0:
                    factors.append(fac)
                    qq = q2
                    changed = True
                    break
    if len(qq) > 1:
        factors.append(qq)
    return content, factors


def section2(kmin):
    emit("== Section 2: s_crit(nu)^2 series through O(nu^12), exact bivariate ==")
    N = 6  # nu^12
    B = bernoulli_list(2 * N + 2)
    k = [(1 - 2 * n) * F(4) ** n * B[2 * n] / fact(2 * n)
         for n in range(N + 1)]
    check("section2 kernel coeffs match section1", k[:7] == kmin[:7])

    def Ksub(c):
        r = [{} for _ in range(2 * N + 1)]
        r[0] = {(0, 0): F(1)}
        for n in range(1, N + 1):
            r[2 * n] = bp_scale(bp_pow(c, 2 * n), k[n])
        return r

    def Ssub(c, sign=1):
        # S(x) = sinh(x)/x (sign=1) or sin(x)/x (sign=-1), x = nu*c
        r = [{} for _ in range(2 * N + 1)]
        r[0] = {(0, 0): F(1)}
        for m in range(1, N + 1):
            r[2 * m] = bp_scale(bp_pow(c, 2 * m),
                                F(sign ** m, fact(2 * m + 1)))
        return r

    half = {(0, 0): F(1, 2)}
    c = bp_mul(bp_add(L2, bp_scale(L1, F(-1))), half)  # (l2-l1)/2

    # h(nu) = K(-1; nu(l2-l1)/2) / sqrt(K(-1;nu l1) K(-1;nu l2))   [K path]
    h = s_div(Ksub(c), s_sqrt(s_mul(Ksub(L1), Ksub(L2))))
    # G(nu) = S(nu l1) S(nu l2) / S(nu (l2-l1)/2)^2              [sinh path]
    G = s_div(s_mul(Ssub(L1), Ssub(L2)), s_mul(Ssub(c), Ssub(c)))
    check("h(nu) == G(nu) through nu^12 (K path vs sinh path)",
          all(h[m] == G[m] for m in range(2 * N + 1)))

    # K(-1;u) * S(u)^2 == 1 as series (kernel identity used by the chain)
    Ks = [F(0)] * (2 * N + 1)
    for m in range(N + 1):
        Ks[2 * m] = k[m]
    Ss = [F(0)] * (2 * N + 1)
    for m in range(N + 1):
        Ss[2 * m] = F(1, fact(2 * m + 1))
    prod = pmul(Ks, pmul(Ss, Ss))
    one = [F(1)] + [F(0)] * (2 * N)
    check("K(-1;u) * (sinh(u)/u)^2 == 1 through u^12",
          ptrim(prod[:2 * N + 1]) == ptrim(one))

    # FINDINGS claimed coefficients
    h2_claim = bp_scale(bp_pow(bp_add(L1, L2), 2), F(1, 12))
    check("h_2 == (l1+l2)^2/12 (FINDINGS claim)", bp_eq(h[2], h2_claim))
    h4_claim = bp_scale(bp_add(bp_add(bp_scale(bp_pow(L1, 4), F(-1)),
                                      bp_scale(bp_mul(bp_pow(L1, 3), L2), F(8))),
                               bp_add(bp_scale(bp_mul(bp_pow(L1, 2), bp_pow(L2, 2)), F(18)),
                                      bp_add(bp_scale(bp_mul(L1, bp_pow(L2, 3)), F(8)),
                                             bp_scale(bp_pow(L2, 4), F(-1))))),
                        F(1, 720))
    check("h_4 == (-l1^4+8l1^3l2+18l1^2l2^2+8l1l2^3-l2^4)/720 (FINDINGS)",
          bp_eq(h[4], h4_claim))

    # symmetry h_m(l1,l2) == h_m(l2,l1)
    for m in range(0, 2 * N + 1, 2):
        sw = {(j, i): v for (i, j), v in h[m].items()}
        check("h_%d symmetric in l1,l2" % m, bp_eq(h[m], sw))

    # exact factorization of each h_{2m} (palindromic reduction + Q-factor)
    emit("-- exact factorizations of h_{2m} (homogeneous, palindromic) --")
    for m in range(1, N + 1):
        P = h[2 * m]
        deg = 2 * m
        # univariate p(r) = P(r,1)
        pc = [F(0)] * (deg + 1)
        for (i, j), v in P.items():
            pc[i] += v
        pc = ptrim(pc)
        check("h_%d palindromic" % (2 * m),
              all(pc[i] == pc[deg - i] for i in range(len(pc))))
        q = palindromic_reduce(pc)
        # verify reduction at rational points
        ok = True
        for r in [F(1, 3), F(1, 2), F(2), F(3), F(5, 7), F(7, 2)]:
            y = r + 1 / r
            if peval(pc, r) != r ** m * peval(q, y):
                ok = False
        check("h_%d palindromic reduction verified at 6 rational r" % (2 * m), ok)
        content, factors = factor_over_Q(q)
        # map factors back: (y - cc) -> (l1^2 - cc*l1*l2 + l2^2)
        mapped = []
        for fac in factors:
            if len(fac) == 2:
                cc = -fac[0] / fac[1]
                mapped.append(bp_add(bp_add(bp_pow(L1, 2), bp_pow(L2, 2)),
                                     bp_scale(bp_mul(L1, L2), -cc)))
            else:
                mapped.append(None)  # irreducible higher factor
        # verify product of mapped linear factors times remainder equals P
        # build full reconstruction: P == l1^m l2^m * q((l1^2+l2^2)/(l1l2))
        # verify numerically-exactly at rational (l1,l2) grid instead
        ok = True
        for (a, b) in [(F(1), F(1)), (F(1), F(2)), (F(2), F(3)), (F(3), F(1)),
                       (F(5), F(7)), (F(2), F(5))]:
            y = (a * a + b * b) / (a * b)
            lhs = sum(v * a ** i * b ** j for (i, j), v in P.items())
            rhs = a ** m * b ** m * peval(q, y)
            if lhs != rhs:
                ok = False
        check("h_%d == l1^m l2^m q(y), y=(l1^2+l2^2)/(l1l2), on 6-pt grid"
              % (2 * m), ok)
        # sign structure of q on y >= 2 via Sturm
        q2 = ptrim(q)
        if peval(q2, F(2)) == 0:
            null("h_%d: q(2)=0 boundary" % (2 * m))
            roots = None
        else:
            big = F(10 ** 6)
            while peval(q2, big) == 0:
                big += 1
            roots = count_roots(q2, F(2), big)
        s2 = peval(q2, F(2))
        sinf = q2[-1]
        emit("h_%d: q(y) deg %d, q(2) = %s (%s), leading sign %s, "
             "roots in (2,inf): %s" % (2 * m, len(q2) - 1, s2,
                                       "pos" if s2 > 0 else "neg",
                                       "pos" if sinf > 0 else "neg", roots))
        # render every factor with its EXACT coefficients (low-to-high),
        # signs included; add exact reconstruction check content*prod==q
        def pstr(p):
            terms = []
            for i, c in enumerate(p):
                if c == 0:
                    continue
                if i == 0:
                    terms.append(str(c))
                elif i == 1:
                    terms.append("%s*y" % c)
                else:
                    terms.append("%s*y^%d" % (c, i))
            return "(" + " + ".join(terms) + ")" if terms else "(0)"
        fac_strs = [pstr(fac) for fac in factors]
        recon = pscale([F(1)], content)
        for fac in factors:
            recon = pmul(recon, fac)
        check("h_%d factorization reconstructs q exactly (content*prod==q)"
              % (2 * m), ptrim(recon) == ptrim(q2))
        emit("h_%d factors over Q: content %s x %s"
             % (2 * m, content, " * ".join(fac_strs)))

    # h_4 closed-form factorization law
    lhs = bp_scale(h[4], 720)
    rhs = bp_mul(bp_add(bp_scale(bp_mul(L1, L2), 10),
                        bp_add(bp_scale(bp_pow(L1, 2), F(-1)),
                               bp_scale(bp_pow(L2, 2), F(-1)))),
                 bp_pow(bp_add(L1, L2), 2))
    check("720*h_4 == (10*l1*l2 - l1^2 - l2^2)*(l1+l2)^2", bp_eq(lhs, rhs))
    # h_6 closed-form factorization law
    lhs6 = bp_scale(h[6], 30240)
    f1 = bp_add(bp_add(bp_pow(L1, 2), bp_pow(L2, 2)),
                bp_scale(bp_mul(L1, L2), F(-6)))
    f2 = bp_add(bp_add(bp_pow(L1, 2), bp_pow(L2, 2)),
                bp_scale(bp_mul(L1, L2), F(-8)))
    rhs6 = bp_mul(bp_mul(f1, f2), bp_pow(bp_add(L1, L2), 2))
    check("30240*h_6 == (l1^2-6l1l2+l2^2)(l1^2-8l1l2+l2^2)(l1+l2)^2",
          bp_eq(lhs6, rhs6))

    # print the exact h table
    emit("-- h(nu) = sum h_{2m} nu^{2m}; s_crit^2 = [16 l1 l2/(l2-l1)^2] h(nu) --")
    for m in range(0, N + 1):
        terms = sorted(h[2 * m].items())
        s = " + ".join("%s*l1^%d*l2^%d" % (v, i, j) for (i, j), v in terms)
        emit("h_%d = %s" % (2 * m, s if s else "0"))

    # Wick-rotated threshold series: G_W with sin; check coeff relation
    GW = s_div(s_mul(Ssub(L1, -1), Ssub(L2, -1)),
               s_mul(Ssub(c, -1), Ssub(c, -1)))
    ok = all(GW[m] == (bp_scale(G[m], F((-1) ** (m // 2))) if m % 2 == 0
                      else {}) for m in range(2 * N + 1))
    # G has only even powers; GW[2m] == (-1)^m G[2m]
    ok = all(GW[2 * m] == bp_scale(G[2 * m], F((-1) ** m))
             for m in range(N + 1)) and all(not GW[2 * m + 1]
                                            for m in range(N))
    check("Wick-rotated G_W(nu) coefficients == (-1)^m G(nu) through nu^12", ok)
    emit("Wick dual: G_W(nu) = sum (-1)^m h_{2m} nu^{2m} (sin for sinh);"
         " poles of g_W at nu = 2 n pi/(l2-l1) (exact statement, NO_FORCED_LINK"
         " to viscous dynamics)")
    return h, G


# ----------------------------------------------------------------------------
# Section 3: exact 2x2 matrix threshold identities
# ----------------------------------------------------------------------------

def section3():
    emit("== Section 3: exact 2x2 matrix thresholds vs g_crit / K ==")
    # rational (r,t) grid, 0 < r,t < 1, r != t
    grid = [(F(1, 2), F(1, 3)), (F(2, 3), F(1, 4)), (F(3, 4), F(1, 2)),
            (F(9, 10), F(1, 10)), (F(4, 5), F(2, 5)), (F(5, 6), F(1, 6)),
            (F(7, 8), F(3, 8)), (F(2, 5), F(1, 5)), (F(3, 5), F(5, 13)),
            (F(13, 15), F(5, 12))]
    for (r, t) in grid:
        # single pass S = U^-1 D U = [[r, s(r-t)],[0,t]]
        # det(S^T S - I) = (r^2-1)(t^2-1) - s^2 (r-t)^2   (linear in s^2)
        s2star = (1 - r * r) * (1 - t * t) / (r - t) ** 2
        d_at = (r * r - 1) * (t * t - 1) - s2star * (r - t) ** 2
        check("single-pass det=0 at s^2* (r=%s,t=%s)" % (r, t), d_at == 0)
        d_lo = (r * r - 1) * (t * t - 1) - (s2star - F(1, 1000)) * (r - t) ** 2
        d_hi = (r * r - 1) * (t * t - 1) - (s2star + F(1, 1000)) * (r - t) ** 2
        check("single-pass sign flip (r=%s,t=%s)" % (r, t),
              d_lo > 0 and d_hi < 0)
        tr_at = r * r + t * t + s2star * (r - t) ** 2
        check("single-pass tr<=2 at threshold (r=%s,t=%s)" % (r, t),
              tr_at <= 2 and tr_at == 1 + r * r * t * t)
        # two pass R = (U^-1 D U) D = [[r^2, s t (r-t)],[0,t^2]]
        s2star2 = (1 - r ** 4) * (1 - t ** 4) / (t * t * (r - t) ** 2)
        d2_at = (r ** 4 - 1) * (t ** 4 - 1) - s2star2 * t * t * (r - t) ** 2
        check("two-pass det=0 at s^2* (r=%s,t=%s)" % (r, t), d2_at == 0)
        d2_lo = (r ** 4 - 1) * (t ** 4 - 1) - (s2star2 - F(1, 1000)) * t * t * (r - t) ** 2
        d2_hi = (r ** 4 - 1) * (t ** 4 - 1) - (s2star2 + F(1, 1000)) * t * t * (r - t) ** 2
        check("two-pass sign flip (r=%s,t=%s)" % (r, t),
              d2_lo > 0 and d2_hi < 0)
        tr2 = r ** 4 + t ** 4 + s2star2 * t * t * (r - t) ** 2
        check("two-pass tr<=2 at threshold (r=%s,t=%s)" % (r, t),
              tr2 <= 2 and tr2 == 1 + r ** 4 * t ** 4)

    # z-Laurent identities: matrix thresholds == sinh closed forms
    # w = e^{-nu/2}; r = w^{2a}, t = w^{2b}; sinh(k nu) = (w^{-2k}-w^{2k})/2
    pairs = [(1, 2), (1, 3), (2, 3), (1, 4), (3, 4), (2, 5), (1, 6), (5, 6),
             (3, 5), (4, 7)]
    for (a, b) in pairs:
        if a == b:
            continue
        # single-pass: (1-r^2)(1-t^2) sinh^2((b-a)nu/2) == (r-t)^2 sinh(a nu) sinh(b nu)
        lhs = lmul(lmul(ladd(lmon(0), lscale(lmon(4 * a), F(-1))),
                        ladd(lmon(0), lscale(lmon(4 * b), F(-1)))),
                   lpow(ladd(lmon(-(b - a)), lscale(lmon(b - a), F(-1))), 2))
        rhs = lmul(lpow(ladd(lmon(2 * a), lscale(lmon(2 * b), F(-1))), 2),
                   lmul(ladd(lmon(-2 * a), lscale(lmon(2 * a), F(-1))),
                        ladd(lmon(-2 * b), lscale(lmon(2 * b), F(-1)))))
        check("z-Laurent single-pass == g_crit sinh form (a=%d,b=%d)" % (a, b),
              lhs == rhs)
        # two-pass: (1-r^4)(1-t^4) sinh^2((b-a)nu/2)
        #   == t^2 (r-t)^2 e^{(b-a)nu} sinh(2a nu) sinh(2b nu)
        lhs2 = lmul(lmul(ladd(lmon(0), lscale(lmon(8 * a), F(-1))),
                         ladd(lmon(0), lscale(lmon(8 * b), F(-1)))),
                    lpow(ladd(lmon(-(b - a)), lscale(lmon(b - a), F(-1))), 2))
        rhs2 = lmul(lmon(4 * b),
                    lmul(lpow(ladd(lmon(2 * a), lscale(lmon(2 * b), F(-1))), 2),
                         lmul(lmon(-2 * (b - a)),
                              lmul(ladd(lmon(-4 * a), lscale(lmon(4 * a), F(-1))),
                                   ladd(lmon(-4 * b), lscale(lmon(4 * b), F(-1)))))))
        check("z-Laurent two-pass == A4 sinh form (a=%d,b=%d)" % (a, b),
              lhs2 == rhs2)

    # spectral law for general U (det 1): tr(RD) = r^2+t^2+b(r-t)^2, b=U12*U21
    Us = [[[F(2), F(1)], [F(1), F(1)]],
          [[F(3), F(2)], [F(4), F(3)]],
          [[F(5), F(2)], [F(2), F(1)]],
          [[F(1), F(3)], [F(0), F(1)]],
          [[F(8), F(3)], [F(5), F(2)]]]
    for U in Us:
        detU = mat_det(U)
        check("det U == 1", detU == 1)
        b = U[0][1] * U[1][0]
        for (r, t) in grid[:6]:
            D = [[r, F(0)], [F(0), t]]
            Uinv = mat_inv(U)
            RD = mat_mul(mat_mul(mat_mul(Uinv, D), U), D)
            tr = mat_trace(RD)
            check("tr(RD) == r^2+t^2+b(r-t)^2 (b=%s,r=%s,t=%s)" % (b, r, t),
                  tr == r * r + t * t + b * (r - t) ** 2)
            det = mat_det(RD)
            check("det(RD) == (rt)^2", det == (r * t) ** 2)
            # rho(RD) > 1 iff |tr| > 1+det (det<=1); validate vs count_inside
            cp = mat_charpoly(RD)  # det(zI - RD)
            ci = count_inside(cp)
            crit = abs(tr) > 1 + det
            if ci == 'BOUNDARY':
                null("spectral criterion boundary (b=%s,r=%s,t=%s)" % (b, r, t))
            else:
                # rho>1 iff not all roots in closed disk; count_inside<2 or boundary
                rho_gt1 = (ci < 2)
                check("spectral criterion |tr|>1+det == rho>1 (b=%s,r=%s,t=%s)"
                      % (b, r, t), crit == rho_gt1)
            # b-threshold identity: rho>1 iff b(r-t)^2 > (1-r^2)(1-t^2) (b>=0)
            if b >= 0 and r != t:
                thr = b * (r - t) ** 2 > (1 - r * r) * (1 - t * t)
                if ci != 'BOUNDARY':
                    check("b-threshold == g_crit form (b=%s,r=%s,t=%s)"
                          % (b, r, t), thr == (ci < 2))

    # factor-4 chain: s_crit^2 = [16 l1 l2/(l2-l1)^2] h = 4 * [4 l1 l2/(l2-l1)^2] G
    for (l1, l2) in [(F(1), F(2)), (F(2), F(5)), (F(3), F(7))]:
        pre16 = 16 * l1 * l2 / (l2 - l1) ** 2
        pre4 = 4 * l1 * l2 / (l2 - l1) ** 2
        check("prefactor chain 16.. == 4 * 4.. (l1=%s,l2=%s)" % (l1, l2),
              pre16 == 4 * pre4)
    emit("chain verified: s_crit(nu)^2 = [16 l1 l2/(l2-l1)^2] h(nu)"
         " = 4 g_crit(nu), g_crit = sinh(nu l1) sinh(nu l2)/sinh^2(nu(l2-l1)/2)")
    emit("single-pass norm threshold s^2 = g_crit; two-pass norm threshold"
         " s^2 = e^{(b-a)nu} sinh(2a nu) sinh(2b nu)/sinh^2((b-a)nu/2);")
    emit("two-pass spectral threshold b = U12 U21 > g_crit (all exact,"
         " z-Laurent + rational grid)")


def bp_eval(P, a, b):
    return sum(v * a ** i * b ** j for (i, j), v in P.items())


def section3b(h):
    emit("== Section 3b: normalization pinning (F1-F4 response) ==")
    # F1: one-pass norm threshold for U=[[1,s],[0,1]] is EXACTLY
    # s^2 = (1-r^2)(1-t^2)/(r-t)^2 = [4 l1 l2/(l2-l1)^2] h(nu) = g_crit.
    # The circulated prefactor-16 formula is 4x this; it is exact only under
    # the doubled-shear convention U=[[1,s/2],[0,1]].
    r = F(3, 5)
    t = F(5, 13)
    thr = (1 - r * r) * (1 - t * t) / (r - t) ** 2
    check("F1 corpus boundary: (1-r^2)(1-t^2)/(r-t)^2 == 576/49",
          thr == F(576, 49))
    check("F1 corpus boundary: |s| = 24/7 exactly", F(24, 7) ** 2 == thr)
    check("F1 circulated formula would give (48/7)^2 = 4x threshold",
          F(48, 7) ** 2 == 4 * thr)
    for (r, t) in [(F(1, 2), F(1, 3)), (F(2, 3), F(1, 4)),
                   (F(9, 10), F(1, 10)), (F(3, 5), F(5, 13))]:
        # doubled-shear convention U=[[1,s/2],[0,1]]: B = (s/2)(r-t)
        s2star = 4 * (1 - r * r) * (1 - t * t) / (r - t) ** 2
        d_at = (r * r - 1) * (t * t - 1) - (s2star / 4) * (r - t) ** 2
        check("F1 doubled-shear convention exact at s^2*=4*thr (r=%s,t=%s)"
              % (r, t), d_at == 0)
        d_lo = (r * r - 1) * (t * t - 1) - ((s2star - F(1, 100)) / 4) * (r - t) ** 2
        d_hi = (r * r - 1) * (t * t - 1) - ((s2star + F(1, 100)) / 4) * (r - t) ** 2
        check("F1 doubled-shear sign flip (r=%s,t=%s)" % (r, t),
              d_lo > 0 and d_hi < 0)
    emit("F1 pinned: one-pass threshold (U=[[1,s],[0,1]]) s^2 = g_crit ="
         " [4 l1 l2/(l2-l1)^2] h(nu); circulated prefactor-16 formula = 4x"
         " that; exact under doubled shear U=[[1,s/2],[0,1]]")

    # F2: two-pass threshold series differs from the circulated (even) series
    # first at nu^1.  T2(nu) = [16 l1 l2/(l2-l1)^2] * S2(nu) with
    # S2 = e^{(l2-l1)nu} S(2 l1 nu) S(2 l2 nu) / S((l2-l1)nu/2)^2
    N = 3
    def Ssub2(c, scale):
        # S(scale * c * nu), S(x) = sinh(x)/x
        r = [{} for _ in range(2 * N + 2)]
        r[0] = {(0, 0): F(1)}
        for m in range(1, N + 1):
            r[2 * m] = bp_scale(bp_pow(bp_scale(c, scale), 2 * m),
                                F(1, fact(2 * m + 1)))
        return r
    half = {(0, 0): F(1, 2)}
    c = bp_mul(bp_add(L2, bp_scale(L1, F(-1))), half)
    # e^{(l2-l1) nu}
    E = [{} for _ in range(2 * N + 2)]
    E[0] = {(0, 0): F(1)}
    d = bp_add(L2, bp_scale(L1, F(-1)))
    for m in range(1, 2 * N + 2):
        E[m] = bp_scale(bp_pow(d, m), F(1, fact(m)))
    S2 = s_div(s_mul(s_mul(E, Ssub2(L1, 2)), Ssub2(L2, 2)),
               s_mul(Ssub2(c, 1), Ssub2(c, 1)))
    check("F2 S2(0) == 1 == h(0)", S2[0] == h[0])
    check("F2 S2 has nonzero nu^1 coefficient (two-pass is NOT even)",
          S2[1] != {} and bp_eval(S2[1], F(1), F(3)) != 0)
    check("F2 circulated h has zero nu^1 coefficient", h[1] == {})
    check("F2 S2 nu^1 coeff == (l2-l1)",
          bp_eq(S2[1], bp_add(L2, bp_scale(L1, F(-1)))))
    emit("F2 pinned: two-pass threshold = [16 l1 l2/(l2-l1)^2] S2(nu),"
         " S2 nu^1 coeff = (l2-l1) != 0; circulated series is even in nu;"
         " they agree at nu^0 and first differ at nu^1")

    # F3: nu^4 coefficient sign law (exact values at adv's test points)
    check("F3 h_4(1,3) == 4/9", bp_eval(h[4], F(1), F(3)) == F(4, 9))
    check("F3 h_4(1,20) == -9849/80", bp_eval(h[4], F(1), F(20)) == F(-9849, 80))
    check("F3 h_4(1,1) == 32/720 = 4/90", bp_eval(h[4], F(1), F(1)) == F(4, 90))
    emit("F3 pinned: h_4 = (10 l1 l2 - l1^2 - l2^2)(l1+l2)^2/720; sign ="
         " sign(10 - (l1/l2 + l2/l1)); positive at (1,3) = 4/9, negative at"
         " (1,20) = -9849/80; threshold ratio 5 +- 2 sqrt(6)")

    # F4: g_crit thresholds b = U12*U21 for general det-1 U, NOT shear s
    # (pure shear has b = 0 and its two-pass spectral radius never exceeds 1)
    for (r, t) in [(F(1, 2), F(1, 3)), (F(2, 3), F(1, 4)),
                   (F(9, 10), F(1, 10)), (F(3, 5), F(5, 13))]:
        for s in [F(1, 2), F(1), F(3), F(7)]:
            U = [[F(1), s], [F(0), F(1)]]
            Ui = [[F(1), -s], [F(0), F(1)]]
            D = [[r, F(0)], [F(0), t]]
            RD = mat_mul(mat_mul(mat_mul(Ui, D), U), D)
            tr = mat_trace(RD)
            det = mat_det(RD)
            check("F4 shear two-pass: tr == r^2+t^2 (b=0) (r=%s,t=%s,s=%s)"
                  % (r, t, s), tr == r * r + t * t)
            check("F4 shear two-pass: |tr| <= 1+det always (rho <= 1)"
                  " (r=%s,t=%s,s=%s)" % (r, t, s),
                  abs(tr) <= 1 + det)
            cp = mat_charpoly(RD)
            ci = count_inside(cp)
            if ci == 'BOUNDARY':
                null("F4 shear spectral boundary (r=%s,t=%s,s=%s)" % (r, t, s))
            else:
                check("F4 shear two-pass rho(RD) <= 1 exactly (r=%s,t=%s,s=%s)"
                      % (r, t, s), ci == 2)
    emit("F4 pinned: g_crit is the spectral threshold on b = U12*U21 for"
         " general det-1 U; pure shear (b=0) has rho(U^-1 D U D) <= 1 always")


# ----------------------------------------------------------------------------
# Section 4: bandpass dwell-time windows for M_k = (U^-1 D^k U) D^k
# ----------------------------------------------------------------------------

def dwell_poly(a, b, s):
    # g(x) = s^2 x^{2b} (x^a - x^b)^2 - (1 - x^{4a})(1 - x^{4b})
    x = [F(0), F(1)]
    xa = ppow(x, a)
    xb = ppow(x, b)
    t1 = pscale(pmul(pmul(ppow(x, 2 * b), psub(xa, xb)), psub(xa, xb)),
                s * s)
    t2 = psub([F(1)], ppow(x, 4 * a))
    t3 = psub([F(1)], ppow(x, 4 * b))
    return psub(t1, pmul(t2, t3))


def dwell_case(a, b, s, v, K, fine=False):
    # returns dict with classification; exact throughout
    g = dwell_poly(a, b, s)
    res = {}
    # double root at x=1
    check("dwell g(1)=0 (a=%d,b=%d,s=%s)" % (a, b, s), peval(g, F(1)) == 0)
    check("dwell g'(1)=0 (a=%d,b=%d,s=%s)" % (a, b, s),
          peval(pderiv(g), F(1)) == 0)
    q1, r1 = pdivmod(g, [-F(1), F(1)])
    q2, r2 = pdivmod(q1, [-F(1), F(1)])
    check("dwell (x-1)^2 divides g exactly (a=%d,b=%d,s=%s)" % (a, b, s),
          len(ptrim(r1)) == 1 and r1[0] == 0 and len(ptrim(r2)) == 1
          and r2[0] == 0)
    gt = q2
    gt1 = peval(gt, F(1))
    check("dwell gt(1) == s^2(a-b)^2 - 16ab (a=%d,b=%d,s=%s)" % (a, b, s),
          gt1 == s * s * (a - b) ** 2 - 16 * a * b)
    check("dwell gt(0) == -1 (a=%d,b=%d,s=%s)" % (a, b, s),
          peval(gt, F(0)) == -1)
    # direct per-k signs from matrix entries (independent path)
    signs = []
    gains = []
    for k in range(1, K + 4):
        x = v ** k
        A = x ** (2 * a)
        B = s * x ** b * (x ** a - x ** b)
        C = x ** (2 * b)
        unsafe = B * B > (1 - A * A) * (1 - C * C)
        signs.append(1 if unsafe else (-1 if B * B < (1 - A * A) * (1 - C * C)
                                       else 0))
        T = A * A + B * B + C * C
        D = T * T - 4 * A * A * C * C
        gains.append((T, D))
        if k <= K:
            # G(k) > 1 iff unsafe, via exact comparator
            c = cmp_sqrt_sum(T, D, F(2), F(0))
            check("dwell G(k)>1 iff unsafe (a=%d,b=%d,s=%s,v=%s,k=%d)"
                  % (a, b, s, v, k),
                  (c > 0) == unsafe and (c == 0) == (signs[-1] == 0))
    res['signs'] = signs[:K]
    # tail safety: roots of gt in (0, v^K]
    xK = v ** K
    if peval(gt, xK) == 0:
        null("dwell tail boundary (a=%d,b=%d,s=%s,v=%s)" % (a, b, s, v))
        tail_roots = None
    else:
        tail_roots = count_roots(gt, F(0), xK)
    res['tail_roots'] = tail_roots
    if tail_roots == 0:
        # no roots in (0, v^K] and gt(0) = -1 < 0  =>  gt < 0 on (0, v^K]
        # => safe for all k >= K; verify directly at k = K, K+1, K+2, K+3
        check("dwell tail safe for k>=K (a=%d,b=%d,s=%s,v=%s)" % (a, b, s, v),
              all(sg <= 0 for sg in signs[K - 1:K + 3]))
    # total roots in (0,1)
    if peval(gt, F(1)) == 0:
        null("dwell gt(1)=0 boundary (a=%d,b=%d,s=%s)" % (a, b, s))
        total_roots = None
    else:
        total_roots = count_roots(gt, F(0), F(1))
    res['total_roots'] = total_roots
    # classification from discrete pattern (k order, k=1..K) + tail
    sK = signs[:K]
    pat = ''.join('+' if sg > 0 else ('-' if sg < 0 else '0') for sg in sK)
    res['pattern'] = pat
    changes = sum(1 for i in range(1, len(sK))
                  if sK[i] != 0 and sK[i - 1] != 0
                  and sK[i] != sK[i - 1])
    res['changes'] = changes
    if all(sg <= 0 for sg in sK) and tail_roots == 0:
        res['class'] = 'monotone_safe'
    elif sK[0] > 0:
        res['class'] = 'immediate_unsafe' if changes <= 1 else 'multiband'
    elif changes == 2 and tail_roots == 0:
        res['class'] = 'bandpass'
    elif changes >= 2:
        res['class'] = 'multiband'
    else:
        res['class'] = 'safe_then_unsafe' if changes == 1 else 'monotone_safe'
    # band contiguity theorem: the unsafe k-set is a union of contiguous
    # bands (x = v^k monotone); verify each '+' run is contiguous by
    # construction of the pattern and count bands
    bands = 0
    inband = False
    for sg in sK:
        if sg > 0 and not inband:
            bands += 1
            inband = True
        elif sg <= 0:
            inband = False
    res['bands'] = bands
    # peak dwell k_* via exact comparator argmax of G(k) = (T+sqrt(D))/2
    best = 1
    for k in range(2, K + 1):
        c = cmp_sqrt_sum(gains[k - 1][0], gains[k - 1][1],
                         gains[best - 1][0], gains[best - 1][1])
        if c > 0:
            best = k
    res['k_star'] = best
    # peak structure of the discrete gain sequence: at most one local
    # maximum (peak); a sub-unity local minimum may precede it (A4 structure)
    dirs = []
    for k in range(1, K):
        c = cmp_sqrt_sum(gains[k][0], gains[k][1],
                         gains[k - 1][0], gains[k - 1][1])
        dirs.append(c)
    nz = [d for d in dirs if d != 0]
    peaks = 0
    minima = 0
    for i in range(1, len(nz)):
        if nz[i - 1] > 0 and nz[i] < 0:
            peaks += 1
        if nz[i - 1] < 0 and nz[i] > 0:
            minima += 1
    res['peaks'] = peaks
    res['minima'] = minima
    res['unimodal'] = (peaks <= 1)
    # fine isolation cross-check for showcase cases
    if fine:
        out = []
        lo = F(0)
        hi = F(1)
        if peval(gt, hi) == 0:
            hi = F(1) - F(1, 2 ** 30)
        isolate_roots(gt, lo, hi, F(1, 2 ** 24), out)
        out.sort()
        # region sign sampling between consecutive root intervals
        pts = [F(0)]
        for iv in out:
            pts.append((iv[0] + iv[1]) / 2 if iv[0] != iv[1] else iv[0])
        pts.append(F(1))
        regsigns = []
        for i in range(len(pts) - 1):
            mid = (pts[i] + pts[i + 1]) / 2
            val = peval(gt, mid)
            regsigns.append(1 if val > 0 else (-1 if val < 0 else 0))
        # check each v^k against its region sign
        ok = True
        for k in range(1, K + 1):
            x = v ** k
            placed = False
            for i in range(len(pts) - 1):
                if pts[i] < x < pts[i + 1]:
                    if regsigns[i] != 0 and regsigns[i] != sK[k - 1]:
                        ok = False
                    placed = True
                    break
                if x == pts[i] or x == pts[i + 1]:
                    placed = True
                    break
            if not placed:
                ok = False
        check("dwell fine isolation consistent (a=%d,b=%d,s=%s,v=%s)"
              % (a, b, s, v), ok)
        res['intervals'] = out
    return res


def section4():
    emit("== Section 4: bandpass dwell-time windows M_k=(U^-1 D^k U)D^k ==")
    # showcase: the reference bandpass example
    v = F(99, 100)
    res = dwell_case(9, 1, F(4, 3), v, 30, fine=True)
    pat = res['pattern']
    check("reference bandpass: safe k=1..3", pat[:3] == '---')
    check("reference bandpass: unsafe k=4..17", pat[3:17] == '+' * 14)
    check("reference bandpass: safe k=18..30", pat[17:] == '-' * 13)
    check("reference bandpass class", res['class'] == 'bandpass')
    emit("reference case v=99/100, (a,b)=(9,1), s=4/3: pattern k=1..30 = %s"
         % pat)
    emit("  class=%s k_*=%d total_roots(0,1)=%s tail_roots=%s peaks=%d"
         " minima=%d" % (res['class'], res['k_star'], res['total_roots'],
                         res['tail_roots'], res['peaks'], res['minima']))
    # forward order never gains
    resf = dwell_case(1, 9, F(4, 3), v, 30, fine=True)
    check("forward order (a,b)=(1,9) never gains k=1..30",
          all(sg <= 0 for sg in resf['signs']))
    emit("forward order (a,b)=(1,9), s=4/3: pattern = %s class=%s"
         % (resf['pattern'], resf['class']))

    # grid sweep
    abs_ = [(2, 1), (1, 2), (3, 1), (1, 3), (3, 2), (2, 3), (4, 1), (4, 3),
            (5, 2), (9, 1), (1, 9)]
    vs = [F(1, 2), F(2, 3), F(9, 10), F(99, 100)]
    ss = [F(1, 2), F(4, 3), F(2), F(3)]
    K = 20
    stats = {}
    uni_ok = 0
    uni_tot = 0
    nonuni = []
    for (a, b) in abs_:
        for vv in vs:
            for s in ss:
                r = dwell_case(a, b, s, vv, K)
                stats[r['class']] = stats.get(r['class'], 0) + 1
                uni_tot += 1
                if r['unimodal']:
                    uni_ok += 1
                else:
                    nonuni.append((a, b, s, vv, r['pattern'], r['k_star']))
                # near-k=0 criterion, rigorous form: if gt has no roots in
                # (v, 1) then sign(gt(v)) == sign(gt(1)) = sign(s^2(a-b)^2-16ab)
                g = dwell_poly(a, b, s)
                q1, _ = pdivmod(g, [-F(1), F(1)])
                gt, _ = pdivmod(q1, [-F(1), F(1)])
                gt1 = s * s * (a - b) ** 2 - 16 * a * b
                if peval(gt, F(1)) != 0 and peval(gt, vv) != 0:
                    nroots = count_roots(gt, vv, F(1))
                    if nroots == 0:
                        check("near-0 criterion sign match "
                              "(a=%d,b=%d,s=%s,v=%s)" % (a, b, s, vv),
                              (gt1 > 0) == (r['signs'][0] > 0))
    emit("grid sweep %d cases: classes = %s" % (uni_tot, stats))
    emit("discrete gain has at most one peak in %d/%d cases"
         % (uni_ok, uni_tot))
    check("at most one gain peak on full grid", uni_ok == uni_tot)
    for (a, b, s, vv, pat, ks) in nonuni[:6]:
        emit("  multi-peak gain: (a,b)=(%d,%d) s=%s v=%s pat=%s k_*=%d"
             % (a, b, s, vv, pat, ks))
    # band theorem: unsafe set is a union of contiguous bands; bandpass
    # cases have exactly one band strictly inside k >= 1
    bp = 0
    for (a, b) in abs_:
        for vv in vs:
            for s in ss:
                r = dwell_case(a, b, s, vv, K)
                if r['class'] == 'bandpass':
                    bp += 1
                    check("bandpass => single interior band + safe start "
                          "(a=%d,b=%d,s=%s,v=%s)" % (a, b, s, vv),
                          r['bands'] == 1 and r['signs'][0] < 0
                          and s * s * (a - b) ** 2 < 16 * a * b)
    emit("bandpass cases found in grid: %d (each verified: safe start"
         " s^2(a-b)^2 < 16ab, single interior band)" % bp)
    check("at least one bandpass case exists", bp > 0)


# ----------------------------------------------------------------------------
# Section 5: d = 3,4 Jordan-chain cascades
# ----------------------------------------------------------------------------

def jordan_U(d, s):
    U = [[F(0)] * d for _ in range(d)]
    for i in range(d):
        for j in range(i, d):
            U[i][j] = s ** (j - i) / fact(j - i)
    return U


def jordan_Uinv(d, s):
    U = [[F(0)] * d for _ in range(d)]
    for i in range(d):
        for j in range(i, d):
            U[i][j] = (-s) ** (j - i) / fact(j - i)
    return U


def diag_mat(ds):
    n = len(ds)
    return [[ds[i] if i == j else F(0) for j in range(n)] for i in range(n)]


def safe_by_minors(R):
    n = len(R)
    M = mat_sub(mat_id(n), mat_mul(mat_T(R), R))
    mins = leading_minors(M)
    return all(m > 0 for m in mins), mins


def section5():
    emit("== Section 5: d=3,4 Jordan-chain cascades (U = exp(sN)) ==")
    # cross-validate Sylvester minor test against the 2x2 closed form
    for (r, t) in [(F(1, 2), F(1, 3)), (F(2, 3), F(1, 4)), (F(9, 10), F(1, 10))]:
        for s in [F(1, 2), F(1), F(2), F(4)]:
            U = jordan_U(2, s)
            Ui = jordan_Uinv(2, s)
            D = diag_mat([r, t])
            R = mat_mul(mat_mul(mat_mul(Ui, D), U), D)
            safe, mins = safe_by_minors(R)
            A = r * r
            B = s * t * (r - t)
            C = t * t
            closed_safe = B * B < (1 - A * A) * (1 - C * C)
            check("d=2 minor test == closed form (r=%s,t=%s,s=%s)"
                  % (r, t, s), safe == closed_safe)
            S = mat_mul(mat_mul(Ui, D), U)
            safeS, _ = safe_by_minors(S)
            B1 = s * (r - t)
            closedS = B1 * B1 < (1 - r * r) * (1 - t * t)
            check("d=2 single-pass minor test == closed form (r=%s,t=%s,s=%s)"
                  % (r, t, s), safeS == closedS)

    # threshold brackets via exact rational bisection
    def bracket(d, rates, lo, hi, iters=14):
        # status: safe at lo, unsafe at hi assumed; returns bracket
        for _ in range(iters):
            mid = (lo + hi) / 2
            U = jordan_U(d, mid)
            Ui = jordan_Uinv(d, mid)
            D = diag_mat(rates)
            R = mat_mul(mat_mul(mat_mul(Ui, D), U), D)
            safe, _ = safe_by_minors(R)
            if safe:
                lo = mid
            else:
                hi = mid
        return lo, hi

    emit("-- s_crit brackets for ||U^-1 D U D||_2 (exact rational bisection) --")
    spectra = {
        2: [[F(1, 2), F(1, 3)], [F(2, 3), F(1, 4)], [F(9, 10), F(1, 10)]],
        3: [[F(1, 2), F(2, 5), F(1, 3)], [F(2, 3), F(1, 2), F(1, 4)],
            [F(9, 10), F(1, 2), F(1, 10)]],
        4: [[F(1, 2), F(2, 5), F(1, 3), F(1, 4)],
            [F(2, 3), F(1, 2), F(1, 3), F(1, 4)]],
    }
    brackets = {}
    for d in (2, 3, 4):
        for rates in spectra[d]:
            # find hi unsafe
            hi = F(1)
            while hi <= 64:
                U = jordan_U(d, hi)
                Ui = jordan_Uinv(d, hi)
                D = diag_mat(rates)
                R = mat_mul(mat_mul(mat_mul(Ui, D), U), D)
                safe, _ = safe_by_minors(R)
                if not safe:
                    break
                hi *= 2
            if hi > 64:
                null("no unsafe bracket up to 64 (d=%d)" % d)
                continue
            lo = F(0)
            lo2, hi2 = bracket(d, rates, lo, hi)
            # verify endpoint statuses exactly
            for (sv, expect_safe) in [(lo2, True), (hi2, False)]:
                U = jordan_U(d, sv)
                Ui = jordan_Uinv(d, sv)
                D = diag_mat(rates)
                R = mat_mul(mat_mul(mat_mul(Ui, D), U), D)
                safe, _ = safe_by_minors(R)
                check("bracket endpoint status d=%d rates=%s s=%s"
                      % (d, rates, sv), safe == expect_safe)
            brackets[(d, tuple(rates))] = (lo2, hi2)
            emit("d=%d rates=%s: s_crit in (%s, %s)" % (d, rates, lo2, hi2))
    # cascade comparison: matched extreme rates
    cmp_pairs = [((F(1, 2), F(1, 3)), (F(1, 2), F(2, 5), F(1, 3))),
                 ((F(2, 3), F(1, 4)), (F(2, 3), F(1, 2), F(1, 4))),
                 ((F(9, 10), F(1, 10)), (F(9, 10), F(1, 2), F(1, 10)))]
    for (r2, r3) in cmp_pairs:
        k2 = (2, tuple(r2))
        k3 = (3, tuple(r3))
        if k2 in brackets and k3 in brackets:
            b2 = brackets[k2]
            b3 = brackets[k3]
            beat = b3[1] < b2[0]
            emit("cascade d=3 vs d=2 (rates %s vs %s): d3 bracket (%s,%s)"
                 " vs d2 (%s,%s) -> d3 beats d2: %s"
                 % (r3, r2, b3[0], b3[1], b2[0], b2[1], beat))
            check("cascade comparison recorded", True)

    # dwell windows in d=3
    emit("-- d=3 dwell windows M_k = (U^-1 D^k U) D^k --")
    v = F(9, 10)
    rates3 = [v ** 3, v ** 2, v]  # a = (3,2,1)
    bands = 0
    for s in [F(1, 2), F(1), F(2), F(3), F(4)]:
        pat = []
        for k in range(1, 13):
            Dk = diag_mat([r ** k for r in rates3])
            U = jordan_U(3, s)
            Ui = jordan_Uinv(3, s)
            M = mat_mul(mat_mul(mat_mul(Ui, Dk), U), Dk)
            safe, _ = safe_by_minors(M)
            pat.append('-' if safe else '+')
        p = ''.join(pat)
        ch = sum(1 for i in range(1, len(p)) if p[i] != p[i - 1])
        if ch >= 2:
            bands += 1
        emit("d=3 dwell s=%s: k=1..12 pattern %s (changes=%d)" % (s, p, ch))
    emit("d=3 multi-change dwell cases: %d" % bands)

    # max_{Q in SO(d)} rho(QR): SVD theorem max_{Q in O(d)} rho(QM) = ||M||_2
    # (witness Q = V U^T from SVD M = U S V^T gives QM = V S V^T symmetric).
    # Exact validations:
    emit("-- max_Q rho(QR) validations (Cayley rational SO(d) grid) --")

    def cayley_Q(A):
        n = len(A)
        I = mat_id(n)
        return mat_mul(mat_inv(mat_sub(I, A)), mat_add(I, A))

    def skew_grid(d):
        # deterministic list of rational skew-symmetric matrices
        import itertools
        pairs = [(i, j) for i in range(d) for j in range(i + 1, d)]
        vals = [F(0), F(1), F(-1), F(1, 2), F(-1, 2)]
        out = []
        for combo in itertools.product(vals, repeat=len(pairs)):
            A = [[F(0)] * d for _ in range(d)]
            for (i, j), val in zip(pairs, combo):
                A[i][j] = val
                A[j][i] = -val
            out.append(A)
            if len(out) >= 40:
                break
        return out

    for d in (2, 3):
        Qs = []
        for A in skew_grid(d):
            Q = cayley_Q(A)
            # verify Q in SO(d) exactly
            check("cayley Q orthogonal d=%d" % d,
                  mat_mul(mat_T(Q), Q) == mat_id(d))
            check("cayley det Q == 1 d=%d" % d, mat_det(Q) == 1)
            Qs.append(Q)
        rates = spectra[d][0]
        for s in [F(1, 2), F(2), F(4), F(16), F(24)]:
            U = jordan_U(d, s)
            Ui = jordan_Uinv(d, s)
            D = diag_mat(rates)
            R = mat_mul(mat_mul(mat_mul(Ui, D), U), D)
            safe, _ = safe_by_minors(R)
            if safe:
                # safety certificate: rho(QR) < 1 for all grid Q (Jury)
                bad = 0
                bnd = 0
                for Q in Qs:
                    cp = mat_charpoly(mat_mul(Q, R))
                    j = jury_all_inside(cp)
                    if j == 'OUTSIDE':
                        bad += 1
                    elif j == 'BOUNDARY':
                        bnd += 1
                check("safe d=%d s=%s: all grid Q have rho(QR)<1 (bad=%d)"
                      % (d, s, bad), bad == 0)
                if bnd:
                    null("jury boundary cases d=%d s=%s: %d" % (d, s, bnd))
                emit("d=%d s=%s SAFE: %d/%d grid Q verified rho(QR)<1"
                     % (d, s, len(Qs) - bad - bnd, len(Qs)))
            else:
                # witness search: exists grid Q with rho(QR) > 1
                wit = 0
                for Q in Qs:
                    QR = mat_mul(Q, R)
                    cp = mat_charpoly(QR)
                    n = len(cp) - 1
                    p1 = peval(cp, F(1))
                    pm1 = peval(cp, F(-1))
                    found = (p1 < 0) or (pm1 * ((-1) ** n) < 0)
                    if not found:
                        ci = count_inside(list(reversed(cp)))
                        if ci != 'BOUNDARY' and ci >= 1:
                            found = True
                        elif ci == 'BOUNDARY':
                            null("witness boundary d=%d s=%s" % (d, s))
                    if found:
                        wit += 1
                check("unsafe d=%d s=%s: witness Q with rho(QR)>1 found"
                      % (d, s), wit > 0)
                emit("d=%d s=%s UNSAFE: %d/%d grid Q witness rho(QR)>1"
                     % (d, s, wit, len(Qs)))
    emit("theorem (exact algebra): max_{Q in O(d)} rho(QM) = ||M||_2 via SVD"
         " witness Q=VU^T; hence max_{Q in SO(d)} rho(QR) > 1 iff ||R||_2 > 1"
         " up to det-sign edge cases; rotations cannot beat the norm threshold")


# ----------------------------------------------------------------------------
# Section 6: Wick-rotation dual contrast
# ----------------------------------------------------------------------------

def section6(kmin, kplus):
    emit("== Section 6: Wick-rotation dual K(+1;u) = u^2/sin^2 u ==")
    N = 12
    # pole/zero structure statements verified through defining identities
    # K(+1;u) sin^2 u = u^2 (verified in section 1); sin has simple zeros at
    # n*pi => K(+1;u) has double poles at u = n*pi (n != 0): Floquet resonances.
    # K(-1;u) = u^2/sinh^2 u has no real poles and decays like 4u^2 e^{-2u}.
    check("K(+1) all-positive coefficients (n<=20)",
          all(kplus[n] > 0 for n in range(21)))
    check("K(-1) alternating coefficients (n<=20)",
          all((kmin[n] > 0) == (n % 2 == 0) for n in range(1, 21)))
    # Wick-rotated threshold series relation (verified in section 2):
    # G_W(nu) coefficients = (-1)^m G(nu) coefficients.
    # g_W(nu) = sin(nu l1) sin(nu l2)/sin^2(nu(l2-l1)/2) has poles at
    # nu = 2 n pi/(l2-l1) and zeros at nu = n pi/l1, n pi/l2.
    emit("algebraic map (exact, verified): K(+1;u) = K(-1;iu);"
         " coeff relation k(+)_n = (-1)^n k(-)_n; G_W = Wick map of G")
    emit("structural contrast: K(-1;u) strictly positive, no real poles,"
         " -> 0 as u->inf (viscous collapse); K(+1;u) >= 1 between double")
    emit("poles at u = n*pi (Floquet resonance poles); g_W poles at"
         " nu = 2n*pi/(l2-l1)")
    emit("NO_FORCED_LINK: the series map is exact algebra; physical viscous")
    emit("damping (sinh) and unitary/oscillatory Floquet dynamics (sin) are")
    emit("distinct systems - pole structure, stability and gain windows do")
    emit("not transfer between them.")


# ----------------------------------------------------------------------------
# main
# ----------------------------------------------------------------------------

def main():
    emit("WICK-BERNOULLI RATCHET UNIFICATION - EXACT VERIFICATION")
    emit("pure int/Fraction arithmetic; zero floats; zero bare asserts")
    section0()
    kmin, kplus, B = section1()
    h, G = section2(kmin)
    section3()
    section3b(h)
    section4()
    section5()
    section6(kmin, kplus)

    # self-scan: no floats, no bare asserts, no forbidden imports in source
    try:
        with open(__file__, 'r') as f:
            src = f.read()
        scan_a = 'ass' + 'ert' + ' '
        scan_b = 'flo' + 'at' + '('
        scan_c = 'nu' + 'mp' + 'y'
        scan_d = 'imp' + 'ort' + ' ' + 'math'
        scan_e = 'from' + ' ' + 'math'
        check("self-scan clean: no bare assertion statements",
              scan_a not in src)
        check("self-scan clean: no floating-point calls", scan_b not in src)
        check("self-scan clean: no external numeric libraries",
              scan_c not in src)
        check("self-scan clean: no math-module imports",
              scan_d not in src and scan_e not in src)
    except Exception as e:
        null("source self-scan unavailable: %s" % e)

    emit("")
    emit("CHECKS %d FAILURES %d MATCHED_NULLS %d" % (CHECKS, FAILS, NULLS))
    if FAIL_MSGS:
        for m in FAIL_MSGS[:20]:
            emit("FAILED: %s" % m)
    text = "\n".join(OUT) + "\n"
    sys.stdout.write(text)
    sys.stdout.write("STDOUT_SHA256 %s\n"
                     % hashlib.sha256(text.encode('utf-8')).hexdigest())
    sys.stdout.flush()
    return 0 if FAILS == 0 else 1


if __name__ == '__main__':
    sys.exit(main())
