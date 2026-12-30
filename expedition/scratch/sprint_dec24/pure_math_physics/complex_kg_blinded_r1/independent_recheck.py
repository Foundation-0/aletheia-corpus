#!/usr/bin/env python3
"""Zero-shared-code exact re-verification of the complex/real Grothendieck package.

Integers and Fractions only.  No float, no assert statement, stdlib only.
Usage: python3 -I -B independent_recheck.py [snapshot_dir]
Written from the mathematics of the report and the raw certificate files, before
the audited verifier was opened.  Every failed test raises SystemExit(1).
"""
import gzip
import json
import os
import sys
from fractions import Fraction as Fr
from math import comb, factorial, gcd, isqrt

SNAP = sys.argv[1] if len(sys.argv) > 1 else os.path.join(
    os.path.expanduser("~"), ".cache/aletheia-snaps/complex_kg_blinded_r1")
CHECKS = [0]


def need(ok, what):
    CHECKS[0] += 1
    if ok is not True:
        print("FAILED:", what)
        raise SystemExit(1)


# ---------------------------------------------------------------- loading
def load(name):
    def pairs(p):
        d = {}
        for k, v in p:
            need(k not in d, "duplicate key " + k)
            d[k] = v
        return d

    def bad(tok):
        need(False, "non-integer literal " + tok)

    def walk(o):
        if type(o) is dict:
            for v in o.values():
                walk(v)
        elif type(o) is list:
            for v in o:
                walk(v)
        else:
            need(type(o) is int, "leaf type")
    with gzip.open(os.path.join(SNAP, "cert_" + name + ".json.gz"), "rt") as f:
        o = json.load(f, object_pairs_hook=pairs, parse_float=bad, parse_constant=bad)
    walk(o)
    return o


# ---------------------------------------------------------------- outward intervals
P = 360
ONE = 1 << P


def dn(x):
    x = Fr(x)
    return Fr((x.numerator << P) // x.denominator, ONE)


def up(x):
    return -dn(-Fr(x))


class Iv:
    __slots__ = ("a", "b")

    def __init__(s, a, b=None):
        s.a = dn(a)
        s.b = up(a if b is None else b)
        if s.a > s.b:
            need(False, "interval order")

    @staticmethod
    def of(x):
        return x if isinstance(x, Iv) else Iv(x)

    def __add__(s, o):
        o = Iv.of(o)
        return Iv(s.a + o.a, s.b + o.b)
    __radd__ = __add__

    def __neg__(s):
        return Iv(-s.b, -s.a)

    def __sub__(s, o):
        return s + (-Iv.of(o))

    def __rsub__(s, o):
        return Iv.of(o) - s

    def __mul__(s, o):
        o = Iv.of(o)
        q = (s.a * o.a, s.a * o.b, s.b * o.a, s.b * o.b)
        return Iv(min(q), max(q))
    __rmul__ = __mul__

    def inv(s):
        need(s.a > 0 or s.b < 0, "interval inverse")
        return Iv(1 / s.b, 1 / s.a)

    def __truediv__(s, o):
        return s * Iv.of(o).inv()

    def __rtruediv__(s, o):
        return Iv.of(o) * s.inv()


def isq(x):
    """sqrt interval"""
    x = Iv.of(x)
    need(x.a >= 0, "sqrt domain")
    lo = isqrt((x.a.numerator << (2 * P)) // x.a.denominator)
    t = -((-x.b.numerator << (2 * P)) // x.b.denominator)
    hi = isqrt(t) + 1
    return Iv(Fr(lo, ONE), Fr(hi, ONE))


def alt_atan_ratio(t2, terms):
    """atan(t)/t for t^2=t2 in [0,1): consecutive partial sums bracket"""
    s, pw = Fr(0), Fr(1)
    for k in range(terms):
        s += (-1) ** k * pw / (2 * k + 1)
        pw *= t2
    nxt = s + (-1) ** terms * pw / (2 * terms + 1)
    return Iv(min(s, nxt), max(s, nxt))


def atan_inv(m, terms):
    return alt_atan_ratio(Fr(1, m * m), terms) * Fr(1, m)


# Stormer: pi/4 = 6 atan(1/8) + 2 atan(1/57) + atan(1/239), checked with Gaussian integers
def gmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


g = (1, 0)
for base, e in (((8, 1), 6), ((57, 1), 2), ((239, 1), 1)):
    for _ in range(e):
        g = gmul(g, base)
need(g[0] == g[1] and g[0] > 0, "Stormer identity")   # angle < 6/8+2/57+1/239 < pi
PI = 4 * (6 * atan_inv(8, 64) + 2 * atan_inv(57, 34) + atan_inv(239, 26))
need(PI.b - PI.a < Fr(1, 10 ** 90), "pi width")
need(Fr(314159265358979, 10 ** 14) < PI.a and PI.b < Fr(314159265358980, 10 ** 14), "pi sanity")


def exp_neg(q):
    """exp(-q), 0<=q rational: halve, positive series for exp, geometric remainder, invert, square"""
    q = Fr(q)
    need(q >= 0, "exp domain")
    h = 0
    while q > Fr(1, 2):
        q /= 2
        h += 1
    s, t, k = Fr(0), Fr(1), 0
    while t > Fr(1, ONE >> 12):    # threshold above the rounding unit 2^-P, so this terminates
        s += t
        k += 1
        t = up(t * q / k)          # upper term; lower sum error accounted below
    slack = Fr(2 * k + 2, ONE)
    r = Iv(s - slack, s + 2 * t + slack).inv()
    for _ in range(h):
        r = r * r
    return r


# ---------------------------------------------------------------- polynomials (ascending Fractions)
def padd(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]


def pmul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        if x:
            for j, y in enumerate(q):
                r[i + j] += x * y
    return r


def pscale(c, p):
    return [c * x for x in p]


def peval(p, x):
    s = Fr(0)
    for c in reversed(p):
        s = s * x + c
    return s


def shift_scale(p, lo, w):
    r = [Fr(0)]
    for c in reversed(p):
        r = padd(pmul(r, [Fr(lo), Fr(w)]), [Fr(c)])
    return r


def to_int(v):
    m = 1
    for c in v:
        d = Fr(c).denominator
        m = m // gcd(m, d) * d
    return [int(Fr(c) * m) for c in v]


def poly_nonneg(p, lo, hi, depth=12):
    """p>=0 on [lo,hi] by Bernstein coefficients with de Casteljau bisection. returns leaves"""
    q = shift_scale(p, lo, Fr(hi) - Fr(lo))
    while len(q) > 1 and q[-1] == 0:
        q.pop()
    n = len(q) - 1
    b = [sum(q[k] * Fr(comb(i, k), comb(n, k)) for k in range(i + 1)) for i in range(n + 1)]
    stack, leaves = [(to_int(b), 0)], 0
    while stack:
        c, dep = stack.pop()
        if min(c) >= 0:
            leaves += 1
            continue
        if dep >= depth or c[0] < 0 or c[-1] < 0:
            return 0
        left, right, row = [c[0] << n], [c[-1] << n], c
        for k in range(1, n + 1):
            row = [row[i] + row[i + 1] for i in range(len(row) - 1)]
            left.append(row[0] << (n - k))
            right.append(row[-1] << (n - k))
        right.reverse()
        stack += [(left, dep + 1), (right, dep + 1)]
    return leaves


def psd2(a, b, c):
    return a >= 0 and c >= 0 and a * c - b * b >= 0


def positive_definite(M):
    """Sylvester's criterion with fraction-free Bareiss elimination on an integer matrix"""
    A = [r[:] for r in M]
    n, prev = len(A), 1
    for k in range(n):
        if A[k][k] <= 0:
            return False
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return True


def dec(x, digits):
    x = Fr(x)
    v = x.numerator * 10 ** digits // x.denominator
    return "%d.%0*d" % (v // 10 ** digits, digits, v % 10 ** digits)


def pair(p):
    need(len(p) == 2 and p[1] > 0, "fraction pair")
    return Fr(p[0], p[1])


# ---------------------------------------------------------------- complex certificates
Q = 460                      # working scale 2^-Q for radial tails


def sphere_tails(d, N, J):
    """T_j(x)=int_x^1 t^j (d-1)(1-t)^(d-2) dt at x=(i/N)^2, exact, from the antiderivative
    in powers of y=1-t:  t^j = sum (-1)^k C(j,k) y^k"""
    out = []
    for i in range(N + 1):
        num, den = N * N - i * i, N * N
        pw = [num ** (d - 1 + k) * den ** (J - k) for k in range(J + 1)]
        full = den ** (d - 1 + J)
        row = []
        for j in range(J + 1):
            s = Fr(0)
            for k in range(j + 1):
                s += Fr((-1) ** k * comb(j, k) * (d - 1) * pw[k], d - 1 + k)
            s /= full
            f = (s.numerator << Q) // s.denominator
            row.append((f, f if s.denominator == 1 else f + 1))
        out.append(row)
    return out


def gaussian_tails(N, J):
    """T_j(x)=int_x^inf t^j e^-t dt = j! e^-x sum_{k<=j} x^k/k! ; e^-x by a multiplicative chain"""
    dlt = Fr(81, N * N)
    st = exp_neg(dlt)
    st2 = exp_neg(2 * dlt)
    one = 1 << Q

    def fl(x):
        return (x.numerator << Q) // x.denominator
    el, eh = one, one
    sl, sh = fl(st.a), fl(st.b) + 1
    rl, rh = fl(st2.a), fl(st2.b) + 1
    out = []
    n2 = N * N
    for i in range(N):
        a = 81 * i * i           # x=a/n2
        # numerators S_j = j! sum x^k/k!  via S_j = j S_{j-1}+x^j, over n2^j
        row, S, pa, pd = [], 1, 1, 1
        row.append((el, eh))
        for j in range(1, J + 1):
            pa *= a
            pd *= n2
            S = j * S * n2 + pa
            row.append((S * el // pd, -((-S * eh) // pd)))
        out.append(row)
        el, eh = (el * sl) >> Q, ((eh * sh) >> Q) + 1
        sl, sh = (sl * rl) >> Q, ((sh * rh) >> Q) + 1
    out.append([(0, 0)] * (J + 1))
    # independent consistency of the chain at the last cut
    direct = exp_neg(Fr(81 * (N - 1) ** 2, n2))
    lo, hi = out[N - 1][0]
    need(Fr(lo, one) <= direct.b and direct.a <= Fr(hi, one), "exp chain")
    return out


def radial(d, N, K, params, weights):
    """returns U interval and the two arrays of inverse-weight moments"""
    lam = params[0]
    W = 10 ** 13
    need(len(weights) == N and len(params) == K + 1, "shape")
    need(min(weights) > lam > 0, "w > lambda > 0")
    J = 2 * K + 1
    T = sphere_tails(d, N, J) if d else gaussian_tails(N, J)
    cl = ch = 0
    M = {1: [[0, 0] for _ in range(J + 1)], -1: [[0, 0] for _ in range(J + 1)]}
    for i in range(N):
        r0, r1, w = T[i], T[i + 1], weights[i]
        for j in range(J + 1):
            lo = max(0, r0[j][0] - r1[j][1])
            hi = r0[j][1] - r1[j][0]
            if j == 0:
                cl += w * lo
                ch += w * hi
            for s in (1, -1):
                D = w + s * lam
                M[s][j][0] += lo * W // D
                M[s][j][1] += -((-hi * W) // D)
    sc = W << Q
    U = (Fr(cl, sc), Fr(ch, sc))
    mom = {s: [(Fr(a, 1 << Q), Fr(b, 1 << Q)) for a, b in M[s]] for s in M}
    # total-mass sanity: the undivided moments sum to 1 at j=0
    need(T[0][0][0] <= (1 << Q) <= T[0][0][1], "unit mass")
    return U, mom


def moment(d, a, b):
    """int x^b (1-x)^a dnu ; Gaussian d=0 (a must be 0)"""
    if d == 0:
        return Fr(factorial(b))
    return Fr((d - 1) * factorial(b) * factorial(a + d - 2), factorial(a + b + d - 1))


def ortho(d, a, b, n):
    """monic Gram-Schmidt for the weight x^b(1-x)^a dnu, degrees 0..n"""
    mm = [moment(d, a, b + k) for k in range(2 * n + 2)]

    def ip(p, q):
        return sum((x * y * mm[i + j] for i, x in enumerate(p) for j, y in enumerate(q)), Fr(0))
    ps, ns = [], []
    for s in range(n + 1):
        p = [Fr(0)] * s + [Fr(1)]
        for q, nq in zip(ps, ns):
            p = padd(p, pscale(-ip([Fr(0)] * s + [Fr(1)], q) / nq, q))
        ps.append(p)
        ns.append(ip(p, p))
        need(ns[-1] > 0, "norm")
        need(all(ip(p, q) == 0 for q in ps[:-1]), "orthogonality")
    return ps, ns


def dimH(p, q, d):
    if p < 0 or q < 0:
        return 0
    if d == 1:
        return 1 if p * q == 0 else 0

    def h(m):
        return comb(m + d - 1, d - 1) if m >= 0 else 0
    return h(p) * h(q) - h(p - 1) * h(q - 1)


def sectors(d, K):
    out = []
    for i in range(K + 2):
        for j in range(K + 1):
            if d == 2 and i * j > 0:
                continue
            out.append((i, j))
    if d:     # branching rule: the sectors exhaust every H_{l+1,l}
        for l in range(K + 1):
            tot = sum(dimH(i, j, d - 1) for i, j in out if max(i - 1, j) <= l)
            need(tot == dimH(l + 1, l, d), "sector dimension count")
    return out


def quad_forms(d, K, params, mom):
    """Verify both operator inequalities in every angular/transverse sector."""
    W = 10 ** 13
    lam = Fr(params[0], W)
    al = [Fr(x, W) for x in params[1:]]
    count = 0
    G = 1 << 330
    for i, j in sectors(d, K):
        b, m, a = abs(1 - i + j), max(i - 1, j), (i + j if d else 0)
        need(b + i + j == 2 * m + 1, "degree identity")
        ps, ns = ortho(d, a, b, K - m)
        size = K - m + 1
        R2 = [Fr(0)] * b + [Fr((-1) ** k * comb(a, k)) for k in range(a + 1)]
        polys = {}
        for r in range(size):
            for c in range(r + 1):
                polys[r, c] = pmul(R2, pmul(ps[r], ps[c]))
        # unweighted analogue must reproduce the norms
        for r in range(size):
            tot = sum(c * moment(d, 0, k) for k, c in enumerate(polys[r, r]))
            need(tot == ns[r], "norm from plain moments")
        for sg in (1, -1):
            mu = mom[sg]
            H = [[0] * size for _ in range(size)]
            err = [0] * size
            for (r, c), pl in polys.items():
                lo = sum((x * (mu[k][0] if x > 0 else mu[k][1]) for k, x in enumerate(pl) if x), Fr(0))
                hi = sum((x * (mu[k][1] if x > 0 else mu[k][0]) for k, x in enumerate(pl) if x), Fr(0))
                mid = (lo + hi) * G / 2
                mid = mid.numerator // mid.denominator
                e = max(hi * G - mid, mid - lo * G)
                e = -((-e.numerator) // e.denominator)
                H[r][c] = H[c][r] = mid
                err[r] += e
                if r != c:
                    err[c] += e
            for r in range(size):
                H[r][r] += err[r]
            t = []
            for r in range(size):
                l = m + r
                if l == 0:
                    if sg == 1:
                        v = 1 + lam if (i, j) == (0, 0) else Fr(0)
                    else:
                        v = -(1 + lam)
                else:
                    v = -sg * al[l - 1]
                t.append(v / ns[r])
            need(positive_definite(H), "H>0")
            # H - H diag(t) H, H=Hint/G : multiply by G^2*den
            den = 1
            for v in t:
                den = den // gcd(den, v.denominator) * v.denominator
            ti = [int(v * den) for v in t]
            S = [[H[r][c] * G * den - sum(H[r][k] * ti[k] * H[k][c] for k in range(size))
                  for c in range(size)] for r in range(size)]
            need(positive_definite(S), "domination sector %d,%d sign %d" % (i, j, sg))
        count += 1
    return count


def grid_ratio(d, K, params, U, cert):
    """the explicit finite game of C5"""
    W = 10 ** 13
    lam = Fr(params[0], W)
    ev = [1 + lam] + [-Fr(x, W) for x in params[1:]]
    ps, ns = ortho(d, 0, 1, K)
    c = [Fr(0)] * (K + 1)
    for l in range(K + 1):
        c = padd(c, pscale(ev[l] * peval(ps[l], Fr(1)) / ns[l], ps[l]))
    need(sum(c[j] * moment(d, 0, j + 1) for j in range(K + 1)) == 1 + lam, "kernel action")
    need([pair(x) for x in cert["kernel"]] == c, "stored zonal kernel")
    Hs = sum(abs(x) for x in c)
    L = sum((2 * j + 1) * abs(x) for j, x in enumerate(c))
    N = cert["N"]
    V = sum(Fr(4 * j * 2 ** j, N) for j in range(2, 2 * d + 1))
    D = Fr(4 * (2 * d - 1), N)
    E = (2 * Hs + lam) * V + L * D
    need(E < Fr(1, 10 ** 20), "grid loss")
    need(pair(cert["tv"]) == V and pair(cert["drift"]) == D and pair(cert["loss"]) == E, "stored loss")
    return (1 - E - Hs * D) / (U + E)


def jacobi56(a, b, d, n):
    """2F1 form p_s(x)=C(s+b,s) sum_k (-s)_k (s+a+b+1)_k/((b+1)_k k!) x^k, squared norms by direct
    integration against x^b(1-x)^a (d-1)dx with orthogonality to every lower monomial checked"""
    mm = [Fr((d - 1) * factorial(b + k) * factorial(a), factorial(a + b + k + 1)) for k in range(2 * n + 1)]
    out = []
    for s in range(n + 1):
        c, t = [], Fr(comb(s + b, s))
        for k in range(s + 1):
            c.append(t)
            t = t * (k - s) * (s + a + b + 1 + k) / ((b + 1 + k) * (k + 1))
        for q in range(s):
            need(sum(x * mm[k + q] for k, x in enumerate(c)) == 0, "jacobi orthogonality")
        nn = c[-1] * sum(x * mm[k + s] for k, x in enumerate(c))
        need(nn > 0, "jacobi norm")
        out.append((c, nn))
    return out


def ceiling(d, barrier, cap):
    """max over [0,1] of F = x Y^2 + (1-x)^3 X^2 is at most cap"""
    n = len(barrier)
    need(n == 56 and d >= 3, "barrier shape")
    B = 700
    v = [Fr(1)] + [Fr(x, 10 ** 24) for x in barrier]
    need(all(abs(x) <= 1 for x in v), "barrier size")
    # transverse (2,1): exponent of (1-x) is d-2+3, frequency 0
    fam = [(jacobi56(d - 2, 1, d, 56), 0, 1), (jacobi56(d + 1, 0, d, 55), 1, 0)]
    res = []
    for basis, off, _ in fam:
        acc, err = [Fr(0)], Fr(0)
        for s, (c, nn) in enumerate(basis):
            l = s + off
            # coefficient v_l*(-1)^s/sqrt(nn), rational approximation within 2^-B
            x = v[l] ** 2 / nn
            y = Fr(isqrt((x.numerator << (2 * B)) // x.denominator), 1 << B)
            sgn = (1 if v[l] >= 0 else -1) * (-1) ** s
            acc = padd(acc, pscale(sgn * y, c))
            err += Fr(2, 1 << B) * sum(abs(z) for z in c)
        bound = sum(abs(z) for z in acc)
        res.append((acc, (2 * bound + err) * err))
    Y, X = res[0][0], res[1][0]
    F = padd(pmul([0, 1], pmul(Y, Y)), pmul([1, -3, 3, -1], pmul(X, X)))
    allow = res[0][1] + res[1][1]
    need(allow < Fr(1, 10 ** 60), "sqrt allowance")
    resid = pscale(Fr(-1), F)
    resid[0] += Fr(cap, 10 ** 9) - allow
    lv = poly_nonneg(resid, 0, 1)
    need(lv > 0, "radial ceiling")
    # how much room is left?  a point value of F shows the cap is not vacuous
    top = max(peval(F, Fr(i, 64)) for i in range(65))
    return lv, top


# ---------------------------------------------------------------- real sphere certificates
def mu_sq(d):
    m = Iv(1) if d % 2 else 2 / PI
    k = 1 if d % 2 else 2
    while k < d:
        k += 2
        m = m * Fr(k - 2, k - 1)
    return m * m


def real_case(d, cert):
    out = {}
    par = cert["dual"]
    u9 = 10 ** 9
    s, dl, eps = Fr(par["s"], u9), Fr(par["slack"], u9), Fr(par["eps"], u9)
    x0, z0, split, tail = (Fr(par[k], u9) for k in ("x0", "z0", "split", "tail"))
    xi = Fr(1, 100000)
    need(cert["d"] == d, "d")
    n = d - 1
    e = Fr(1, n)
    S = Fr(n + 6, 2) - s
    c = Fr((n + 2) * (n + 4), 6) / S
    need(c == {9: Fr(20000, 6921), 10: Fr(178750, 55689)}[d], "c")
    m2 = mu_sq(d)
    kap = 1 - (3 * d + 1) * c / (d + 1) ** 2
    need(kap > 0, "kappa")
    Ustar = m2.b * (kap + dl / S)
    # ---- tail (sound direction: score upper bound < certified lower value of U*)
    al = (1 - 3 * c / (d + 2)) / d
    be = 6 * c / (d * (d + 2) * (d + 4))
    need(al >= be > 0 and al >= xi / d, "alpha,beta")
    worst = max(5 - Fr(sum((-1) ** k * (1 if (b >> k) & 1 else -1) for k in range(5)) ** 2, 5)
                for b in range(32))
    need(worst == Fr(24, 5), "decagon")
    need(Fr(24, 25) * be + (al - be) * d * m2.b * (1 - tail) ** 2 <= m2.a * (kap + dl / S), "tail")
    # sharp X where the tail argument starts to work, for the wrong-direction question
    out["tail_margin"] = m2.a * (kap + dl / S) - Fr(24, 25) * be - (al - be) * d * m2.b * (1 - tail) ** 2
    # ---- constants of (1)
    A = (1 + 4 * e) / 3
    B0 = (1 + 2 * e) * (1 + 4 * e)
    C = (1 + 3 * e) * B0 / 6
    V = S * (1 - xi)
    K11, K12, K22 = Fr(n + 4, 2) - V, -V * e, B0 / 2 - V * e * e
    J11, J12, J22 = n * B0 / 2 - V, -V * e, B0 / 6 - V * e * e
    # identity (1), non-v part, on a unisolvent set of the quadratics in (X,Z) and rho^2
    for X, Z in ((0, 0), (1, 0), (0, 1), (1, 1), (2, 0), (0, 2), (3, 5)):
        for rho2 in (0, 1):
            X, Z = Fr(X), Fr(Z)
            r3 = Fr(2, n + 2) - e * Z
            mm = 1 - X
            left = S * (kap - mm ** 2 + c * (r3 ** 2 + 3 * e * (mm - r3) ** 2 + 3 * e * e * rho2))
            right = (2 - 2 * s) * X + (4 * e + s) * X * X + (A - B0 * X) * Z + C * Z * Z + B0 * rho2 / 2
            need(left == right, "expansion (1)")
    # v part: angular projector coefficients
    Sc = S * c
    need(Sc * 6 * n / Fr(n * (n + 2) * (n + 4)) == 1, "pi3 W0")
    need(Sc * 3 * n / Fr(n * (n + 2)) - V == K11 and Sc * 3 * e * e - V * e * e == K22, "K")
    need(Sc * 3 * 2 / Fr(n * (n + 2)) == 1 + 4 * e, "pi2 W1")
    need(Sc * 3 * e - V == J11 and Sc * e * e - V * e * e == J22, "J")
    # ---- E4
    lam = max(Fr(0), K22 + K12 ** 2 / (1 - K11))
    tau = max(Fr(0), J22 + J12 ** 2 / (1 + 4 * e - J11))
    need(psd2(1 - K11, -K12, lam - K22) and psd2(1 + 4 * e - J11, -J12, tau - J22), "Schur E4")

    def cprime(l, t):
        return C + e * l - t - (1 - e) * l * l / (2 * B0)
    Cp = cprime(lam, tau)
    a0, b0 = Fr(n + 4, 3), Fr(1, n + 2)
    need(a0 * b0 <= 1, "psi increasing")
    need(2 - 3 * a0 * b0 - eps * n * b0 >= 0 and 2 - 2 * eps * n * b0 >= 0, "reflection")
    Pz = [a0 - eps * n, 0, -Fr(5, 2) * a0]
    Qz = [n + 2 - a0 / 2, Fr(n + 2)]
    need(Qz[0] > 0, "Q>0")
    PQ = padd(Pz, Qz)
    need(poly_nonneg(PQ, 0, 1) > 0, "P+Q>=0")
    need(poly_nonneg(padd(pmul(PQ, PQ), pscale(-1, pmul(pmul(Qz, Qz), [1, 0, -1]))), 0, 1) > 0, "(4)")
    need(Cp <= 0 and 2 * eps * e * e + 2 * Cp <= 0 and 2 * A * e * e + 2 * Cp <= 0, "concavity in Z")
    X_ = [Fr(0), Fr(1)]

    def Pa(a, Zn, Dn):
        """(P_a + delta) * Dn^2 for Z = Zn/Dn"""
        D2 = pmul(Dn, Dn)
        t1 = pmul([dl, -2 * s, 4 * e + s], D2)
        t2 = padd(pmul(X_, Dn), pscale(-e, Zn))
        t3 = pmul(pmul(Zn, Dn), [A + 2 * e, -(B0 + lam)])
        return padd(padd(t1, pscale(a, pmul(t2, t2))), padd(t3, pscale(Cp, pmul(Zn, Zn))))
    tenth = Fr(1, 10)
    ZX = [Fr(0), Fr(0), Fr(1)]
    need(x0 ** 2 / (1 + 2 * e * x0) <= z0 and z0 * e <= tenth, "Z endpoint order")
    need((A + 2 * e + eps) ** 2 * x0 ** 2 <= 1, "monotone in sqrt Z")
    need(eps * x0 <= 1 and A * tenth <= 1, "j0 coefficient")
    need(poly_nonneg(Pa(eps, [z0], [Fr(1)]), tenth, x0) > 0, "P_eps at z0")
    need(poly_nonneg(Pa(eps, ZX, [Fr(1), 2 * e]), tenth, x0) > 0, "P_eps at curve")
    Yc = Fr(2) / (11 * A)
    r0 = tenth / Yc
    need(2 * Yc <= Fr(n, n + 2) and r0 <= 1 and eps >= A * (2 * r0 - r0 ** 2), "sharp region")
    phi = [Fr(0), Fr(0), Fr(1), (1 - 2 * e) / 3]
    need(e * (2 + 1 - 2 * e) <= 1 and peval(phi, tenth) <= z0, "phi")
    dphi = 2 * tenth + (1 - 2 * e) * tenth ** 2
    need(2 - 2 * A * tenth >= (A + 2 * e) * dphi, "j0 absorbs")
    # Z<=X/e always, so X-eZ>=0 is used only on admissible pairs
    need(poly_nonneg(Pa(A, phi, [Fr(1)]), 0, tenth) > 0, "P_A at phi")
    need(poly_nonneg(Pa(A, [z0], [Fr(1)]), 0, tenth) > 0, "P_A at z0")
    # ---- E5
    Ge = ((1 / (1 + 4 * e), 2 / B0), (2 / B0, 8 / B0))
    det = Ge[0][0] * Ge[1][1] - Ge[0][1] ** 2
    need(det > 0, "Gram")
    need(psd2(Ge[1][1] / det - J11, -Ge[0][1] / det - J12, Ge[0][0] / det - J22), "G^-1 >= J")
    need(par["psd"] == 10000 and len(par["rows"]) == 2, "rows")
    ranges = [[(Fr(0), x0, z0), (x0, split, Fr(0))], [(split, tail, Fr(0))]]
    need(0 < x0 < split < tail < 1, "coverage of X")
    leaves = []
    for row, rng in zip(par["rows"], ranges):
        PP, k, th, hs = Fr(row[0], 1000), Fr(row[2], 1000), Fr(row[3], 1000), Fr(row[4], 1000)
        HH = Fr(row[1], 1000) + e
        need(PP >= 1 and HH >= e and 0 < k <= 1 and 0 <= th <= 1, "row signs")
        # least lambda >= 0
        q11, q12 = 1 + k * th * th - K11, -k * th - K12
        l2 = max(Fr(0), K22 - k + q12 ** 2 / q11)
        need(q11 > 0 and psd2(q11, q12, k + l2 - K22), "Schur E5")
        leaves.append(meridian(n, PP, HH, k, th, hs))
        C2 = cprime(l2, Fr(0))
        need(C2 > 0, "C'>0")
        p0, p1 = A + PP * e - HH, -(B0 + l2)      # linear coefficient p0+p1 X
        base = [dl - hs, 2 - 2 * s - PP, 4 * e + s]
        for xa, xb, zl in rng:
            # vertex Z* = -(p0+p1 X)/(2C'), increasing in X
            cross = (2 * C2 * zl + p0) / (-p1)
            at_left = padd(base, padd(pscale(zl, [p0, p1]), [C2 * zl * zl]))
            disc = padd(base, pscale(-1 / (4 * C2), pmul([p0, p1], [p0, p1])))
            if cross > xa:
                need(poly_nonneg(at_left, xa, min(cross, xb)) > 0, "middle left")
            if cross < xb:
                need(poly_nonneg(disc, max(cross, xa), xb) > 0, "middle vertex")
    out["leaves"] = leaves
    # ---- grid game
    gr = cert["grid"]
    N, L, W = gr["N"], gr["L"], gr["W"]
    need(N == 2048 and L == W == 10 ** 14, "grid shape")
    F2 = 4 * N * N
    nodes, wts = [], [[] for _ in range(n)]
    for l in range(2 * N + 1):
        r, u, q = F2 - l * l, 4 * N * l, F2 + l * l      # exact r/q, u/q
        nodes.append((L * r // q, L * u // q))
        rp = 1
        for j in range(n):                                # level j+2, r^j/(1+x^2)
            wts[j].append(W * rp * F2 // (q ** (j + 1)))
            rp *= r
    need([list(z) for z in nodes] == gr["nodes"] and wts == gr["weights"], "stored grid")
    need(all(r * r + u * u <= L * L for r, u in nodes), "norm")
    # one-dimensional sums, node (r,u) with mid (rh,uh) of its bin
    names = ("1", "rR", "uU", "r3R", "u2rR", "r2uU", "u3U", "r2", "u2")
    sums = []
    for j in range(n):
        t = dict.fromkeys(names, 0)
        w = wts[j]
        for i in range(N):
            R, Uh = nodes[2 * i + 1]
            for off, mult in ((0, 1), (1, 4), (2, 1)):
                r, u = nodes[2 * i + off]
                ww = mult * w[2 * i + off]
                t["1"] += ww
                t["rR"] += ww * r * R
                t["uU"] += ww * u * Uh
                t["r3R"] += ww * r * r * r * R
                t["u2rR"] += ww * u * u * r * R
                t["r2uU"] += ww * r * r * u * Uh
                t["u3U"] += ww * u * u * u * Uh
                t["r2"] += ww * r * r
                t["u2"] += ww * u * u
        sums.append(t)

    def prod(sel):
        """sel: function level->name; factor 2 per sign, incl. sigma_1"""
        v = 2
        for j in range(2, d + 1):
            v *= 2 * sums[j - 2][sel(j)]
        return v

    def lin(l):       # sum w X_l U_l ; coordinate 1 has only r factors
        return prod(lambda j: "1" if j < l else ("uU" if j == l else "rR"))

    def cub(l, b):    # sum w X_l X_b^2 U_l ; coordinate b=1 treated as pure r^2
        def nm(j):
            if l == b:
                return "1" if j < l else ("u3U" if j == l else "r3R")
            if j < min(l, b):
                return "1"
            if j < max(l, b):         # only the lower coordinate is alive
                if l < b:
                    return "uU" if j == l else "rR"
                return "u2" if j == b else "r2"
            if j == max(l, b):
                return "u2rR" if b > l else "r2uU"
            return "r3R"
        return prod(nm)
    # in homogeneous units every level carries degree 1 of L; restore L^(levels skipped)
    # X_l = u_l L^(l-2) prod_{j>l} r_j   (X_1: L^0)
    skip = {l: (l - 2 if l >= 2 else 0) for l in range(1, d + 1)}
    Rr = L ** n
    M1 = sum((lin(l) * L ** (2 * skip[l])) ** 2 for l in range(1, d + 1))
    M3 = 0
    for l in range(1, d + 1):
        for b in range(1, d + 1):
            f = L ** (2 * skip[l] + 2 * skip[b])
            M3 += (1 if l == b else 3) * (cub(l, b) * f) ** 2
    c0, c1 = c.denominator, c.numerator
    Tt = prod(lambda j: "1")
    Qn = c0 * Rr ** 4 * M1 - c1 * M3
    Dn = c0 * Rr ** 6 * Tt ** 2
    need(cert["coeff"] == [c0 * Rr ** 4, -c1], "stored kernel")

    # ---- quadrature error
    def D4(p):
        ser = [1, 0, 0, 0, 0]
        for _ in range(p):
            ser = [sum(ser[k] * (1 if i == k else 2) for k in range(i + 1)) for i in range(5)]
        return 24 * ser[4]

    def Eh(h):
        tot = Fr(0)
        for j in range(2, d + 1):
            mass = Fr(sums[j - 2]["1"], 6 * N * W)
            tot += (Fr(D4(j - 1 + h) + D4(j - 1), 720 * N ** 4) + Fr(2, W)) / mass + Fr(2 * h, L)
        return 2 * tot
    Egrid = Eh(1) + c * Eh(3)
    Bx = Dn * (Ustar + Egrid)
    B = -((-Bx.numerator) // Bx.denominator)
    res = cert["result"]
    need(res["Q"] == Qn and res["R"] == Rr and res["scale"] == Dn, "stored Q,R,scale")
    need(res["size"] == 2 * (2 * N) ** n and pair(res["quadrature_error"]) == Egrid, "size, error")
    need(abs(Fr(res["B"] - B, B)) < Fr(1, 10 ** 40), "stored B agrees to 1e-40")
    ratio = Fr(Qn, Rr ** 2 * max(B, res["B"]))
    need(pair(res["ratio"]) == Fr(Qn, Rr ** 2 * res["B"]), "stored ratio")
    # sphere-limit ratio (before the grid) as an independent plausibility check
    out["sphere"] = al / Ustar
    need(ratio < out["sphere"] and out["sphere"] - ratio < Fr(1, 10 ** 3), "grid vs continuum")
    out["ratio"] = ratio
    return out


def meridian(n, PP, HH, k, th, hs):
    """own adaptive cover of [0,1]x[-2,2] for inequality (7), own mesh and rounding"""
    mesh, sc = 4096, 1 << 64
    tab = []
    q0 = mesh * mesh
    for l in range(mesh + 1):
        q = q0 + l * l
        r, u = Fr(q0 - l * l, q), Fr(2 * mesh * l, q)
        g = 2 * n * r ** (n - 1) * Fr(q0, q)
        cs = (g * 2 * r ** 3, g * 2 * r * (n * u * u - th * r * r),
              g * u * (PP * r * r + n * HH * u * u), g * u * (r * r + u * u) / 4)
        tab.append(tuple(c.numerator * sc // c.denominator for c in cs))
    m = n + 3
    unit = 1 << 20      # box coordinates in units 2^-20

    def leaf(yl, yh, zl, zh):
        y, z = Fr(yl + yh, 2 * unit), Fr(zl + zh, 2 * unit)
        ay, az = Fr(yh - yl, 2 * unit), Fr(zh - zl, 2 * unit)
        den = 2 * unit
        yi, zi = yl + yh, zl + zh
        tot = 0
        for idx, (c1, c2, c3, c4) in enumerate(tab):
            v = abs(yi * c1 + zi * c2) - den * c3
            f = max(0, 2 * v, v + 2 * den * c4)           # twice the scaled maximum
            tot += f if 0 < idx < mesh else f // 2 + 1
        integ = Fr(tot, 2 * den * sc * mesh)
        integ += Fr(6, sc)                                 # floor errors, |y|+|z|+2<=5
        M2 = 2 * n * (4 * m * m + 2 * m) * (2 * abs(y - z * th) + 2 * n * abs(z) + PP + n * HH + 1)
        integ += M2 / (12 * mesh * mesh)
        return integ + n * (ay * ay + az * az / k - y * y - z * z / k) <= hs
    stack, cnt = [(0, unit, -2 * unit, 2 * unit, 0)], 0
    while stack:
        yl, yh, zl, zh, dep = stack.pop()
        if leaf(yl, yh, zl, zh):
            cnt += 1
            continue
        need(dep < 24, "meridian cover depth")
        if zh - zl >= yh - yl:
            c = (zl + zh) // 2
            stack += [(yl, yh, zl, c, dep + 1), (yl, yh, c, zh, dep + 1)]
        else:
            c = (yl + yh) // 2
            stack += [(yl, c, zl, zh, dep + 1), (c, yh, zl, zh, dep + 1)]
    return cnt


# ---------------------------------------------------------------- real Gaussian
def real_gaussian(cert):
    p = {k: pair(v) for k, v in cert["params"].items()}
    a, b, C, g, cut, small, u = (p[k] for k in ("a", "b", "C", "gain", "cut", "small", "u"))
    need(a == Fr(89, 200) and b == Fr(1, 100000) and C == Fr(16, 5) and g == Fr(1, 10 ** 7), "params")
    need(u == Fr(27, 200) and small == Fr(1, 2000) and cut == Fr(19, 50), "params2")
    # odd: (4/3)(A^2+6B^2) - (A^2-2AB+5B^2); 5 = E(2t-3)^2, -1 = E(2t-3), t exponential
    need((2 - 3, 4 * 2 - 12 + 9) == (-1, 5), "exponential moments")
    need(psd2(Fr(4, 3) - 1, Fr(1), Fr(4, 3) * 6 - 5), "odd PSD")
    eta = Fr(4, 3) / C
    r = Fr(8, 9)
    # U = int_r^inf e^-t/(2t): integrand convex so the trapezoid rule is an upper bound
    st, steps = Fr(1, 32), 32 * 24
    tot = Fr(0)
    e0, q = exp_neg(r), exp_neg(st)
    cur = e0
    for i in range(steps + 1):
        t = r + i * st
        f = cur.b / (2 * t)
        tot += f if 0 < i < steps else f / 2
        if i < steps:
            cur = cur * q
    U = tot * st + cur.b / (2 * (r + steps * st))
    need(U <= u, "U<=27/200")
    k0 = 2 / (1 - eta ** 2 / 4)
    for E in (e0.a, e0.b):
        for v in ((1, -1), (1, 2 * r - 1)):
            m11 = k0 * v[0] ** 2 + u
            m12 = k0 * v[0] * v[1] - u + E
            m22 = k0 * v[1] ** 2 + u + 2 * r * E
            need(psd2(C - m11, -m12, 2 * C - m22), "even PSD")
    D = 1 - a / 6
    third = Fr(1, 3)
    F1a = padd([Fr(1), Fr(-2) + a * C, Fr(1)], pscale(-a / 6, [1, -6, 9]))
    F1b = [Fr(1), Fr(-2) + a * C, Fr(1)]
    F2 = padd(pscale(1 - a, [1, -2, 1]), [a * PI.b / 2])
    big = b * PI.b / 2
    need(poly_nonneg(padd([D], pscale(-1, F1a)), 0, small) > 0, "F1 small")
    for F, lo, hi in ((F1a, small, third), (F1b, third, cut), (F2, cut, Fr(1))):
        need(poly_nonneg(padd([D - g - big], pscale(-1, F)), lo, hi) > 0, "F range")
    need((8 - 20 + 15, 2 * (4 * 37 - 20 * 6)) == (3, 56), "H5 constants")
    y = 3 - 15 * small - 56 * exp_neg(5).b
    need(y > 0, "H5 sign")
    need(b * (y * y / 120 - isq(PI * small).b) >= g, "fifth level gain")
    return PI.a / (2 * (D - g))


# ---------------------------------------------------------------- benchmarks
def benchmarks(cert):
    enc, roots, sc = cert["enclosures"], cert["roots"], cert["scale"]
    need(sc == 10 ** 13, "scale")
    seen = []

    def bracket(name):
        c = roots[name]
        return Fr(c - 5, 10 ** 15), Fr(c + 5, 10 ** 15)

    def inside(name, lo, hi):
        a, b = (Fr(x, sc) for x in enc[name])
        need(b - a == Fr(1, sc) and a < lo and hi < b, "benchmark " + name)
        seen.append(name)
    for d in range(2, 7):
        def ab(r):
            A = (1 - (1 - r * r) ** d) / (d * r * r)
            prim = sum(Fr((-1) ** k * comb(d - 1, k), 2 * k + 1) * (1 - r ** (2 * k + 1)) for k in range(d))
            return A, r * A + prim
        lo, hi = bracket("shift%d" % d)
        (A1, b1), (A2, b2) = ab(lo), ab(hi)
        need(2 * A1 - d * b1 ** 2 > 1 > 2 * A2 - d * b2 ** 2, "shift root")
        inside("shift%d" % d, 1 / (d * b1 ** 2), 1 / (d * b2 ** 2))

    def gint(x, c):
        """int_0^x exp(-c t^2) dt, alternating series"""
        s, t = Fr(0), x
        for k in range(40):
            s += t / (2 * k + 1)
            t = -t * c * x * x / (k + 1)
        n = s + t / 81
        return Iv(min(s, n), max(s, n))
    lo, hi = bracket("Davie")
    vals = []
    for r in (lo, hi):
        A = (1 - exp_neg(r * r)) / (r * r)
        b = r * A + isq(PI) * Fr(1, 2) - gint(r, Fr(1))
        vals.append((2 * A - b * b, 1 / (b * b)))
    need(vals[0][0].a > 1 and vals[1][0].b < 1, "Davie root")
    inside("Davie", vals[0][1].a, vals[1][1].b)
    lo, hi = bracket("Reeds")
    vals = []
    for x in (lo, hi):
        p = isq(2 / PI) * gint(x, Fr(1, 2))
        gg = 2 / PI * exp_neg(x * x)
        vals.append((2 * p + gg, gg))
    need(vals[0][0].b < 1 and vals[1][0].a > 1, "Reeds root")
    gmin = vals[1][1].a
    lamhi = hi * isq(2 / PI).b
    need(2 * lamhi < 1 and lamhi < (1 - lamhi) * gmin, "Reeds far endpoint")
    inside("Reeds", 1 / vals[0][1].b, 1 / vals[1][1].a)
    lo, hi = bracket("BV2")
    vals = []
    for q in (lo, hi):
        need(q > Fr(1, 2), "q")
        t2 = (1 - q) / q
        t = isq(t2)
        asin = PI * Fr(1, 2) - t * alt_atan_ratio(t2, 90)
        rt = isq(q * (1 - q))
        vals.append((asin - (1 + 2 * q) * rt, 1 / (2 * rt)))
    need(vals[0][0].b < 0 < vals[1][0].a, "BV2 root")
    inside("BV2", vals[0][1].a, vals[1][1].b)
    for d in (9, 10):
        v = Fr(3 * (d + 1) * (3 * d + 7), 4 * d * (d + 2) * (2 * d + 3)) / mu_sq(d)
        inside("cubic%d" % d, v.a, v.b)
    v = 4 / PI
    inside("projection", v.a, v.b)
    # Krivine pi/(2 log(1+sqrt2)); log(1+sqrt2)=asinh 1 = sum over 2 atanh(t), t=sqrt2-1
    t = isq(Fr(2)) - 1
    s, pw = Iv(0), t
    for k in range(60):
        s = s + pw / (2 * k + 1)
        pw = pw * t * t
    s = Iv(s.a, (s + pw * 2).b)
    v = PI / (4 * s)
    inside("Krivine", v.a, v.b)
    # H series
    J = 420
    cj = [Fr(1)]
    for j in range(J):
        cj.append(cj[-1] * Fr((2 * j + 1) ** 2, 4 * (j + 1) * (j + 2)))
    BB = 200

    def series(u):
        """floored coefficients of H(ut)/t in t^2 at scale 2^BB and the allowed total deficit"""
        u2 = u * u
        pw = Fr(1)
        lst = []
        for j in range(J):
            x = cj[j] * u * pw
            lst.append((x.numerator << BB) // x.denominator)
            pw = up(pw * u2) if j else u2
        tail = cj[J] * u * pw / (1 - u2)
        x = tail * (1 << BB)
        # up() rounding on pw overestimates each coefficient by <2^-300; one extra unit covers it
        return lst, 2 * J + 2 + int(x)
    lo, hi = bracket("Haagerup")
    vv = []
    for x in (lo, hi):
        l, e = series(x)
        vv.append((Fr(2 * (sum(l) - J), 1 << BB) - 1 - x, Fr(2 * (sum(l) + e), 1 << BB) - 1 - x))
    need(vv[0][1] < 0 < vv[1][0], "Haagerup root")
    inside("Haagerup", (8 / (PI * (1 + hi))).a, (8 / (PI * (1 + lo))).b)

    def conv(a, b):
        # Kronecker substitution, nonnegative integers
        w = 1400
        A = int.from_bytes(b"".join(x.to_bytes(w // 8, "little") for x in a), "little")
        B = int.from_bytes(b"".join(x.to_bytes(w // 8, "little") for x in b), "little")
        n = len(a) + len(b) - 1
        raw = (A * B).to_bytes((n + 1) * (w // 8), "little")
        return [int.from_bytes(raw[i * (w // 8):(i + 1) * (w // 8)], "little") for i in range(n)]
    for d in (2, 3):
        lo, hi = bracket("inverse%d" % d)
        rr, hh = [], []
        for u in (lo, hi):
            l, e = series(u)
            l = [max(0, x - 1) for x in l]
            e += J
            H0 = sum(l)
            tot = Iv(0)
            pow_, p = l, 1
            for j in range(d - 1):
                while p < 3 + 2 * j:
                    pow_, p = conv(pow_, l), p + 1
                num = sum(Fr(x, 2 * i + p + 1) for i, x in enumerate(pow_))
                I = Iv(num / (H0 + e) ** p, (num + (H0 + e) ** p - H0 ** p) / H0 ** p)
                tot = tot + Fr((-1) ** j * comb(d - 2, j), 3 + 2 * j) * (1 - I)
            rr.append(4 * d * (d - 1) * u * tot - u - 1)
            hh.append(4 / (PI * Iv(Fr(H0, 1 << BB), Fr(H0 + e, 1 << BB))))
        # opposite signs at the two ends (either orientation)
        need((rr[0].b < 0 < rr[1].a) or (rr[1].b < 0 < rr[0].a), "inverse root")
        inside("inverse%d" % d, hh[1].a, hh[0].b)
    # Fishburn-Reeds: full Gray-code traversal, no symmetry chamber
    rows = []
    for i in range(5):
        for j in range(i):
            for sg in (1, -1):
                r = [0] * 5
                r[i], r[j] = 1, sg
                rows.append(tuple(r))
    need(len(rows) == 20, "rows")
    score = sum((3 * sum(x * y for x, y in zip(p, q)) - (4 if i == j else 0)) * sum(x * y for x, y in zip(p, q))
                for i, p in enumerate(rows) for j, q in enumerate(rows))
    need(score == 800, "vector score 2*400")
    sup = [[(k, x) for k, x in enumerate(r) if x] for r in rows]
    y = [sum(r[k] for r in rows) for k in range(5)]
    sgn = [1] * 20
    idx = [(p[0][0], p[1][0], p[0][1], p[1][1]) for p in sup]
    best = 0
    for code in range(1, (1 << 19) + 1):
        # sum |3 (V y)_i - 4 s_i| = sum s-aware
        v = 0
        for (a, b, p, q), s in zip(idx, sgn):
            v += abs(3 * (p * y[a] + q * y[b]) - 4 * s)
        if v > best:
            best = v
        bit = (code & -code).bit_length() - 1
        if bit < 19:
            s = sgn[bit] = -sgn[bit]
            a, b, p, q = idx[bit]
            y[a] += 2 * s * p
            y[b] += 2 * s * q
    need(best == 280, "Fishburn-Reeds scalar norm")
    inside("Fishburn_Reeds", Fr(10, 7), Fr(10, 7))
    need(sorted(seen) == sorted(enc), "all benchmarks covered")
    return enc


# ---------------------------------------------------------------- driver
CLAIM = {"C2": "1.175443971182049", "C3": "1.219319986792389", "C4": "1.251721606631756",
         "C5": "1.271720640068918", "C6": "1.285285111635076", "CG": "1.355846325973233",
         "R9": "1.645078777822548", "R10": "1.657152619501032", "RG": "1.696629879162431"}
CAPS = {3: "1.219320120", 4: "1.251721780", 5: "1.271720860", 6: "1.285285390"}
UCAP = {2: "0.850742378638754", 3: "0.820129261253772", 4: "0.798899687200327",
        5: "0.786336219207551", 6: "0.778037488295379", 0: "0.737546712222121"}
PROBE = ("1.355244405294961", "1.355778759570374", "1.355828703985966")


def report(tag, ratio, note):
    need(ratio > Fr(CLAIM[tag]), "claimed bound " + tag)
    need(dec(ratio, 15) == CLAIM[tag], "claimed digits " + tag)
    print("%-4s > %s  mine %s  %s" % (tag, CLAIM[tag], dec(ratio, 24), note), flush=True)


def main():
    enc = benchmarks(load("benchmarks"))
    for k in sorted(enc):
        print("%-15s [%s, %s]" % (k, dec(Fr(enc[k][0], 10 ** 13), 13), dec(Fr(enc[k][1], 10 ** 13), 13)))
    bm = {k: Fr(v[1], 10 ** 13) for k, v in enc.items()}
    for d in range(2, 7):
        c = load("complex_%d" % d)
        need(c["d"] == d and c["K"] == 6 and c["N"] == 2048 and c["scale"] == 10 ** 13, "header")
        U, mom = radial(d, 2048, 6, c["params"], c["weights"])
        need(U[1] <= Fr(UCAP[d]), "U table")
        need(Fr(c["cost"][0], 10 ** 83) <= U[1] and U[0] <= Fr(c["cost"][1], 10 ** 83), "stored cost")
        cnt = quad_forms(d, 6, c["params"], mom)
        ratio = grid_ratio(d, 6, c["params"], U[1], c["grid"])
        need(abs(pair(c["ratio"]) - ratio) < Fr(1, 10 ** 60) and c["ratio"] == c["grid"]["ratio"], "stored ratio")
        note = "sectors=%d signs=2" % cnt
        need(cnt == (14 if d == 2 else 56), "sector count")
        if d >= 3:
            need(dec(Fr(c["cap"], 10 ** 9), 9) == CAPS[d], "cap digits")
            lv, top = ceiling(d, c["barrier"], c["cap"])
            need(Fr(1) / U[0] < Fr(c["cap"], 10 ** 9), "ceiling above achieved")
            need(Fr(c["cap"], 10 ** 9) - ratio < Fr(3, 10 ** 7), "gap 3e-7")
            need(ratio > bm["shift%d" % d], "beats shifted")
            note += "  ceiling<=%s leaves=%d maxF_sampled=%s" % (CAPS[d], lv, dec(top, 12))
        else:
            need(bm["shift2"] < ratio < Fr(enc["BV2"][0], 10 ** 13), "order-2 position")
        report("C%d" % d, ratio, note)
    c = load("complex_gaussian")
    need(c["d"] == 0 and c["K"] == 10 and c["N"] == 16384, "header")
    U, mom = radial(0, 16384, 10, c["params"], c["weights"])
    need(U[1] <= Fr(UCAP[0]), "U table G")
    need(Fr(c["cost"][0], 10 ** 83) <= U[1] and U[0] <= Fr(c["cost"][1], 10 ** 83), "stored cost G")
    cnt = quad_forms(0, 10, c["params"], mom)
    need(cnt == 132, "132")
    need(1 / U[1] > bm["Davie"], "beats Davie")
    need(pair(c["ratio"]) == Fr(10 ** 83, c["cost"][1]), "ratio G")
    report("CG", 1 / U[1], "sectors=132 signs=2")
    rows = load("probes")["rows"]
    need(len(rows) == 3, "probe count")
    for row, claim, K in zip(rows, PROBE, (1, 2, 4)):
        need(row["K"] == K, "probe K")
        U, mom = radial(0, 1024, K, row["params"], row["weights"])
        cnt = quad_forms(0, K, row["params"], mom)
        need(dec(1 / U[1], 15) == claim, "probe digits")
        print("probe degree %d > %s sectors=%d" % (2 * K + 1, claim, cnt), flush=True)
    for d in (9, 10):
        r = real_case(d, load("real_%d" % d))
        need(r["ratio"] > bm["cubic%d" % d], "beats cubic")
        report("R%d" % d, r["ratio"], "own cover leaves=%d+%d  tail margin=%s  continuum=%s" % (
            r["leaves"][0], r["leaves"][1], dec(r["tail_margin"], 9), dec(r["sphere"], 12)))
    c = load("real_gaussian")
    rg = real_gaussian(c)
    need(rg > bm["Reeds"], "beats Reeds")
    report("RG", rg, "degree-5 test")
    print("ALL PASS  exact checks=%d" % CHECKS[0])


if __name__ == "__main__":
    main()
