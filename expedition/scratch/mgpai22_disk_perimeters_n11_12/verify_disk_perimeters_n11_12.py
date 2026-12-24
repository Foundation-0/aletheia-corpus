"""Stage-1 exact frontier probe of Schuermann Conjecture 10 (disk-perimeters)
at n = 11, 12, 13, 14.

Pure stdlib. Exact arithmetic in Q(sqrt(3)) (Fraction pairs) for all lattice
and algebraic quantities; certified interval arithmetic on Decimal(prec=60)
for transcendental quantities (pi via Machin, sin/cos via Taylor with
alternating-series truncation bounds). No bare asserts: every check goes
through check(), which counts TOTAL_CHECKS / FAILURES and aborts nonzero.

Emits deterministic JSON certificate DISK_PERIMETERS_N11_12_CERT.json with
CERT_SHA256 (sha256 of the canonical JSON without the hash field).
"""

import hashlib
import json
import sys
from decimal import Decimal, getcontext
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from math import isqrt
from pathlib import Path

getcontext().prec = 60

TOTAL = 0
FAILURES = 0


def check(name, cond, detail=""):
    global TOTAL, FAILURES
    TOTAL += 1
    if not cond:
        FAILURES += 1
        print(f"FAIL {name} {detail}")


# --------------------------------------------------------------------------
# Exact arithmetic in Q(sqrt(3)): element (a, b) meaning a + b*sqrt(3).
# --------------------------------------------------------------------------

SQ3_LO = F(173205, 100000)          # exact rational bounds used only for
SQ3_HI = F(173206, 100000)          # cross-checks; comparisons are exact below


def q3(a, b=0):
    return (F(a), F(b))


def qadd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def qsub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def qmul(x, y):
    return (x[0] * y[0] + 3 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def qneg(x):
    return (-x[0], -x[1])


def qsign(x):
    """Exact sign of a + b*sqrt(3) using only integer arithmetic."""
    a, b = x
    if b == 0:
        return (a > 0) - (a < 0)
    if a == 0:
        return (b > 0) - (b < 0)
    if (a > 0) == (b > 0):
        return 1 if a > 0 else -1
    # opposite signs: sign(a + b*sqrt(3)) = sign(a^2 - 3*b^2) when b < 0,
    # and negated when b > 0 (since a + b*sqrt3 > 0 iff a > -b*sqrt3)
    d = a * a - 3 * b * b
    s = (d > 0) - (d < 0)
    return s if b < 0 else -s


def qle(x, y):
    return qsign(qsub(x, y)) <= 0


def qstr(x):
    a, b = x
    return f"{a} + ({b})*sqrt(3)"


# Certified bounds for sqrt(3) as Decimals (isqrt-exact rationals).
_S = isqrt(3 * 10 ** 120)
SQRT3_LO = Decimal(_S) / Decimal(10 ** 60)
SQRT3_HI = Decimal(_S + 1) / Decimal(10 ** 60)


# --------------------------------------------------------------------------
# Certified interval arithmetic: Interval(lo, hi) with Decimal endpoints.
# Every analytic evaluation carries a rigorous enclosure.
# --------------------------------------------------------------------------

EPS = Decimal(10) ** Decimal(-55)   # certified slack per operation chain


def iv(lo, hi):
    return (Decimal(lo), Decimal(hi))


def iv_const(x):
    d = Decimal(x) if not isinstance(x, Decimal) else x
    return (d, d)


def iv_pi():
    """Machin formula with exact Fraction alternating series -> bounds."""
    def atan_inv(x):  # bounds for atan(1/x), x integer >= 1
        lo = F(0)
        hi = F(0)
        term = F(1, x)
        j = 0
        while term != 0:
            if j % 2 == 0:
                lo += term / (2 * j + 1)
                hi += term / (2 * j + 1)
            else:
                lo -= term / (2 * j + 1)
                hi -= term / (2 * j + 1)
            # alternating with decreasing terms: error <= next term
            nxt = term / (x * x)
            lo -= nxt / (2 * j + 3)
            hi += nxt / (2 * j + 3)
            term = nxt
            j += 1
            if j > 400:
                break
        return lo, hi
    l5, h5 = atan_inv(5)
    l239, h239 = atan_inv(239)
    lo = 16 * l5 - 4 * h239
    hi = 16 * h5 - 4 * l239
    return (Decimal(lo.numerator) / Decimal(lo.denominator) - EPS,
            Decimal(hi.numerator) / Decimal(hi.denominator) + EPS)


PI = iv_pi()


def iv_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def iv_sub(x, y):
    return (x[0] - y[1], x[1] - y[0])


def iv_mul(x, y):
    vals = [x[0] * y[0], x[0] * y[1], x[1] * y[0], x[1] * y[1]]
    return (min(vals) - EPS, max(vals) + EPS)


def iv_div_pos(x, y):  # requires y[0] > 0
    return (x[0] / y[1] - EPS, x[1] / y[0] + EPS)


def iv_scale(x, c):
    if isinstance(c, F):
        cd = Decimal(c.numerator) / Decimal(c.denominator)
        c_iv = (cd - EPS, cd + EPS)
        return iv_mul(x, c_iv)
    c = Decimal(c)
    if c >= 0:
        return (x[0] * c - EPS, x[1] * c + EPS)
    return (x[1] * c - EPS, x[0] * c + EPS)


def iv_sqrt_pos(x):  # requires x[0] > 0; Decimal.sqrt is correctly rounded
    return (x[0].sqrt() - EPS, x[1].sqrt() + EPS)


def _sin_cos_cert(x):
    """Certified sin/cos of Interval x (radians) via Taylor after reduction
    to [0, pi/4]; series is alternating with decreasing terms there."""
    lo, hi = x
    two_pi = iv_scale(PI, 2)
    # shift by multiples of 2*pi into a window of width < 2*pi
    l = lo - (lo / two_pi[1]).to_integral_value(rounding="ROUND_FLOOR") * two_pi[1]
    h = hi - (hi / two_pi[0]).to_integral_value(rounding="ROUND_FLOOR") * two_pi[0]
    # now l,h in (-2pi, 2pi) roughly; map to [0, pi/2] by symmetry cases
    half_pi = iv_scale(PI, F(1, 2))
    quarter_pi = iv_scale(PI, F(1, 4))
    pi_iv = PI

    def sc_positive(a, b):
        # sin/cos for interval within [0, pi/2]
        if b <= quarter_pi[1]:
            return _taylor_sin_cos(a, b)
        # split at pi/4
        s1 = _taylor_sin_cos(a, min(b, quarter_pi[1]))
        if b <= half_pi[1]:
            # sin on [pi/4,pi/2] = cos(pi/2 - x), argument in [0,pi/4]
            cs = _taylor_sin_cos(half_pi[0] - b, half_pi[1] - quarter_pi[0])
            sn = (min(s1[0][0], cs[0][0]), max(s1[0][1], cs[1][1]))
            cc = _taylor_sin_cos(half_pi[0] - b, half_pi[1] - a)
            co = (min(s1[1][0], cc[0][0]), max(s1[1][1], cc[1][1]))
            return sn, co
        raise ValueError("out of range")

    def _taylor_sin_cos(a, b):
        # sin/cos on [a,b] subset [0, pi/4]
        def series(which):
            slo = Decimal(0)
            shi = Decimal(0)
            term_lo = Decimal(1)
            term_hi = Decimal(1)
            n = 0
            xmax = max(abs(a), abs(b))
            while True:
                # term = x^(2n+1)/(2n+1)! for sin, x^(2n)/(2n)! for cos
                if which == "sin":
                    t_lo = (a ** (2 * n + 1)) / Decimal(_fact(2 * n + 1)) if n else Decimal(0)
                    t_hi = (b ** (2 * n + 1)) / Decimal(_fact(2 * n + 1)) if n else Decimal(0)
                    if n == 0:
                        t_lo, t_hi = a, b
                else:
                    t_lo = (a ** (2 * n)) / Decimal(_fact(2 * n))
                    t_hi = (b ** (2 * n)) / Decimal(_fact(2 * n))
                if n % 2 == 0:
                    slo += t_lo
                    shi += t_hi
                else:
                    slo -= t_hi
                    shi -= t_lo
                nxt = (xmax ** (2 * n + (3 if which == "sin" else 2))) / Decimal(
                    _fact(2 * n + (3 if which == "sin" else 2)))
                if nxt < Decimal(10) ** Decimal(-58) and n > 4:
                    break
                n += 1
                if n > 60:
                    break
            return slo - nxt - EPS, shi + nxt + EPS
        return series("sin"), series("cos")

    # Reduce [l,h] to [0, pi/2] handling wrap: assume width < 2*pi
    if h - l > two_pi[1] - two_pi[0]:
        raise ValueError("interval too wide")
    if l >= Decimal(0) and h <= half_pi[1]:
        return sc_positive(l, h)
    if l >= half_pi[0] and h <= pi_iv[1]:
        # sin x = sin(pi - x), cos x = -cos(pi - x)
        s, c = sc_positive(pi_iv[0] - h, pi_iv[1] - l)
        return s, (-c[1], -c[0])
    if l >= -half_pi[0] and h <= Decimal(0):
        s, c = sc_positive(-h, -l)
        return (-s[1], -s[0]), c
    if l >= -pi_iv[0] and h <= -half_pi[1]:
        s, c = sc_positive(h + pi_iv[0], l + pi_iv[1])
        return (-s[1], -s[0]), (-c[1], -c[0])
    raise ValueError("reduction failed")


def _fact(n):
    r = 1
    for i in range(2, n + 1):
        r *= i
    return r


def iv_tan_pi_over(k):
    """Certified tan(pi/k) for integer k >= 3."""
    x = iv_div_pos(PI, iv_const(k))
    s, c = _sin_cos_cert(x)
    check("cos positive", c[0] > 0, f"k={k}")
    return iv_div_pos(s, c)


def iv_from_q3(x):
    """Certified Decimal interval for a + b*sqrt(3) with exact Fractions."""
    a, b = x
    da_lo = Decimal(a.numerator) / Decimal(a.denominator)
    da_hi = da_lo
    db_lo = Decimal(b.numerator) / Decimal(b.denominator)
    db_hi = db_lo
    lo = da_lo + min(db_lo * SQRT3_LO, db_lo * SQRT3_HI,
                     db_hi * SQRT3_LO, db_hi * SQRT3_HI) - EPS
    hi = da_hi + max(db_lo * SQRT3_LO, db_lo * SQRT3_HI,
                     db_hi * SQRT3_LO, db_hi * SQRT3_HI) + EPS
    return (lo, hi)


def iv_mid(x):
    return (x[0] + x[1]) / 2


def iv_num(x, digits=30):
    m = iv_mid(x)
    return f"{m:.{digits}f}"


# --------------------------------------------------------------------------
# Part 1: exact triangular-lattice minimal scaled center perimeter, n = 6..15.
# Independent reimplementation of the exact lattice search + witness check.
# --------------------------------------------------------------------------

def hull(points):
    def half(seq):
        h = []
        for x, y in seq:
            while len(h) > 1:
                a, b = h[-2]
                u, v = h[-1]
                if (u - a) * (y - b) > (v - b) * (x - a):
                    break
                h.pop()
            h.append((x, y))
        return h[:-1]
    return half(sorted(points)) + half(sorted(points, reverse=True))


def qdist(u, v):
    a, b = u[0] - v[0], u[1] - v[1]
    return a * a + b * b + a * b


def lattice_candidates(p):
    pts = []
    M = ((p + 3) ** 2 + 3) // 12
    for s in range((p + 2) // 3, 2 * p // 3 + 1):
        for x, y, z in combinations_with_replacement(range(s + 1), 3):
            if y + z > s or 3 * s - x - y - z != p:
                continue
            if (s + 1) * (s + 2) - sum(a * (a + 1) for a in (x, y, z)) != 2 * M:
                continue
            pts.append(frozenset((i, j) for i in range(s - y + 1)
                                 for j in range(max(0, x - i), min(s - i, s - z) + 1)))
    return pts


def is_witness(pts, p, k):
    v = hull(pts)
    straight = oblique = 0
    for a, b in zip(v, v[1:] + v[:1]):
        sq = qdist(a, b)
        if isqrt(sq) ** 2 == sq:
            straight += isqrt(sq)
        elif 3 * isqrt(sq // 3) ** 2 == sq:
            oblique += isqrt(sq // 3)
        else:
            return False
    return straight == p - 2 * k and oblique == k


def lattice_solve(n):
    """Exact minimal (p, k) over triangular-lattice hulls; comparison in
    Q(sqrt(3)) is exact integer arithmetic."""
    L = isqrt(12 * n - 4) - 2
    possible = []
    for p in range(L, isqrt(4 * L * L // 3) + 1):
        c = ((p + 3) ** 2 + 3) // 12 - n
        k = min(F(c), F(c + 6, 2))
        possible.append((p, c, k))
    # exact minimization of p - 2k + k*sqrt(3) in Q(sqrt(3))
    best = possible[0]
    for cand in possible[1:]:
        # compare cand vs best: value = p - 2k + k*sqrt3
        v_c = q3(cand[0], 0)
        v_c = qsub(v_c, q3(2 * 0, 0))
        val_c = (F(cand[0]) - 2 * cand[2], cand[2])
        val_b = (F(best[0]) - 2 * best[2], best[2])
        if qsign(qsub(val_c, val_b)) < 0:
            best = cand
    p, c, k = best
    check(f"lattice n={n} k integer", k.denominator == 1, f"k={k}")
    k = int(k)
    # certificate: no other candidate beats the best (exact)
    for j, _, t in possible:
        vj = (F(j) - 2 * t, t)
        vb = (F(p) - 2 * k, F(k))
        if j != p:
            check(f"lattice n={n} optimal p={p}", qsign(qsub(vb, vj)) <= 0, f"vs p={j}")
    for h in lattice_candidates(p):
        for cuts in combinations(hull(h), min(c, 6)):
            pts = set(h) - set(cuts)
            if len(pts) == n and is_witness(pts, p, k):
                return {"n": n, "p": p, "k": k, "perimeter": q3(p - 2 * k, k),
                        "points": sorted(pts)}
    return None


lattice = {}
for n in range(6, 16):
    w = lattice_solve(n)
    check(f"lattice n={n} witness found", w is not None)
    if w:
        lattice[n] = w
        print(f"lattice n={n}: P_lat = {qstr(w['perimeter'])} (k={w['k']})")

# Cross-check against known values (exact Q(sqrt(3)) equality)
expected = {6: q3(4, 1), 7: q3(6, 0), 8: q3(7, 0), 9: q3(6, 1), 10: q3(8, 0),
            11: q3(7, 1), 12: q3(9, 0), 13: q3(8, 1), 14: q3(10, 0), 15: q3(9, 1)}
for n, e in expected.items():
    check(f"lattice n={n} value", qsign(qsub(lattice[n]["perimeter"], e)) == 0,
          f"got {qstr(lattice[n]['perimeter'])} want {qstr(e)}")

# (a, b), k, boundary and strictly-interior center counts for n = 11..15.
# Boundary lattice points on the hull walk = number of steps = (p-2k) + k = p-k;
# m_int = n - (p - k).
for n in range(11, 16):
    a, b = lattice[n]["perimeter"]
    k = lattice[n]["k"]
    p = lattice[n]["p"]
    ea, eb = expected[n]
    check(f"lattice n={n} (a,b) expected", a == ea and b == eb,
          f"got ({a},{b}) want ({ea},{eb})")
    n_boundary = p - k
    m_int = n - n_boundary
    check(f"lattice n={n} m_int sane", 0 <= m_int <= n,
          f"m_int={m_int} boundary={n_boundary}")
    lattice[n]["boundary"] = n_boundary
    lattice[n]["m_int"] = m_int
    print(f"n={n}: P_lat = {qstr(lattice[n]['perimeter'])} (p={p}, k={k}), "
          f"boundary={n_boundary}, m_int={m_int}")

# --------------------------------------------------------------------------
# Part 2: reproduce the n = 9 and n = 10 angle-sum certificates exactly.
# Equation (4) majorant: S <= 30(m+1) + a*u + (b-a)*q, u = d-1,
# q = max(0, min(1,u) - r), r = sqrt(3)-1, a = 30(m+1)/r, b = 120/(1-r).
# --------------------------------------------------------------------------

R = q3(-1, 1)                       # sqrt(3)-1
ONE = q3(1, 0)
# exact division helper in Q(sqrt(3)): (a+b s)/(c+d s) with norm


def qdiv(x, y):
    a, b = x
    c, d = y
    nrm = c * c - 3 * d * d
    return ((a * c - 3 * b * d) / nrm, (b * c - a * d) / nrm)


A = {}
for m in range(1, 20):
    A[m] = qdiv(q3(30 * (m + 1)), R)
B = qdiv(q3(120), qsub(q3(2), q3(0, 1)))   # 120/(2-sqrt3)

# n=9 identity: 30*h*(m+1) + a*(k+r) + (b-a)*k*(1-r) = 360*m, h=9-m, k=m-2
n9_ok = True
for m in (3, 4, 5):
    h = 9 - m
    k = m - 2
    lhs = q3(30 * h * (m + 1))
    lhs = qadd(lhs, qmul(A[m], qadd(q3(k), R)))
    lhs = qadd(lhs, qmul(qsub(B, A[m]), qmul(q3(k), qsub(ONE, R))))
    ok = qsign(qsub(lhs, q3(360 * m))) == 0
    n9_ok = n9_ok and ok
    check(f"n9 certificate identity m={m}", ok, f"lhs={qstr(lhs)}")
check("N9_N10_ANGLE_SUM_REPRO part1", n9_ok)

# affine coefficient identity: a*r + b*(1-r) = 30*(m+5)
for m in range(1, 10):
    lhs = qadd(qmul(A[m], R), qmul(B, qsub(ONE, R)))
    check(f"affine coeff identity m={m}", qsign(qsub(lhs, q3(30 * (m + 5)))) == 0)

# n=10 identity: 30*((10-m)(m+1) + (m+5)(m-2)) = 360*m  (pure integer)
for m in (3, 4, 5):
    lhs = 30 * ((10 - m) * (m + 1) + (m + 5) * (m - 2))
    check(f"n10 certificate identity m={m}", lhs == 360 * m, f"lhs={lhs}")

# --------------------------------------------------------------------------
# Part 3: frontier operator test for n = 11..14.
# For every split (k boundary centers, m interior, k + m = n):
#   (a) trivial: p >= k
#   (b) area: Oler n <= 1 + p/2 + 2A/sqrt3 and A <= p^2/(4 k tan(pi/k))
#       => p^2 + c p - c (n-1) >= 0, c = sqrt(3) k tan(pi/k)
#   (c) winding with affine viewing-angle majorant:
#       360 m <= 30 k (m+1) + 30 (m+5) (p - k)
#       => p >= k + (12 m - k (m+1)) / (m+5)          [exact Fraction]
#   (c') piecewise (4) with bonus sum bound, m >= 3:
#       p >= k + [360 m - 30 k (m+1) - (b-a)(m-2)(1-r)] / a   [certified]
# --------------------------------------------------------------------------

sqrt3_iv = (SQRT3_LO, SQRT3_HI)


def frontier_case(n, k):
    m = n - k
    p_triv = iv_const(k)
    # area lower bound
    t = iv_tan_pi_over(k)
    c_iv = iv_mul(sqrt3_iv, iv_scale(t, k))
    # positive root of p^2 + c p - c (n-1) = 0
    disc = iv_add(iv_mul(c_iv, c_iv),
                  iv_scale(iv_mul(c_iv, iv_const(n - 1)), 4))
    root = iv_div_pos(iv_sub(iv_sqrt_pos(disc), c_iv), iv_const(2))
    p_area = root
    # winding affine (exact)
    p_wind_exact = F(k) + (12 * m - k * (m + 1)) / F(m + 5)
    p_wind = iv_from_q3(q3(p_wind_exact))
    # winding piecewise (certified), only m >= 3
    p_pw = None
    if m >= 3:
        kk = m - 2
        num = qsub(q3(360 * m), q3(30 * k * (m + 1)))
        num = qsub(num, qmul(qsub(B, A[m]), qmul(q3(kk), qsub(ONE, R))))
        pw_val = qadd(q3(k), qdiv(num, A[m]))
        p_pw = iv_from_q3(pw_val)
    cands = [p_triv, p_area, p_wind] + ([p_pw] if p_pw else [])
    p_lb = (min(c[0] for c in cands), max(c[1] for c in cands))
    # actually lower bound is the MAX of the lower bounds
    p_lb = (max(c[0] for c in cands), max(c[1] for c in cands))
    return {"k": k, "m": m, "p_triv": p_triv, "p_area": p_area,
            "p_wind": p_wind, "p_wind_pw": p_pw, "p_lb": p_lb,
            "p_wind_exact": str(p_wind_exact)}


frontier = {}
for n in (11, 12, 13, 14):
    plat = lattice[n]["perimeter"]
    plat_iv = iv_from_q3(plat)
    cases = []
    for k in range(3, n):  # non-collinear splits with m >= 1
        c = frontier_case(n, k)
        m = c["m"]
        # Exact angle-sum slack of the affine viewing-angle majorant (eq (4)
        # combined form) evaluated at the lattice perimeter:
        #   max_S = 30*k*(m+1) + 30*(m+5)*(P_lat - k)   in Q(sqrt(3))
        #   slack = max_S - 360*m ;  slack < 0  <=>  case CLOSED by majorant
        max_S = qadd(q3(30 * k * (m + 1)),
                     qmul(q3(30 * (m + 5)), qsub(plat, q3(k))))
        slack = qsub(max_S, q3(360 * m))
        c["angle_slack"] = slack
        c["angle_slack_dec"] = iv_from_q3(slack)
        c["angle_closed"] = qsign(slack) < 0
        # gap = P_lat - P_lb; closed iff certified p_lb.lo >= plat.hi,
        # i.e. gap.hi <= 0 (lower bound exceeds lattice perimeter).
        gap_lo = iv_sub(plat_iv, c["p_lb"])[0]
        c["gap_lo"] = gap_lo
        c["gap_hi"] = iv_sub(plat_iv, c["p_lb"])[1]
        c["closed"] = bool(c["gap_hi"] <= 0)
        cases.append(c)
    # collinear / all-boundary cases
    collinear_p = 2 * (n - 1)
    check(f"n={n} collinear case closed", collinear_p >= iv_from_q3(plat)[1])
    allb_p = n  # m = 0: p >= k = n
    check(f"n={n} all-boundary case closed", allb_p >= iv_from_q3(plat)[1])
    frontier[n] = {"p_lat": qstr(plat), "p_lat_iv": plat_iv, "cases": cases}
    n_closed = sum(1 for c in cases if c["closed"])
    open_cases = [c for c in cases if not c["closed"]]
    if open_cases:
        # bottleneck = open split closest to closing (smallest gap.hi)
        bott = min(open_cases, key=lambda c: c["gap_hi"])
        verdict = "OPEN"
    else:
        bott = None
        verdict = "CLOSED"
    frontier[n]["n_closed"] = n_closed
    frontier[n]["verdict"] = verdict
    if bott:
        frontier[n]["bottleneck"] = {"k": bott["k"], "m": bott["m"],
                                     "gap": iv_num((bott["gap_lo"], bott["gap_hi"]), 25)}
        print(f"n={n}: closed {n_closed}/{len(cases)} splits, bottleneck "
              f"(k,m)=({bott['k']},{bott['m']}) gap~{iv_num((bott['gap_lo'], bott['gap_hi']))}")
    else:
        print(f"n={n}: CLOSED all {len(cases)} splits")

# sharpened piecewise bound already included in p_lb for m>=3; report whether
# it changes any verdict vs affine-only
for n in (11, 12, 13, 14):
    diff = []
    for c in frontier[n]["cases"]:
        if c["p_wind_pw"] is not None:
            # does piecewise beat affine lower bound?
            if c["p_wind_pw"][1] > c["p_wind"][1] + Decimal(10) ** Decimal(-40):
                diff.append((c["k"], c["m"]))
    frontier[n]["piecewise_improves"] = diff

def iv_ser(x):
    return {"lo": str(x[0]), "hi": str(x[1])}


# Angle-majorant-only summary per n: which (n, m_int) cases does eq (4)
# alone close, and what is the exact smallest surviving slack?
for n in (11, 12, 13, 14):
    ac = [c for c in frontier[n]["cases"] if c["angle_closed"]]
    ao = [c for c in frontier[n]["cases"] if not c["angle_closed"]]
    frontier[n]["angle_closed"] = [(c["k"], c["m"]) for c in ac]
    frontier[n]["angle_open"] = [(c["k"], c["m"]) for c in ao]
    if ao:
        # smallest slack = min over open cases by certified decimal lower bound
        s = min(ao, key=lambda c: c["angle_slack_dec"][0])
        frontier[n]["smallest_angle_slack"] = {
            "k": s["k"], "m": s["m"], "slack": qstr(s["angle_slack"]),
            "slack_dec": iv_ser(s["angle_slack_dec"])}
    else:
        frontier[n]["smallest_angle_slack"] = None
    print(f"n={n}: angle majorant alone closes {len(ac)}/{len(frontier[n]['cases'])} "
          f"splits; open (k,m)={frontier[n]['angle_open']}")

# --------------------------------------------------------------------------
# Certificate JSON
# --------------------------------------------------------------------------

def iv_ser(x):
    return {"lo": str(x[0]), "hi": str(x[1])}


cert = {
    "total_checks": TOTAL,
    "failures": FAILURES,
    "lattice": {str(n): {"perimeter": qstr(lattice[n]["perimeter"])}
                for n in lattice},
    "n9_n10_angle_sum_repro": "PASS" if FAILURES == 0 else "FAIL",
    "frontier": {},
}
for n in (11, 12, 13, 14):
    cert["frontier"][str(n)] = {
        "p_lat": frontier[n]["p_lat"],
        "n_closed": frontier[n]["n_closed"],
        "n_cases": len(frontier[n]["cases"]),
        "verdict": frontier[n]["verdict"],
        "bottleneck": frontier[n].get("bottleneck"),
        "piecewise_improves": frontier[n]["piecewise_improves"],
        "angle_closed": frontier[n]["angle_closed"],
        "angle_open": frontier[n]["angle_open"],
        "smallest_angle_slack": frontier[n]["smallest_angle_slack"],
        "cases": [{"k": c["k"], "m": c["m"], "closed": c["closed"],
                   "angle_closed": c["angle_closed"],
                   "angle_slack": qstr(c["angle_slack"]),
                   "angle_slack_dec": iv_ser(c["angle_slack_dec"]),
                   "p_wind_exact": c["p_wind_exact"],
                   "p_area": iv_ser(c["p_area"]),
                   "p_wind_pw": iv_ser(c["p_wind_pw"]) if c["p_wind_pw"] else None,
                   "p_lb": iv_ser(c["p_lb"]),
                   "gap": iv_ser((c["gap_lo"], c["gap_hi"]))}
                  for c in frontier[n]["cases"]],
    }
# lattice entries: fill m_int cleanly
for n in lattice:
    w = lattice[n]
    cert["lattice"][str(n)] = {
        "perimeter": qstr(w["perimeter"]),
        "a": str(w["perimeter"][0]),
        "b": str(w["perimeter"][1]),
        "k_oblique": w["k"],
        "hull_p": w["p"],
        "boundary": w.get("boundary", w["p"] - w["k"]),
        "m_int": w.get("m_int", n - (w["p"] - w["k"])),
    }

blob = json.dumps(cert, indent=1, sort_keys=True)
digest = hashlib.sha256(blob.encode()).hexdigest()
cert["CERT_SHA256"] = digest
out = Path(__file__).resolve().parent / "DISK_PERIMETERS_N11_12_CERT.json"
out.write_text(json.dumps(cert, indent=1, sort_keys=True) + "\n")
print(f"TOTAL_CHECKS={TOTAL} FAILURES={FAILURES}")
print(f"CERT_SHA256={digest}")
if FAILURES:
    sys.exit(1)
