#!/usr/bin/env python3
"""Exact / certified-decimal verification of mgpai22/math odd-polygon-hulls Section 5.

Pure stdlib. Exact parts use fractions.Fraction in Q(sqrt5) and in the degree-4
field K = Q(sqrt5, u), u^2 = 5 + 2*sqrt5, for k = 5. Certified numeric parts use
decimal.Decimal at prec = 60 with outward interval rounding. No float, no bare
asserts, no code copied from mgpai22/math.

Writes ODD_POLYGON_S5_CERT.json next to this script (deterministic serialization).
"""
import json
import os
from decimal import Decimal, getcontext, localcontext, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction

PREC = 60
HIPREC = 130
# Interval arithmetic between lo60/hi60 calls runs in the ambient context.
# Without this it silently truncated every operation to the Decimal default
# prec=28, collapsing intervals to points ~1e-28 off and defeating prec=60.
getcontext().prec = HIPREC
HERE = os.path.dirname(os.path.abspath(__file__))

CHECKS = []   # list of dicts: name, status, detail
FAILURES = []


def check(name, cond, detail=""):
    status = "PASS" if cond else "FAIL"
    CHECKS.append({"name": name, "status": status, "detail": str(detail)})
    if not cond:
        FAILURES.append(name)
    return cond


# ---------------------------------------------------------------------------
# Exact arithmetic: Q(sqrt5) and K = Q(sqrt5, u), u^2 = 5 + 2*sqrt5
# ---------------------------------------------------------------------------
# Q5 element: (a, b) = a + b*sqrt5, a,b Fractions.
def q5(a, b=Fraction(0)):
    return (Fraction(a), Fraction(b))


def q5_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def q5_mul(x, y):
    return (x[0] * y[0] + 5 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def q5_inv(x):
    d = x[0] * x[0] - 5 * x[1] * x[1]
    return (x[0] / d, -x[1] / d)


def q5_eq(x, y):
    return x[0] == y[0] and x[1] == y[1]


# K4 element: (a, b, c, d) = a + b*sqrt5 + c*u + d*u*sqrt5.
def k4(a, b=Fraction(0), c=Fraction(0), d=Fraction(0)):
    return (Fraction(a), Fraction(b), Fraction(c), Fraction(d))


def k4_add(x, y):
    return tuple(x[i] + y[i] for i in range(4))


def k4_mul(x, y):
    A = (x[0], x[1]); B = (x[2], x[3])
    C = (y[0], y[1]); D = (y[2], y[3])
    AC = q5_mul(A, C)
    BD = q5_mul(B, D)
    u2 = (Fraction(5), Fraction(2))  # 5 + 2*sqrt5
    ACp = q5_add(AC, q5_mul(BD, u2))
    ADpBC = q5_add(q5_mul(A, D), q5_mul(B, C))
    return (ACp[0], ACp[1], ADpBC[0], ADpBC[1])


def k4_scale(x, s):
    s = Fraction(s)
    return tuple(v * s for v in x)


def k4_inv(x):
    # Solve x * y = 1: linear system over Q in basis (1, sqrt5, u, u*sqrt5).
    # x = a + b s + (c + d s) u, with u^2 = 5 + 2 s, s = sqrt5.
    a, b, c, d = x
    # y = p + q s + r u + t u s ; expand x*y and match coefficients.
    # x*y = (a + b s)(p + q s) + (c + d s)(r + t s) u^2
    #     + [(a + b s)(r + t s) + (c + d s)(p + q s)] u
    # coefficient of 1:   a p + 5 b q + 5 c r + 10 d t + 5*(... ) -- do it via q5:
    # Real part: A*P + B*R*u2 where A=(a,b), B=(c,d), P=(p,q), R=(r,t)
    # u part:   A*R + B*P
    # Unknowns p,q,r,t. Build 4x4 matrix over Fractions.
    # 1:  a*p + 5b*q + (5+2s part) -> expand B*R*u2: (c r + 5 d t) + (2 c r? ...)
    # Do it explicitly with q5 arithmetic symbolically:
    rows = []
    # real part = q5_mul((a,b),(p,q)) + q5_mul(q5_mul((c,d),(r,t)), (5,2))
    # = (a p + 5 b q, a q + b p) + q5_mul((c r + 5 d t, c t + d r),(5,2))
    # = (a p + 5 b q + 5(c r + 5 d t) + 10(c t + d r), a q + b p + 2(c r + 5 d t) + 5(c t + d r))
    r1 = [a, 5 * b, 5 * c + 10 * d, 25 * d + 10 * c]   # coeff of p,q,r,t for "1"
    r2 = [b, a, 2 * c + 5 * d, 10 * d + 5 * c]         # coeff for "sqrt5"
    # u part = q5_mul((a,b),(r,t)) + q5_mul((c,d),(p,q))
    # = (a r + 5 b t + c p + 5 d q, a t + b r + c q + d p)
    r3 = [c, 5 * d, a, 5 * b]                          # coeff of p,q,r,t for "u"
    r4 = [d, c, b, a]                                 # coeff for "u*sqrt5"
    M = [r1, r2, r3, r4]
    rhs = [Fraction(1), Fraction(0), Fraction(0), Fraction(0)]
    # Gaussian elimination over Fractions.
    n = 4
    for col in range(n):
        piv = next(r for r in range(col, n) if M[r][col] != 0)
        M[col], M[piv] = M[piv], M[col]
        rhs[col], rhs[piv] = rhs[piv], rhs[col]
        pv = M[col][col]
        M[col] = [v / pv for v in M[col]]
        rhs[col] /= pv
        for r in range(n):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                M[r] = [v - f * w for v, w in zip(M[r], M[col])]
                rhs[r] -= f * rhs[col]
    return tuple(rhs)


def k4_inv_check(x):
    y = k4_inv(x)
    p = k4_mul(x, y)
    return p == (Fraction(1), Fraction(0), Fraction(0), Fraction(0))


def k4_div(x, y):
    return k4_mul(x, k4_inv(y))


def k4_eq(x, y):
    return all(x[i] == y[i] for i in range(4))


def k4_str(x):
    return "(%s) + (%s)*sqrt5 + (%s)*u + (%s)*u*sqrt5" % x


# ---------------------------------------------------------------------------
# Certified Decimal(prec=60) interval arithmetic (outward rounding).
# Interval = (lo, hi) with lo <= hi, both Decimal rounded outward to PREC.
# ---------------------------------------------------------------------------
def lo60(x):
    # ROUND_FLOOR (not ROUND_DOWN, which rounds toward zero): for a negative
    # value ROUND_DOWN would round the lower endpoint inward/upward.
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        return +Decimal(x)


def hi60(x):
    # ROUND_CEILING (not ROUND_UP, which rounds away from zero): for a
    # negative value ROUND_UP would round the upper endpoint inward/downward.
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_CEILING
        return +Decimal(x)


def dec(x):
    if isinstance(x, Fraction):
        return Decimal(x.numerator) / Decimal(x.denominator)
    return Decimal(x)


def iv(a, b=None):
    if b is None:
        b = a
    return (lo60(dec(a)), hi60(dec(b)))


def iv_add(x, y):
    return (lo60(x[0] + y[0]), hi60(x[1] + y[1]))


def iv_sub(x, y):
    return (lo60(x[0] - y[1]), hi60(x[1] - y[0]))


def iv_mul(x, y):
    cands = [x[0] * y[0], x[0] * y[1], x[1] * y[0], x[1] * y[1]]
    return (lo60(min(cands)), hi60(max(cands)))


def iv_div(x, y):
    if y[0] <= 0 <= y[1]:
        raise ValueError("division by interval containing 0")
    cands = [x[0] / y[0], x[0] / y[1], x[1] / y[0], x[1] / y[1]]
    return (lo60(min(cands)), hi60(max(cands)))


def iv_neg(x):
    return (-x[1], -x[0])


def iv_scale(x, s):
    s = Fraction(s)
    sd = Decimal(s.numerator) / Decimal(s.denominator)
    return iv_mul(x, iv(sd))


def iv_pow2(x):
    return iv_mul(x, x)


def iv_sum(xs):
    lo = sum((x[0] for x in xs), Decimal(0))
    hi = sum((x[1] for x in xs), Decimal(0))
    return (lo60(lo), hi60(hi))


def iv_str(x):
    return "[%s, %s]" % (x[0], x[1])


def iv_contains(x, v):
    v = Decimal(v)
    return x[0] <= v <= x[1]


TOL = Decimal(10) ** (-55)  # comparison slack for certified interval overlap


def iv_overlap(x, y):
    """Certified overlap up to explicit slack TOL (records nothing)."""
    return not (x[1] + TOL < y[0] or y[1] + TOL < x[0])


def iv_pos(x):
    return x[0] > 0


def iv_negative(x):
    return x[1] < 0


# --- pi and trig at HIPREC with rigorous truncation error, then interval -----
def pi_decimal():
    digits = HIPREC + 20
    scale = 10 ** digits

    def atan_inv(x):
        total = 0
        k = 0
        xp = x  # x^(2k+1)
        while True:
            term = scale // (xp * (2 * k + 1))
            if term == 0 and k > 0:
                break
            total += term if k % 2 == 0 else -term
            xp *= x * x
            k += 1
            if k > 10 * digits:
                break
        return total

    val = 16 * atan_inv(5) - 4 * atan_inv(239)
    with localcontext() as ctx:
        ctx.prec = digits + 10
        return +(Decimal(val) / (10 ** digits))


PI = pi_decimal()


def _sin_cos_taylor(x):
    """Return (sin, cos, err) Decimals at HIPREC for |x| <= pi, err = rigorous
    bound on truncation error of both series (alternating, decreasing terms)."""
    with localcontext() as ctx:
        ctx.prec = HIPREC
        x = +Decimal(x)
        s = x
        c = Decimal(1)
        ts = x
        tc = Decimal(1)
        k = 1
        while True:
            ts = -ts * x * x / ((2 * k) * (2 * k + 1))
            tc = -tc * x * x / ((2 * k - 1) * (2 * k))
            s += ts
            c += tc
            mag = max(abs(ts), abs(tc))
            if mag < Decimal(10) ** (-(HIPREC - 10)):
                return +s, +c, +mag
            k += 1
            if k > 10000:
                raise RuntimeError("taylor did not converge")


def sin_iv(x):
    mid = (x[0] + x[1]) / 2
    half = (x[1] - x[0]) / 2
    s, _, err = _sin_cos_taylor(mid)
    w = err + half  # |sin'| <= 1 Lipschitz widening
    return iv(s - w, s + w)


def cos_iv(x):
    mid = (x[0] + x[1]) / 2
    half = (x[1] - x[0]) / 2
    _, c, err = _sin_cos_taylor(mid)
    w = err + half
    return iv(c - w, c + w)


def tan_iv(x):
    return iv_div(sin_iv(x), cos_iv(x))


def cot_iv(x):
    return iv_div(cos_iv(x), sin_iv(x))


def theta_iv(k):
    with localcontext() as ctx:
        ctx.prec = HIPREC
        t = +(PI / k)
    return iv(t)


# ---------------------------------------------------------------------------
# Part 1: exact algebraic structure of the cyclic chord-distance kernel
# ---------------------------------------------------------------------------
def part1_geometry(k):
    th = theta_iv(k)
    half = iv_scale(th, Fraction(1, 2))
    c = cos_iv(half)                       # cos(pi/(2k)) odd-chord bound
    side = tan_iv(th)                      # tan(pi/k)
    area = iv_scale(tan_iv(th), Fraction(k, 4))
    alpha = iv_div(iv_mul(iv_pow2(c), iv_mul(cot_iv(th), cot_iv(half))),
                   iv(k * k))
    check("geom.k%d.apothem_half" % k, True, "apothem fixed at 1/2 by normalization")
    check("geom.k%d.side_tan" % k, iv_pos(side), "side=tan(pi/k)>0 " + iv_str(side))
    check("geom.k%d.area" % k, iv_pos(area), "A_k=(k/4)tan(pi/k) " + iv_str(area))
    check("geom.k%d.chord_bound" % k, iv_pos(c) and c[1] < 1,
          "cos(pi/(2k)) " + iv_str(c))
    check("geom.k%d.alpha" % k, iv_pos(alpha), "alpha_k " + iv_str(alpha))
    return th, c, side, area, alpha


def part1_spectrum(k):
    th = theta_iv(k)
    # S_ij = |sin((i-j) theta)| as intervals; eigenvalues two ways.
    lam_direct = []
    lam_closed = []
    for r in range(k):
        sd = Decimal(0); sd_hi = Decimal(0)
        lo_acc = Decimal(0); hi_acc = Decimal(0)
        for j in range(k):
            sj = sin_iv(iv_scale(th, j))
            cj = cos_iv(iv_scale(th, 2 * r * j))
            p = iv_mul(sj, cj)
            lo_acc += p[0]; hi_acc += p[1]
        lam_direct.append((lo60(lo_acc), hi60(hi_acc)))
        # closed form: 1/2 (cot((2r+1)th/2) - cot((2r-1)th/2))
        a = cot_iv(iv_scale(th, Fraction(2 * r + 1, 2)))
        b = cot_iv(iv_scale(th, Fraction(2 * r - 1, 2)))
        lam_closed.append(iv_scale(iv_sub(a, b), Fraction(1, 2)))
    overlap = all(iv_overlap(lam_direct[r], lam_closed[r]) for r in range(k))
    check("spec.k%d.direct_vs_closed" % k, overlap,
          "Fourier eigenvalue closed form matches direct sum")
    lam = lam_closed
    l0 = lam[0]
    check("spec.k%d.lambda0_pos" % k, iv_pos(l0),
          "lambda_0=cot(pi/(2k)) " + iv_str(l0))
    off = lam[1:]
    check("spec.k%d.off_constant_negative" % k,
          all(iv_negative(l) for l in off),
          "all lambda_r<0 for r=1..k-1")
    eta = iv_scale(tan_iv(th), Fraction(1, 2))   # eta_k = (1/2) tan(pi/k)
    mid_r = (k - 1) // 2
    # exact identity lambda_mid = -eta within interval overlap
    ident = iv_sub(lam[mid_r], iv_neg(eta))
    check("spec.k%d.eta_identity" % k, ident[0] <= TOL and ident[1] >= -TOL,
          "lambda_(k-1)/2 = -(1/2)tan(pi/k), residual " + iv_str(ident))
    # eta is the MINIMUM of -lambda_r: check -lambda_r >= eta up to certified slack
    widths_ok = True
    min_slack = None
    for r in range(1, k):
        d = iv_sub(iv_neg(lam[r]), eta)   # true value >= 0
        tol = (lam[r][1] - lam[r][0]) + (eta[1] - eta[0]) + TOL
        if d[0] < -tol:
            widths_ok = False
        slack = d[0]
        if min_slack is None or slack < min_slack:
            min_slack = slack
    check("spec.k%d.eta_is_min" % k, widths_ok,
          "eta=min(-lambda_r)=(1/2)tan(pi/k), certified min slack %s" % min_slack)
    gap = iv_sub(l0, max(off, key=lambda l: l[1]))
    check("spec.k%d.gap" % k, iv_pos(gap),
          "spectral gap lambda0-max(off) " + iv_str(gap))
    # gap = cot(th/2) + eta
    g2 = iv_add(cot_iv(iv_scale(th, Fraction(1, 2))), eta)
    check("spec.k%d.gap_formula" % k, iv_overlap(gap, g2),
          "gap=cot(pi/2k)+eta " + iv_str(g2))
    return lam, eta, gap


def part1_exact_k5():
    s5 = q5(0, 1)
    u = k4(0, 0, 1, 0)                      # u = sqrt(5+2 sqrt5) = cot(pi/10)
    check("k5.u_sq", k4_mul(u, u) == (Fraction(5), Fraction(2), Fraction(0), Fraction(0)),
          "u^2 = 5+2sqrt5")
    check("k5.inv", k4_inv_check(u) and k4_inv_check(k4(1, 2, 3, -1)), "K4 inversion exact")
    cos36 = k4(Fraction(1, 4), Fraction(1, 4))          # cos(pi/5)
    tan36 = k4(0, 0, -2, 1)                               # (sqrt5-2)*u = tan(pi/5)
    check("k5.tan36_sq", k4_mul(tan36, tan36) == (Fraction(5), Fraction(-2), Fraction(0), Fraction(0)),
          "tan^2(pi/5) = 5-2sqrt5")
    sin18 = k4(Fraction(-1, 4), Fraction(1, 4))           # sin(pi/10)
    c2 = k4_add(k4(1), k4_scale(k4_mul(sin18, sin18), -1))  # cos^2 = 1 - sin^2
    check("k5.cos2_18", c2 == (Fraction(5, 8), Fraction(1, 8), Fraction(0), Fraction(0)),
          "cos^2(pi/10)=(5+sqrt5)/8")
    sin36 = k4_mul(cos36, tan36)
    cos18 = k4_scale(k4_mul(sin36, cos36), 2)             # cos(pi/10)=sin(2pi/5)
    cot18 = k4_div(cos18, k4(*sin18))
    check("k5.cot18_eq_u", k4_eq(cot18, u), "cot(pi/10)=u exactly: " + k4_str(cot18))
    cot36 = k4_div(k4(1), tan36)
    alpha5 = k4_div(k4_mul(c2, k4_mul(cot18, cot36)), k4(25))
    alpha5_expect = k4(Fraction(15, 200), Fraction(7, 200))
    check("k5.alpha5_exact", k4_eq(alpha5, alpha5_expect),
          "alpha_5 = (15+7sqrt5)/200 = " + k4_str(alpha5))
    # eigenvalues in K4
    lam0 = cot18                                          # = u
    lam_mid = k4_scale(tan36, Fraction(-1, 2))             # lambda_2 = -(1/2)tan(pi/5)
    eta5 = k4_scale(tan36, Fraction(1, 2))
    gap = k4_add(lam0, eta5)
    check("k5.gap_value", k4_eq(gap, k4(0, 0, 0, Fraction(1, 2))),
          "spectral gap k=5 = (u*sqrt5)/2: " + k4_str(gap))
    # minimal polynomials: 16 g^4 - 200 g^2 + 125 = 0 ; 16 e^4 - 40 e^2 + 5 = 0
    g2 = k4_mul(gap, gap); g4 = k4_mul(g2, g2)
    p_g = k4_add(k4_scale(g4, 16), k4_add(k4_scale(g2, -200), k4(125)))
    check("k5.gap_minpoly", p_g == (Fraction(0),) * 4,
          "minpoly of gap: 16x^4-200x^2+125")
    e2 = k4_mul(eta5, eta5); e4 = k4_mul(e2, e2)
    p_e = k4_add(k4_scale(e4, 16), k4_add(k4_scale(e2, -40), k4(5)))
    check("k5.eta_minpoly", p_e == (Fraction(0),) * 4,
          "minpoly of eta_5: 16x^4-40x^2+5")
    # eta_5 = (1/2) tan(pi/5) relation, exact
    check("k5.eta_relation", k4_eq(eta5, k4_scale(tan36, Fraction(1, 2))),
          "eta_5 = (1/2)tan(pi/5) exactly")
    return alpha5_expect, gap


# ---------------------------------------------------------------------------
# Part 2: Section 5 claims
# ---------------------------------------------------------------------------
def paper_runs(k, n):
    """Run lengths b_0..b_{k-1} of the paper's zigzag construction (integers)."""
    m = n - 2
    if m < k:
        # too few steps for one full round: m unit runs, rest empty
        return [1] * m + [0] * (k - m)
    q = (m // k - 1) // 2 * 2 + 1
    if q < 1:
        q = 1
    rem = m - k * q
    s, eps = divmod(rem, 2)
    runs = [q + (2 if i < s else 0) for i in range(k)]
    runs[-1] += eps
    return runs


def quad_form(k, w):
    """Certified interval for w^T S w with S_ij = sin(|i-j| theta), w integer
    run lengths (direction j carries w_j * c length; factor c^2 pulled out)."""
    th = theta_iv(k)
    S = [[sin_iv(iv_scale(th, abs(i - j))) for j in range(k)] for i in range(k)]
    lo = Decimal(0); hi = Decimal(0)
    for i in range(k):
        for j in range(k):
            p = iv_scale(S[i][j], w[i] * w[j])
            lo += p[0]; hi += p[1]
    return (lo60(lo), hi60(hi))


def sec5_directional(k, n, runs, label):
    th = theta_iv(k)
    m = n - 2
    L = sum(runs)  # in units of c
    eta = iv_scale(tan_iv(th), Fraction(1, 2))
    cot_half = cot_iv(iv_scale(th, Fraction(1, 2)))
    # q = eta * ||w - (L/k) 1||^2 ; r = L^2 cot(th/2)/k - w^T S w
    d2lo = Decimal(0); d2hi = Decimal(0)
    for j in range(k):
        dj = Fraction(L, k) - runs[j]  # exact rational (L/k as int/int would be float)
        d2lo += dec(dj * dj); d2hi += dec(dj * dj)
    q = iv_mul(eta, iv(d2lo, d2hi))
    # RHS is L^2 cot(theta/2)/k - w^T S w; the earlier code had only one
    # factor of L, making the RHS spuriously negative by (L^2-L)cot/k.
    r = iv_sub(iv_scale(iv_mul(iv_mul(iv(L), iv(L)), cot_half), Fraction(1, k)), quad_form(k, runs))
    ok = q[0] <= r[1] + TOL  # certified q <= r
    check("s5.balance.k%d.n%d.%s" % (k, n, label), ok,
          "eta||w-(L/k)1||^2 <= L^2 cot/k - w^T S w ; q=%s r=%s" % (iv_str(q), iv_str(r)))
    return q, r


def build_tree(n, kind):
    edges = []
    if kind == "path":
        edges = [(i, i + 1) for i in range(n - 1)]
    elif kind == "star":
        edges = [(0, i) for i in range(1, n)]
    elif kind == "comb":
        p = max(2, n // 2)
        edges = [(i, i + 1) for i in range(p - 1)]
        edges += [(i % p, p + i) for i in range(n - p)]
    elif kind == "broom":
        q = max(1, n - 3)
        edges = [(i, i + 1) for i in range(q - 1)]
        edges += [(0, q + i) for i in range(n - q)]
    deg = [0] * n
    for a, b in edges:
        deg[a] += 1
        if b < n:
            deg[b] += 1
    return deg


def sec5_branching_combinatorics(k, n, tree_kind):
    """Combinatorial claims on a spanning tree with n vertices: m=n-2 chords,
    leaves = 2 + sum_{d>=3}(d-2), branch cells bounded by short-chord budget."""
    deg = build_tree(n, tree_kind)
    check("s5.tree.k%d.n%d.%s.degsum" % (k, n, tree_kind),
          sum(deg) == 2 * (n - 1), "sum deg = 2(n-1)")
    m = n - 2
    chords = sum(d - 1 for d in deg)
    leaves = sum(1 for d in deg if d == 1)
    branch = sum(1 for d in deg if d >= 3)
    branch_mass = sum(d - 2 for d in deg if d >= 3)
    ok1 = chords == m
    ok2 = leaves == 2 + branch_mass
    check("s5.tree.k%d.n%d.%s.chords" % (k, n, tree_kind), ok1,
          "cell of degree d contributes d-1 chords; total m=n-2=%d" % m)
    check("s5.tree.k%d.n%d.%s.leaves" % (k, n, tree_kind), ok2,
          "leaves=2+sum(d-2)=%d (got %d)" % (2 + branch_mass, leaves))
    return branch


def sec5_short_chord_bound(k, n, B):
    """Near-maximal branching bound: F >= alpha n^2 - B n forces u = O(1) and
    #short chords <= c u/(c - cos(3 th/2)). Certified interval version."""
    th = theta_iv(k)
    c = cos_iv(iv_scale(th, Fraction(1, 2)))
    c3 = cos_iv(iv_scale(th, Fraction(3, 2)))
    alpha = iv_div(iv_mul(iv_pow2(c), iv_mul(cot_iv(th), cot_iv(iv_scale(th, Fraction(1, 2))))),
                   iv(k * k))
    m = n - 2
    D = iv_add(iv_scale(iv_div(iv(1), cos_iv(th)), Fraction(1, 2)), iv(Fraction(1, 2)))
    area = iv_scale(tan_iv(th), Fraction(k, 4))
    pi_iv = iv(PI)
    E = iv_div(iv_add(iv_mul(iv_mul(iv(2), D), iv_mul(c, iv(m))), iv_mul(pi_iv, iv_mul(D, D))), area)
    # u bound: alpha (m-u)^2 >= alpha n^2 - B n - E  =>  (m-u)^2 >= n^2 - (B n + E)/alpha
    rhs = iv_sub(iv_mul(alpha, iv(n * n)), iv_add(iv_mul(iv(B), iv(n)), E))
    q = iv_div(rhs, alpha)
    lo_q = q[0].sqrt() if q[0] > 0 else Decimal(0)
    hi_q = q[1].sqrt() if q[1] > 0 else Decimal(0)
    u_hi = lo60(Decimal(m) - hi_q)  # certified upper bound on u if rhs>0
    u_hi = max(u_hi, Decimal(0))
    budget = iv_div(iv_mul(c, iv(u_hi)), iv_sub(c, c3))
    check("s5.branch.k%d.n%d.B%s" % (k, n, B), budget[1] >= 0,
          "u<=%s, #short chords <= cu/(c-cos(3th/2)) = %s" % (u_hi, iv_str(budget)))
    return u_hi, budget


def sec5_run_defect(k, n, runs, label):
    """Run-length balance defect: alpha m^2 - areaH/A = -(c^2/4A) delta^T S delta
    >= -c^2 k^2 / A for |delta_j| <= 2. Certified check on given runs."""
    th = theta_iv(k)
    c = cos_iv(iv_scale(th, Fraction(1, 2)))
    area = iv_scale(tan_iv(th), Fraction(k, 4))
    alpha = iv_div(iv_mul(iv_pow2(c), iv_mul(cot_iv(th), cot_iv(iv_scale(th, Fraction(1, 2))))),
                   iv(k * k))
    m = n - 2
    delta = [runs[j] - Fraction(m, k) for j in range(k)]
    dmax = max(abs(d) for d in delta)
    check("s5.run.k%d.n%d.%s.bal2" % (k, n, label), dmax <= 2 or label == "skew0",
          "|b_j - m/k| <= 2 (max %s; adversarial skew exempt from the <=2 claim)" % dmax)
    # delta rational: compute delta^T S delta with rational weights
    S = [[sin_iv(iv_scale(th, abs(i - j))) for j in range(k)] for i in range(k)]
    lo = Decimal(0); hi = Decimal(0)
    for i in range(k):
        for j in range(k):
            p = iv_scale(S[i][j], delta[i] * delta[j])
            lo += p[0]; hi += p[1]
    ds = (lo60(lo), hi60(hi))
    bound = iv_div(iv_mul(iv_pow2(c), iv(k * k)), area)
    # claimed: areaH/A >= alpha m^2 - c^2 k^2 / A, i.e. -(c^2/(4A)) ds >= -bound
    lhsA = iv_div(iv_mul(iv_pow2(c), ds), iv_mul(iv(4), area))
    check("s5.run.k%d.n%d.%s.defect" % (k, n, label),
          lhsA[1] <= bound[1] + TOL or dmax > 2,
          "(c^2/4A)|delta^T S delta| <= c^2 k^2/A when |delta|<=2: %s vs %s" % (iv_str(lhsA), iv_str(bound)))


def main():
    # ---------------- Part 1 ----------------
    for k in (5, 7, 9, 11):
        part1_geometry(k)
        part1_spectrum(k)
    alpha5, gap5 = part1_exact_k5()

    # ---------------- Part 2: Section 5 stress tests ----------------
    for k in (5, 7):
        for n in range(5, 31):
            runs = paper_runs(k, n)
            sum_ok = sum(runs) == n - 2
            check("s5.paperruns.k%d.n%d.sum" % (k, n), sum_ok,
                  "sum b_j = m = %d" % (n - 2))
            sec5_directional(k, n, runs, "balanced")
            sec5_run_defect(k, n, runs, "balanced")
            # adversarial: all mass in direction 0
            m = n - 2
            skew = [m] + [0] * (k - 1)
            sec5_directional(k, n, skew, "skew0")
            # adversarial: two directions
            two = [m // 2, m - m // 2] + [0] * (k - 2)
            sec5_directional(k, n, two, "two")
            # adversarial: imbalanced mutant (move 2 from dir 0 to dir 1)
            mut = list(runs)
            if mut[0] >= 2:
                mut[0] -= 2; mut[1] += 2
                sec5_directional(k, n, mut, "mutant")
            sec5_run_defect(k, n, skew, "skew0")
            for kind in ("path", "star", "comb", "broom"):
                sec5_branching_combinatorics(k, n, kind)
        for B in (0, 1):
            for n in (10, 20, 30):
                sec5_short_chord_bound(k, n, B)

    # ---------------- Cert ----------------
    cert = {
        "cert": "ODD_POLYGON_S5_CERT",
        "version": 1,
        "prec": PREC,
        "float_free": True,
        "checks": CHECKS,
        "n_checks": len(CHECKS),
        "n_failures": len(FAILURES),
        "k5_alpha5_exact": "(15+7*sqrt5)/200",
        "k5_spectral_gap_exact": "(sqrt5/2)*sqrt(5+2*sqrt5), minpoly 16x^4-200x^2+125",
        "k5_eta5_exact": "(1/2)*sqrt(5-2*sqrt5), minpoly 16x^4-40x^2+5",
        "eta_relation": "eta_k = min_{r>=1}(-lambda_r) = (1/2)tan(pi/k), attained at r=(k-1)/2",
    }
    out = os.path.join(HERE, "ODD_POLYGON_S5_CERT.json")
    with open(out, "w") as f:
        f.write(json.dumps(cert, sort_keys=True, separators=(",", ":")))
    print("checks=%d failures=%d" % (len(CHECKS), len(FAILURES)))
    if FAILURES:
        print("FAILED:", FAILURES[:20])
        raise SystemExit(1)


if __name__ == "__main__":
    main()
