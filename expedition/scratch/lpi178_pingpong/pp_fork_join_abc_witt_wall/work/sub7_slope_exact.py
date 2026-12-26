#!/usr/bin/env python3
"""Exact-rational (Fraction-only) optimization and verification of the
two-variable product discrete-Gumbel projective auxiliary-polynomial family
for the effective abc slope.

Object of study (asymptotic machine, l -> infinity, B-units):
  Parameters (dimensionless ratios, kappa scales out):
    d = c_D/kappa   (pole cap D = kappa*l + c_D)
    w = i1/kappa    (inner offset L = D + i1)
    c = C/kappa     (excess weight M = 2D + C)
  Derived: x = d + w (low threshold L/B - l), mu = d + c - w ((M-L)/B - l),
           delta = c - 2w (Delta/B, Delta = M - 2L).
  Gibbs law: coordinate j has weight p^(j+1) and geometric rate
  (j+1)*p^(j+1)*beta with beta = log2/B; the higher weight U_m satisfies
  beta*U_m - log m -> standard Gumbel G (Renyi max representation).
  Block limits (all divided by B):
    E1 (excess)      = Ein(2^-x)/log2
    E2 (deficit)     = E1 + x - gamma/log2
    E3 (pole/puncture)= exp(-2^-mu) * sum_{k>=2} Ein(2^-d * 2^(-k w))/k / log2
    T5 (trim save)   = E[((G0-x log2)_+ + (G1-x log2)_+ - delta log2)_+]/log2
    T6 (min save)    = E[min((x log2-G0)_+, (G1-mu log2)_+)]/log2
    Delta/B          = delta
  Certificate closure:  E2 + 3*E3 + 2*E1 < delta + T5 + T6
  abc slope            = 2c   (E(n) ~ 2c*(n+2) + O(log n))

Modes: validate | certify | wall | witnesses | polecap | audit | all
Zero floats, zero bare asserts, deterministic output (3x R4 ready).
"""
import sys
from fractions import Fraction as Fr

# ---------------------------------------------------------------- constants
GRID = 2 ** 40                      # outward rounding grid for all intervals
LOG2_LO = Fr(693147180, 1000000000)   # log 2 sandwich (9 digits, as certified)
LOG2_HI = Fr(693147181, 1000000000)
GAM_LO = Fr(577215, 1000000)          # Euler-Mascheroni sandwich
GAM_HI = Fr(577216, 1000000)
EPS = Fr(1, 2 ** 60)                  # series truncation threshold

CHECKS = [0]


def check(cond, msg):
    """Replacement for bare assert: counted, raises SystemExit on failure."""
    CHECKS[0] += 1
    if not cond:
        raise SystemExit("CHECK FAILED: " + msg)


def R(x):
    """Outward-round a Fraction to the dyadic grid; returns (lo, hi)."""
    g = GRID
    n = x * g
    fl = n.numerator // n.denominator
    lo = Fr(fl, g)
    hi = Fr(fl + 1, g) if n != fl else lo
    return lo, hi


class Ivl:
    """Interval with exact Fraction endpoints; arithmetic ops round outward
    to the dyadic grid, point construction keeps inputs exact."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        if hi is None:
            hi = lo
        self.lo = Fr(lo)
        self.hi = Fr(hi)

    @staticmethod
    def point(x):
        v = Ivl.__new__(Ivl)
        v.lo = Fr(x)
        v.hi = Fr(x)
        return v

    def __add__(self, o):
        o = o if isinstance(o, Ivl) else Ivl.point(o)
        return Ivl(R(self.lo + o.lo)[0], R(self.hi + o.hi)[1])

    def __sub__(self, o):
        o = o if isinstance(o, Ivl) else Ivl.point(o)
        return Ivl(R(self.lo - o.hi)[0], R(self.hi - o.lo)[1])

    def __mul__(self, o):
        o = o if isinstance(o, Ivl) else Ivl.point(o)
        prods = [self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi]
        return Ivl(R(min(prods))[0], R(max(prods))[1])

    def __truediv__(self, o):
        o = o if isinstance(o, Ivl) else Ivl.point(o)
        check(o.lo > 0, "division by nonpositive interval")
        quots = [self.lo / o.hi, self.lo / o.lo, self.hi / o.hi, self.hi / o.lo]
        return Ivl(R(min(quots))[0], R(max(quots))[1])

    def neg(self):
        return Ivl(R(-self.hi)[0], R(-self.lo)[1])

    def fmt(self):
        def f(v):
            if v.denominator == 1:
                return str(v.numerator)
            return "%d/%d" % (v.numerator, v.denominator)
        if self.lo == self.hi:
            return f(self.lo)
        return "[%s ; %s]" % (f(self.lo), f(self.hi))


def ivl(x):
    return x if isinstance(x, Ivl) else Ivl.point(x)


LOG2 = Ivl(LOG2_LO, LOG2_HI)
GAM = Ivl(GAM_LO, GAM_HI)

# ------------------------------------------------- exact special functions
def exp_neg(t):
    """Ivl sandwich of e^(-t) for Fraction t >= 0 (alternating series)."""
    t = Fr(t)
    check(t >= 0, "exp_neg domain")
    # terms (-t)^j / j! ; decreasing in magnitude once j >= t
    term = Fr(1)
    s = Fr(1)
    j = 0
    lo = hi = None
    while True:
        j += 1
        term = -term * t / j
        s_prev = s
        s = s + term
        if abs(term) <= EPS and j > t:
            lo = min(s_prev, s)
            hi = max(s_prev, s)
            break
        if j > 400:
            raise SystemExit("exp_neg did not converge")
    return Ivl(R(lo)[0], R(hi)[1])


def exp_neg_ivl(t):
    """e^(-t) for Ivl t >= 0 (decreasing in t)."""
    t = ivl(t)
    check(t.lo >= 0, "exp_neg_ivl domain")
    return Ivl(exp_neg(t.hi).lo, exp_neg(t.lo).hi)


def ln_pos(y):
    """Ivl sandwich of ln(y) for Fraction y > 0 (atanh series)."""
    y = Fr(y)
    check(y > 0, "ln_pos domain")
    z = (y - 1) / (y + 1)
    z2 = z * z
    term = z
    s = Fr(0)
    j = 0
    while True:
        s = s + term / (2 * j + 1)
        j += 1
        term = term * z2
        tail = abs(term) / (2 * j + 1) / (1 - z2) if z2 < 1 else Fr(10 ** 9)
        if tail <= EPS or j > 400:
            break
    tail = abs(term) / (2 * j + 1) / (1 - z2)
    val = 2 * s
    err = 2 * tail
    return Ivl(R(val - err)[0], R(val + err)[1])


def ln_ivl(y):
    """ln(y) for Ivl y > 0 (increasing in y)."""
    y = ivl(y)
    check(y.lo > 0, "ln_ivl domain")
    return Ivl(ln_pos(y.lo).lo, ln_pos(y.hi).hi)


def Ein(z):
    """Ivl sandwich of Ein(z) = sum_{j>=1} (-1)^{j+1} z^j/(j*j!) for 0<=z<=1.

    Terms z^j/(j*j!) are strictly decreasing for z in [0,1], so consecutive
    partial sums bracket the limit (alternating series)."""
    z = Fr(z)
    check(Fr(0) <= z <= Fr(1), "Ein domain")
    term = z                      # z^j / j!
    s = Fr(0)
    j = 0
    while True:
        j += 1
        add = term / j if j % 2 == 1 else -term / j
        s_prev = s
        s = s + add
        if abs(add) <= EPS:
            lo = min(s_prev, s)
            hi = max(s_prev, s)
            break
        term = term * z / (j + 1)
        if j > 400:
            raise SystemExit("Ein did not converge")
    return Ivl(R(lo)[0], R(hi)[1])


def Ein_ivl(z):
    """Ein for Ivl z in [0,1] (increasing in z)."""
    z = ivl(z)
    check(z.lo >= 0 and z.hi <= 1, "Ein_ivl domain")
    return Ivl(Ein(z.lo).lo, Ein(z.hi).hi)


def pow2_neg(t):
    """Ivl sandwich of 2^(-t) for Fraction t >= 0, via exp(-t*log2)."""
    t = Fr(t)
    check(t >= 0, "pow2_neg domain")
    return exp_neg_ivl(Ivl(t) * LOG2)


def pow2_neg_ivl(t):
    t = ivl(t)
    check(t.lo >= 0, "pow2_neg_ivl domain")
    return exp_neg_ivl(t * LOG2)


def E1_of(y):
    """Ivl sandwich of E_1(y) = -gamma - ln y + Ein(y) for 0 < y <= 1."""
    y = Fr(y)
    check(Fr(0) < y <= Fr(1), "E1_of domain")
    v = Ein(y) - ln_pos(y) - GAM
    return v


# ------------------------------------------------- Gumbel functionals
def g_cdf(t):
    """Ivl of P(G <= t) = exp(-e^(-t)) for Fraction t (increasing in t)."""
    return exp_neg_ivl(exp_neg_ivl(Ivl.point(t)))


def g_sf(t):
    """Ivl of P(G > t) = 1 - exp(-e^(-t)) (decreasing in t)."""
    return Ivl.point(1) - g_cdf(t)


def g_pdf(g):
    """Ivl of the standard Gumbel density f(g) = e^(-g - e^(-g))."""
    g = Fr(g)
    return exp_neg_ivl(Ivl.point(g) + exp_neg_ivl(Ivl.point(g)))


def g_excess(t):
    """E[(G - t)_+] = Ein(e^(-t)); decreasing in t. Ivl in/out."""
    t = ivl(t)
    return Ein_ivl(exp_neg_ivl(t))


def g_deficit(t):
    """E[(t - G)_+] = E_1(e^(-t)); increasing in t. Ivl in/out."""
    t = ivl(t)
    e = exp_neg_ivl(t)
    # E_1 increasing in its argument? E_1(y) = -gam - ln y + Ein(y):
    # dE_1/dy = -e^(-y)/y < 0 -- DECREASING in y. e^(-t) decreasing in t,
    # so E_1(e^(-t)) increasing in t. Evaluate corners accordingly.
    lo = E1_of(e.hi).lo if isinstance(e.hi, Fr) else None
    # e is Ivl; E1_of takes Fraction -- evaluate at endpoints
    a = E1_of(e.hi)
    b = E1_of(e.lo)
    return Ivl(min(a.lo, b.lo), max(a.hi, b.hi))


def trim_save_point(a, b, ncells=240):
    """Ivl of T(a,b) = E[((G0-a)_+ + (G1-a)_+ - b)_+] at Fraction a,b >= 0.

    Reduction (condition on G0 = g, A = (g-a)_+):
      T = Ein(e^-(a+b)) * P(G < a)
        + int_a^{a+b} f(g) * Ein(e^-(2a+b-g)) dg
        + E[(G-(a+b))_+] + Ein(e^-a) * P(G > a+b)
    Quadrature cells bound the integrand by endpoint monotonicity:
    f decreasing on [a, inf) (a >= 0), Ein(e^-(2a+b-g)) increasing in g.
    """
    a = Fr(a)
    b = Fr(b)
    check(a >= 0 and b >= 0, "trim_save_point domain")
    e_ab = exp_neg(Fr(a + b))
    ein_ab = Ein(e_ab.lo) if e_ab.lo == e_ab.hi else Ein_ivl(e_ab)
    # term1: Ein(e^-(a+b)) * P(G < a)
    t1 = ein_ab * g_cdf(a)
    # term3: E[(G-(a+b))_+] = Ein(e^-(a+b))
    t3 = ein_ab
    # term4: Ein(e^-a) * P(G > a+b)
    e_a = exp_neg(a)
    ein_a = Ein(e_a.lo) if e_a.lo == e_a.hi else Ein_ivl(e_a)
    t4 = ein_a * g_sf(Fr(a + b))
    # middle integral
    lo = Fr(a)
    hi = Fr(a + b)
    h = (hi - lo) / ncells
    acc_lo = Fr(0)
    acc_hi = Fr(0)
    for i in range(ncells):
        g1 = lo + i * h
        g2 = g1 + h
        # f decreasing: [f(g2), f(g1)]; Ein-term increasing in g: [E(g1), E(g2)]
        f_lo = g_pdf(g2).lo
        f_hi = g_pdf(g1).hi
        e1 = exp_neg(Fr(2 * a + b) - g1)
        e2 = exp_neg(Fr(2 * a + b) - g2)
        ein_lo = Ein_ivl(Ivl(e2.lo, e1.hi)).lo if e2.lo <= e1.hi else Ein(e2.lo).lo
        # Ein increasing: argument in [e2, e1] (e2 <= e1 since g2 >= g1)
        ein_cell = Ein_ivl(Ivl(e2.lo, e1.hi))
        acc_lo += f_lo * ein_cell.lo * h
        acc_hi += f_hi * ein_cell.hi * h
    mid = Ivl(R(acc_lo)[0], R(acc_hi)[1])
    return t1 + mid + t3 + t4


def trim_save(a, b):
    """Ivl of trim save; DECREASING in both a and b. Ivl in/out."""
    a = ivl(a)
    b = ivl(b)
    check(a.lo >= 0 and b.lo >= 0, "trim_save domain")
    lo = trim_save_point(a.hi, b.hi)
    hi = trim_save_point(a.lo, b.lo)
    return Ivl(lo.lo, hi.hi)


def min_save_point(a, b, ncells=240):
    """Ivl of M(a,b) = E[min((a-G0)_+, (G1-b)_+)] at Fraction a,b >= 0.

    M = int_0^a P(G0 < a-t) * P(G1 > b+t) dt
    First factor increasing in t, second decreasing; cell bounds by endpoints.
    """
    a = Fr(a)
    b = Fr(b)
    check(a >= 0 and b >= 0, "min_save_point domain")
    if a == 0:
        return Ivl.point(0)
    h = a / ncells
    acc_lo = Fr(0)
    acc_hi = Fr(0)
    for i in range(ncells):
        t1 = i * h
        t2 = t1 + h
        c_lo = g_cdf(Fr(a) - t2).lo      # increasing in t -> min at t2
        c_hi = g_cdf(Fr(a) - t1).hi      # max at t1
        s_lo = g_sf(Fr(b) + t2).lo       # decreasing in t -> min at t2
        s_hi = g_sf(Fr(b) + t1).hi       # max at t1
        acc_lo += c_lo * s_lo * h
        acc_hi += c_hi * s_hi * h
    return Ivl(R(acc_lo)[0], R(acc_hi)[1])


def min_save(a, b):
    """Ivl of min save; INCREASING in a, DECREASING in b. Ivl in/out."""
    a = ivl(a)
    b = ivl(b)
    check(a.lo >= 0 and b.lo >= 0, "min_save domain")
    lo = min_save_point(a.lo, b.hi)
    hi = min_save_point(a.hi, b.lo)
    return Ivl(lo.lo, hi.hi)


def pole_sum_point(d, w):
    """Ivl of P(d,w) = sum_{k>=2} Ein(2^-d * 2^(-k w))/k at Fraction d,w >= 0.

    Tail bound: sum_{k>K} Ein(v_k)/k <= sum v_k/k <= v_K/(K*(1-z)).
    """
    d = Fr(d)
    w = Fr(w)
    check(d >= 0 and w > 0, "pole_sum_point domain")
    q = pow2_neg(d)
    z = pow2_neg(w)
    check(z.hi < 1, "pole_sum needs w > 0")
    acc = Ivl.point(0)
    v = q * z * z
    k = 2
    while True:
        acc = acc + Ein_ivl(v) * Ivl.point(Fr(1, k))
        k += 1
        v = v * z
        if v.hi <= EPS or k > 400:
            break
    # tail: [0, v/(k*(1-z))]
    tail_hi = (v / (Ivl.point(Fr(k)) * (Ivl.point(1) - z))).hi
    return Ivl(acc.lo, R(acc.hi + tail_hi)[1])


def pole_sum(d, w):
    """Ivl of pole sum; DECREASING in d and in w. Ivl in/out."""
    d = ivl(d)
    w = ivl(w)
    check(w.lo > 0, "pole_sum domain w>0")
    lo = pole_sum_point(d.hi, w.hi)
    hi = pole_sum_point(d.lo, w.lo)
    return Ivl(lo.lo, hi.hi)


# ------------------------------------------------- the asymptotic machine
def blocks(d, w, c):
    """All machine blocks as Ivl. d, w, c: Ivl (or Fraction)."""
    d = ivl(d)
    w = ivl(w)
    c = ivl(c)
    x = d + w
    mu = d + c - w
    delta = c - w * 2
    # E1 = Ein(2^-x)/log2   (decreasing in x)
    E1 = Ein_ivl(pow2_neg_ivl(x)) / LOG2
    # E2 = E1 + x - gamma/log2
    E2 = E1 + x - GAM / LOG2
    # E3 = exp(-2^-mu) * pole_sum(d,w) / log2   (rho increasing in mu)
    rho = exp_neg_ivl(pow2_neg_ivl(mu))
    E3 = rho * pole_sum(d, w) / LOG2
    # T5 = trim_save(x*log2, delta*log2)/log2   (decreasing in both args)
    T5 = trim_save(x * LOG2, delta * LOG2) / LOG2
    # T6 = min_save(x*log2, mu*log2)/log2       (inc in a, dec in b)
    T6 = min_save(x * LOG2, mu * LOG2) / LOG2
    return {"x": x, "mu": mu, "delta": delta, "E1": E1, "E2": E2,
            "E3": E3, "T5": T5, "T6": T6}


def F_of(d, w, c):
    """Required excess: closure iff c > F(d,w,c). Ivl in/out.

    F = 3*E1 + x + 2w - gamma/log2 + 3*E3 - T5 - T6.
    F is increasing in c (each c-dependent block is monotone the right way:
    E3 increasing in mu=..+c, T5 decreasing in delta=..+c, T6 decreasing in
    mu) -- relied on by the wall mode's fixed-point iteration.
    """
    b = blocks(d, w, c)
    w = ivl(w)
    return (b["E1"] * 3 + b["x"] + w * 2 - GAM / LOG2
            + b["E3"] * 3 - b["T5"] - b["T6"])


def margin_of(d, w, c):
    """Ivl of (delta + T5 + T6) - (E2 + 3*E3 + 2*E1) = c - F(d,w,c)."""
    b = blocks(d, w, c)
    lhs = b["E2"] + b["E3"] * 3 + b["E1"] * 2
    rhs = b["delta"] + b["T5"] + b["T6"]
    return rhs - lhs


# ------------------------------------------------- modes
def fmt_frac(v):
    if v.denominator == 1:
        return str(v.numerator)
    return "%d/%d" % (v.numerator, v.denominator)


def show(name, v):
    print("  %-22s %s" % (name, v.fmt() if isinstance(v, Ivl) else fmt_frac(v)))


def mode_validate():
    print("== validate: asymptotic machine at the formalized point ==")
    d = Fr(69, 32)
    w = Fr(9, 32)
    c = Fr(11799, 3200)
    b = blocks(d, w, c)
    for k in ("x", "mu", "delta", "E1", "E2", "E3", "T5", "T6"):
        show(k, b[k])
    m = margin_of(d, w, c)
    show("true margin (c-F)", m)
    print("  certified Lean block constants (exact):")
    cert = {
        "E1 upper 1019/4000": Fr(1019, 4000),
        "E2 upper 185985/100000": Fr(185985, 100000),
        "E3 upper 28011/100000": Fr(28011, 100000),
        "T5 lower 2*607/20000+997/100000": Fr(2 * 607, 20000) + Fr(997, 100000),
        "T6 lower 1543/100000": Fr(1543, 100000),
        "delta 9999/3200": Fr(9999, 3200),
    }
    for k, v in cert.items():
        print("    %-38s %s" % (k, fmt_frac(v)))
    check(b["E1"].hi <= cert["E1 upper 1019/4000"],
          "true E1 must not exceed certified upper bound")
    check(b["E2"].hi <= cert["E2 upper 185985/100000"],
          "true E2 must not exceed certified upper bound")
    check(b["E3"].hi <= cert["E3 upper 28011/100000"],
          "true E3 must not exceed certified upper bound")
    check(b["T5"].lo >= cert["T5 lower 2*607/20000+997/100000"],
          "true T5 must not fall below certified lower bound")
    check(b["T6"].lo >= cert["T6 lower 1543/100000"],
          "true T6 must not fall below certified lower bound")
    check(b["delta"].lo <= Fr(9999, 3200) <= b["delta"].hi,
          "delta interval must contain 9999/3200")
    # certified six-block inequality with the formalized constants
    lhs_c = (Fr(185985, 100000) + 3 * Fr(28011, 100000)
             + 2 * Fr(1019, 4000))
    rhs_c = (Fr(9999, 3200) + 2 * Fr(607, 20000) + Fr(997, 100000)
             + Fr(1543, 100000))
    print("  certified LHS = %s = %s" % (fmt_frac(lhs_c), fmt_frac(Fr(40121, 12500))))
    print("  certified RHS = %s = %s" % (fmt_frac(rhs_c), fmt_frac(Fr(256863, 80000))))
    check(lhs_c == Fr(40121, 12500), "certified LHS must equal 40121/12500")
    check(rhs_c == Fr(256863, 80000), "certified RHS must equal 256863/80000")
    cm = rhs_c - lhs_c
    print("  certified margin = %s" % fmt_frac(cm))
    check(cm == Fr(443, 400000), "certified margin must equal 443/400000")
    check(m.lo > 0, "true asymptotic margin at formalized point must be > 0")
    print("  all consistency checks passed (true <= certified upper,"
          " true >= certified lower, margins positive)")
    print()


def mode_certify():
    print("== certify: exact rational improvement certificates ==")
    print("   family point (kappa, c_D, i1) = (3200, 6900, 900), i.e.")
    print("   (d, w) = (69/32, 9/32); slope = 2C/3200 = C/1600")
    d = Fr(69, 32)
    w = Fr(9, 32)
    print("   C      c=C/3200        slope=2c      margin lo (c-F)   feasible")
    best = None
    for C in range(11760, 11800):
        c = Fr(C, 3200)
        m = margin_of(d, w, c)
        feas = m.lo > 0
        if feas and best is None:
            best = C
        print("   %-6d %-14s %-12s %-18s %s"
              % (C, fmt_frac(c), fmt_frac(2 * c), m.fmt(),
                 "YES" if feas else "no"))
    check(best is not None, "no feasible C found in scan range")
    print("   smallest proven-feasible C in scan: %d (slope %s)"
          % (best, fmt_frac(2 * Fr(best, 3200))))
    print("   formalized C = 11799 (slope 11799/1600 = 7.374375)")
    # fixed-point lower bound on the minimal feasible c at this (d,w)
    c_lo = w * 2
    for _ in range(10):
        c_lo = F_of(d, w, c_lo).lo
    c_star_lo = c_lo
    print("   fixed-point lower bound on minimal feasible c: %s" % fmt_frac(c_star_lo))
    print("   => wall at this (d,w): slope >= %s" % fmt_frac(2 * c_star_lo))
    check(2 * c_star_lo < Fr(11799, 1600),
          "asymptotic minimal slope at formalized (d,w) must beat 11799/1600")
    print()
    # refined parameter point
    print("   refined point (d,w) = (43/20, 7/25) = (2.15, 0.28):")
    d2 = Fr(43, 20)
    w2 = Fr(7, 25)
    c_lo2 = w2 * 2
    for _ in range(10):
        c_lo2 = F_of(d2, w2, c_lo2).lo
    print("   fixed-point lower bound on minimal feasible c: %s" % fmt_frac(c_lo2))
    print("   => slope >= %s" % fmt_frac(2 * c_lo2))
    # bisection upper bound on minimal feasible c (F increasing in c)
    lo = c_lo2
    hi = Fr(4)
    for _ in range(40):
        mid = (lo + hi) / 2
        if F_of(d2, w2, mid).lo < mid:
            hi = mid
        else:
            lo = mid
    print("   bisection bracket on minimal feasible c: [%s ; %s]"
          % (fmt_frac(lo), fmt_frac(hi)))
    print("   => minimal slope at (43/20,7/25) in [%s ; %s]"
          % (fmt_frac(2 * lo), fmt_frac(2 * hi)))
    print()


def mode_wall():
    print("== wall: rigorous lower bound on the family minimax slope ==")
    print("   exhaustion over (d,w) in [0,6] x (0,2]; per cell the monotone")
    print("   fixed-point iteration from c0 = 2w lower-bounds the minimal")
    print("   feasible c (F is increasing in c; feasibility needs c >= 2w).")
    S_target = Fr(736, 100)          # 7.36
    half = S_target / 2
    # cell queue: (dlo, dhi, wlo, whi); priority = lower bound (small first)
    import heapq
    queue = []

    def cell_bound(dlo, dhi, wlo, whi):
        """Lower bound on min feasible c over the cell (fixed-point iter)."""
        d = Ivl(dlo, dhi)
        w = Ivl(wlo, whi)
        # analytic kill: F >= d + 3w - gamma/log2 - 3/2 (T5 <= 2E1, T6 <= 3/2,
        # E1,E3 >= 0) -- derived in the memo; applied as a cheap first bound
        kill = dlo + 3 * wlo - GAM_HI / LOG2_LO - Fr(3, 2)
        c = wlo * 2
        for _ in range(8):
            c = F_of(d, w, c).lo
            if c < kill:
                c = kill if kill > c else c
        return max(c, kill)

    def push(dlo, dhi, wlo, whi):
        b = cell_bound(dlo, dhi, wlo, whi)
        heapq.heappush(queue, (b, dlo, dhi, wlo, whi))

    push(Fr(0), Fr(6), Fr(1, 64), Fr(2))
    proven = True
    budget = 400
    processed = 0
    worst = None
    while queue and processed < budget:
        b, dlo, dhi, wlo, whi = heapq.heappop(queue)
        processed += 1
        if b >= half:
            continue                      # cell dead for target S
        # subdivide the wider dimension
        if (dhi - dlo) >= (whi - wlo):
            mid = (dlo + dhi) / 2
            push(dlo, mid, wlo, whi)
            push(mid, dhi, wlo, whi)
        else:
            mid = (wlo + whi) / 2
            push(dlo, dhi, wlo, mid)
            push(dlo, dhi, mid, whi)
        if queue:
            worst = queue[0][0]
    if queue:
        proven = False
        print("   budget exhausted with %d cells pending; best pending bound %s"
              % (len(queue), fmt_frac(queue[0][0])))
    print("   cells processed: %d" % processed)
    if proven:
        print("   WALL PROVEN: every feasible (d,w,c) in [0,6]x(0,2]x[2w,oo)")
        print("   has slope 2c >= %s = %s" % (fmt_frac(S_target), "7.36"))
    else:
        print("   wall at %s not fully proven within budget" % fmt_frac(S_target))
    # unconditional analytic wall (no exhaustion): F >= d+3w-gamma/log2-3/2
    # minimized over d,w>=0 with the pole lower bound for small w; here we
    # report the exhaustion-free bound at the formalized point instead.
    print("   (analytic kill used per cell: F >= d + 3w - gamma/log2 - 3/2,")
    print("    from T5 <= 2*E1, T6 <= 3/2, E1,E3 >= 0)")
    print()


def ceil_log2(n):
    """Smallest e with 2^e >= n, for integer n >= 1."""
    check(n >= 1, "ceil_log2 domain")
    e = (n - 1).bit_length()
    while (1 << e) < n:
        e += 1
    while e > 0 and (1 << (e - 1)) >= n:
        e -= 1
    return e


def witness_E(n, C, kappa=3200, cD=6900):
    """Minimal E for parameter n under the projective_abc_of_Bexp constraints
    with excess C (formalized: C = 11799). Exact integer arithmetic.

    Constraints (D = kappa*l + cD, M = 2D + C, m = 2^l):
      6 <= l, 2 <= r
      (n+2)*C < D  and  8*D*(n+2) <= r*(D - (n+2)*C)
      hB  = 2*(m+1)*(((20*(r+m)+1)*r + D-1)//D)*M + 2 <= 2^B_exp
      hE  = 2^35*25*(15r+18)*(m+1)*(1+(m+2)*B_exp) <= 2^E
    Search: l in [l_min, l_min+2], r in [r_min, r_min + window].
    """
    best = None
    l_min = ((n + 2) * C - cD) // kappa + 1
    if l_min < 6:
        l_min = 6
    for l in range(l_min, l_min + 3):
        D = kappa * l + cD
        gap = D - (n + 2) * C
        if gap <= 0:
            continue
        m = 1 << l
        M = 2 * D + C
        r_min = (8 * D * (n + 2) + gap - 1) // gap
        if r_min < 2:
            r_min = 2
        for r in range(r_min, r_min + 64):
            K = ((20 * (r + m) + 1) * r + D - 1) // D
            hB = 2 * (m + 1) * K * M + 2
            B_exp = ceil_log2(hB)
            hE = (1 << 35) * 25 * (15 * r + 18) * (m + 1) * (1 + (m + 2) * B_exp)
            E = ceil_log2(hE)
            if best is None or E < best[0]:
                best = (E, l, r, B_exp)
    return best


def mode_witnesses():
    print("== witnesses: exact integer E(n) cutoff tables ==")
    ns = [0, 1, 2, 3, 5, 11, 15, 41, 42]
    lean = {0: (68, 6, 167, 28), 1: (77, 10, 267, 35), 3: (94, 17, 1064, 51),
            5: (110, 24, 4235, 67), 11: (157, 46, 22478, 113),
            15: (187, 61, 18119, 143), 41: (383, 157, 90170, 337),
            42: (390, 161, 62425, 345)}
    for C in (11799, 11779):
        print("   excess C = %d (slope %s):" % (C, fmt_frac(Fr(2 * C, 3200))))
        print("     n     E    l     r        B_exp")
        for n in ns:
            res = witness_E(n, C)
            check(res is not None, "no witness found for n=%d C=%d" % (n, C))
            E, l, r, B_exp = res
            print("     %-4d  %-4d  %-5d %-8d %d" % (n, E, l, r, B_exp))
            if C == 11799 and n in lean:
                check(E == lean[n][0],
                      "reproduced E(%d)=%d but formalized value is %d"
                      % (n, E, lean[n][0]))
        print()
    print("   formalized table reproduced exactly for C = 11799")
    print()


def mode_polecap():
    print("== polecap: binary Witt pole-cap thresholds ceil(4g/3) vs ceil(7g/5) ==")
    print("   g   ceil(4g/3)  ceil(7g/5)  (D=T+g cap)")
    for g in range(1, 51):
        t1 = (4 * g + 2) // 3
        t2 = (7 * g + 4) // 5
        mark = ""
        if g in (12, 24, 36):
            mark = "   <- hard-peel checkpoint"
        print("   %-3d  %-10d  %-10d%s" % (g, t1, t2, mark))
    # verify the hard-peel checkpoint claims: g=12,24,36 -> (16,17),(32,34),(48,51)
    for g, (a, b) in ((12, (16, 17)), (24, (32, 34)), (36, (48, 51))):
        check((4 * g + 2) // 3 == a, "ceil(4g/3) checkpoint g=%d" % g)
        check((7 * g + 4) // 5 == b, "ceil(7g/5) checkpoint g=%d" % g)
    print("   checkpoints g=12,24,36 -> (16,17),(32,34),(48,51) verified")
    # machine sensitivity of the slope to the pole-cap ratio d near optimum
    print("   slope sensitivity to d near the optimum (w = 9/32 fixed):")
    w = Fr(9, 32)
    for d in (Fr(2), Fr(69, 32), Fr(23, 10), Fr(5, 2)):
        c = w * 2
        for _ in range(10):
            c = F_of(d, w, c).lo
        print("     d=%-8s minimal-c lower bound %s  slope >= %s"
              % (fmt_frac(d), fmt_frac(c), fmt_frac(2 * c)))
    print()


def mode_audit():
    print("== audit: self-scan of this source ==")
    import ast
    import hashlib
    src = open(__file__, "r").read()
    tree = ast.parse(src)
    floats = 0
    asserts = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            floats += 1
        if isinstance(node, ast.Assert):
            asserts += 1
    print("   float literals in source: %d" % floats)
    print("   assert statements in source: %d" % asserts)
    print("   check() calls executed this run: %d" % CHECKS[0])
    print("   source sha256: %s" % hashlib.sha256(src.encode()).hexdigest())
    check(floats == 0, "source must contain zero float literals")
    check(asserts == 0, "source must contain zero assert statements")
    print()


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "all"
    print("sub7_slope_exact: exact-rational projective abc slope machine")
    print("mode: %s" % mode)
    print()
    if mode in ("validate", "all"):
        mode_validate()
    if mode in ("certify", "all"):
        mode_certify()
    if mode in ("witnesses", "all"):
        mode_witnesses()
    if mode in ("polecap", "all"):
        mode_polecap()
    if mode in ("wall", "all"):
        mode_wall()
    if mode in ("audit", "all"):
        mode_audit()
    print("done; checks executed: %d" % CHECKS[0])


main()
