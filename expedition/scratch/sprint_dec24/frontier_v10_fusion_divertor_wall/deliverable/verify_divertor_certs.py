#!/usr/bin/env python3
"""Exact checks of the divertor certificates. Standard library only; imports nothing from the solver.

Every inequality is decided with integers. Reals are enclosed in intervals whose endpoints are dyadic
rationals k/2^160 with outward rounding, and exp, ln and the cooling polynomial are enclosed with
explicit remainders, so the result does not depend on floating point. Final bounds are Fractions.

What a pass means: the stated steady state of the stated 1D model exists inside the stated box.
It says nothing about whether the model describes a tokamak.
"""
import copy
import json
import math
import os
import sys
from fractions import Fraction as Q
from math import isqrt
from multiprocessing import Pool

P = 160
ONE = 1 << P


class Reject(RuntimeError):
    """A certificate or a claim failed."""


def need(ok, why):
    if not ok:
        raise Reject(why)


# ---------------------------------------------------------------- intervals

def fl(x):
    return (x.numerator << P) // x.denominator


def ce(x):
    return -((-x.numerator << P) // x.denominator)


class I:
    __slots__ = ("a", "b")

    def __init__(self, a, b):
        self.a, self.b = a, b

    @staticmethod
    def of(x, y=None):
        x = Q(x)
        return I(fl(x), ce(x if y is None else Q(y)))

    def __add__(self, o):
        o = o if isinstance(o, I) else I.of(o)
        return I(self.a + o.a, self.b + o.b)
    __radd__ = __add__

    def __neg__(self):
        return I(-self.b, -self.a)

    def __sub__(self, o):
        o = o if isinstance(o, I) else I.of(o)
        return I(self.a - o.b, self.b - o.a)

    def __rsub__(self, o):
        return I.of(o) - self

    def __mul__(self, o):
        o = o if isinstance(o, I) else I.of(o)
        z = (self.a * o.a, self.a * o.b, self.b * o.a, self.b * o.b)
        return I(min(z) >> P, -((-max(z)) >> P))
    __rmul__ = __mul__

    def inv(self):
        need(self.a > 0 or self.b < 0, "division by an interval containing zero")
        return I((ONE << P) // self.b, -((-ONE << P) // self.a))

    def __truediv__(self, o):
        o = o if isinstance(o, I) else I.of(o)
        return self * o.inv()

    def __rtruediv__(self, o):
        return I.of(o) * self.inv()

    def sqrt(self):
        need(self.a >= 0, "square root of a negative interval")
        return I(isqrt(self.a << P), isqrt(self.b << P) + 1)

    def lo(self):
        return Q(self.a, ONE)

    def hi(self):
        return Q(self.b, ONE)

    def hull(self, o):
        return I(min(self.a, o.a), max(self.b, o.b))


def _atanh_series(z, terms):
    """2*atanh(z) for |z| <= 1/3 as an interval of width below 2^-150."""
    z2, t, s = z * z, z, z
    for k in range(3, 2 * terms, 2):
        t = t * z2
        s = s + t / k
    r = max(abs(t.a), abs(t.b)) // 4 + 2
    return (s + I(-r, r)) * 2


LN2 = _atanh_series(I.of(Q(1, 3)), 60)


def ln_pt(n):
    """ln of the positive fixed-point number n/2^160."""
    need(n > 0, "logarithm of a nonpositive number")
    k = n.bit_length() - 1 - P
    m = Q(n, 1) / (Q(2) ** (k + P))           # in [1,2)
    if m > Q(3, 2):
        m, k = m / 2, k + 1
    return _atanh_series(I.of((m - 1) / (m + 1)), 60) + LN2 * k


def ln(x):
    return I(ln_pt(x.a).a, ln_pt(x.b).b)


def exp_pt(n):
    k = round(Q(n, 1) / Q(LN2.a))
    r = (I(n, n) - LN2 * k) * Q(1, 256)
    need(abs(r.a) < ONE >> 8 and abs(r.b) < ONE >> 8, "exponential range reduction")
    s, t = I(ONE, ONE), I(ONE, ONE)
    for j in range(1, 19):
        t = t * r / j
        s = s + t
    e = (abs(t.a) + abs(t.b)) // 64 + 2
    s = s + I(-e, e)
    for _ in range(8):
        s = s * s
    return I(s.a << k, s.b << k) if k >= 0 else I(s.a >> -k, -((-s.b) >> -k))


def exp(x):
    return I(exp_pt(x.a).a, exp_pt(x.b).b)


def exp_small(x):
    """Enclosure of exp over an interval inside [-1/8, 1/8] by Taylor's formula with a geometric tail bound."""
    out = []
    for n, up in ((x.a, 0), (x.b, 1)):
        need(abs(n) <= ONE >> 3, "small exponential out of range")
        s = t = ONE
        k = 0
        while abs(t) > 1:
            k += 1
            t = ((t * n) >> P) // k
            s += t
        out.append(s + (4 * k + 8 if up else -4 * k - 8))      # each term loses at most 2 units
    return I(*out)


def ln_ratio(b, a):
    """ln(b/a) for rationals a<b with b/a close to 1."""
    z = (b - a) / (b + a)
    need(0 < z < Q(1, 10), "ratio too large")
    return _atanh_series(I.of(z), 26)


def power(x, e):
    """x^e for positive x and rational e."""
    e = Q(e)
    if e == 0:
        return I(ONE, ONE)
    return exp(ln(x) * e)


LN10 = ln(I.of(10))

# ---------------------------------------------------------------- physics, entered independently

K0 = Q(2390)
CH = Q("1.602176634e-19")
MI = Q("2.5") * Q("1.66053906660e-27")
GAM = Q(8)
CASES = {"ITER-A": (Q("0.3"), Q("0.04"), Q(80), Q(20)), "ITER-B": (Q(1), Q("0.04"), Q(80), Q(20)),
         "SPARC": (Q(2), Q("0.1"), Q("19.2"), Q("4.8")), "DEMO": (Q("1.2"), Q("0.042"), Q("94.4"), Q("23.6"))}
# q in GW/m2, n in 1e21/m3, lengths in m. Coefficient order: 1, X, Y, X^2, XY, Y^2, X^3, X^2 Y, X Y^2, Y^3
FITS = {
    "N": ((10, 30, 100, 300, 1000), """-35.312 -58.692 -20.301 -77.571 -29.401 -27.201
 7.1926 68.148 -8.8594 50.488 -.38191 -4.464
 .00782 .36209 6.05 -6.5889 3.527 .7696
 -3.5696 -54.257 -2.7129 -18.187 -1.0347 .92450
 -.0128 .14835 -7.67 6.8691 -2.4192 -.6772
 .01118 -.00147 .10705 .83119 .32269 .26185
 .35812 13.476 1.9691 2.0259 .22501 -.05628
 -.00251 -.29646 2.3943 -1.7572 .39511 .12014
 -.02202 .22706 .14088 -.29376 .02651 .04687
 -.001 .05422 .04745 .0172 .07893 .07925"""),
    "Ne": ((10, 70, 300, 1000, 3000), """-38.61 -36.822 -6.6901 -112.61 -263.3 -111.74
 12.606 4.9706 -24.212 85.765 216.73 61.907
 .17866 -1.5334 7.3589 -2.1093 1.2973 4.7967
 -10.213 1.1973 5.7352 -30.372 -67.799 -16.289
 -.77051 2.7279 -7.4602 2.2928 -.7331 -2.5731
 .02751 .09009 -.07903 .77055 .44883 .4262
 4.339 -1.3992 -.08502 3.5346 7.0398 1.4263
 .64207 -1.1084 1.8679 -.56062 .09319 .33443
 -.03356 .01362 .22507 -.18569 -.01539 -.00093734
 -.00013333 .0243 .07142 .03755 .07766 .08422"""),
    "Ar": ((10, 50, 150, 500, 1500), """-36.586 -48.732 -23.157 -68.134 55.851 -62.758
 12.841 38.185 -8.5132 36.408 -78.618 25.163
 .02308 -.70622 1.5617 -7.3868 10.52 -.74717
 -12.087 -25.859 1.5478 -10.735 22.871 -6.817
 -.0098 1.285 -1.888 6.88 -7.7061 .69486
 -.00246 -.06871 .2283 .31142 -.1853 .46946
 4.8823 5.4372 .28279 .8044 -2.1616 .59969
 -.03747 -.52157 .55767 -1.574 1.4123 -.13487
 .00111 .14016 -.0996 -.09918 .18409 -.08138
 .00111 .01912 -.01528 .00945 .06747 .02584"""),
}
FM = [Q(x) for x in ("0.8858679172531956", "3.8263045353064467", "0.8282347762381935")]
FP = [Q(x) for x in ("0.8532115334413933", "5.195481324376164", "0.9642427916765323")]
FN = [Q(x) for x in ("0.5587910467003282", "2.020427078509838", "0.9600157520406738")]


def cubics(sp):
    """log10 L_Z = cubic in X=log10 T on each interval, at ne*tau = 5e16."""
    Y = ln(I.of(Q(5, 1000))) / LN10
    rows = [[Q(v) for v in r.split()] for r in FITS[sp][1].split("\n")]
    out = []
    for j in range(6):
        c = [r[j] for r in rows]
        out.append((c[0] + Y * c[2] + Y * Y * c[5] + Y * Y * Y * c[9], c[1] + Y * c[4] + Y * Y * c[8], I.of(c[3]) + Y * c[7], I.of(c[6])))
    return [Q(e) for e in FITS[sp][0]], out


def fit(T, c):
    return power(1 - exp(-(T / c[1])), c[2]) * c[0]


def target(Tt):
    """T at the hot edge of the convective layer, and q_cc/p in GW/m2 per (1e21 eV/m3)."""
    T = I.of(Tt)
    m = fit(T, FM)
    cs = (I.of(2 * Tt) * I.of(CH / MI * Q(1, 10 ** 10))).sqrt() * 10 ** 5
    return T * 2 * fit(T, FN) / m, m / fit(T, FP) * cs * (GAM / 2 * CH * 10 ** 12)


class Grid:
    """Geometric temperature grid with enclosures of u=T^3.5, of int L_Z dT/T^-1/2 and of g=L_Z/T^2 per cell.

    L_Z in 1e-30 W m3. Cells never straddle a break point of the fit.
    """

    def __init__(self, sp, T0, T1, n):
        edges, cub = cubics(sp)
        pts = [Q(T0)] + [e for e in edges if T0 < e < T1] + [Q(T1)]
        ltot = math.log(T1 / T0)
        self.T, self.dL, self.g, self.u = [Q(T0)], [], [], []
        half, t32, tw, L10i = I.of(Q(1, 2)), I.of(Q(3, 2)), I.of(Q(1, 24)), 1 / LN10
        X = ln(I.of(T0)) * L10i
        U = [I.of(t) * t * t * I.of(t).sqrt() for t in self.T]
        for a, b in zip(pts, pts[1:]):
            k = max(2, int(n * math.log(b / a) / ltot) + 1)
            c0, c1, c2, c3 = cub[sum(1 for e in edges if a >= e)]
            c3x3, c3x6, c2x2, c0 = c3 * 3, c3 * 6, c2 * 2, c0 + 30
            # node positions are free, so floating point may choose them; everything after uses the exact rationals
            nodes = [a] + [Q(round(float(a) * (float(b) / float(a)) ** (i / k) * 2 ** 30), 2 ** 30) for i in range(1, k)] + [b]
            for lo, hi in zip(nodes, nodes[1:]):
                h = ln_ratio(hi, lo) * L10i
                X1 = X + h
                m, cell = (X + X1) * half, X.hull(X1)
                d = cell - m
                D1 = c1 + cell * (c2x2 + cell * c3x3)
                D2 = c2x2 + cell * c3x6
                # int sqrt(T) L dT = ln10 int 10^(G+1.5X) dX: midpoint rule with second-derivative remainder
                mid = exp((c0 + m * (c1 + m * (c2 + m * c3)) + m * t32) * LN10)
                r = D1 + t32
                rl = r * LN10
                rem = mid * exp_small(d * rl) * (rl * rl + D2 * LN10) * h * h * h * tw
                self.dL.append((mid * h + rem) * LN10)
                u1 = I.of(hi * hi * hi) * I.of(hi).sqrt()
                # mid = T^(3/2) L and g = L/T^2 = mid/u, with u = sqrt(u0 u1) at the midpoint in log T
                gm = mid / (U[-1] * u1).sqrt()
                self.g.append(gm * exp_small(d * (D1 - 2) * LN10))
                self.T.append(hi)
                U.append(u1)
                X = X1
        self.u = U
        self.N = len(self.dL)
        self.w = [b - a for a, b in zip(self.u, self.u[1:])]
        self.D = [d * Q(7, 2) for d in self.dL]       # int g du over each cell


def seg(du, y0, m):
    """int_0^du dv/sqrt(y0+m v) for nonnegative y0, y0+m du."""
    y1 = y0 + m * du
    need(y1.a >= 0, "heat flux enclosure lost its sign")
    s = y0.sqrt() + y1.sqrt()
    return du * 2 / s


KP = K0 / 10 ** 9                                 # GW/m/eV^3.5


def rt(n):
    return isqrt(n << P)


def upstream(gr, S, c, Tu, Lm):
    """March down from Q=0 at T_u. y=Q^2 obeys dy/du=c g-A with A=(4/7) k0 S.

    Returns T-enclosure [Tlo, Thi] of the point where the main chamber length is used up and the hull of y there.
    Raw integers scaled by 2^160: x>>P is a floor, -((-x)>>P) a ceiling.
    """
    A, fac = I.of(Q(4, 7) * KP * S), I.of(KP / Q(7, 2))
    Aa, Ab, ca, cb, La, Lb = A.a, A.b, c.a, c.b, ce(Lm), fl(Lm)
    # start at least 1% below T_u: a very thin first cell would have a large relative error under the square root
    top = max(i for i in range(gr.N + 1) if ce(gr.T[i] * Q(101, 100)) < Tu.a)
    end = next(i for i in range(top, gr.N) if ce(gr.T[i + 1]) > Tu.b)
    g = gr.g[top]
    for k in range(top + 1, end + 1):
        g = g.hull(gr.g[k])
    du = power(Tu, Q(7, 2)) - gr.u[top]
    m = A - c * g
    need(m.a > 0, "upstream slope")
    y, s = du * m, (du / m).sqrt() * 2 * fac
    ya, yb, sa, sb, i, Thi, hull = y.a, y.b, s.a, s.b, top, None, None
    while i > 0:
        i -= 1
        g, w, D = gr.g[i], gr.w[i], gr.D[i]
        ma, mb = Aa + ((-cb * g.b) >> P), Ab + ((-ca * g.a) >> P) + 1
        ea = ya + min((ma * w.a) >> P, (ma * w.b) >> P)
        eb = yb - min((-mb * w.a) >> P, (-mb * w.b) >> P)
        need(ea > 0 and ya > 0, "heat flux enclosure lost its sign")
        na = sa + (((2 * w.a * fac.a) >> P) << P) // (rt(yb) + rt(eb) + 2)
        nb = sb - (((-2 * w.b * fac.b) >> P) << P) // (rt(ya) + rt(ea))
        y1a = ya + ((w.a * Aa) >> P) + ((-cb * D.b) >> P)
        y1b = yb - ((-w.b * Ab) >> P) - ((ca * D.a) >> P)
        if Thi is None and nb >= Lb:
            Thi, hull = gr.T[i + 1], (min(ya, ea), max(yb, eb))
        elif Thi is not None:
            hull = (min(hull[0], ya, ea), max(hull[1], yb, eb))
        if na >= La:
            return gr.T[i], Thi, I(*hull)
        ya, yb, sa, sb = y1a, y1b, na, nb
    raise Reject("main chamber longer than the enclosure reaches")


def leg(gr, start, c, y0, bt, Ld, Tlo, Thi):
    """March up from the target. dy/du=c g/b(s)^2, ds/du=fac/(b(s) sqrt y), b nondecreasing in s.

    The system is cooperative in (y, -s), so the solution through the smallest data gives (y-, s+) and the one
    through the largest gives (y+, s-), and these bracket every solution (Kamke). Returns enclosures over [Tlo, Thi].
    """
    fac, sl, ld, b0 = I.of(KP / Q(7, 2)), I.of((1 - bt) / Ld), fl(Ld), I.of(bt)
    Tcc, ucc = start
    i = next(k for k in range(gr.N) if ce(gr.T[k + 1]) > Tcc.b)
    need(fl(gr.T[i]) < Tcc.a, "layer temperature crosses a grid node")
    bf = (lambda s: b0.a + ((sl.a * s) >> P) if s < ld else min(ONE, b0.a + ((sl.a * s) >> P)))
    bc = (lambda s: min(ONE, b0.b - ((-sl.b * s) >> P)))
    fa, fb, ca, cb = fac.a, fac.b, c.a, c.b
    yl, sh, yh, sl_, first, seen = y0.a, 0, y0.b, 0, True, None
    while True:
        g = gr.g[i]
        w = gr.u[i + 1] - ucc if first else gr.w[i]
        D = g * w if first else gr.D[i]
        wa, wb = w.a, w.b
        # smallest flux, longest distance
        r, b1 = rt(yl), bf(sh)
        s2 = sh - ((((-wb * fb) >> P) << P) // ((r * b1) >> P))
        b2 = bc(s2)
        bb = -((-b2 * b2) >> P)
        m = (((ca * g.a) >> P) << P) // bb
        r2 = rt(yl + ((m * wb) >> P))
        sh -= ((((-2 * wb * fb) >> P) << P) // (((r + r2) * b1) >> P))
        yl += (((ca * D.a) >> P) << P) // bb
        # largest flux, shortest distance
        r, b1 = rt(yh), bf(sl_)
        s2 = sl_ - ((((-wb * fb) >> P) << P) // ((r * b1) >> P))
        b2, bb = bc(s2), (b1 * b1) >> P
        m = -((((-cb * g.b) >> P) << P) // bb)
        r2 = rt(yh - ((-m * wa) >> P)) + 1
        sl_ += (((2 * wa * fa) >> P) << P) // -((-(r + 1 + r2) * b2) >> P)
        yh -= (((-cb * D.b) >> P) << P) // bb
        i, first = i + 1, False
        t = gr.T[i]
        if t == Tlo:
            seen = yl, sl_
        if t == Thi:
            need(seen is not None, "matching point below the target")
            return I(seen[0], yh), I(seen[1], sh)


def frac(x, why="number"):
    need(isinstance(x, str) and len(x) < 400, why + " must be a string")
    try:
        v = Q(x)
    except (ValueError, ZeroDivisionError):
        raise Reject(why + " is not rational") from None
    need(str(v) == x, why + " is not in lowest terms")
    return v


GRIDS = {}


def grid(sp, n=2600):
    if (sp, n) not in GRIDS:
        GRIDS[sp, n] = Grid(sp, Q(1), Q(400), n)
    return GRIDS[sp, n]


def check_leg(ct):
    """Poincare-Miranda: on the box f=f0(1+eps(M1 a+M2 b)), T_u=T0(1+eps(M3 a+M4 b)), |a|,|b|<=1,

    the first residual changes sign between a=-1 and a=1 for every b, the second between b=-1 and b=1.
    Both residuals are continuous, so they vanish together somewhere in the box. Each side is cut into nsub parts.
    """
    need(isinstance(ct, dict) and set(ct) == {"case", "species", "fR", "Tt", "m", "f", "Tu", "M"}, "fields")
    need(ct["case"] in CASES and ct["species"] in FITS, "unknown case or species")
    q, n, Lm, Ld = CASES[ct["case"]]
    fR, Tt, f0, T0, mul = (frac(ct[k], k) for k in ("fR", "Tt", "f", "Tu", "m"))
    need(1 <= fR <= 4 and 1 <= Tt <= 150 and 0 < f0 < 3 and 20 < T0 < 380 and 1 <= mul <= 3, "range")
    q, (eps, nsub) = q * mul, (Q(1, 50), 20) if Tt <= 10 else (Q(1, 25), 64)
    need(isinstance(ct["M"], list) and len(ct["M"]) == 4, "preconditioner")
    M = [frac(m, "M") for m in ct["M"]]
    need(M[0] * M[3] != M[1] * M[2] and max(map(abs, M)) < 20, "preconditioner is singular or too large")
    gr, S, bt = grid(ct["species"]), q / Lm, 1 / fR
    Tcc, kq = target(Tt)
    start = (Tcc, power(Tcc, Q(7, 2)))
    for side in range(4):
        for k in range(nsub):
            w = (Q(2 * k, nsub) - 1, Q(2 * k + 2, nsub) - 1)
            fixed = Q(1 if side % 2 else -1)
            a, b = ((fixed, fixed), w) if side < 2 else (w, (fixed, fixed))
            A, B = I.of(*a), I.of(*b)
            f = (A * M[0] + B * M[1]) * (eps * f0) + f0
            Tu = (A * M[2] + B * M[3]) * (eps * T0) + T0
            p = Tu * n
            c = f * p * p * (2 * KP / Q(7, 2) * 1000)
            y0 = (kq * p * fR) * (kq * p * fR)
            Tlo, Thi, yX = upstream(gr, S, c, Tu, Lm)
            yl, sl = leg(gr, start, c, y0, bt, Ld, Tlo, Thi)
            r1, r2 = (yl - yX) / (q * q), sl / Ld - 1
            r = r1 if side < 2 else r2
            need(r.a > 0 if side % 2 else r.b < 0,
                 "no sign change on side %d part %d: [%.4g, %.4g]" % (side, k, r.lo(), r.hi()))
    d = [eps * (abs(M[0]) + abs(M[1])), eps * (abs(M[2]) + abs(M[3]))]
    return {"f": (f0 * (1 - d[0]), f0 * (1 + d[0])), "Tu": (T0 * (1 - d[1]), T0 * (1 + d[1]))}


def x_length(sp, case, Tu, n=600):
    """Upstream length needed when the cold edge sits at the X-point and the upstream temperature is Tu (a rational).

    The first integral fixes c, so this is one scalar function of one variable.
    """
    q, nu, Lm, _ = CASES[case]
    gr = Grid(sp, Q(3, 2), Tu, n)
    A = Q(4, 7) * KP * (q / Lm)
    Tcc, kq = target(Q(1))
    p = I.of(Tu * nu)
    ucc, y0 = power(Tcc, Q(7, 2)), kq * p * (kq * p)
    i0 = next(k for k in range(gr.N) if ce(gr.T[k + 1]) > Tcc.b)
    need(fl(gr.T[i0]) < Tcc.a, "layer temperature crosses a grid node")
    inc = [gr.g[i0] * (gr.u[i0 + 1] - ucc)] + [x * Q(7, 2) for x in gr.dL[i0 + 1:]]
    tot = I(0, 0)
    for x in inc:
        tot = tot + x
    c = ((gr.u[-1] - ucc) * A - y0) / tot
    fac, m_of = KP / Q(7, 2), (lambda k: c * gr.g[k] - A)
    N, half = gr.N, max(k for k in range(gr.N) if gr.T[k] < 40)
    s, y, u = I(0, 0), y0, ucc
    for k in range(i0, half):                                 # upward from the cold edge
        w = gr.u[k + 1] - u
        s = s + seg(w, y, m_of(k)) * fac
        y, u = y + c * inc[k - i0] - w * A, gr.u[k + 1]
    w = gr.u[N] - gr.u[N - 1]
    m = -m_of(N - 1)
    need(m.a > 0, "upstream slope")
    y, s = w * m, s + (w / m).sqrt() * 2 * fac
    for k in range(N - 2, half - 1, -1):                      # downward from Q=0
        w = gr.u[k + 1] - gr.u[k]
        s = s + seg(w, y, -m_of(k)) * fac
        y = y + w * A - c * inc[k - i0]
    return s, c / (p * p * (2 * KP / Q(7, 2) * 1000))


def check_x(ct):
    """Intermediate value theorem in T_u for a front whose cold edge is at the X-point."""
    need(isinstance(ct, dict) and set(ct) == {"case", "species", "f", "Tu_lo", "Tu_hi"}, "fields")
    need(ct["case"] in CASES and ct["species"] in FITS, "unknown case or species")
    a, b, f0 = frac(ct["Tu_lo"]), frac(ct["Tu_hi"]), frac(ct["f"])
    need(20 < a < b < 390 and b / a < Q(101, 100), "bracket")
    Lm = CASES[ct["case"]][2]
    s0, f1 = x_length(ct["species"], ct["case"], a)
    s1, f2 = x_length(ct["species"], ct["case"], b)
    need((s0 - Lm).b < 0 < (s1 - Lm).a, "no sign change: [%.6g, %.6g] and [%.6g, %.6g]" % (s0.lo(), s0.hi(), s1.lo(), s1.hi()))
    # c(T_u)=N/D with N and D increasing, so mix the end values to bound f on the whole bracket
    q, nu, _, _ = CASES[ct["case"]]
    r = (b / a) ** 6
    lo, hi = min(f1.lo(), f2.lo()) / r, max(f1.hi(), f2.hi()) * r
    need(lo <= f0 <= hi, "claimed f outside the certified interval")
    return {"f": (lo, hi), "Tu": (a, b)}


# ---------------------------------------------------------------- certificate file and claims

ZN = {"N": 7, "Ne": 10, "Ar": 18}
CAL = {"ITER-B": Q("4.3"), "SPARC": Q("4.3"), "DEMO": Q(5)}      # Lengyel overestimate assumed for each device
RUNS = [(1, 1), (1, 2), (2, 1), (2, 2), (3, 2), (3, 3)]             # (power factor, fR) at T_t = 5 eV
HOT = {"N": 80, "Ne": 80, "Ar": 60}


def key(ct):
    need(isinstance(ct, dict) and all(isinstance(ct.get(k), str) for k in ("case", "species", "fR", "Tt", "m")), "fields")
    return tuple(ct[k] for k in ("case", "species", "fR", "Tt", "m"))


def scope(certs):
    """The file must hold exactly the promised certificates: none missing, none extra, none repeated."""
    need(isinstance(certs, dict) and set(certs) == {"schema", "steady_leg", "steady_hot", "steady_x", "claims"}, "sections")
    need(certs["schema"] == "divertor-certs-2", "schema")
    pairs = [(c, sp) for c in CAL for sp in ZN]
    want = sorted((c, sp, str(R), "5", str(m)) for c, sp in pairs for m, R in RUNS)
    need(sorted(key(x) for x in certs["steady_leg"]) == want, "leg certificates missing, extra or repeated")
    want = sorted((c, sp, "1", str(HOT[sp]), "1") for c, sp in pairs)
    need(sorted(key(x) for x in certs["steady_hot"]) == want, "attached certificates missing, extra or repeated")
    need(sorted((x["case"], x["species"]) for x in certs["steady_x"]) == sorted(pairs), "X-point certificates missing, extra or repeated")
    ids = [json.dumps({k: v for k, v in c.items() if k not in ("at_least", "at_most", "fits")}, sort_keys=True) for c in certs["claims"]]
    need(len(set(ids)) == len(ids) == 9 * (2 + 2 + 1 + 1 + 4) + 5 + 2, "claims missing, extra or repeated")


def thin7(R):
    """Seventh power of the thin-front ratio f_X/f_t = R^2 (1 + (Ld/Lm)(1+1/R))^(4/7) for Ld/Lm = 1/4."""
    return R ** 14 * (1 + (1 + 1 / R) / 4) ** 4


def check_claim(c, F, X):
    """Decide one statement from certified intervals: F[case, species, fR, Tt, m] for f, X[case, species] for the X-point limit."""
    k = c.get("kind") if isinstance(c, dict) else None
    if k in ("thin_window", "thin_step"):
        if k == "thin_window":
            R, a, b = frac(c["fR"]), frac(c["at_least"]), frac(c["at_most"])
            need(R >= 1 and 0 <= a < b, "range")
            need((1 + a) ** 7 <= thin7(R) <= (1 + b) ** 7, "thin-front window outside the claimed bounds")
        else:
            m, a, b = frac(c["m"]), frac(c["fR_above"]), frac(c["fR_below"])
            need(1 <= a < b, "range")
            need(thin7(a) < m ** 10 < thin7(b), "thin-front step threshold outside the claimed bounds")
        return "proved"
    need(k in ("window", "enrichment", "widening", "hysteresis", "step"), "unknown claim")
    cs, sp = c["case"], c["species"]
    need((cs, sp) in X, "unknown case or species")
    lo, hi = X[cs, sp]
    if k == "hysteresis":
        need(F[cs, sp, "1", str(HOT[sp]), "1"][0] > hi, "attached state does not lie above the X-point limit")
    elif k == "step":
        f = F[cs, sp, c["fR"], "5", c["m"]]
        need(isinstance(c["fits"], bool), "fits must be true or false")
        need(f[1] < lo if c["fits"] else f[0] > hi, "power-step claim contradicts the certified intervals")
    elif k == "widening":
        need(F[cs, sp, "1", "5", "1"][0] / F[cs, sp, "2", "5", "1"][1] >= frac(c["at_least"]), "widening factor too large")
    else:
        f, v = F[cs, sp, c["fR"], "5", "1"], frac(c["at_least"])
        if k == "window":
            need(lo / f[1] - 1 >= v, "window wider than certified")
        else:
            need(f[0] * ZN[sp] * (ZN[sp] - 1) / (CAL[cs] * Q(3, 5)) >= v, "enrichment requirement larger than certified")
    return "proved"


# ---------------------------------------------------------------- tampered inputs that must be refused

def tampered(certs):
    """(name, function, argument, expected words in the refusal)."""
    leg = next(x for x in certs["steady_leg"] if key(x) == ("ITER-B", "N", "1", "5", "1"))
    hot = next(x for x in certs["steady_hot"] if x["case"] == "ITER-B" and x["species"] == "N")
    xp = next(x for x in certs["steady_x"] if x["case"] == "ITER-B" and x["species"] == "N")

    def ed(base, **kw):
        c = copy.deepcopy(base)
        c.update(kw)
        return c

    def mul(v, r):
        return str(Q(v) * Q(r))
    flip = "no sign change"
    out = [("impurity fraction raised 10%", "leg", ed(leg, f=mul(leg["f"], "11/10")), flip),
           ("impurity fraction lowered 10%", "leg", ed(leg, f=mul(leg["f"], "9/10")), flip),
           ("upstream temperature raised 5%", "leg", ed(leg, Tu=mul(leg["Tu"], "21/20")), flip),
           ("species swapped", "leg", ed(leg, species="Ne"), flip),
           ("flux expansion swapped", "leg", ed(leg, fR="2"), flip),
           ("device swapped", "leg", ed(leg, case="SPARC"), flip),
           ("power doubled without a new solution", "leg", ed(leg, m="2"), "main chamber longer"),
           ("target temperature 5 to 20 eV", "leg", ed(leg, Tt="20"), flip),
           ("preconditioner sign reversed", "leg", ed(leg, M=[mul(v, -1) for v in leg["M"]]), flip),
           ("singular preconditioner", "leg", ed(leg, M=["1", "1", "1", "1"]), "singular"),
           ("floating-point number", "leg", ed(leg, f=float(Q(leg["f"]))), "must be a string"),
           ("fraction not in lowest terms", "leg", ed(leg, Tt="10/2"), "lowest terms"),
           ("extra field", "leg", ed(leg, note="trusted"), "fields"),
           ("attached state moved 15%", "leg", ed(hot, f=mul(hot["f"], "23/20")), flip),
           ("X-point bracket moved 1%", "x", ed(xp, Tu_lo=mul(xp["Tu_lo"], "101/100"), Tu_hi=mul(xp["Tu_hi"], "101/100")), flip),
           ("X-point impurity limit raised 3%", "x", ed(xp, f=mul(xp["f"], "103/100")), "outside the certified interval")]
    sel = {(c["kind"], c.get("fR"), c.get("m")): c for c in certs["claims"] if c.get("case", "ITER-B") == "ITER-B" and c.get("species", "N") == "N"}
    out += [("window inflated by 0.1", "claim", ed(sel["window", "1", None], at_least=str(Q(sel["window", "1", None]["at_least"]) + Q(1, 10))), "window wider"),
            ("widening factor inflated by 0.3", "claim", ed(sel["widening", None, None], at_least=str(Q(sel["widening", None, None]["at_least"]) + Q(3, 10))), "widening factor"),
            ("enrichment requirement inflated by 10%", "claim", ed(sel["enrichment", "1", None], at_least=mul(sel["enrichment", "1", None]["at_least"], "11/10")), "enrichment"),
            ("2x step said to fit without flux expansion", "claim", ed(sel["step", "1", "2"], fits=True), "contradicts"),
            ("2x step said to be lost at fR=2", "claim", ed(sel["step", "2", "2"], fits=False), "contradicts"),
            ("thin-front window off by 0.001", "claim", ed(sel["thin_window", "2", None], at_least=sel["thin_window", "2", None]["at_most"], at_most=str(Q(sel["thin_window", "2", None]["at_most"]) + Q(1, 1000))), "outside the claimed bounds"),
            ("thin-front step threshold moved", "claim", ed(sel["thin_step", None, "3"], fR_above="201/100", fR_below="203/100"), "outside the claimed bounds"),
            ("unknown claim", "claim", {"kind": "machine is safe"}, "unknown claim")]
    drop, twice = copy.deepcopy(certs), copy.deepcopy(certs)
    drop["steady_leg"].pop()
    twice["claims"][1] = twice["claims"][0]
    out += [("certificate removed", "scope", drop, "missing"), ("claim repeated over another", "scope", twice, "repeated")]
    return out


def work(j):
    kind, arg = j
    try:
        r = {"leg": check_leg, "x": check_x, "scope": scope}[kind](arg)
        return True, r
    except Reject as e:
        return False, str(e)


def outward(iv, d=10 ** 6):
    lo, hi = iv
    return [str(Q(math.floor(lo * d), d)), str(Q(math.ceil(hi * d), d))]


def main(src, dst):
    with open(src, encoding="utf-8") as h:
        certs = json.load(h)["certificates"]
    scope(certs)
    jobs = [("leg", c) for c in certs["steady_leg"] + certs["steady_hot"]] + [("x", c) for c in certs["steady_x"]]
    bad = tampered(certs)
    with Pool(min(4, os.cpu_count() or 1)) as pool:
        res = pool.map(work, jobs + [(k, a) for _, k, a, _ in bad if k != "claim"], chunksize=1)
    F, X, lines, table = {}, {}, [], []
    for (kind, c), (ok, r) in zip(jobs, res):
        if not ok:
            raise SystemExit("FAILED %s %s: %s" % (kind, json.dumps(c, sort_keys=True), r))
        if kind == "leg":
            F[key(c)] = r["f"]
            table.append(dict(zip(("case", "species", "fR", "Tt", "m"), key(c)), f=outward(r["f"]), Tu=outward(r["Tu"], 1000)))
        else:
            X[c["case"], c["species"]] = r["f"]
            table.append({"case": c["case"], "species": c["species"], "front": "X-point", "f": outward(r["f"]), "Tu": outward(r["Tu"], 1000)})
    count = {}
    for c in certs["claims"]:
        try:
            check_claim(c, F, X)
        except Reject as e:
            raise SystemExit("FAILED claim %s: %s" % (json.dumps(c, sort_keys=True), e))
        count[c["kind"]] = count.get(c["kind"], 0) + 1
    rest, controls = iter(res[len(jobs):]), []
    for name, kind, arg, words in bad:
        if kind == "claim":
            try:
                check_claim(arg, F, X)
                ok, r = True, None
            except Reject as e:
                ok, r = False, str(e)
        else:
            ok, r = next(rest)
        if ok or words not in r:
            raise SystemExit("CONTROL NOT REFUSED AS EXPECTED: %s: %s" % (name, r))
        controls.append({"control": name, "refused": r})
    with open(dst, "w", encoding="utf-8") as h:
        json.dump({"steady_states": table, "claims_proved": count, "claims": certs["claims"], "tampered_inputs_refused": controls},
                  h, indent=1, sort_keys=True)
        h.write("\n")
    print("steady states enclosed: %d" % len(jobs))
    print("claims proved: %d %s" % (sum(count.values()), json.dumps(count, sort_keys=True)))
    print("tampered inputs refused: %d of %d" % (len(controls), len(bad)))


if __name__ == "__main__":
    here = os.path.dirname(os.path.abspath(__file__))
    main(sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, "divertor_certificates.json"),
         sys.argv[2] if len(sys.argv) > 2 else os.path.join(here, "divertor_receipt.json"))
