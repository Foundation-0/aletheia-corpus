#!/usr/bin/env python3
"""Grid-Cert-Q certificate synthesizer.

Builds exact-rational certificates for fault ride-through, loss of
synchronism, small-signal damping and controller comparison of low-inertia
grids.  Validated flow tubes are computed here in dyadic midpoint-radius (ball)
integer arithmetic.  Floating point is used ONLY to propose candidates (regions,
levels, modal matrices); nothing proposed in floating point is trusted, because
only the exported benchmark format is accepted by the separate exact checker.
The legacy build_* routines below are search utilities, never verdicts.
"""
import json
import math
import os
import sys
from fractions import Fraction as F

# ---------------------------------------------------------------- ball arithmetic
S = 72
ONE = 1 << S
ZERO = (0, 0)


def ball(lo, hi=None):
    lo = F(lo)
    hi = lo if hi is None else F(hi)
    if hi < lo:
        raise ValueError("reversed ball")
    a = (lo.numerator << S) // lo.denominator
    b = -((-hi.numerator << S) // hi.denominator)
    m = (a + b) >> 1
    return (m, max(b - m, m - a))


def bmul(a, b):
    return ((a[0] * b[0]) >> S,
            ((abs(a[0]) * b[1] + abs(b[0]) * a[1] + a[1] * b[1]) >> S) + 2)


def badd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def bneg(a):
    return (-a[0], a[1])


def bsup(a):
    return abs(a[0]) + a[1]


def bdivint(a, k):
    if type(k) is not int or k <= 0:
        raise ValueError("positive integer required")
    return (a[0] // k, a[1] // k + 2)


def bdot(us, vs):
    """Sum of products with a single final rounding."""
    m = r = 0
    for (a, ra), (b, rb) in zip(us, vs, strict=True):
        m += a * b
        r += abs(a) * rb + abs(b) * ra + ra * rb
    return (m >> S, (r >> S) + 2)


def binv_pos(lo, hi):
    if not 0 < lo <= hi:
        raise ValueError("invalid reciprocal domain")
    return ball(1 / F(hi), 1 / F(lo))


def _sincos_point(m):
    """Enclose sin, cos of m/2^S: Taylor at m/2^(S+k), then angle doubling."""
    k = max(0, abs(m).bit_length() - S + 2)
    if k > S:
        return (0, ONE), (0, ONE)
    x = (m >> k, 1 if k else 0)
    x2 = bmul(x, x)
    s = t = x
    c = u = (ONE, 0)
    n = 1
    while True:
        u = bdivint(bneg(bmul(u, x2)), (2 * n - 1) * (2 * n))
        t = bdivint(bneg(bmul(t, x2)), (2 * n) * (2 * n + 1))
        c = badd(c, u)
        s = badd(s, t)
        n += 1
        if bsup(u) < 16 and bsup(t) < 16:
            break
    s = (s[0], s[1] + 16)      # alternating tail is below the last term
    c = (c[0], c[1] + 16)
    for _ in range(k):
        if max(s[1], c[1]) >= ONE:
            return (0, ONE), (0, ONE)
        s2 = bmul(s, s)
        sc = bmul(s, c)
        s = (2 * sc[0], 2 * sc[1])
        c = (ONE - 2 * s2[0], 2 * s2[1])
    return s, c


def bsincos(x):
    s, c = _sincos_point(x[0])
    r = x[1]
    if r == 0:
        return s, c
    if r >= 2 * ONE:
        return (0, ONE), (0, ONE)
    q = ((r * r) >> (S + 1)) + 1
    ds = ((bsup(c) * r) >> S) + 1 + q
    dc = ((bsup(s) * r) >> S) + 1 + q
    return (s[0], s[1] + min(ds, 2 * ONE)), (c[0], c[1] + min(dc, 2 * ONE))


def fr(m):
    return F(m, ONE)


# ---------------------------------------------------------------- polynomial models
DEG = 3        # clearing-time dependence is carried as a cubic in s, |s| <= 1


def tdot(us, vs):
    """Sum of products of models ((c0..c3), r) meaning c0 + c1 s + c2 s^2 + c3 s^3 + [-r, r]."""
    a0 = a1 = a2 = a3 = r = 0
    for (u, ru), (v, rv) in zip(us, vs, strict=True):
        u0, u1, u2, u3 = u
        v0, v1, v2, v3 = v
        a0 += u0 * v0
        a1 += u0 * v1 + u1 * v0
        a2 += u0 * v2 + u1 * v1 + u2 * v0
        a3 += u0 * v3 + u1 * v2 + u2 * v1 + u3 * v0
        r += abs(u1 * v3 + u2 * v2 + u3 * v1) + abs(u2 * v3 + u3 * v2) + abs(u3 * v3)
        if ru or rv:
            r += (abs(u0) + abs(u1) + abs(u2) + abs(u3)) * rv + (abs(v0) + abs(v1) + abs(v2) + abs(v3)) * ru + ru * rv
    return ((a0 >> S, a1 >> S, a2 >> S, a3 >> S), (r >> S) + 5)


def tball(a, us, vs):
    """tdot where the left factors are plain balls."""
    return tdot([((m, 0, 0, 0), r) for m, r in us], vs) if a is None else tadd(a, tball(None, us, vs))


def tadd(a, b):
    return (tuple(x + y for x, y in zip(a[0], b[0], strict=True)), a[1] + b[1])


def tdiv(a, k):
    if type(k) is not int or k <= 0:
        raise ValueError("positive integer required")
    return (tuple(x // k for x in a[0]), a[1] // k + 5)


def tneg(a):
    return (tuple(-x for x in a[0]), a[1])


def tspread(a):
    return sum(abs(x) for x in a[0][1:]) + a[1]


def tsincos(a):
    s0, c0 = _sincos_point(a[0][0])
    q = ((0,) + tuple(a[0][1:]), a[1])
    Q = tspread(a)
    q2 = tdot([q], [q])
    q3 = tdot([q2], [q])
    Q2 = ((Q * Q) >> S) + 1
    Q4 = ((Q2 * Q2) >> S) + 1
    Q5 = ((Q4 * Q) >> S) + 1
    sq = tadd(q, tdiv(tneg(q3), 6))
    sq = (sq[0], sq[1] + Q5 // 120 + 1)
    cq = tdiv(tneg(q2), 2)
    cq = ((cq[0][0] + ONE,) + cq[0][1:], cq[1] + Q4 // 24 + 1)
    s = tball(None, [s0, c0], [cq, sq])
    c = tball(None, [c0, bneg(s0)], [cq, sq])
    return s, c


# ---------------------------------------------------------------- piecewise linear laws
def pwl(knots, left, right):
    return {"k": [[str(F(a)), str(F(b))] for a, b in knots], "l": str(F(left)), "r": str(F(right))}


class PWL:
    def __init__(self, d):
        self.k = [(F(a), F(b)) for a, b in d["k"]]
        if not self.k or any(b <= a for (a, _), (b, _) in zip(self.k, self.k[1:])):
            raise ValueError("unordered knots")
        self.l, self.r = F(d["l"]), F(d["r"])
        self.fk = [(float(a), float(b)) for a, b in self.k]
        self.fl, self.fr = float(self.l), float(self.r)

    def __call__(self, x):
        k = self.k
        if x <= k[0][0]:
            return k[0][1] + self.l * (x - k[0][0])
        for (a, ya), (b, yb) in zip(k, k[1:]):
            if x <= b:
                return ya + (yb - ya) * (x - a) / (b - a)
        return k[-1][1] + self.r * (x - k[-1][0])

    def flt(self, x):
        k = self.fk
        if x <= k[0][0]:
            return k[0][1] + self.fl * (x - k[0][0])
        for (a, ya), (b, yb) in zip(k, k[1:]):
            if x <= b:
                return ya + (yb - ya) * (x - a) / (b - a)
        return k[-1][1] + self.fr * (x - k[-1][0])

    def primitive(self, x):
        """Float integral from the first knot (first knot value is 0 for limiters)."""
        k = self.fk
        if x <= k[0][0]:
            dx = x - k[0][0]
            return dx * (k[0][1] + self.fl * dx / 2)
        acc = 0.0
        for (a, ya), (b, yb) in zip(k, k[1:]):
            if x <= b:
                y = ya + (yb - ya) * (x - a) / (b - a)
                return acc + (ya + y) * (x - a) / 2
            acc += (ya + yb) * (b - a) / 2
        return acc + k[-1][1] * (x - k[-1][0]) + self.fr * (x - k[-1][0]) ** 2 / 2

    def affine(self, lo, hi):
        """slope, intercept, eps with |law - (slope x + intercept)| <= eps on [lo, hi]."""
        if lo > hi:
            raise ValueError("reversed interval")
        lo, hi = F(lo), F(hi)
        inner = [x for x, _ in self.k if lo < x < hi]
        ylo, yhi = self(lo), self(hi)
        if hi == lo:
            return F(0), ylo, F(0)
        sl = (yhi - ylo) / (hi - lo)
        if not inner:
            return sl, ylo - sl * lo, F(0)
        e = [self(x) - sl * x for x in [lo, hi] + inner]
        return sl, (max(e) + min(e)) / 2, (max(e) - min(e)) / 2


PI_LO, PI_HI = F(314159265358979, 10 ** 14), F(314159265358980, 10 ** 14)


class Soft:
    """Overspeed shaper: with a = k (w - wd), 0 for a <= 0, (U/4)(1 - cos a)^2 on [0, pi], U beyond."""

    def __init__(self, d):
        self.U, self.k, self.wd = (F(d["U"]), F(d["k"]), F(d["wd"])) if d else (F(0), F(1), F(0))
        if self.U < 0 or self.k <= 0:
            raise ValueError("invalid soft shaper")
        self.fU, self.fk, self.fw = float(self.U), float(self.k), float(self.wd)

    def flt(self, w):
        a = self.fk * (w - self.fw)
        return 0.0 if a <= 0 else self.fU if a >= math.pi else self.fU / 4 * (1 - math.cos(a)) ** 2

    def bump(self, a):
        """Exact upper bound of (1 - cos a)^2 / 4 at a rational point."""
        _, c = bsincos(ball(a))
        v = 1 - fr(c[0] - c[1])
        return v * v / 4

    def mode(self, lo, hi):
        """('zero'|'trig'|'full', eps)."""
        if lo > hi:
            raise ValueError("reversed interval")
        lo, hi = F(lo), F(hi)
        if not self.U or hi <= self.wd:
            return "zero", F(0)
        a, b = self.k * (lo - self.wd), self.k * (hi - self.wd)
        if a >= PI_HI:
            return "full", F(0)
        if a >= 0 and b <= PI_LO:
            return "trig", F(0)
        if a < -2 or b > 5:
            return "full", self.U
        below = self.U * self.bump(a) if a < 0 else F(0)
        above = F(0)
        if b > PI_LO:
            _, c = bsincos(ball(b))
            above = self.U * (1 - (max(0, 1 - fr(c[0] + c[1])) ** 2) / 4)
        opts = [(max(below, above), "trig")]
        if b <= PI_LO:
            opts.append((self.U * self.bump(b), "zero"))
        e, m = min(opts)
        return m, e


FLAT = {"k": [["0", "0"]], "l": "0", "r": "0"}


# ---------------------------------------------------------------- network reduction
def cdiv(a, b):
    d = b[0] * b[0] + b[1] * b[1]
    if not d:
        raise ValueError("zero impedance or pivot")
    d = F(d)
    return ((a[0] * b[0] + a[1] * b[1]) / d, (a[1] * b[0] - a[0] * b[1]) / d)


def cmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def kron(grid, fault, opened):
    """Exact complex-rational Kron reduction to the machine internal nodes."""
    ng, nb = len(grid["gen"]), grid["nbus"]
    buses = range(1, nb + 1)
    if fault is not None and fault not in buses:
        raise ValueError("unknown fault bus")
    ids = [sorted([i, j]) for i, j, *_ in grid["lines"]]
    if opened is not None and (len(opened) != 2 or ids.count(sorted(opened)) != 1):
        raise ValueError("ambiguous or missing trip")
    if any(i not in buses for key in ("loads", "gen") for i, *_ in grid[key]) or any(
            i not in buses or j not in buses or i == j for i, j in ids):
        raise ValueError("invalid bus")
    n = ng + nb
    Y = [[(F(0), F(0))] * n for _ in range(n)]

    def add(i, j, y):
        Y[i][j] = (Y[i][j][0] + y[0], Y[i][j][1] + y[1])

    def branch(i, j, z, bh):
        y = cdiv((F(1), F(0)), z)
        add(i, i, (y[0], y[1] + bh))
        add(j, j, (y[0], y[1] + bh))
        add(i, j, (-y[0], -y[1]))
        add(j, i, (-y[0], -y[1]))

    for g, (bus, x) in enumerate(grid["gen"]):
        branch(g, ng + bus - 1, (F(0), F(x)), F(0))
    for a, b, r, x, bh in grid["lines"]:
        if opened is None or sorted([a, b]) != sorted(opened):
            branch(ng + a - 1, ng + b - 1, (F(r), F(x)), F(bh))
    for bus, g, b in grid["loads"]:
        add(ng + bus - 1, ng + bus - 1, (F(g), F(b)))
    keep = [i for i in range(n) if fault is None or i != ng + fault - 1]
    for k in [i for i in keep if i >= ng]:
        if Y[k][k] == (0, 0):
            raise ValueError("singular or unsupported Kron pivot")
        keep.remove(k)
        for i in keep:
            if Y[i][k] == (0, 0):
                continue
            m = cdiv(Y[i][k], Y[k][k])
            for j in keep:
                p = cmul(m, Y[k][j])
                Y[i][j] = (Y[i][j][0] - p[0], Y[i][j][1] - p[1])
    return [row[:ng] for row in Y[:ng]]


# ---------------------------------------------------------------- compiled dynamics
class Dyn:
    """x = (angles, speeds).  Every phase of motion is x' = Lx + b + trig terms."""

    def __init__(self, model, netname):
        self.model = model
        self.n = n = model["n"]
        self.grounded = model["ref"] == "infinite"
        self.na = na = n if self.grounded else n - 1
        self.N = na + n
        self.sigma = [PWL(d) for d in model["sigma"]]
        self.psi = [PWL(d or FLAT) for d in model["psi"]]
        self.soft = [Soft(d) for d in model.get("soft") or [None] * n]
        self.M = [(F(a), F(b)) for a, b in model["M"]]
        self.P = [(F(a), F(b)) for a, b in model["P"]]
        self.iM = [binv_pos(a, b) for a, b in self.M]
        net = model["networks"][netname]
        if any(len(v) != n for v in (self.sigma, self.psi, self.soft, self.M, self.P)) or any(a > b for a,b in self.P):
            raise ValueError("invalid machine data")
        if not self.grounded and any(model["psi"]):
            raise ValueError("absolute angle control in floating grid")
        self.const = [F(0)] * n
        self.edges = []      # (form, [(row, S, C)]) with exact coefficients of P_e
        self.lim = []        # (machine, b0, ilim)
        if net.get("kind") == "lines":
            if self.grounded or len(model["grid"]["gen"]) != n or len(model["grid"]["E"]) != n:
                raise ValueError("incompatible Kron model")
            Y = kron(model["grid"], net["fault"], net["open"])
            E = [F(e) for e in model["grid"]["E"]]
            for i in range(n):
                self.const[i] = E[i] ** 2 * Y[i][i][0]
                for j in range(i + 1, n):
                    g, b = (E[i] * E[j] * v for v in Y[i][j])
                    if g or b:
                        self.edges.append((self.form(i, j), [(i, b, g), (j, -b, g)]))
        else:
            for i in range(n):
                b0, il = F(net["b0"][i]), net["ilim"][i]
                if not self.grounded or b0 < 0 or (il is not None and F(il) <= 0):
                    raise ValueError("invalid infinite bus or limit")
                if F(net["b"][i][i]) or any(F(net["b"][i][j]) != F(net["b"][j][i]) for j in range(n)):
                    raise ValueError("invalid coupling")
                if b0 and il is None:
                    self.edges.append((((i, 1),), [(i, b0, F(0))]))
                elif b0:
                    self.lim.append((i, b0, F(il)))
                for j in range(i + 1, n):
                    b = F(net["b"][i][j])
                    if b:
                        self.edges.append((self.form(i, j), [(i, b, F(0)), (j, -b, F(0))]))

    def form(self, i, j):
        if self.grounded:
            return ((i, 1), (j, -1))
        return tuple((k - 1, s) for k, s in ((i, 1), (j, -1)) if k > 0)

    # ------------------------------------------------------------ floats, proposals only
    def fpe(self, x):
        pe = [float(c) for c in self.const]
        for form, rows in self.fedges():
            a = sum(s * x[i] for i, s in form)
            s, c = math.sin(a), math.cos(a)
            for i, sc, cc in rows:
                pe[i] += sc * s + cc * c
        for i, b0, il in self.lim:
            pe[i] += max(-float(il), min(float(il), 2 * float(b0) * math.sin(x[i] / 2))) * math.cos(x[i] / 2)
        return pe

    def fedges(self):
        if not hasattr(self, "_fe"):
            self._fe = [(f, [(i, float(a), float(b)) for i, a, b in rows]) for f, rows in self.edges]
            self._fm = [float(a + b) / 2 for a, b in self.M]
            self._fp = [float(a + b) / 2 for a, b in self.P]
        return self._fe

    def f(self, x):
        na = self.na
        pe = self.fpe(x)
        w = x[na:]
        d = list(w) if self.grounded else [v - w[0] for v in w[1:]]
        for i in range(self.n):
            ps = self.psi[i].flt(x[i]) if self.grounded else 0.0
            d.append((self._fp[i] - pe[i] - self.sigma[i].flt(w[i]) - self.soft[i].flt(w[i]) - ps) / self._fm[i])
        return d

    def rk4(self, x, T, h=1e-3):
        k = max(1, math.ceil(T / h))
        h = T / k
        for _ in range(k):
            a = self.f(x)
            b = self.f([u + h / 2 * v for u, v in zip(x, a)])
            c = self.f([u + h / 2 * v for u, v in zip(x, b)])
            d = self.f([u + h * v for u, v in zip(x, c)])
            x = [u + h / 6 * (p + 2 * q + 2 * r + s) for u, p, q, r, s in zip(x, a, b, c, d)]
        return x

    def fjac(self, x):
        cols = []
        for j in range(self.N):
            u, v = list(x), list(x)
            u[j] += 1e-6
            v[j] -= 1e-6
            cols.append([(p - q) / 2e-6 for p, q in zip(self.f(u), self.f(v))])
        return [[cols[j][i] for j in range(self.N)] for i in range(self.N)]

    def equilibrium(self, x):
        for _ in range(60):
            d = fsolve(self.fjac(x), [-v for v in self.f(x)])
            m = max(abs(v) for v in d)
            x = [a + b * min(1, 0.3 / m if m else 1) for a, b in zip(x, d)]
        return x

    # ------------------------------------------------------------ rigorous pieces
    def compile(self, B):
        """Smooth model valid on box B plus componentwise defect bound."""
        N, na, n = self.N, self.na, self.n
        if len(B) != N or any(lo > hi for lo,hi in B):
            raise ValueError("invalid domain")
        B = [(F(a),F(b)) for a,b in B]
        L = [dict() for _ in range(N)]
        b = [ZERO] * N
        eps = [0] * N
        for k in range(na):
            if self.grounded:
                L[k][na + k] = (ONE, 0)
            else:
                L[k][na + k + 1] = (ONE, 0)
                L[k][na] = (-ONE, 0)
        terms = []
        for form, rows in self.edges:
            terms.append((form, None, [(na + i, bneg(bmul(self.iM[i], ball(s))), bneg(bmul(self.iM[i], ball(c))))
                                    for i, s, c in rows]))
        extra = [F(0)] * n
        for i, b0, il in self.lim:
            lo, hi = B[i]
            m = ball(lo / 2, hi / 2)
            s, _ = bsincos(m)
            ulo, uhi = 2 * b0 * fr(s[0] - s[1]), 2 * b0 * fr(s[0] + s[1])
            opts = [(max(F(0), uhi - il, -il - ulo), 0),
                    (max(F(0), il - ulo), 1), (max(F(0), uhi + il), -1)]
            e, mode = min(opts, key=lambda t: t[0])
            extra[i] += e
            if mode == 0:
                terms.append((((i, 1),), None, [(na + i, bneg(bmul(self.iM[i], ball(b0))), ZERO)]))
            else:
                terms.append((((i, 1),), HALF, [(na + i, ZERO, bneg(bmul(self.iM[i], ball(mode * il))))]))
        for i in range(n):
            sl, ic, e = self.sigma[i].affine(*B[na + i])
            md, es = self.soft[i].mode(*B[na + i])
            e += es
            U, k = self.soft[i].U, self.soft[i].k
            if md == "full":
                ic += U
            elif md == "trig":            # (U/4)(3/2 - 2 cos kw + cos(2kw)/2)
                ic += U * 3 / 8
                f = ((na + i, 1),)
                (s1, c1), (s2, c2) = bsincos(ball(k * self.soft[i].wd)), bsincos(ball(2 * k * self.soft[i].wd))
                u, v = bmul(self.iM[i], ball(U / 2)), bneg(bmul(self.iM[i], ball(U / 8)))
                terms.append((f, ball(k), [(na + i, bmul(u, s1), bmul(u, c1))]))
                terms.append((f, ball(2 * k), [(na + i, bmul(v, s2), bmul(v, c2))]))
            c = ball(self.P[i][0] - self.const[i] - ic, self.P[i][1] - self.const[i] - ic)
            if sl:
                L[na + i][na + i] = bneg(bmul(self.iM[i], ball(sl)))
            if self.grounded:
                s2, i2, e2 = self.psi[i].affine(*B[i])
                e += e2
                c = badd(c, ball(-i2))
                if s2:
                    L[na + i][i] = bneg(bmul(self.iM[i], ball(s2)))
            b[na + i] = bmul(self.iM[i], c)
            e += extra[i]
            if e:
                eps[na + i] = bsup(bmul(self.iM[i], ball(e)))
        return Smooth(N, na, [sorted(r.items()) for r in L], b, terms, eps, self.grounded, B)


class Smooth:
    def __init__(self, N, na, L, b, terms, eps, grounded, B):
        self.N, self.na, self.L, self.b, self.terms, self.eps = N, na, L, b, terms, eps
        # weighted Lipschitz bound on the (convex) box B
        trig = [bsincos(v) for v in self.phases([ball(*b) for b in B])]
        J = [[0] * N for _ in range(N)]
        for i, row in enumerate(L):
            for j, c in row:
                J[i][j] += bsup(c)
        for (form, sc, rows), (sn, cs) in zip(terms, trig):
            for i, s, c in rows:
                g = bdot((s, bneg(c)), (cs, sn))
                g = bsup(bmul(g, sc) if sc else g)
                for j, _ in form:
                    J[i][j] += g
        top = max(sum(bsup(s) + bsup(c) for form, _, rows in terms for k, s, c in rows if k == i and form[0][0] < na)
                  for i in range(na, N)) * (1 if grounded else 2)
        wt = max(1, math.isqrt((top >> S) // (1 if grounded else 2)))
        self.d = [1] * na + [wt] * (N - na)
        self.lip = max(sum(F(J[i][j]) * self.d[j] for j in range(N)) / self.d[i] for i in range(N)) / ONE

    def phases(self, x):
        out = []
        for form, half, _ in self.terms:
            m = r = 0
            for i, s in form:
                m += s * x[i][0]
                r += x[i][1]
            out.append(bmul((m, r), half) if half else (m, r))
        return out

    def field(self, x):
        sc = [bsincos(p) for p in self.phases(x)]
        out = []
        for i in range(self.N):
            v = bdot([c for _, c in self.L[i]], [x[j] for j, _ in self.L[i]])
            out.append(badd(v, self.b[i]))
        for (s, c), (_, _, rows) in zip(sc, self.terms):
            for i, a, g in rows:
                out[i] = badd(out[i], bdot((a, g), (s, c)))
        return out

    def series(self, x0, p, H):
        """Taylor coefficients, scaled by powers of the step H, of the flow and of sin/cos of every phase."""
        N = self.N
        xs = [list(x0)]
        ph, sn, cs = [[] for _ in self.terms], [[] for _ in self.terms], [[] for _ in self.terms]
        for j in range(p + 1):
            for e, v in enumerate(self.phases(xs[j])):
                ph[e].append((v[0] * j, v[1] * j) if j else v)
                if j == 0:
                    s, c = bsincos(v)
                else:
                    us = ph[e][1:j + 1]
                    s = bdivint(bdot(us, cs[e][j - 1::-1]), j)
                    c = bdivint(bneg(bdot(us, sn[e][j - 1::-1])), j)
                sn[e].append(s)
                cs[e].append(c)
            if j == p:
                break
            nx = []
            for i in range(N):
                nx.append(bdot([c for _, c in self.L[i]], [xs[j][k] for k, _ in self.L[i]]))
                if j == 0:
                    nx[i] = badd(nx[i], self.b[i])
            for e, (_, _, rows) in enumerate(self.terms):
                for i, a, g in rows:
                    nx[i] = badd(nx[i], bdot((a, g), (sn[e][j], cs[e][j])))
            xs.append([bdivint(bmul(v, H), j + 1) for v in nx])
        return xs, sn, cs

    def series_poly(self, x0, p, H):
        """Same recursion as series() for a state that is a cubic model in s."""
        xs = [list(x0)]
        T = len(self.terms)
        ph, sn, cs = [[] for _ in range(T)], [[] for _ in range(T)], [[] for _ in range(T)]
        for j in range(p):
            for e, (form, half, _) in enumerate(self.terms):
                v = ((0, 0, 0, 0), 0)
                for i, sg in form:
                    v = tadd(v, xs[j][i] if sg > 0 else tneg(xs[j][i]))
                if half:
                    v = tball(None, [half], [v])
                if j == 0:
                    sc = tsincos(v)
                    ph[e].append(v)
                else:
                    ph[e].append((tuple(j * q for q in v[0]), j * v[1]))
                    us = ph[e][1:j + 1]
                    sc = (tdiv(tdot(us, cs[e][j - 1::-1]), j), tdiv(tneg(tdot(us, sn[e][j - 1::-1])), j))
                sn[e].append(sc[0])
                cs[e].append(sc[1])
            nx = []
            for i in range(self.N):
                v = tball(None, [c for _, c in self.L[i]], [xs[j][k] for k, _ in self.L[i]])
                nx.append(tadd(v, ((self.b[i][0], 0, 0, 0), self.b[i][1])) if j == 0 else v)
            for e, (_, _, rows) in enumerate(self.terms):
                for i, a, g in rows:
                    nx[i] = tball(nx[i], (a, g), (sn[e][j], cs[e][j]))
            xs.append([tdiv(tball(None, [H], [v]), j + 1) for v in nx])
        return xs

    def variation(self, sn, cs, Y0, p, H):
        """Scaled Taylor coefficients of Y' = J(x(t)) Y; returns list of N x N matrices."""
        N = self.N
        Ys = [Y0]
        psi = [[[] for _ in range(N)] for _ in self.terms]
        for j in range(p):
            Y = Ys[j]
            nx = [[bdot([c for _, c in self.L[i]], [Y[k][q] for k, _ in self.L[i]]) for q in range(N)]
                  for i in range(N)]
            for e, (form, half, rows) in enumerate(self.terms):
                for q in range(N):
                    m = r = 0
                    for i, s in form:
                        m += s * Y[i][q][0]
                        r += Y[i][q][1]
                    psi[e][q].append(bmul((m, r), half) if half else (m, r))
                    rev = psi[e][q][::-1]
                    ds = bdot(cs[e][:j + 1], rev)
                    dc = bneg(bdot(sn[e][:j + 1], rev))
                    for i, a, g in rows:
                        nx[i][q] = badd(nx[i][q], bdot((a, g), (ds, dc)))
            Ys.append([[bdivint(bmul(v, H), j + 1) for v in row] for row in nx])
        return Ys


# ---------------------------------------------------------------- validated tube
GRID = 1 << 24


def out_box(bs):
    """Outward rounding of balls to a coarse dyadic grid, as Fractions."""
    sh = S - 24
    return [(F((m - r) >> sh, GRID), F(-((-(m + r)) >> sh), GRID)) for m, r in bs]


class TubeSet:
    """x in c(s) + A r, |s| <= 1, r in a box; A is a near-orthogonal dyadic matrix.
    q holds the s, s^2, s^3 coefficients of each coordinate (all zero for a plain box)."""

    def __init__(self, c, A, r, q=None):
        n = len(c)
        if (not n or len(A) != n or len(r) != n or any(len(row) != n for row in A)
                or any(v < 0 for _,v in r) or any(v < 0 for row in A for _,v in row)
                or (q is not None and (len(q) != n or any(len(row) != 3 for row in q)))):
            raise ValueError("invalid tube dimensions or radius")
        self.c, self.A, self.r = c, A, r
        self.q = q

    def hull(self):
        out = []
        for i in range(len(self.c)):
            v = bdot(self.A[i], self.r)
            w = sum(abs(a) for a in self.q[i]) if self.q else 0
            out.append((self.c[i] + v[0], v[1] + w))
        return out


def box_set(box):
    N = len(box)
    bs = [ball(lo, hi) for lo, hi in box]
    I = [[(ONE, 0) if i == j else ZERO for j in range(N)] for i in range(N)]
    return TubeSet([m for m, _ in bs], I, [(0, r) for _, r in bs])


def near_orthogonal(V, lens):
    """Float pivoted Gram-Schmidt proposal, returned as an exact dyadic matrix."""
    N = len(V)
    cols = sorted(range(N), key=lambda j: -lens[j])
    basis = []
    for j in cols + [None] * N:
        cand = [[V[i][j] for i in range(N)]] if j is not None else \
            [[1.0 if i == k else 0.0 for i in range(N)] for k in range(N)]
        for v in cand:
            n0 = math.sqrt(sum(a * a for a in v)) or 1.0
            v = [a / n0 for a in v]
            for _ in range(2):
                for u in basis:
                    d = sum(a * b for a, b in zip(u, v))
                    v = [a - d * b for a, b in zip(v, u)]
            nn = math.sqrt(sum(a * a for a in v))
            if nn > 1e-9 and len(basis) < N:
                basis.append([a / nn for a in v])
        if len(basis) == N:
            break
    return [[(int(math.ldexp(basis[j][i], 50)) << (S - 50), 0) for j in range(N)] for i in range(N)]


SPEED_BITS = 4      # speeds are measured in units of 2^4 rad/s when orienting tubes


def reorient(parts, extra, na):
    """Enclose {sum_k M_k r_k + e} by D Q r; parts = [(matrix, r)], extra = ball vector.
    Q is near orthogonal, D = diag(1, ..., 1, 2^4, ..., 2^4)."""
    N = len(extra)

    def down(v, i):
        return v if i < na else (v[0] >> SPEED_BITS, (v[1] >> SPEED_BITS) + 2)
    extra = [down(v, i) for i, v in enumerate(extra)]
    cols, rs = [], []
    for M, r in parts:
        for j in range(len(r)):
            cols.append([down(M[i][j], i) for i in range(N)])
            rs.append(r[j])
    lens = [math.ldexp(bsup(r), -S) * math.sqrt(sum(math.ldexp(c[0], -S) ** 2 for c in col))
            for col, r in zip(cols, rs)]
    top = sorted(range(len(cols)), key=lambda j: -lens[j])[:N]
    V = [[math.ldexp(cols[j][i][0], -S) for j in top] for i in range(N)]
    Q = near_orthogonal(V, [lens[j] for j in top])
    Qt = [[Q[i][j] for i in range(N)] for j in range(N)]
    defect = 0
    for i in range(N):
        s = 0
        for j in range(N):
            g = bdot(Qt[i], [Q[k][j] for k in range(N)])
            s += bsup((g[0] - (ONE if i == j else 0), g[1]))
        defect = max(defect, s)
    # Then ||Q^-1||_inf <= ||Qt||_inf/(1-defect) <= 2N.
    if 2 * defect >= ONE or any(abs(m) > ONE or r for row in Q for m, r in row):
        raise ValueError("unsafe change of basis")
    new = []
    for i in range(N):
        m = [bdot(Qt[i], col) for col in cols]
        new.append(badd(bdot(m, rs), bdot(Qt[i], extra)))
    big = max(bsup(v) for v in new)
    pad = (big * defect) // (ONE - defect) + 2
    return ([row if i < na else [(v[0] << SPEED_BITS, 0) for v in row] for i, row in enumerate(Q)],
            [(m, r + pad) for m, r in new])


class TubeFailure(Exception):
    pass


def picard(dyn, X, h):
    """A dyadic box B with X + [0,h] F(B) inside B, and its smooth model."""
    if h <= 0 or len(X) != dyn.N:
        raise ValueError("invalid step")
    Xb = out_box(X)
    B = [(lo - F(1, 1 << 16), hi + F(1, 1 << 16)) for lo, hi in Xb]
    H = ball(0, h)
    for _ in range(14):
        sm = dyn.compile(B)
        fld = sm.field([ball(*b) for b in B])
        img = [badd(x, bmul(H, (f[0], f[1] + e))) for x, f, e in zip(X, fld, sm.eps)]
        need = out_box(img)
        if all(b[0] <= q[0] and q[1] <= b[1] for b, q in zip(B, need)):
            return B, sm
        B = [(q[0] - (q[1] - q[0]) / 12 - F(1, 1 << 18), q[1] + (q[1] - q[0]) / 12 + F(1, 1 << 18)) for q in need]
        B = [(F(math.floor(lo * GRID), GRID), F(math.ceil(hi * GRID), GRID)) for lo, hi in B]
        if any(hi - lo > 8 for lo, hi in B[:dyn.na]):
            break
    return None, None


HALF = (ONE >> 1, 0)
ORDER, VORDER = 11, 7


def advance(dyn, ts, h):
    h = F(h)
    if any(m or r < 0 for m, r in ts.r):
        raise ValueError("centred error box required")
    X = ts.hull()
    B, sm = picard(dyn, X, h)
    if B is None:
        return None
    hl = h * sm.lip
    if hl >= F(3, 5):
        return None
    N = dyn.N
    H = ball(h)

    def total(vs):
        return (sum(v[0] for v in vs), sum(v[1] for v in vs))
    Bb = [ball(*b) for b in B]
    if ts.q:
        xs = sm.series_poly([((c,) + tuple(q), 0) for c, q in zip(ts.c, ts.q)], ORDER, H)
        yp = [tball(None, [(ONE, 0)] * (ORDER + 1), [xs[j][i] for j in range(ORDER + 1)]) for i in range(N)]
    else:
        xs, _, _ = sm.series([(c, 0) for c in ts.c], ORDER, H)
        yp = [total([xs[j][i] for j in range(ORDER + 1)]) for i in range(N)]
        yp = [((m, 0, 0, 0), r) for m, r in yp]
    rx, rsn, rcs = sm.series(Bb, ORDER + 1, H)
    y = [badd((yp[i][0][0], yp[i][1]), rx[ORDER + 1][i]) for i in range(N)]
    g = hl / (1 - hl)
    I = [[(ONE, 0) if i == j else ZERO for j in range(N)] for i in range(N)]
    Yb = [[(I[i][j][0], math.ceil(ONE * g * F(sm.d[i], sm.d[j]))) for j in range(N)] for i in range(N)]
    _, sn, cs = sm.series(X, VORDER, H)
    Ys = sm.variation(sn, cs, I, VORDER, H)
    Yr = sm.variation(rsn, rcs, Yb, VORDER + 1, H)[VORDER + 1]
    Y = [[badd(total([Ys[k][i][j] for k in range(VORDER + 1)]), Yr[i][j])
          for j in range(N)] for i in range(N)]
    ed = max(F(e, w) for e, w in zip(sm.eps, sm.d)) * h / (1 - hl)
    pad = [math.ceil(ed * w) for w in sm.d]
    c = [m for m, _ in y]
    err = [(0, r + p) for (_, r), p in zip(y, pad)]
    YA = [[bdot(Y[i], [ts.A[k][j] for k in range(N)]) for j in range(N)] for i in range(N)]
    Q, r = reorient([(YA, ts.r)], err, dyn.na)
    # recentre
    shift = [bdot(Q[i], [(m, 0) for m, _ in r]) for i in range(N)]
    nc = [a + s[0] for a, s in zip(c, shift)]
    fix = [(0, s[1]) for s in shift]
    r = [(0, q) for _, q in r]
    ex = max(s[1] for s in fix)
    r = [(0, q + 2 * N * ex + 2) for _, q in r]      # certified inverse infinity norm <= 2N
    return TubeSet(nc, Q, r, [p[0][1:] for p in yp] if ts.q else None), B, sm, X


HMIN = F(1, 8192)
KINK = F(1, 10 ** 5)      # rad/s; defects below this never force a smaller step


def flow(dyn, ts, T, hmax=F(1, 32), limit=None, stop=None, maxw=None):
    """Integrate for time T; returns final set and the certificate steps."""
    T, hmax = F(T), F(hmax)
    if T < 0 or hmax <= 0:
        raise ValueError("invalid horizon")
    t = F(0)
    steps = []
    h = hmax
    while t < T:
        h = min(h * 2, hmax)
        while True:
            hh = min(h, T - t)
            res = advance(dyn, ts, hh)
            good = res is not None
            if good and any(res[2].eps) and hh > HMIN:
                _, B, sm, X = res
                for i, e in enumerate(sm.eps):
                    if e * hh > KINK * ONE:
                        k = i - dyn.na
                        grow = max((F(B[q][1] - B[q][0]) - F(2 * X[q][1], ONE)) / max(F(2 * X[q][1], ONE), F(1, 2000))
                                   for q in ([i, k] if dyn.grounded else [i]))
                        if grow > 1:
                            good = False
            if good:
                break
            h = h / 2
            if h < HMIN / 4:
                raise TubeFailure("step underflow at t=%s" % float(t))
        ts, B, _, X = res
        steps.append((hh, B))
        t += hh
        w = fr(max(r for _, r in ts.hull()))
        if maxw is not None and w > maxw:
            raise TubeFailure("tube too wide at t=%.3f" % float(t))
        if stop is not None and stop(ts):
            break
    return ts, steps


def steps_json(steps):
    return [[str(h), [[math.floor(lo * GRID), math.ceil(hi * GRID)] for lo, hi in B]] for h, B in steps]


# ---------------------------------------------------------------- float linear algebra
def fsolve(A, b):
    n = len(A)
    M = [list(map(float, r)) + [float(v)] for r, v in zip(A, b)]
    for i in range(n):
        p = max(range(i, n), key=lambda r: abs(M[r][i]))
        M[i], M[p] = M[p], M[i]
        for r in range(n):
            if r != i:
                m = M[r][i] / M[i][i]
                M[r] = [a - m * c for a, c in zip(M[r], M[i])]
    return [M[i][n] / M[i][i] for i in range(n)]


def finv(A):
    n = len(A)
    cols = [fsolve(A, [1.0 if i == j else 0.0 for i in range(n)]) for j in range(n)]
    return [[cols[j][i] for j in range(n)] for i in range(n)]


def csolve(A, b):
    n = len(A)
    M = [list(r) + [v] for r, v in zip(A, b)]
    for i in range(n):
        p = max(range(i, n), key=lambda r: abs(M[r][i]))
        M[i], M[p] = M[p], M[i]
        for r in range(i + 1, n):
            m = M[r][i] / M[i][i]
            M[r] = [a - m * c for a, c in zip(M[r], M[i])]
    x = [0j] * n
    for i in reversed(range(n)):
        x[i] = (M[i][n] - sum(M[i][j] * x[j] for j in range(i + 1, n))) / M[i][i]
    return x


def eigen(A):
    """Eigenvalues by Durand-Kerner on the characteristic polynomial, vectors by inverse iteration."""
    n = len(A)
    c = [1.0]
    M = [[0.0] * n for _ in range(n)]
    for k in range(1, n + 1):
        M = [[sum(A[i][q] * M[q][j] for q in range(n)) + (c[-1] if i == j else 0.0) for j in range(n)]
             for i in range(n)]
        c.append(-sum(A[i][q] * M[q][i] for i in range(n) for q in range(n)) / k)
    sc = max(abs(v) ** (1.0 / k) for k, v in enumerate(c) if k)
    z = [sc * (0.4 + 0.9j) ** k for k in range(n)]
    for _ in range(3000):
        nz = []
        for i, v in enumerate(z):
            p = 1.0 + 0j
            for a in c[1:]:
                p = p * v + a
            q = 1.0 + 0j
            for j, u in enumerate(z):
                if j != i:
                    q *= v - u
            nz.append(v - p / q)
            z[i] = nz[-1]
    out = []
    for v in z:
        if v.imag < -1e-7:
            continue
        if abs(v.imag) <= 1e-7:
            v = complex(v.real, 0)
        sh = v + (1e-7 + 1e-7j if v.imag else 1e-7)
        u = [complex(1, 0.3 * (i + 1) if v.imag else 0) for i in range(n)]
        for _ in range(4):
            u = csolve([[A[i][j] - (sh if i == j else 0) for j in range(n)] for i in range(n)], u)
            m = math.sqrt(sum(abs(a) ** 2 for a in u))
            u = [a / m for a in u]
        out.append((v, u))
    return out


def modal(A):
    """W with W A W^-1 block diagonal; returns W and the least damping ratio (floats)."""
    cols, z = [], 1.0
    for v, u in eigen(A):
        z = min(z, -v.real / abs(v))
        if v.imag:
            cols += [[a.real for a in u], [a.imag for a in u]]
        else:
            cols.append([a.real for a in u])
    n = len(A)
    T = [[cols[j][i] for j in range(n)] for i in range(n)]
    return finv(T), z, max(v.real for v, _ in eigen(A))


def rat(x, q=1 << 20):
    return str(F(round(x * q), q))


# ---------------------------------------------------------------- energy landscape (proposals)
class Energy:
    def __init__(self, model, net="post", centre=None):
        if model["ref"] != "infinite":
            raise ValueError("energy proposal requires lossless grounded model")
        self.dyn = Dyn(model, net)
        self.dyn.fedges()
        self.n = model["n"]
        self.r = centre or [0.0] * self.n

    def W(self, d):
        dy = self.dyn
        v = 0.0
        for i in range(self.n):
            v += -dy._fp[i] * (d[i] - self.r[i]) + dy.psi[i].primitive(d[i])
        for form, rows in dy._fe:
            a = sum(s * d[i] for i, s in form)
            v += rows[0][1] * (1 - math.cos(a))
        for i, b0, il in dy.lim:
            b0, il = float(b0), float(il)
            s = abs(math.sin(d[i] / 2))
            v += 2 * b0 * s * s if 2 * b0 * s <= il else 2 * il * s - il * il / (2 * b0)
        return v

    def region(self, lo=-2.6, hi=5.6, step=0.05, start=None):
        """Box maximizing the least boundary level; mountain-pass style alternating search."""
        n = self.n
        m = int(round((hi - lo) / step))
        ax = [lo + step * k for k in range(m + 1)]
        if n == 3:
            m = int(round((hi - lo) / 0.1))
            ax = [lo + 0.1 * k for k in range(m + 1)]
        import itertools
        tab = {}
        for idx in itertools.product(range(m + 1), repeat=n):
            tab[idx] = self.W([ax[k] for k in idx])
        eq = [min(range(m + 1), key=lambda k: abs(ax[k] - s)) for s in start]
        R = [[0, m] for _ in range(n)]
        for _ in range(6):
            for i in range(n):
                others = [range(R[j][0], R[j][1] + 1) if j != i else (0,) for j in range(n)]
                prof = []
                for k in range(m + 1):
                    prof.append(min(tab[tuple(k if j == i else o[j] for j in range(n))]
                                    for o in itertools.product(*others)))
                R[i][1] = max(range(eq[i] + 1, m + 1), key=lambda k: (prof[k], -k))
                R[i][0] = max(range(0, eq[i]), key=lambda k: (prof[k], k))
        # tighten: move each face to the first position whose face minimum already reaches the level
        def face(i, k):
            others = [range(R[j][0], R[j][1] + 1) if j != i else (0,) for j in range(n)]
            return min(tab[tuple(k if j == i else o[j] for j in range(n))] for o in itertools.product(*others))
        level = min(face(i, R[i][s]) for i in range(n) for s in (0, 1))
        for i in range(n):
            R[i][1] = next(k for k in range(eq[i] + 1, R[i][1] + 1) if face(i, k) >= level)
            R[i][0] = next(k for k in range(eq[i] - 1, R[i][0] - 1, -1) if face(i, k) >= level)
        level = min(face(i, R[i][s]) for i in range(n) for s in (0, 1))
        low = self.W(self.dyn.equilibrium(list(start) + [0.0] * n)[:n])
        return [(ax[a], ax[b]) for a, b in R], level, low


# ---------------------------------------------------------------- models
def pt(x):
    return [str(F(x)), str(F(x))]


def droop(D, P, cap):
    """Baseline GFM law: linear droop damping, command clipped at the hardware cap."""
    D, P, cap = F(D), F(P), F(cap)
    if D <= 0 or cap <= abs(P):
        raise ValueError("invalid droop budget")
    return pwl([(-(cap - P) / D, -(cap - P)), ((cap + P) / D, cap + P)], 0, 0)


def shaped(D, K, wd, P, cap, U2):
    """Redesigned speed channel: same droop inside the deadband, slope D+K outside,
    clipped so that together with a limiter budget U2 the command never leaves the cap."""
    D, K, wd, P, cap, U2 = map(F, (D, K, wd, P, cap, U2))
    if D <= 0 or K < 0 or wd < 0 or cap <= abs(P) or not 0 <= U2 < cap+P:
        raise ValueError("invalid shaping budget")
    if not wd:
        D, K = D + K, F(0)
    up, dn = cap - P, cap + P - U2
    ks = []
    if D * wd < up:
        ks += [(-(wd + (up - D * wd) / (D + K)), -up), (-wd, -D * wd)]
    else:
        ks += [(-up / D, -up)]
    if D * wd < dn:
        if wd:
            ks += [(wd, D * wd)]
        ks += [(wd + (dn - D * wd) / (D + K), dn)]
    else:
        ks += [(dn / D, dn)]
    return pwl(ks, 0, 0)


def limiter(a, kap, U2):
    a, kap, U2 = F(a), F(kap), F(U2)
    if kap <= 0 or U2 < 0:
        raise ValueError("invalid angle limiter")
    if U2 == 0:
        return pwl([(a, 0)], 0, 0)
    return pwl([(a, 0), (a + U2 / kap, U2)], 0, 0)


def linear(D):
    return pwl([(0, 0)], D, D)


def smib(name, M, P, D, Bpre, Bpost, cap, ilim=None, law=None):
    net = lambda b: {"b0": [str(F(b))], "ilim": [None if ilim is None or not F(b) else str(F(ilim))], "b": [["0"]]}
    m = {"name": name, "ref": "infinite", "n": 1, "M": [pt(M)], "P": [pt(P)], "gfm": [True], "pcap": [str(F(cap))],
         "sigma": [droop(D, P, cap)], "psi": [None],
         "networks": {"pre": net(Bpre), "fault": net(0), "post": net(Bpost)}}
    if law:
        m["sigma"] = [shaped(D, law["K"], law["wd"], P, cap, law["U2"])]
        if F(law["U2"]):
            m["psi"] = [limiter(law["a"], law["kap"], law["U2"])]
    return m


def multibus(name, M, P, D, gfm, cap, pre, fault, post, law=None, Pband=None, Mband=None):
    n = len(M)
    net = lambda q: {"b0": [str(F(v)) for v in q[0]], "ilim": [None] * n, "b": [[str(F(v)) for v in r] for r in q[1]]}
    m = {"name": name, "ref": "infinite", "n": n, "M": Mband or [pt(v) for v in M], "P": Pband or [pt(v) for v in P],
         "gfm": gfm, "pcap": [str(F(c)) if g else None for c, g in zip(cap, gfm)],
         "sigma": [droop(D[i], P[i], cap[i]) if gfm[i] else linear(D[i]) for i in range(n)], "psi": [None] * n,
         "networks": {"pre": net(pre), "fault": net(fault), "post": net(post)}}
    if law:
        for i in range(n):
            if gfm[i]:
                q = law[i]
                m["sigma"][i] = shaped(D[i], q["K"], q["wd"], P[i], cap[i], q["U2"])
                m["psi"][i] = limiter(q["a"], q["kap"], q["U2"])
    return m


WSCC = {"nbus": 9, "E": ["10566/10000", "10502/10000", "10170/10000"],
        "gen": [[1, "608/10000"], [2, "1198/10000"], [3, "1813/10000"]],
        "lines": [[1, 4, "0", "576/10000", "0"], [2, 7, "0", "625/10000", "0"],
                  [3, 9, "0", "586/10000", "0"], [4, 5, "10/1000", "85/1000", "88/1000"], [4, 6, "17/1000", "92/1000", "79/1000"],
                  [5, 7, "32/1000", "161/1000", "153/1000"], [6, 9, "39/1000", "170/1000", "179/1000"],
                  [7, 8, "85/10000", "720/10000", "745/10000"], [8, 9, "119/10000", "1008/10000", "1045/10000"]],
        "loads": [[5, "12610/10000", "-5044/10000"], [6, "8777/10000", "-2926/10000"],
                  [8, "9690/10000", "-3391/10000"]]}


def nine_bus(name, M, D, cap, soft=None, P=("716/1000", "163/100", "85/100"), gfm=(False, True, True)):
    m = {"name": name, "ref": "machine0", "n": 3, "grid": WSCC, "M": [pt(v) for v in M], "P": [pt(v) for v in P],
         "gfm": list(gfm), "pcap": [str(F(c)) if g else None for c, g in zip(cap, gfm)],
         "sigma": [droop(D[i], P[i], cap[i]) if gfm[i] else linear(D[i]) for i in range(3)], "psi": [None] * 3,
         "networks": {"pre": {"kind": "lines", "fault": None, "open": None},
                      "fault": {"kind": "lines", "fault": 7, "open": None},
                      "post": {"kind": "lines", "fault": None, "open": [5, 7]}}}
    if soft:
        m["soft"] = [None if q is None else {"U": str(F(q["U"])), "k": str(F(q["k"])), "wd": str(F(q["wd"]))} for q in soft]
        for i in range(3):
            if soft[i]:
                D_, P_, c, U = (F(v) for v in (D[i], P[i], cap[i], soft[i]["U"]))
                if not gfm[i] or not 0 <= U < c+P_ or F(soft[i]["wd"]) < 0:
                    raise ValueError("invalid overspeed budget")
                m["sigma"][i] = pwl([(-(c - P_) / D_, -(c - P_)), ((c + P_ - U) / D_, c + P_ - U)], 0, 0)
    return m


# ---------------------------------------------------------------- certificate builders
def start_box(model, guess, rad):
    dyn = Dyn(model, "pre")
    dyn.fedges()
    x = dyn.equilibrium(guess)
    rad = rad if isinstance(rad, list) else [rad] * dyn.N
    if len(rad) != dyn.N or any(r < 0 for r in rad):
        raise ValueError("invalid initial radii")
    return [(F(math.floor((F(v)-F(r))*GRID), GRID), F(math.ceil((F(v)+F(r))*GRID), GRID))
            for v, r in zip(x, rad)], x


def boxjs(box):
    return [[str(F(a)), str(F(b))] for a, b in box]


def ceil_rat(x, q):
    return F(math.ceil(x * q), q)


def build_ride_through(model, T, guess, wmax, rad=1e-5, permanent=False, x0box=None, gap=0.012, hmax=F(1, 128),
                       core=0.12, region=None):
    """Energy certificate valid for every clearing time in [0, T] (and [0, infinity) if permanent)."""
    n = model["n"]
    if x0box is None:
        x0box, x0 = start_box(model, guess, rad)
    else:
        x0 = [float(a + b) / 2 for a, b in x0box]
    post = Dyn(model, "post")
    post.fedges()
    xs = post.equilibrium(list(x0))[:n]
    dyn = Dyn(model, "fault")
    dyn.fedges()
    ts, steps = flow(dyn, box_set(x0box), F(T), hmax=hmax)
    tip = [m / ONE for m, _ in ts.hull()][:n]
    centre = [round(v, 2) for v in tip]
    en = Energy(model, "post", centre)
    box, level, low = region or en.region(start=xs)
    c = level - gap * (level - low)
    cert = {"type": "ride_through", "model": model, "T": str(F(T)), "x0": boxjs(x0box), "fault_steps": steps_json(steps),
            "region": {"centre": [rat(v, 100) for v in centre], "box": boxjs([(F(round(a * 1000), 1000), F(round(b * 1000), 1000)) for a, b in box]),
                       "level": rat(c, 10000), "floor": rat(low - 0.01 * (level - low), 10000),
                       "core": boxjs([(F(round((v - core) * 1000), 1000), F(round((v + core) * 1000), 1000)) for v in xs])},
            "omega_max": [str(F(w)) for w in wmax]}
    if permanent:
        ff = Energy(model, "fault", centre)
        fx = [float(a + b) / 2 for a, b in out_box(ts.hull())]
        fdy = ff.dyn
        fe = fdy.rk4(list(fx), 20.0, 2e-3)
        kin = sum(fdy._fm[i] * (abs(ts.hull()[n + i][0]) + ts.hull()[n + i][1]) ** 2 / ONE ** 2 / 2 for i in range(n))
        vT = ff.W([m / ONE for m, _ in ts.hull()[:n]]) + kin
        low = ff.W(fe[:n])
        half = 0.02
        while True:
            if half > 100:
                raise TubeFailure("no trap candidate")
            tb = [(fe[i] - half, fe[i] + half) for i in range(n)]
            m = min(ff.W([tb[i][s] if j == i else fe[j] for j in range(n)]) for i in range(n) for s in (0, 1))
            if m > low + 4 * (vT - low) + 1e-4:
                break
            half *= 1.25
        lv = low + 2.0 * (vT - low) + 3e-5
        cert["trap"] = {"box": boxjs([(F(round(a * 100000), 100000), F(round(b * 100000), 100000)) for a, b in tb]),
                        "level": rat(lv, 10 ** 7), "floor": rat(low - 0.05 * (lv - low) - 2e-6, 10 ** 7)}
    return cert


def build_slip(model, T, guess, rad=1e-6, horizon=F(8), perpetual=False, coord=0, x0box=None):
    if x0box is None:
        x0box, _ = start_box(model, guess, rad)
    fd, pd = Dyn(model, "fault"), Dyn(model, "post")
    ts, s1 = flow(fd, box_set(x0box), F(T), hmax=F(1, 64))
    hi0 = float(x0box[coord][1])
    goal = hi0 + 2 * math.pi + 0.01
    hist = []

    def stop(t):
        h = t.hull()[coord]
        hist.append(t.hull())
        return (h[0] - h[1]) / ONE > (goal if not perpetual else goal + 4.0)
    ts, s2 = flow(pd, ts, horizon, hmax=F(1, 32), stop=stop)
    if not stop(ts):
        raise TubeFailure("no slip within horizon")
    cert = {"type": "pole_slip", "model": model, "T": str(F(T)), "x0": boxjs(x0box), "fault_steps": steps_json(s1),
            "post_steps": steps_json(s2), "coord": coord}
    if perpetual:
        if not pd.grounded or pd.n != 1 or any(model["psi"]):
            raise ValueError("periodic return test needs an angle-periodic SMIB")
        best = None
        for a in range(len(hist) - 1):
            d = hist[a]
            hiw = (d[1][0] + d[1][1]) / ONE
            l2, h2 = (d[0][0] - d[0][1]) / ONE + 2 * math.pi - 1e-6, (d[0][0] + d[0][1]) / ONE + 2 * math.pi + 1e-6
            if (hist[-1][0][0] - hist[-1][0][1]) / ONE <= h2:
                continue
            rows = [B for _, B in s2[a + 1:] if B[0][1] >= l2 and B[0][0] <= h2]
            mn = min(float(B[1][0]) for B in rows)
            if min(float(B[1][0]) for _, B in s2[a + 1:]) > 0 and (best is None or mn - hiw > best[0]):
                best = (mn - hiw, a + 1)
        if best is None or best[0] <= 0:
            raise TubeFailure("no perpetual slip witness")
        cert["perpetual_from"] = best[1]
    return cert


def build_small_signal(model, guess, q, rad=2e-6):
    dyn = Dyn(model, "post")
    dyn.fedges()
    x = dyn.equilibrium(guess)
    W, z, sig = modal(dyn.fjac(x))
    box = [(F(math.floor((F(v)-F(rad))*GRID), GRID), F(math.ceil((F(v)+F(rad))*GRID), GRID)) for v in x]
    return {"type": "small_signal", "model": model, "eq": boxjs(box), "W": [[rat(v, 1 << 24) for v in r] for r in W],
            "q": str(F(q))}, z, sig


def terminal(model, guess, lam_frac=0.35):
    """Contraction ellipsoid {|W(x-xc)|^2 <= rho} around the post-fault equilibrium."""
    dyn = Dyn(model, "post")
    dyn.fedges()
    x = dyn.equilibrium(guess)
    W, z, sig = modal(dyn.fjac(x))
    n = dyn.N
    lam = -sig * lam_frac
    Wi = finv(W)
    ext = [math.sqrt(sum(v * v for v in r)) for r in Wi]

    def ok(rho):
        rad = [e * math.sqrt(rho) for e in ext]
        J0 = dyn.fjac(x)
        dev = [[0.0] * n for _ in range(n)]
        for form, rows in dyn._fe:
            a = sum(s * x[i] for i, s in form)
            ra = sum(rad[i] for i, _ in form)
            for i, sc, cc in rows:
                g = (abs(-sc * math.sin(a) - cc * math.cos(a)) * ra + (abs(sc) + abs(cc)) * ra * ra / 2) / dyn._fm[i]
                for j, _ in form:
                    dev[dyn.na + i][j] += g
        for i in range(dyn.n):
            lo, hi = x[dyn.na + i] - rad[dyn.na + i], x[dyn.na + i] + rad[dyn.na + i]
            sl = [(dyn.sigma[i].flt(u + 1e-7) - dyn.sigma[i].flt(u - 1e-7)) / 2e-7
                  for u in [lo, hi] + [k + s for k, _ in dyn.sigma[i].fk for s in (-1e-5, 1e-5) if lo < k < hi]]
            s0 = dyn.sigma[i].flt(x[dyn.na + i] + 1e-7) - dyn.sigma[i].flt(x[dyn.na + i] - 1e-7)
            sf = [(dyn.soft[i].flt(u + 1e-6) - dyn.soft[i].flt(u - 1e-6)) / 2e-6
                  for u in [lo + (hi - lo) * k / 8 for k in range(9)]]
            dev[dyn.na + i][dyn.na + i] += (max(abs(s - s0 / 2e-7) for s in sl) + max(sf) - min(sf)) / dyn._fm[i]
        mid = [[sum(W[i][k] * J0[k][l] for k in range(n)) for l in range(n)] for i in range(n)]
        mid = [[sum(mid[i][k] * Wi[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
        wd = [[sum(abs(W[i][k]) * dev[k][l] for k in range(n)) for l in range(n)] for i in range(n)]
        wd = [[sum(wd[i][k] * abs(Wi[k][j]) for k in range(n)) for j in range(n)] for i in range(n)]
        for i in range(n):
            s = 2 * mid[i][i] + 2 * wd[i][i] + 2 * lam
            s += sum(abs(mid[i][j] + mid[j][i]) + wd[i][j] + wd[j][i] for j in range(n) if j != i)
            if s >= 0:
                return False
        return True
    lo, hi = 0.0, 1e4
    for _ in range(80):
        m = (lo + hi) / 2
        lo, hi = (m, hi) if ok(m) else (lo, m)
    rho = lo * 0.93
    proposal = {"centre": [rat(v, 1 << 24) for v in x], "W": [[rat(v, 1 << 20) for v in r] for r in W],
            "rho": rat(rho, 1 << 24), "lam": rat(lam, 1000), "radius": [rat(e * math.sqrt(rho) * 1.001 + 1e-6, 1 << 20) for e in ext]}
    return (proposal, [[F(v) for v in row] for row in proposal["W"]],
            list(map(F, proposal["centre"])), F(proposal["rho"]))


def segment_set(dyn, ts, h, B):
    """Cubic model of the states x(t_k + h (1 + s) / 2), |s| <= 1, given a box B that
    contains the fault trajectory on the whole window.  None if the law has a kink in B."""
    if ts.q is not None or h <= 0 or any(m or r < 0 for m,r in ts.r):
        raise ValueError("segment needs unparameterized start and positive duration")
    h = F(h)
    N, p = dyn.N, 9
    sm = dyn.compile(B)
    if any(sm.eps):
        return None
    X = ts.hull()
    # Require a single self-map even when callers merge several steps.
    field = sm.field([ball(*b) for b in B])
    for v, f, (lo,hi) in zip(X, field, B, strict=True):
        m, rad = badd(v,bmul(ball(0,h),f))
        if fr(m-rad) < lo or fr(m+rad) > hi:
            return None
    xs, _, _ = sm.series(X, p, ball(h))
    rx, _, _ = sm.series([ball(*b) for b in B], p + 1, ball(h))
    hp = [(ONE >> k, 0) for k in range(p + 1)]
    xs[0] = [(c, 0) for c in ts.c]
    c, q, err = [], [], []
    for i in range(N):
        co = [bdot([(math.comb(j, k) * xs[j][i][0], math.comb(j, k) * xs[j][i][1]) for j in range(k, p + 1)], hp[k:p + 1])
              for k in range(p + 1)]
        rad = sum(bsup(v) for v in co[4:]) + sum(v[1] for v in co[:4]) + bsup(rx[p + 1][i])
        c.append(co[0][0])
        q.append(tuple(v[0] for v in co[1:4]))
        err.append((0, rad))
    Q, r = reorient([(ts.A, ts.r)], err, dyn.na)
    return TubeSet(c, Q, r, q)


def captured(ts, W, xc, rho):
    """Exact set inclusion only. The proposed ellipsoid needs a separate proof."""
    n = len(xc)
    if len(W) != n or len(ts.c) != n or any(len(row) != n for row in W):
        raise ValueError("invalid ellipsoid dimensions")
    delta = [fr(c) - F(v) for c, v in zip(ts.c, xc)]
    norm2 = F(0)
    for row in W:
        a = list(map(F, row))
        v = abs(sum(x*y for x,y in zip(a, delta)))
        if ts.q:
            v += sum(abs(sum(a[i]*fr(ts.q[i][j]) for i in range(n))) for j in range(3))
        for j in range(n):
            m = sum(a[i]*fr(ts.A[i][j][0]) for i in range(n))
            e = sum(abs(a[i])*fr(ts.A[i][j][1]) for i in range(n))
            v += (abs(m)+e)*fr(bsup(ts.r[j]))
        norm2 += v*v
    return norm2 < F(rho)


def build_tube_ride(model, T, guess, wmax, term_guess, window=(0, 1), hf=F(1, 192), horizon=F(6), rad=1e-6, widest=5,
                    verbose=False):
    """Flow-tube certificate for lossy grids.  Covers every clearing time in the part
    of [0, T] selected by the fractions in `window` (aligned to fault steps)."""
    x0box, _ = start_box(model, guess, rad)
    fd, pd = Dyn(model, "fault"), Dyn(model, "post")
    term, W, xc, rho = terminal(model, term_guess)
    ts = box_set(x0box)
    sets, steps, t = [ts], [], F(0)
    if hf <= 0:
        raise ValueError("invalid fault step")
    while t < F(T):
        ts, st = flow(fd, ts, min(hf, F(T) - t), hmax=hf)
        # keep the intermediate sets by replaying single steps
        cur = sets[-1]
        for h, B in st:
            cur = advance(fd, cur, h)[0]
            steps.append((h, B))
            sets.append(cur)
            t += h
        ts = cur
    n = len(steps)
    lo, hi = round(n * F(window[0])), round(n * F(window[1]))
    if not 0 <= lo < hi <= n:
        raise ValueError("invalid clearing window")
    segs, k, m = [], lo, 2
    while k < hi:
        m = min(m, hi - k)
        h = sum(a for a, _ in steps[k:k + m])
        B = [(min(b[i][0] for _, b in steps[k:k + m]), max(b[i][1] for _, b in steps[k:k + m])) for i in range(fd.N)]
        seg = segment_set(fd, sets[k], h, B)
        why = "kink or failed segment inclusion"
        if seg is not None:
            try:
                end, st = flow(pd, seg, horizon, hmax=F(1, 24), stop=lambda z: captured(z, W, xc, rho), maxw=2.5)
                if not captured(end, W, xc, rho):
                    raise TubeFailure("not captured")
                segs.append({"from": k, "to": k + m, "steps": steps_json(st)})
                if verbose:
                    print("  ", k, m, float(h), len(st), flush=True)
                k += m
                m = min(m + 1, widest)
                continue
            except TubeFailure as e:
                why = str(e)
        if verbose:
            print("   split", k, m, why, flush=True)
        if m == 1:
            raise TubeFailure("segment %d of %d (clearing time %.4f): %s" % (k, n, float(sum(a for a, _ in steps[:k])), why))
        m = max(1, m // 2)
    return {"type": "tube_ride_through", "model": model, "T": str(F(T)), "x0": boxjs(x0box),
            "fault_steps": steps_json(steps), "window": [lo, hi], "segments": segs, "terminal": term,
            "omega_max": [str(F(w)) for w in wmax]}
