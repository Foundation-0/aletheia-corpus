"""AmmoniaCert-Q engine: exact-rational enclosures for an autothermal ammonia loop.

State x = (T1, T2, P): two catalyst-bed temperatures (deg C) and loop pressure (bar).
Gas composition is quasi-steady (gas residence is seconds, bed inertia is minutes).

  C1 T1' = m1 (Tin - T1) + J m1 (y1 - y0) - U1 (T1 - Ta)
  C2 T2' = m1 T1 + mq Tf - m T2 + J (m y2 - m1 y1 - mq y0) - U2 (T2 - Ta)
     P'  = KP (L G - m (y2 - y0)) - KV max(0, P - PR)
  Tin    = Tf + eps phi (1 - b) (T2 - Tf)                       (fixed bypass)
  Tin    = min(Tset +- dT, Tf + eps phi (T2 - Tf))              (bypass modulated)
  m_k (y_k - yin_k) = a W_k r(T_k, P, y_k)                      (Temkin-Pyzhev, alpha = 1/2)
  r = (kf P^2 s^4 - kr y^2) / (y sqrt(P s^3)),  s = 1 - inert - y

Every number is an int or a Fraction. Trajectories are enclosed by piecewise-linear
tubes l(t) <= x(t) <= u(t) that satisfy Mueller's differential inequalities on each whole
time segment, so there is no uncontrolled truncation error.
"""
from fractions import Fraction as Fr
from math_free import isqrt, lcm

TS = 1024                    # temperature and pressure grid (1/1024)
YB = 24
YS = 1 << YB                 # mole-fraction grid
KB = 64                      # rate-constant fixed point
EB = 96                      # exponential working precision

MODEL = {
    "J": Fr(1450), "G": Fr(13, 100), "Tf": Fr(30), "Ta": Fr(25), "y0": Fr(3, 100),
    "C1": Fr(8), "C2": Fr(16), "W1": Fr(1), "W2": Fr(2),
    "U1": Fr(3, 125), "U2": Fr(9, 250), "KP": Fr(60), "PR": Fr(200), "KV": Fr(3),
    "eps": Fr(9, 10), "th1": Fr(10475), "th2": Fr(23871), "Tref": Fr(14463, 20),
    "Kp2": Fr(77, 1000000), "S": Fr(2),
}
T_FLOOR = Fr(360)
T_SINTER = Fr(525)
KELVIN = Fr(5463, 20)


def exp_bounds(x):
    """Integers (lo, hi) with lo <= 2^EB exp(x) <= hi, for rational |x| <= 64."""
    if x < 0:
        lo, hi = exp_bounds(-x)
        one = 1 << (2 * EB)
        return one // hi, -((-one) // lo)
    if x > 64:
        raise ValueError("exp range")
    n = 10
    num, den = x.numerator, x.denominator << n
    zl = (num << EB) // den
    zh = zl + 1
    # Taylor on z in [0, 1/16], 14 terms, tail <= 2 * z^14/14!
    lo = hi = tl = th = 1 << EB
    for k in range(1, 14):
        tl = (tl * zl >> EB) // k
        th = -(-(-(-(th * zh) >> EB)) // k)
        lo += tl
        hi += th
    hi += 2 * (-(-(-(-(th * zh) >> EB)) // 14)) + 2
    for _ in range(n):
        lo = lo * lo >> EB
        hi = -(-(hi * hi) >> EB)
    return lo, hi


_KC = {}


def rate_constants(T):
    """(kf_lo, kf_hi, kr_lo, kr_hi) * 2^KB at grid temperature T / TS deg C."""
    v = _KC.get(T)
    if v is None:
        M = MODEL
        z = 1 / M["Tref"] - 1 / (Fr(T, TS) + KELVIN)
        out = []
        for th, c in ((M["th1"], M["S"] * M["Kp2"] * Fr(27, 256)), (M["th2"], M["S"])):
            lo, hi = exp_bounds(th * z)
            n, d = c.numerator, c.denominator << (EB - KB)
            out += [lo * n // d, -((-hi * n) // d)]
        v = _KC[T] = tuple(out)
    return v


_T1N, _T2N = MODEL["th1"].numerator, MODEL["th2"].numerator
_SH_R = 2 * YB + 20          # kr y^2 to the scale of kf P^2 s^4
_SH_L = KB + 20 + 4 * YB - (2 * YB + (3 * YB + 10) // 2)


class Bed:
    """Certified bounds of the quasi-steady ammonia fraction leaving one bed."""

    def __init__(self, m, W, alo, ahi, ilo, ihi):
        self.top_lo = YS - (-((-ihi * YS).__floor__()))      # 1 - inert_hi, floor
        self.top_hi = YS - (ilo * YS).__floor__()            # 1 - inert_lo, ceil
        q = lcm(m.denominator, (alo * W).denominator, (ahi * W).denominator)
        self.M, self.Al, self.Ah = int(m * q), int(alo * W * q), int(ahi * W * q)

    def g_low(self, Y, Yin, k0, k1, P):
        """Lower bound of m(y-yin) - aW r over T in [T0,T1] and the parameter box."""
        s = self.top_hi - Y
        al, be = P * P * s ** 4, (Y * Y) << _SH_R
        if _T1N * k0[1] * al <= _T2N * k0[2] * be:
            h = k0[1] * al - k0[2] * be
        elif _T1N * k1[0] * al >= _T2N * k1[3] * be:
            h = k1[1] * al - k1[2] * be
        else:
            h = k1[1] * al - k0[2] * be
        R = isqrt(P * s ** 3) + (1 if Y < Yin else 0)
        return ((self.M * (Y - Yin) * Y * R) << _SH_L) - (self.Ah if h >= 0 else self.Al) * h

    def g_high(self, Y, Yin, k0, k1, P):
        s = self.top_lo - Y
        al, be = P * P * s ** 4, (Y * Y) << _SH_R
        h = min(k0[0] * al - k0[3] * be, k1[0] * al - k1[3] * be)
        R = isqrt(P * s ** 3) + (1 if Y >= Yin else 0)
        return ((self.M * (Y - Yin) * Y * R) << _SH_L) - (self.Al if h >= 0 else self.Ah) * h

    def bound(self, up, Yin, T0, T1, P, hint):
        """Smallest Y with g_low >= 0 (up) or largest Y with g_high <= 0 (down)."""
        k0 = rate_constants(T0)
        k1 = k0 if T1 == T0 else rate_constants(T1)
        g = self.g_low if up else self.g_high
        cap = (self.top_hi if up else self.top_lo) - 1
        w = 1 << 10
        a = b = min(max(hint, 1), cap)
        ga = gb = g(a, Yin, k0, k1, P)
        while ga > 0 and a > 1:
            b, gb = a, ga
            a = max(1, a - w)
            w *= 8
            ga = g(a, Yin, k0, k1, P)
        while gb < 0:
            if b >= cap:
                raise ValueError("no root below cap")
            a, ga = b, gb
            b = min(cap, b + w)
            w *= 8
            gb = g(b, Yin, k0, k1, P)
        side = 0
        while b - a > 1:                     # Illinois, integer version
            c = a + (b - a) * -ga // (gb - ga) if gb > ga else (a + b) // 2
            c = min(max(c, a + 1), b - 1)
            gc = g(c, Yin, k0, k1, P)
            if gc >= 0:
                b, gb = c, gc
                if side == 1:
                    ga //= 2
                side = 1
            else:
                a, ga = c, gc
                if side == -1:
                    gb //= 2
                side = -1
            if gc == 0:
                return c
        if up:
            return b
        return a if ga <= 0 else 0


def _lin(den, coefs):
    d = den
    for c in coefs:
        d = lcm(d, c.denominator)
    return d, [int(c * d) for c in coefs]


class Field:
    """Rate bounds for one control setting and one (possibly degenerate) parameter box.

    ctl = {L, m, q, b} or {L, m, q, Tset, dT};  par = {a:(lo,hi), i:(lo,hi), phi:(lo,hi)}.
    """

    def __init__(self, ctl, par):
        M = MODEL
        L, m, q = ctl["L"], ctl["m"], ctl["q"]
        m1, mq = m * (1 - q), m * q
        self.q = q
        self.b1 = Bed(m1, M["W1"], *par["a"], *par["i"])
        self.b2 = Bed(m, M["W2"], *par["a"], *par["i"])
        self.Y0l = (M["y0"] * YS).__floor__()
        self.Y0h = self.Y0l + 1
        J, Tf, Ta, y0 = M["J"], M["Tf"], M["Ta"], M["y0"]
        self.tin = []
        for side in (0, 1):
            e = M["eps"] * par["phi"][side] * (1 - ctl.get("b", Fr(0)))
            cap = None
            if "Tset" in ctl:
                cap = ctl["Tset"] + (ctl["dT"] if side else -ctl["dT"])
            self.tin.append((Tf * (1 - e), e / TS, cap))
        c = 1 / M["C1"]
        self.r1 = (c * m1, -c * (m1 + M["U1"]) / TS, c * J * m1 / YS, c * (M["U1"] * Ta - J * m1 * y0))
        c = 1 / M["C2"]
        self.d2, self.r2 = _lin(1, [c * m1 / TS, -c * (m + M["U2"]) / TS, c * J * m / YS,
                                    -c * J * m1 / YS, c * (mq * Tf - J * mq * y0 + M["U2"] * Ta)])
        self.dP, self.rP = _lin(1, [-M["KP"] * m / YS, M["KP"] * (L * M["G"] + m * y0), M["KV"] / TS])
        self.PR = int(M["PR"] * TS)
        self.h = [YS // 6] * 8
        self.d1 = [None, None]
        for side in (0, 1):
            o, e, cap = self.tin[side]
            free = _lin(1, [self.r1[0] * e, self.r1[1], self.r1[2], self.r1[3] + self.r1[0] * o])
            capd = None
            if cap is not None:
                capd = _lin(1, [Fr(0), self.r1[1], self.r1[2], self.r1[3] + self.r1[0] * cap])
                thr = (cap - o) / e
            self.d1[side] = (free, capd, thr if cap is not None else None)

    def yin2(self, y1, up):
        q = self.q
        n, d = q.numerator, q.denominator
        v = (d - n) * y1 + n * (self.Y0h if up else self.Y0l)
        return -(-v // d) if up else v // d

    def tin_bound(self, side, T2):
        o, e, cap = self.tin[side]
        v = o + e * T2
        return v if cap is None else min(v, cap)

    def _T1rate(self, side, T1, T2, y):
        free, capd, thr = self.d1[side]
        d, c = free if capd is None or T2 < thr else capd
        return Fr(c[0] * T2 + c[1] * T1 + c[2] * y + c[3], d)

    def rates(self, H, lo_seg, hi_seg, nsub=1):
        """Mueller face bounds. H = [(l,u)]*3 hull; *_seg = range of each moving face.

        nsub splits the pressure range on the T2 faces to keep y1 and y2 correlated.
        """
        (T1l, T1h), (T2l, T2h), (Pl, Ph) = H
        h = self.h
        b1, b2, Y0l, Y0h = self.b1, self.b2, self.Y0l, self.Y0h
        z = h[0] = b1.bound(False, Y0l, *lo_seg[0], Pl, h[0])
        l1 = self._T1rate(0, lo_seg[0][1], T2l, z)
        z = h[1] = b1.bound(True, Y0h, *hi_seg[0], Ph, h[1])
        u1 = self._T1rate(1, hi_seg[0][0], T2h, z)
        # m y2 - m1 y1 is nonincreasing in y1 because dy2/dyin2 is in (0, 1]
        d, c = self.d2, self.r2
        l2 = u2 = None
        for j in range(nsub):
            pa = Pl + (Ph - Pl) * j // nsub
            pb = Pl + (Ph - Pl) * (j + 1) // nsub
            ylo = h[2] = b1.bound(False, Y0l, T1l, T1h, pa, h[2])
            yhi = h[3] = b1.bound(True, Y0h, T1l, T1h, pb, h[3])
            z = h[4] = b2.bound(False, self.yin2(yhi, False), *lo_seg[1], pa, h[4])
            v = c[0] * T1l + c[1] * lo_seg[1][1] + c[2] * z + c[3] * yhi + c[4]
            l2 = v if l2 is None else min(l2, v)
            z = h[5] = b2.bound(True, self.yin2(ylo, True), *hi_seg[1], pb, h[5])
            v = c[0] * T1h + c[1] * hi_seg[1][0] + c[2] * z + c[3] * ylo + c[4]
            u2 = v if u2 is None else max(u2, v)
        l2, u2 = Fr(l2, d), Fr(u2, d)
        d, c = self.dP, self.rP
        yhi = b1.bound(True, Y0h, T1l, T1h, lo_seg[2][1], h[3])
        z = h[6] = b2.bound(True, self.yin2(yhi, True), T2l, T2h, lo_seg[2][1], h[6])
        l3 = Fr(c[0] * z + c[1] - c[2] * max(0, lo_seg[2][1] - self.PR), d)
        ylo = b1.bound(False, Y0l, T1l, T1h, hi_seg[2][0], h[2])
        z = h[7] = b2.bound(False, self.yin2(ylo, False), T2l, T2h, hi_seg[2][0], h[7])
        u3 = Fr(c[0] * z + c[1] - c[2] * max(0, hi_seg[2][0] - self.PR), d)
        return (l1, l2, l3), (u1, u2, u3)


NSUB = 6


def box_rates(F, box):
    """Face rates of a constant box: invariant if every l > 0 and every u < 0."""
    return F.rates(box, [(l, l) for l, _ in box], [(u, u) for _, u in box], NSUB)


def _hull(a, b):
    return (a, b) if a <= b else (b, a)


SLACK = Fr(1, 200)


def step(F, box, h, prev):
    """One certified segment of length h: returns the node box at its end."""
    lr, ur = prev
    pad = 1
    for _ in range(40):
        ln = [(box[k][0] + (lr[k] * h * TS)).__floor__() for k in range(3)]
        un = [-((-(box[k][1] + (ur[k] * h * TS))).__floor__()) for k in range(3)]
        ln = [v - pad for v in ln]
        un = [v + pad for v in un]
        ls = [_hull(box[k][0], ln[k]) for k in range(3)]
        us = [_hull(box[k][1], un[k]) for k in range(3)]
        H = [(ls[k][0], us[k][1]) for k in range(3)]
        lt, ut = F.rates(H, ls, us)
        if all((ln[k] - box[k][0]) <= (lt[k] - SLACK) * h * TS for k in range(3)) and \
           all((un[k] - box[k][1]) >= (ut[k] + SLACK) * h * TS for k in range(3)):
            return [(ln[k], un[k]) for k in range(3)], (lt, ut)
        g = Fr(1, 100)
        lr = [min(lt[k] - SLACK - g, lt[k] - SLACK - g) for k in range(3)]
        ur = [ut[k] + SLACK + g for k in range(3)]
        pad = 1 if pad == 1 else pad
        pad += 1
    raise ValueError("step rejected")


def find_invariant(F, seed, slack=Fr(1, 50), iters=400, h=Fr(2)):
    """Relax a box under its own face rates until every face points strictly inward."""
    box = [tuple(v) for v in seed]
    for n in range(iters):
        lt, ut = box_rates(F, box)
        if all(v > 0 for v in lt) and all(v < 0 for v in ut):
            return box
        new = []
        for k in range(3):
            g = h if k < 2 else h / 2
            a = box[k][0] + ((lt[k] - slack) * g * TS).__floor__()
            b = box[k][1] - ((-(ut[k] + slack) * g * TS).__floor__())
            if a > b:
                a = b = (a + b) // 2
            new.append((a, b))
        box = new
        if box[0][0] < 100 * TS or box[0][1] > 640 * TS or box[2][0] < 5 * TS or box[1][0] < 100 * TS:
            return None
    return None


def inside(a, b):
    return all(b[k][0] <= a[k][0] and a[k][1] <= b[k][1] for k in range(3))


def tube(F, box, tmax, stop=None, hmax=Fr(1, 2), move=2 * TS, h=Fr(1, 16)):
    """Adaptive certified tube. Returns (steps, nodes, finished)."""
    hs, nodes = [], [list(box)]
    prev = ((Fr(0),) * 3, (Fr(0),) * 3)
    t = Fr(0)
    while t < tmax:
        try:
            nb, rt = step(F, box, h, prev)
        except ValueError:
            nb = None
        mv = move + 1 if nb is None else max(
            abs(nb[k][s] - box[k][s]) // (1 if k < 2 else 3) for k in range(3) for s in (0, 1))
        if mv > move and h > Fr(1, 256):
            h /= 2
            continue
        if nb is None:
            return hs, nodes, False
        hs.append(h)
        t += h
        box, prev = nb, rt
        nodes.append(list(box))
        if stop is not None and stop(box):
            return hs, nodes, True
        if box[0][1] - box[0][0] > 150 * TS:
            return hs, nodes, False
        stiff = Fr(1, 8) if box[2][1] > 197 * TS else hmax     # keep h * KV well below 1
        if h > stiff:
            h = stiff
        elif 3 * mv < move and h < stiff:
            h *= 2
    return hs, nodes, stop is None


def _mid(F, x):
    lt, ut = F.rates([(v, v) for v in x], [(v, v) for v in x], [(v, v) for v in x])
    return [(lt[k] + ut[k]) / 2 for k in range(3)]


def _inv3(A):
    n = 3
    M = [list(A[i]) + [Fr(int(i == j)) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = max(range(c, n), key=lambda r: abs(M[r][c]))
        M[c], M[p] = M[p], M[c]
        M[c] = [v / M[c][c] for v in M[c]]
        for r in range(n):
            if r != c:
                M[r] = [M[r][j] - M[r][c] * M[c][j] for j in range(2 * n)]
    return [row[n:] for row in M]


def _q(v, d=1 << 24):
    return Fr((v * d).__floor__(), d)


def jac_inv(F, x, d=256):
    cols = []
    for k in range(3):
        a, b = list(x), list(x)
        a[k] -= d
        b[k] += d
        fa, fb = _mid(F, a), _mid(F, b)
        cols.append([_q((fb[j] - fa[j]) / (2 * d)) for j in range(3)])
    return [[_q(v, 1 << 12) for v in r] for r in _inv3([[cols[k][j] for k in range(3)] for j in range(3)])]


def newton(F, seed, iters=25):
    x = [int(v * TS) for v in seed]
    for _ in range(iters):
        f = _mid(F, x)
        A = jac_inv(F, x)
        dx = [-sum(A[k][j] * f[j] for j in range(3)) for k in range(3)]
        big = max(abs(v) for v in dx)
        if big > 15 * TS:
            dx = [v * 15 * TS / big for v in dx]
        x = [x[k] + dx[k].__floor__() for k in range(3)]
        if big < 3:
            return x
    raise ValueError("newton")


def miranda(F, x, A, rad, n):
    """Existence of a steady state in x +- rad: signs of -A f on every tiled face."""
    B = [(x[k] - rad[k], x[k] + rad[k]) for k in range(3)]
    for k in range(3):
        o = [j for j in range(3) if j != k]
        for side in (0, 1):
            for i0 in range(n):
                for i1 in range(n):
                    X = [None] * 3
                    X[k] = (B[k][side],) * 2
                    for j, i in zip(o, (i0, i1)):
                        w = B[j][1] - B[j][0]
                        X[j] = (B[j][0] + w * i // n, B[j][0] + w * (i + 1) // n)
                    lt, ut = F.rates(X, X, X)
                    # g = A f with A = J^-1 behaves like x - x*
                    lo = sum(min(A[k][j] * lt[j], A[k][j] * ut[j]) for j in range(3))
                    hi = sum(max(A[k][j] * lt[j], A[k][j] * ut[j]) for j in range(3))
                    if (side == 0 and hi >= 0) or (side == 1 and lo <= 0):
                        return False
    return True


def big_invariant(F, seed):
    """Invariant box with the largest inward margin among a fixed ladder of margins."""
    best = None
    for n in (Fr(1, 50), Fr(1, 20), Fr(1, 10), Fr(1, 5), Fr(2, 5), Fr(3, 5)):
        b = find_invariant(F, best or seed, slack=n)
        if b is None or b[0][1] > 524 * TS or b[1][0] < 362 * TS:
            break
        best = b
    return best
