"""Independent verifier for the four certificates. Shares no code with the
engine: exponentials come from a ln2-reduced series, the ODE right-hand side is
written once in interval jets (value and time derivative), and every published
bound must be implied by, and close to, the bound recomputed here."""
import hashlib
from functools import lru_cache
import json
import multiprocessing
import os
import sys
from fractions import Fraction as F

B = 44
ONE = 1 << B
KB = 64
RG = F(8314, 1000)
ZK = F(27315, 100)
NAMES = ("cert1_hotspot_and_quench", "cert2_ignition_cliff", "cert3_climate_box", "cert4_energy_floor")


class Reject(Exception):
    pass


def need(ok, msg):
    if not ok:
        raise Reject(msg)


def down(x):
    return x.numerator // x.denominator


def upp(x):
    return -((-x.numerator) // x.denominator)


def cq(a, b):
    return -(-a // b)


# ------------------------------------------------------------ exact functions
def _ln2(bits=240):
    w = 1 << bits
    lo = hi = 0
    for k in range(bits // 3 + 2):         # ln2 = 2 atanh(1/3)
        d = (2 * k + 1) * 3 ** (2 * k + 1)
        lo += 2 * w // d
        hi += cq(2 * w, d)
    return lo, hi + 4


LN2 = _ln2()


def exp_iv(x, bits=48):
    """Integers (l, h) with l <= exp(x) 2^bits <= h, for rational x."""
    w = 1 << 240
    xl, xh = down(x * w), upp(x * w)
    n = xl // LN2[1] if xl >= 0 else -cq(-xl, LN2[0])
    c = (n * LN2[0], n * LN2[1])
    rl, rh = xl - max(c), xh - min(c)
    need(0 <= rl <= rh < w, "exp reduction")
    sl = tl = sh = th = w
    for i in range(1, 50):
        tl = tl * rl // (w * i)
        th = cq(th * rh, w * i)
        sl += tl
        sh += th
    sh += 2 * th
    e = 240 - bits - n
    return (sl >> e, cq(sh, 1 << e)) if e >= 0 else (sl << -e, sh << -e)


@lru_cache(None)
def ln_iv(x):
    """Rational enclosure of ln(x), x >= 1, by halving and atanh series."""
    x = F(x)
    need(x >= 1, "log domain")
    n = 0
    while x > F(4, 3):
        x /= 2
        n += 1
    w = 1 << 120
    y = (x - 1) / (x + 1)
    yl, yh = down(y * w), upp(y * w)
    y2l, y2h = down(y * y * w), upp(y * y * w)
    lo = hi = 0
    for k in range(60):
        lo += 2 * yl // (2 * k + 1) if yl >= 0 else -cq(-2 * yl, 2 * k + 1)
        hi += cq(2 * yh, 2 * k + 1)
        yl, yh = (yl * y2l // w, cq(yh * y2h, w)) if yl >= 0 else (-cq(-yl * y2h, w), cq(yh * y2l, w))
    need(abs(y) <= F(1, 5), "log tail")
    pad = 1 << 40
    return F(n * LN2[0], 1 << 240) + F(lo - pad, w), F(n * LN2[1], 1 << 240) + F(hi + pad, w)


class Exp1T:
    """Interval evaluation of exp(s E/R (1/T0 - 1/T)) from nodes 1/16 K apart,
    interpolated in log space: exp(u) for |u| small is bracketed by 1+u+u^2/2."""

    def __init__(self, e, t0, s):
        self.increasing = s > 0
        self.k = s * F(e) / RG
        self.t0 = 1 / (ZK + t0)
        self.n = {}
        self.K = (down(self.k * ONE), upp(self.k * ONE))

    def at(self, t):
        i = t * 16 >> B
        if i not in self.n:
            need(-640 <= i <= 16 * 460, "temperature range")
            tn = ZK + F(i, 16)
            v = exp_iv(self.k * (self.t0 - 1 / tn), B)
            # d/dT of exponent, times 2^B, at the node and one node above
            g0, g1 = self.k / tn ** 2, self.k / (tn + F(1, 16)) ** 2
            self.n[i] = (v, down(min(g0, g1) * ONE), upp(max(g0, g1) * ONE), (i << B) >> 4)
        v, gl, gh, tn = self.n[i]
        d = t - tn
        ul, uh = gl * d >> B, cq(gh * d, ONE)
        need(-ONE < ul <= uh < ONE, "exp interpolation")
        lo = ONE + ul
        hi = ONE + uh + cq(uh * uh, ONE)           # |u| < 1
        if ul >= 0:
            lo += ul * ul >> (B + 1)
        return v[0] * lo >> B, cq(v[1] * hi, ONE)

    def iv(self, a, b):
        x, y = (a, b) if self.increasing else (b, a)
        return self.at(x)[0], self.at(y)[1]


_TAB = {}


def tab(e, t0, s):
    k = (e, t0, s)
    if k not in _TAB:
        _TAB[k] = Exp1T(e, t0, s)
    return _TAB[k]


# -------------------------------------------------------------- interval jets
def ip(a, b, sh=B):
    if a[0] >= 0:
        return (a[0 if b[0] >= 0 else 1]*b[0] >> sh, -(-a[1 if b[1] >= 0 else 0]*b[1] >> sh))
    c = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return min(c) >> sh, -(-max(c) >> sh)


def ia(*xs):
    if len(xs) == 2:
        a,b = xs
        return a[0]+b[0], a[1]+b[1]
    l = h = 0
    for x,y in xs:
        l += x
        h += y
    return l,h


def neg(a):
    return -a[1], -a[0]


def con(x):
    x = x if isinstance(x, tuple) else (x, x)
    return down(x[0] * ONE), upp(x[1] * ONE)


def rate(x):
    x = x if isinstance(x, tuple) else (x, x)
    return down(x[0] * (1 << KB)), upp(x[1] * (1 << KB))


class Bed:
    """Physical constants and constitutive laws; each law returns (value,
    d/dT-type factors) so a caller can chain time derivatives."""

    def __init__(self, ph, z):
        self.ph, self.z = ph, z
        self.M = len(z["U"])
        self.steps = 0
        self.aS = tab(ph["E_stab"], ph["T_ref_ox"], 1)
        self.aD = tab(ph["E_site"], ph["T_ref_ox"], 1)
        self.aC = tab(ph["dH_CO2"] * 1000, ph["T_ref_iso"], -1)
        self.aW = tab(ph["dH_H2O"] * 1000, ph["T_ref_iso"], 1)
        self.zk = con(ZK)
        self.c = {k: con(ph[k]) for k in ("K_O2", "gab_K", "gab_c", "gab_qm", "omega_hum", "q_half_hum", "q_CO2_max")}

    def lnslope(self, arr, T):
        k1, k2 = (T[0] + self.zk[0]) ** 2, (T[1] + self.zk[1]) ** 2
        v = (arr.K[0], arr.K[1])
        return (v[0] * ONE * ONE // (k2 if v[0] >= 0 else k1), cq(v[1] * ONE * ONE, k1 if v[1] >= 0 else k2))

    def water(self, st, T, dT=None):
        c = self.c
        ps = self.aW.iv(*T)
        xl, xh = st["xw"][0] * ONE // ps[1], cq(st["xw"][1] * ONE, ps[0])
        K, g, m, cap = c["gab_K"], c["gab_c"], c["gab_qm"], st["cap"]
        yl = min(xl, cap[0]) * K[0] >> B
        yh = cq(min(xh, cap[1]) * K[1], ONE)
        need(yh < ONE, "isotherm domain")

        def q(y, i):
            n = m[i] * g[i] * y
            d = (ONE - y) * (ONE + (g[i] - ONE) * y // ONE + (0 if i else 1))
            return n // d if i == 0 else cq(n, d)
        v = q(yl, 0), q(yh, 1)
        if dT is None:
            return v, None
        if xl >= cap[1]:
            return v, (0, 0)
        # dq/dy = m c (1+(c-1)y^2) / ((1-y)(1+(c-1)y))^2 ;  dy/dt = -y dlnps
        r1 = (ONE + (g[0] - ONE) * (yl * yl >> B) // ONE, ONE + cq((g[1] - ONE) * cq(yh * yh, ONE), ONE))
        d1 = ((ONE - yh) * (ONE + ((g[0] - ONE) * yl >> B)) >> B, cq((ONE - yl) * (ONE + cq((g[1] - ONE) * yh, ONE)), ONE))
        s = (m[0] * g[0] * r1[0] // d1[1] ** 2, cq(m[1] * g[1] * r1[1], d1[0] ** 2))
        dy = neg(ip(ip((yl, yh), self.lnslope(self.aW, T)), dT))
        d = ip(s, dy)
        if xh > cap[0]:
            d = min(d[0], 0), max(d[1], 0)
        return v, d

    def carbon(self, st, T, w, dT=None, dw=None):
        c = self.c
        b = self.aC.iv(*T)
        u = ip(st["bp"], b)
        th = u[0] * ONE // (ONE + u[0]), cq(u[1] * ONE, ONE + u[1])
        h, om, qm = c["q_half_hum"], c["omega_hum"], c["q_CO2_max"]
        en = ONE + om[0] * w[0] // (w[0] + h[1]), ONE + cq(om[1] * w[1], w[1] + h[0])
        t = ip(qm, th)
        v = ip(t, en)
        if dT is None:
            return v, None
        dth = ip(ip(ip(v, (ONE - th[1], ONE - th[0])), self.lnslope(self.aC, T)), dT)
        de = (om[0] * h[0] * ONE // (w[1] + h[1]) ** 2, cq(om[1] * h[1] * ONE, (w[0] + h[0]) ** 2))
        return v, ia(dth, ip(ip(t, de), dw))

    def monod(self, p):
        K = self.c["K_O2"]
        return p[0] * ONE // (p[0] + K[1]), cq(p[1] * ONE, p[1] + K[0])

    def monod_d(self, p):
        K = self.c["K_O2"]
        return K[0] * ONE * ONE // (K[1] + p[1]) ** 2, cq(K[1] * ONE * ONE, (K[0] + p[0]) ** 2)

    def stage(self, s):
        """Interval constants of one stage from exact stage data."""
        ph, z, M = self.ph, self.z, self.M
        g = s.get
        C = ph["C_dry"]
        lam = s["leak"] if isinstance(s["leak"], tuple) else (s["leak"], s["leak"])
        vent, us = g("vent", F(0)), g("U_sweep", F(0))
        o = {"xw": con(s["p_H2O"] / ph["p_sat_ref"]), "cap": con(s["x_cap"]),
             "bp": con(ph["b_CO2"] * s["p_CO2"]), "Tw": con(s["T_wall"]), "Ts": con(g("T_sweep", F(0))),
             "pa": con(ph["p_O2_air"]), "u": [rate(x / C) for x in z["U"]], "us": rate(us / C),
             "g": rate(z["G"] / C), "gp": rate(z["Gp"]), "kap": rate(s["pump"]),
             "lam": [rate((w * lam[0] + vent, w * lam[1] + vent)) for w in z["leak_weight"]],
             "kc": rate(s["k_CO2"]), "kw": rate(s["k_H2O"]),
             "hc": rate(ph["dH_CO2"] * 1000 * s["k_CO2"] / C), "hw": rate(ph["dH_H2O"] * 1000 * s["k_H2O"] / C),
             "oS": rate(ph["dH_ox"] * 1000 * ph["k_stab"] / C), "oD": rate(ph["dH_ox"] * 1000 * ph["k_site"] / C),
             "cS": rate(ph["alpha_gas"] * ph["k_stab"]), "cD": rate(ph["alpha_gas"] * ph["k_site"]),
             "kd": rate(ph["k_site"] / ph["N_site"])}
        beta = ph["dH_ox"] * 1000 / (C * ph["alpha_gas"])
        d = z["G"] / C - z["Gp"]
        o["ib"], o["d"] = con(1 / beta), rate(d)
        o["zt"], o["zz"], o["z0"], o["order"] = [], [], [], [d]
        if lam[0] == lam[1] and not isinstance(s["x_cap"], tuple) and not isinstance(s["T_wall"], tuple):
            slack = self.order_slack(s)
            for j in range(M):
                k = (1 if j else 0) + (1 if j + 1 < M else 0)
                l = z["leak_weight"][j] * lam[0] + vent
                t = l + s["pump"] - (z["U"][j] + us) / C - k * d
                o["order"].append(t - slack[0])
                o["zt"].append(rate(t))
                o["zz"].append(rate(l + s["pump"] + k * z["Gp"]))
                o["z0"].append(con((z["U"][j] * s["T_wall"] + us * g("T_sweep", F(0))) / C + beta * l * ph["p_O2_air"]))
            o["order"].append(slack[1])
        return o

    def order_slack(self, s):
        """Rational bound on kinetic heat feedback -d(heat)/dT, and the sign of
        the water-loading coupling, needed for the comparison theorem."""
        ph = self.ph
        t = ZK + min(self.tcold, s["T_wall"], s.get("T_sweep", s["T_wall"]))
        c, y = ph["gab_c"], ph["gab_K"] * s["x_cap"]
        top = F(0)
        for i in range(100):
            a, b = y * i / 100, y * (i + 1) / 100
            top = max(top, c * b * (1 + (c - 1) * b * b) / ((1 - b) * (1 + (c - 1) * a)) ** 2)
        ec, ew = 1000 * ph["dH_CO2"], 1000 * ph["dH_H2O"]
        sw = ph["gab_qm"] * top * ew / RG / t ** 2
        sc = ph["q_CO2_max"] * (1 + ph["omega_hum"]) / 4 * ec / RG / t ** 2
        return ((ec * s["k_CO2"] * sc + ew * s["k_H2O"] * sw) / ph["C_dry"],
                ew * s["k_H2O"] - ec * s["k_CO2"] * ph["q_CO2_max"] * ph["omega_hum"] / ph["q_half_hum"])


class Comparison(Bed):
    """One-sided bound of the cooperative (T, z, -qc, -qw) system."""

    def __init__(self, ph, z, upper, x0):
        super().__init__(ph, z)
        self.up = upper
        self.tcold = F(20)
        self.bound_p = x0["p"]
        # At T=20, loadings <= saturation and the cold wall term alone
        # dominates every possible net desorption sink at the lower face.
        self.loss = [0] * self.M
        r, a = (upp, down) if upper else (down, upp)
        beta = ph["dH_ox"] * 1000 / (ph["C_dry"] * ph["alpha_gas"])
        v = [r(x0["T"] * ONE), r((x0["T"] + beta * x0["p"]) * ONE), 0, a(x0["qc"] * ONE), a(x0["qw"] * ONE)]
        self.y = [[x] * self.M for x in v]
        self.t = F(0)
        self.top = max(self.y[0])
        self.avg = sum(self.y[0])
        self.gas = [0] * self.M
        self.prev = None

    def field(self, st, lo, hi, vl=None, vh=None):
        """Interval field on a band; with velocities, its time derivative."""
        M, out, diff = self.M, [], vl is not None

        for j in range(M):
            nb = [n for n in (j - 1, j + 1) if 0 <= n < M]
            X = [(lo[v][j], hi[v][j]) for v in range(5)]
            V = [(vl[v][j], vh[v][j]) for v in range(5)] if diff else None
            T, z = X[0], X[1]
            p = ip(ia(z, neg(T)), st["ib"])
            p = max(p[0], 0), max(p[1], 0)
            f = self.monod(p)
            aS, aD = self.aS.iv(*T), self.aD.iv(*T)
            qw, dqw = self.water(st, T, V and V[0])
            qc, dqc = self.carbon(st, T, X[4], V and V[0], V and V[4])
            if diff:
                dT, dz = V[0], V[1]
                dp = ip(ia(dz, neg(dT)), st["ib"])
                need(T[0] >= 20*ONE and X[4][0] >= 0, "comparison domain")
                fd = ip(self.monod_d(p), dp)
                if z[0] <= T[1]:
                    fd = min(fd[0],0), max(fd[1],0)
                rS = ip(aS, ia(ip(ip(f, self.lnslope(self.aS, T)), dT), fd))
                rD = ip(aD, ia(ip(ip(f, self.lnslope(self.aD, T)), dT), fd))
                T, z, qw, qc = dT, dz, dqw, dqc
                C, W = V[3], V[4]
                nT = ia(*[(vl[0][n], vh[0][n]) for n in nb]) if nb else (0, 0)
                nz = ia(*[(vl[1][n], vh[1][n]) for n in nb]) if nb else (0, 0)
                wall, sweep, z0 = neg(T), neg(T), (0, 0)
            else:
                rS, rD = ip(aS, f), ip(aD, f)
                C, W = X[3], X[4]
                nT = ia(*[(lo[0][n], hi[0][n]) for n in nb]) if nb else (0, 0)
                nz = ia(*[(lo[1][n], hi[1][n]) for n in nb]) if nb else (0, 0)
                wall, sweep, z0 = ia(st["Tw"], neg(T)), ia(st["Ts"], neg(T)), st["z0"][j]
            k = len(nb)
            ec, ew = ia(qc, neg(C)), ia(qw, neg(W))
            kin = ia(ip(st["hc"], ec, KB), ip(st["hw"], ew, KB))
            out.append((
                ia(ip(st["u"][j], wall, KB), ip(st["us"], sweep, KB),
                   ip(st["g"], ia(nT, (-k * T[1], -k * T[0])), KB),
                   ip(st["oS"], rS, KB), ip(st["oD"], rD, KB), kin),
                ia(z0, ip(st["d"], nT, KB), ip(st["zt"][j], T, KB), neg(ip(st["zz"][j], z, KB)),
                   ip(st["gp"], nz, KB), kin),
                (0,0), ip(st["kc"], ec, KB), ip(st["kw"], ew, KB)))
        return out

    def advance(self, st, h):
        """Quadratic sub/super-solution over a step of h seconds."""
        M, y = self.M, self.y
        pick = [1, 1, 1, 0, 0] if self.up else [0, 0, 0, 1, 1]
        r = self.field(st, y, y)
        a = [[r[j][v][pick[v]] for j in range(M)] for v in range(5)]
        g = self.prev or [[0] * M for _ in range(5)]
        n, m = h.numerator, h.denominator
        for it in range(12):
            lo, hi, vl, vh, gl, gh = ([[0] * M for _ in range(5)] for _ in range(6))
            for v in range(5):
                for j in range(M):
                    e = ((abs(g[v][j]) >> 4) + (abs(a[v][j]) * m // n >> 10) + 64) << it
                    p, q, w = g[v][j] - e, g[v][j] + e, a[v][j]
                    gl[v][j], gh[v][j] = p, q
                    b = max(abs(p), abs(q)) * n * n // (2 * m * m) + 2
                    lo[v][j] = y[v][j] + min(0, w * n // m) - b
                    hi[v][j] = y[v][j] + max(0, cq(w * n, m)) + b
                    vl[v][j] = w + min(0, p * n // m)
                    vh[v][j] = w + max(0, cq(q * n, m))
            try:
                r = self.field(st, lo, hi, vl, vh)
            except (Reject, ZeroDivisionError):
                return False
            g = [[r[j][v][pick[v]] for j in range(M)] for v in range(5)]
            if all(gl[v][j] <= g[v][j] <= gh[v][j] for v in range(5) for j in range(M)):
                break
        else:
            return False
        new = []
        for v in range(5):
            row = []
            for j in range(M):
                num = 2 * a[v][j] * n * m + g[v][j] * n * n
                row.append(y[v][j] + (cq(num, 2 * m * m) if pick[v] else num // (2 * m * m)))
            new.append(row)
        if self.up:
            crest = [max(p, q) + abs(b) * n * n // (8 * m * m) + 1 for p, q, b in zip(y[0], new[0], g[0])]
            for j,temp in enumerate(crest):
                ds = cq(self.aD.at(temp)[1]*st["sat"], ONE)
                stab = cq(self.aS.at(temp)[1]*st["sat"], ONE)
                self.loss[j] += cq(ds * st["kd"][1] * n, m << KB)
                self.gas[j] += cq((ds * st["cD"][1] + stab * st["cS"][1]) * n, m << KB)
        else:
            crest = [max(p, q) for p, q in zip(y[0], new[0])]
        self.steps += 1
        self.top, self.avg = max(self.top, max(crest)), max(self.avg, sum(crest))
        self.last_band = (lo,hi)
        self.y, self.prev = new, g
        return True

    def integrate(self, stage, dur, h, stop=None):
        st = self.stage(stage)
        need(min(st["order"]) >= 0, "comparison order condition")
        # Nonnegative loadings satisfy qC <= 2, qW <= 4 in these stages.
        ph = self.ph
        y = stage["x_cap"] * ph["gab_K"]
        need(0 <= y < 1 and ph["gab_qm"]*ph["gab_c"]*y <= 4*(1-y)*(1+(ph["gab_c"]-1)*y)
             and ph["q_CO2_max"]*(1+ph["omega_hum"]) <= 2, "hot adsorption domain")
        need(min(self.z["U"])*(stage["T_wall"]-20) >= 1000*(
            2*stage["k_CO2"]*ph["dH_CO2"]+4*stage["k_H2O"]*ph["dH_H2O"])
             and stage.get("T_sweep", F(20)) >= 20, "lower temperature invariant")
        lam = stage["leak"]*max(self.z["leak_weight"]) + stage.get("vent",0)
        self.bound_p = max(self.bound_p, lam*ph["p_O2_air"]/(lam + stage["pump"]))
        st["sat"] = upp(ONE*self.bound_p/(self.bound_p+ph["K_O2"]))
        need(dur >= 0 and h > 0, "integration interval")
        self.prev = None
        end = self.t + dur
        while self.t < end:
            hot = max(self.y[0]) >> B
            macro = min(h, end-self.t)
            left, k = macro, sum(hot >= x for x in (106, 111, 116, 121, 129, 137, 148, 160))
            while left > 0:
                s = macro / (1 << k)
                need(k < 12, "integration does not close")
                if self.advance(st, s):
                    left -= s
                else:
                    k += 1
                    self.prev = None
            self.t += macro
            self.prev = self.prev if k == 0 else None
            if stop and stop(self):
                return True
        return False


class Tube2(Bed):
    """Two-sided tube: each face obeys the interval field with its own variable
    pinned to the face and every other variable free in the tube."""

    def __init__(self, ph, z, T, p, qc, qw):
        super().__init__(ph, z)
        box = [con(T), con(p), (0, 0), con(qc), con(qw)]
        self.x = [[b] * self.M for b in box]
        self.top = box[0][1]
        self.prev = None
        self.adjacent = [tuple(i for i in (j-1,j+1) if 0<=i<self.M) for j in range(self.M)]

    def face_equilibria(self,st,lower,upper,W):
        """Only the minimum at the lower face and maximum at the upper
        face enter the heat equation. Both equilibria decrease with T."""
        c=self.c
        K,g,m=c["gab_K"],c["gab_c"],c["gab_qm"]
        h,om,qm=c["q_half_hum"],c["omega_hum"],c["q_CO2_max"]
        powers = self.aW.at(lower)[1],self.aW.at(upper)[0]
        y0 = min(st["cap"][0], st["xw"][0]*ONE//powers[0])*K[0] >> B
        y1 = cq(min(st["cap"][1], cq(st["xw"][1]*ONE,powers[1]))*K[1],ONE)
        need(0<=y0<ONE and 0<=y1<ONE,"humidity pole")
        wlo = m[0]*g[0]*y0//((ONE-y0)*(ONE+1+((g[0]-ONE)*y0 >> B)))
        whi = cq(m[1]*g[1]*y1,(ONE-y1)*(ONE+((g[1]-ONE)*y1 >> B)))
        bl = st["bp"][0]*self.aC.at(lower)[0] >> B
        bh = cq(st["bp"][1]*self.aC.at(upper)[1],ONE)
        cl = (qm[0]*(bl*ONE//(ONE+bl)) >> B)*(ONE+om[0]*W[0]//(W[0]+h[1])) >> B
        ch = cq(cq(qm[1]*cq(bh*ONE,ONE+bh),ONE)*(ONE+cq(om[1]*W[1],W[1]+h[0])),ONE)
        return (wlo,whi),(cl,ch)

    def faces(self, st, lo, hi, hull):
        """lo/hi: bands swept by the two faces; hull: whole tube over the step."""
        n = []
        for j,nb in enumerate(self.adjacent):
            T,p,_,C,W = (hull[v][j] for v in range(5))
            aS,aD = self.aS.iv(*T),self.aD.iv(*T)
            f = self.monod(p)
            rS,rD = ip(aS,f),ip(aD,f)
            heat = ia(ip(st["oS"],rS,KB),ip(st["oD"],rD,KB))
            sk = ia(ip(st["cS"],aS,KB),ip(st["cD"],aD,KB))
            qwh = self.water(st,T)[0]
            qch = self.carbon(st,T,W)[0]
            wf,cf = self.face_equilibria(st,lo[0][j][1],hi[0][j][0],W)
            TN = ia(*(hull[0][i] for i in nb))
            PN = ia(*(hull[1][i] for i in nb))
            loss = ip(st["kd"],rD,KB)
            k = len(nb)
            r=[]
            for side,fc in enumerate((lo,hi)):
                t,q = fc[0][j],fc[1][j]
                # Kinetic terms use the opposite end of the loading hull.
                a = (ip(st["u"][j],ia(st["Tw"],neg(t)),KB)[side]
                     +ip(st["g"],ia(TN,(-k*t[1],-k*t[0])),KB)[side]+heat[side]
                     +ip(st["hc"],ia(cf,neg(C)),KB)[side]+ip(st["hw"],ia(wf,neg(W)),KB)[side])
                b = (ip(st["lam"][j],ia(st["pa"],neg(q)),KB)[side]-ip(st["kap"],q,KB)[1-side]
                     +ip(st["gp"],ia(PN,(-k*q[1],-k*q[0])),KB)[side]-ip(sk,self.monod(q))[1-side])
                r.append((a,b,loss[side],ip(st["kc"],ia(qch,neg(fc[3][j])),KB)[side],
                          ip(st["kw"],ia(qwh,neg(fc[4][j])),KB)[side]))
            n.append(r)
        return n

    def advance(self, st, h):
        M, x = self.M, self.x
        nn, m = h.numerator, h.denominator
        g = self.prev or [[(0, 0, 0, 0, 0), (0, 0, 0, 0, 0)] for _ in range(M)]
        for it in range(12):
            lo, hi, hull, ok = ([[None] * M for _ in range(5)] for _ in range(4))
            for v in range(5):
                for j in range(M):
                    e = []
                    for s in (0, 1):
                        r = g[j][s][v]
                        pad = ((abs(r) >> (3 if v==0 else 4)) + 1024) << it
                        base = x[v][j][s]
                        ends = base + (r - pad) * nn // m, base + cq((r + pad) * nn, m)
                        b = min(base, ends[0]), max(base, ends[1])
                        if v:
                            b = max(b[0], 0), max(b[1], 0)
                        e.append((b, (r - pad, r + pad)))
                    lo[v][j], hi[v][j] = e[0][0], e[1][0]
                    hull[v][j] = e[0][0][0], e[1][0][1]
                    ok[v][j] = e[0][1], e[1][1]
            try:
                g = self.faces(st, lo, hi, hull)
            except (Reject, ZeroDivisionError):
                return False
            if all(ok[v][j][s][0] <= g[j][s][v] <= ok[v][j][s][1] for v in range(5) for j in range(M) for s in (0, 1)):
                break
        else:
            return False
        new = []
        for v in range(5):
            row = []
            for j in range(M):
                a = x[v][j][0] + g[j][0][v] * nn // m
                b = x[v][j][1] + cq(g[j][1][v] * nn, m)
                need((max(a, 0) if v else a) <= b, "tube order")
                row.append((max(a, 0) if v else a, b))
            new.append(row)
        # Refine loose cold tubes before acceptance to bound humidity.
        if st["kw"][1] and st["Tw"][1] <= 32*ONE and max(x[1] for x in new[0]) > st["Tw"][1]+2*ONE:
            return False
        self.steps += 1
        self.x, self.prev = new, g
        self.top = max(self.top, max(b for _, b in new[0]))
        return True

    def integrate(self, stage, dur, h):
        st = self.stage(stage)
        t = F(0)
        while t < dur:
            s = min(h, dur - t)
            while not self.advance(st, s):
                s /= 2
                self.prev = None
                need(s > h / 2000, "tube does not close")
            t += s

    def mean(self, v):
        r = self.x[v]
        return F(sum(a for a, _ in r), ONE * self.M), F(sum(b for _, b in r), ONE * self.M)


# ------------------------------------------------------------- certificate logic
def parse(o):
    if isinstance(o, str):
        try:
            return F(o)
        except ValueError:
            return o
    if isinstance(o, dict):
        return {k: parse(v) for k, v in o.items()}
    if isinstance(o, list):
        return [parse(v) for v in o]
    return o


def bound(claim, mine, upper, tol, what):
    """The claim must follow from the recomputed bound and must be tight."""
    need(isinstance(claim, F), what + ": not rational")
    need(claim >= mine if upper else claim <= mine, what + ": claim not implied")
    need(abs(claim - mine) <= tol, what + ": claim not tight")


def frozen(x):
    return json.dumps(x, sort_keys=True, default=str)


_MEMO = {}


def memo(fn, *a):
    k = (fn.__name__, frozen(a))
    if k not in _MEMO:
        try:
            _MEMO[k] = (True, fn(*a))
        except (Reject, ZeroDivisionError, KeyError, TypeError, IndexError, ValueError) as e:
            _MEMO[k] = (False, repr(e))
    ok, v = _MEMO[k]
    if not ok:
        raise Reject("recomputation failed: " + str(v))
    return v


def one_zone(z):
    n = len(z["U"])
    return {"U": [sum(z["U"]) / n], "leak_weight": [sum(z["leak_weight"]) / n], "G": F(0), "Gp": F(0)}


def sustain(r, st, sc, dwell):
    """Prove invariance above a stationary lower solution, then use oxygen balance."""
    t = r.y[0]
    j = t.index(max(t))
    need(0 < j < r.M-1, "non-interior maximum")
    w, ph = sc["barrier"], r.ph
    low = [[],[],[],[],[]]
    for k in range(r.M):
        u = w["T"] if k == j else w["edge"]
        z = u + (w["dz"] if k==j else 0)
        low[0].append(down(u*ONE))
        low[1].append(down(z*ONE))
        low[2].append(0)
        low[3].append(upp(w["qc" if k==j else "outer_c"]*ONE))
        low[4].append(upp(w["qw" if k==j else "outer_w"]*ONE))
    g = r.field(r.stage(st), low, low)
    for k,row in enumerate(g):
        for v in (0,1):
            need(r.y[v][k] >= low[v][k] and row[v][0] >= 0, "stationary temperature comparison")
        for v in (3,4):
            need(r.y[v][k] <= low[v][k] and row[v][1] <= 0, "stationary loading comparison")
    need(ph["E_site"] > ph["E_stab"] and w["T"] == F(low[0][j],ONE), "site fraction order")
    x = (1/(ZK+ph["T_ref_ox"]) - 1/(ZK+w["T"]))/RG
    site = ph["k_site"]*F(exp_iv(x*ph["E_site"])[0],1<<48)
    stab = ph["k_stab"]*F(exp_iv(x*ph["E_stab"])[0],1<<48)
    ratio = ph["k_stab"]/ph["k_site"]*F(exp_iv(x*(ph["E_stab"]-ph["E_site"]))[1],1<<48)
    inlet = st["leak"]*r.z["leak_weight"][j]+st.get("vent",0)
    pa = ph["p_O2_air"]
    penalty = (st["pump"]+inlet+2*r.z["Gp"])*(pa+ph["K_O2"])/(site+stab)
    reacted = (dwell*inlet - 1)*pa/(penalty + ph["alpha_gas"])
    L = reacted/((1+ratio)*ph["N_site"])
    need(0 < L < 1, "integrated site loss")
    return j,L-L*L/2


def hot_solve(ph,z,sc,lim,mode):
    if mode == "lumped":
        z = one_zone(z)
    upper = mode in ("lumped","purged","safe","inert","mean")
    leak = sc["leak_safe" if upper else "leak_runaway"] if "leak_safe" in sc else sc["leak"]
    p0 = sc["p0"]
    if mode == "purged":
        p0,leak = sc["purge"]["p0"],sc["purge"]["leak"]
    need(0<=p0<=ph["p_O2_air"] and 0<=sc["qc0"]<=2 and 0<=sc["qw0"]<=4 and sc["T0"]>=20, "initial state")
    r = Comparison(ph,z,upper,dict(T=sc["T0"],p=p0,qc=sc["qc0"],qw=sc["qw0"]))
    st = {k:sc[k] for k in ("T_wall","pump","p_CO2","p_H2O","x_cap","k_CO2","k_H2O")}
    st["leak"] = leak
    r.integrate(st,sc["ramp"],sc["dt_ramp"])
    dt = sc["dt_hold"]
    end = sc["ramp"]+sc["hold"]
    result = {}
    def to(timepoint):
        r.integrate(st,timepoint-r.t,dt)
    if mode in ("safe","purged","lumped"):
        to(end)
        result.update(t_end=r.t,O2_uptake_max=F(max(r.gas),ONE)/ph["alpha_gas"])
    elif mode in ("air","inert"):
        sw = sc[mode]
        need((sc["alarm_sample"]-r.t)%dt==0,"sample grid")
        to(sc["alarm_sample"]-dt)
        before = F(r.top,ONE)
        n = r.steps
        to(sc["alarm_sample"])
        need(r.steps==n+1, "alarm enclosure coverage")
        result.update(t_alarm_lo=r.t-dt,t_alarm_hi=r.t)
        at_end=F(max(r.y[0]),ONE)
        lower,higher=r.last_band
        # Monotone restart permits every state at the first threshold hit.
        r.y = higher[:3]+lower[3:] if upper else lower[:3]+higher[3:]
        r.top = max(r.top,max(r.y[0]))
        st.update(T_sweep=sw["T_sweep"],U_sweep=sw["gas_heat"]*sw["flush"])
        dt = sw["dt"]
        if upper:
            result["T_before_max"]=before
            st["pump"]=sw["flush"]
            to(r.t+sw["duration"])
            result["T_end_max"]=F(max(r.y[0]),ONE)
        else:
            result["T_alarm_min"]=at_end
            st.update(vent=sw["flush"],pump=F(0))
            end = r.t+sw["duration"]
    else:
        if upper:
            to(sc["air"]["lock"]+dt)
            normal_peak=F(r.top,ONE)
        to(sc["cross_sample"])
        if upper:
            return {"T_unswept_max":normal_peak,"T_mean_max": F(r.avg,ONE*r.M)},r.steps
        result.update(t_cross=r.t,T_cross_min=F(max(r.y[0]),ONE))
        sw = sc
    if upper:
        result.update(D_max=F(max(r.loss),ONE),T_peak_max=F(r.top,ONE))
    else:
        to(sw["lock"])
        j,d = sustain(r,st,sc,sw["dwell"])
        need(r.t+sw["dwell"]<=end,"loss horizon")
        result.update(t_loss=r.t+sw["dwell"],D_min=d,zone=j,T_peak_min=F(r.y[0][j],ONE))
    return result,r.steps


def hot_check(b, key, mode):
    sc,lim = b["scenario"],b["limits"]
    c = b["claims"][key]
    m,steps = memo(hot_solve,b["physics"],b["zones"],sc,lim,mode)
    need(set(c)==set(m), "hot fields")
    for k,v in m.items():
        if k.startswith("t_") or k=="zone":
            need(c[k]==v,key+" "+k)
        else:
            tol = (F(1) if mode=="cliff" else F(1,4)) if k.startswith("T_") else abs(v)/25
            bound(c[k],v,k.endswith("_max"),tol,key+" "+k)
    if "D_max" in c:
        need(c["T_peak_max"]<lim["T_safe"] and c["D_max"]<lim["D_cycle"],"safety verdict")
        need(10000*c["D_max"] < F(1,5), "lifetime")
    if "D_min" in c:
        need(c["T_peak_min"]>lim["T_runaway"] and c["D_min"]>=lim["D_runaway"],"runaway verdict")
        if "t_cross" in c:
            need(c["T_cross_min"]>lim["T_runaway"] and c["t_cross"]<=c["t_loss"],"crossing")
    return steps


def cert1(b):
    s,l,c = b["scenario"],b["limits"],b["claims"]
    paths = dict(lumped="lumped", coupled="runaway", coupled_mean="mean",
                 air_sweep="air",inert_sweep="inert",purged="purged")
    need(set(c)==set(paths),"hot claims")
    need(all(s["air"][k]==s["inert"][k] for k in ("flush","gas_heat","T_sweep")), "quench matched")
    steps = sum(hot_check(b,k,v) for k,v in paths.items())
    need(max(c["lumped"]["T_peak_max"],c["coupled_mean"]["T_mean_max"])<l["T_mean"],"bed mean")
    need(c["coupled_mean"]["T_unswept_max"]<l["T_safe"],"unswept comparison")
    i,a = c["inert_sweep"],c["air_sweep"]
    need(i["T_before_max"]<l["T_alarm"]<=a["T_alarm_min"] and i["T_end_max"]<l["T_alarm"],"alarm crossing")
    return steps


def cert2(b):
    s,c = b["scenario"],b["claims"]
    a,h = s["leak_safe"],s["leak_runaway"]
    need(set(c)=={"safe","runaway","relative_width"}, "cliff claims")
    need(0<a<h and (h-a)*256<=a and c["relative_width"]==(h-a)/h, "bracket width")
    steps = hot_check(b,"safe","safe")+hot_check(b,"runaway","cliff")
    need(c["safe"]["t_end"]==c["runaway"]["t_loss"]==s["hold"]+s["ramp"],"common horizon")
    return steps


def loaded(ph, z, s, T, RH):
    bed = Bed(ph, z)
    st = {"xw": (ONE << 20, ONE << 20), "cap": con(RH), "bp": con(ph["b_CO2"] * s["p_CO2_air"])}
    t = con(T)
    w = bed.water(st, t)[0]
    q = bed.carbon(st, t, w)[0]
    # Integrate the linear chord in humidity against the kinetic kernel.
    t_ads = s["ads_time"]*s["ads_k"]
    r = F(exp_iv(-t_ads)[1],1<<48)
    base = bed.carbon(st,t,(0,0))[0][0]
    need(1-(1+t_ads)*r>0 and q[0]>=base, "adsorption chord")
    cmin = (base*t_ads*r + q[0]*(1-(1+t_ads)*r))/ONE
    return (cmin,F(q[1],ONE)),(F(w[0],ONE)*(1-r),F(w[1],ONE))


def evolve(ph,z,s,i,j):
    # Enclose the union of both leak slabs, then tighten the flow ledger
    # separately for each subinterval. All inputs here are physical data.
    RH,T = tuple(s["RH"][i:i+2]),tuple(s["T_amb"][j:j+2])
    qc,qw = loaded(ph,z,s,T,RH)
    lk = s["leak"][0],s["leak"][-1]
    pa = (ph["p_O2_air"],)*2
    base = {"leak":lk, "pump":s["pump"], "k_H2O":s["k_hot"]}
    hot = dict(base,x_cap=RH,p_CO2=s["p_CO2_des"],p_H2O=s["p_H2O_des"],k_CO2=s["k_hot"])
    b = Tube2(ph,z,T,pa,qc,qw)
    b.integrate(dict(hot,T_wall=s["base"]["T_wall"]),s["base"]["hold"],s["dt"])
    g = s["staged"]
    pw = s["p_H2O_purge"][j]*g["purge_rh_factor"][i]
    r = Tube2(ph,z,T,pa,qc,qw)
    r.integrate(dict(base,T_wall=T,x_cap=s["x_cap_purge"],p_CO2=s["p_CO2_purge"],p_H2O=pw,
                     k_CO2=s["k_cold_CO2"],k_H2O=s["k_cold_H2O"]),g["purge"][i],s["dt"])
    cold,tc = r.x, F(r.top,ONE)
    hot["x_cap"] = s["x_cap_staged"]
    r.integrate(dict(hot,T_wall=g["T_wall"][j]),g["hold"],s["dt"])
    exit_box = r.x
    r.integrate(dict(hot,T_wall=T,k_CO2=F(0),k_H2O=F(0)),g["cool"],s["dt"])
    # Carryover after cooling is inside the next adsorption initial box.
    need(max(y for _,y in exit_box[3])<=qc[0]*ONE and max(y for _,y in exit_box[4])<=qw[0]*ONE,"adsorption reset")
    need(qc[0]>b.mean(3)[1] and qw[0]>b.mean(4)[1] and min(x for x,_ in b.x[0])>T[1]*ONE,"baseline signs")
    return qc,qw,pw,(b.mean(0)[0],b.mean(3)[0],b.mean(4)[1]),cold,tc,exit_box,r.x,F(r.top,ONE),b.steps+r.steps


def saturation(ph,t,high):
    h = ph["dH_H2O"]*1000/RG
    v = exp_iv(h*(1/(ZK+ph["T_ref_iso"])-1/(ZK+t)))
    return ph["p_sat_ref"]*F(v[high],1<<48)


def cell(ph,z,s,i,j,k):
    T = s["T_amb"][j:j+2]
    lo,hi = s["leak"][k:k+2]
    need(s["leak"][0]<=lo<hi<=s["leak"][-1],"leak subset")
    qc,qw,pw,(tb,cb,wb),cold,tc,hot,opened,peak,_ = memo(evolve,ph,z,s,i,j)
    g = s["staged"]
    hc,hw,C,cw = ph["dH_CO2"]*1000,ph["dH_H2O"]*1000,ph["C_dry"],ph["c_water"]
    unit = 1/ph["M_CO2"]/10**6
    lp,el,ep = ln_iv(s["p_product"]/s["p_CO2_des"]),s["elec_factor"],s["eta_pump"]
    heat = ((C+cw*qw[0])*(tb-T[1])+ph["C_shell"]*(s["base"]["T_wall"]-T[1])+hw*(qw[0]-wb))
    bt = (hc+heat/(qc[1]-cb))*unit
    be = bt+el*unit*(RG*(ZK+T[0])*lp[0]/ep+s["blower"])
    eta = g["eta_rec"]
    solid = dn = excess = F(0)
    M = len(z["U"])
    # Only recover the smaller of dry heat-up and available cooldown.
    for a in range(M):
        start,end,finish = F(cold[0][a][0],ONE),F(hot[0][a][1],ONE),F(opened[0][a][1],ONE)
        need(end>start and hot[0][a][0]>max(opened[0][a][1],cold[0][a][1]),"sensible signs")
        solid += (C+cw*F(cold[4][a][1],ONE))*(end-start)-eta*C*min(end-start,end-finish)
        dn += min(qc[0],F(cold[3][a][0],ONE))-F(hot[3][a][1],ONE)
        excess += max(F(0),F(cold[3][a][1],ONE)-qc[0])
    dn /= M
    need(dn>0, "net product")
    tau = g["purge"][i]
    approach = 1-F(exp_iv(-tau*s["k_cold_CO2"])[0],1<<48)
    debit = min(excess/M,approach*(ph["q_CO2_max"]*(1+ph["omega_hum"])-qc[0]))
    def mean(box,side):
        return F(sum(x[side] for x in box[4]),ONE*M)
    shed = qw[1]-mean(cold,0)
    latent = hw*(mean(cold,1)-mean(hot,0))
    shell = ph["C_shell"]*(g["T_wall"][j]-T[0])*(1-eta)
    sth = (hc*(dn+debit)+solid/M+shell+latent)*unit/dn
    void = s["p_total"]/ph["alpha_gas"]
    air = sum(z["leak_weight"])*hi*void/M
    ps = saturation(ph,T[1],1)
    rt = RG*(ZK+T[1])
    air_log = ln_iv(s["p_total"]/min(s["p_CO2_des"],s["p_CO2_purge"]))[1]
    work = s["blower"]+rt/ep/dn*((dn+debit)*lp[1]+shed*ln_iv(ps/pw)[1]
                                   +(air*(tau+g["hold"]+g["cool"])+void)*air_log)
    se = sth+el*work*unit
    a = max(z["leak_weight"])*hi
    air_left = void*(a/(a+s["pump"])+F(exp_iv(-s["pump"]*tau)[1],1<<48))
    oxy = ph["p_O2_air"]
    act = exp_iv(ph["E_site"]/RG*(1/(ZK+ph["T_ref_ox"])-1/(ZK+T[1])))[1]
    dose = s["ads_time"]*ph["k_site"]*oxy*F(act,1<<48)/((ph["K_O2"]+oxy)*ph["N_site"])
    need(shed>0 and qw[0]>mean(cold,1) and mean(cold,0)>mean(hot,1),"water signs")
    return {"base_th_min":(bt,0),"staged_th_max":(sth,1),"saving_th_min":(1-sth/bt,0),
            "base_eq_min":(be,0),"staged_eq_max":(se,1),"saving_eq_min":(1-se/be,0),
            "yield_min":(dn,0),"purity_min":(dn/(dn+air*g["hold"]+air_left),0),
            "T_peak_max":(peak,1),"D_max":(F(max(x[1] for x in opened[2]),ONE)+dose,1),
            "T_open_max":(F(max(x[1] for x in opened[0]),ONE),1),
            "T_purge_min":(F(min(x[0] for x in cold[0]),ONE),0),
            "O2_preheat_max":(F(max(x[1] for x in cold[1]),ONE),1),
            "water_shed":(1-mean(cold,1)/qw[0],0),"elec_max":(work*unit,1),
            "cold_latent_max":(hw*shed*unit/dn,1),"hot_water_min":(mean(cold,0)-mean(hot,1),0)}


TOL3 = {"T_peak_max": F(5), "T_open_max": F(1), "T_purge_min": F(1), "D_max": F(1, 80000000),
        "O2_preheat_max": F(1, 100), "elec_max": F(1, 10), "yield_min": F(1, 20), "purity_min": F(1, 200),
        "water_shed": F(1, 30), "saving_th_min": F(1, 20), "saving_eq_min": F(1, 20)}


def cover(edges, a, b, what):
    need(edges[0] == a and edges[-1] == b and all(x < y for x, y in zip(edges, edges[1:])), what + ": partition")


BOX = {"RH": (F(3, 10), F(3, 4)), "T_amb": (F(12), F(32)), "leak": (F(0), F(1, 50000))}


def cert3(b):
    ph, z, s, l, c = b["physics"], b["zones"], b["scenario"], b["limits"], b["claims"]
    vol = F(1)
    for k, (x, y) in BOX.items():
        cover(s[k], x, y, k)
        vol *= y - x
    want = [[i, j, k] for i in range(len(s["RH"]) - 1) for j in range(len(s["T_amb"]) - 1) for k in range(len(s["leak"]) - 1)]
    need([r["cell"] for r in c["cells"]] == want, "cell list")
    got = sum((s["RH"][i + 1] - s["RH"][i]) * (s["T_amb"][j + 1] - s["T_amb"][j]) * (s["leak"][k + 1] - s["leak"][k]) for i, j, k in want)
    need(got == vol == F(9,50000), "volume")
    need(set(c)=={"cells","saving_th_min","saving_th_best","saving_eq_min","D_max",
                  "T_peak_max","purity_min","yield_min"}, "climate claims")
    # Cancel each interior face against its neighbour, including both
    # tangential spans. An equal-volume substitution cannot pass this test.
    faces = {}
    for cell_id in want:
        spans = tuple(tuple(s[k][i:i+2]) for k,i in zip(BOX,cell_id))
        for axis, pair in enumerate(spans):
            for side, at in enumerate(pair):
                face = (axis,at,spans[:axis]+spans[axis+1:])
                faces.setdefault(face,[]).append(side)
    matched = 0
    for (axis,x,_),sides in faces.items():
        outer = tuple(BOX.values())[axis]
        if x in outer:
            need(sides==[outer.index(x)],"boundary face")
        else:
            need(sorted(sides)==[0,1],"adjacency")
            matched += 1
    need(matched==105,"face count")
    g = s["staged"]
    need(0 <= g["eta_rec"] == g["hx_eff"] * g["stores"] / (g["stores"] + 1) and g["hx_eff"] < 1, "heat recovery limit")
    # cheap verdicts first
    for r in c["cells"]:
        need(r["T_peak_max"] < l["T_safe"] and r["D_max"] < l["D_cycle"] and 10000*r["D_max"] < F(1,5), "cell safety")
        need(r["purity_min"] >= l["purity"] and r["yield_min"] >= l["dn_min"], "cell product")
        need(r["saving_th_min"] >= F(1, 4) and r["saving_eq_min"] > 0, "cell saving")
        need(4*r["staged_th_max"] <= 3*r["base_th_min"], "cell order")
        need(0<r["water_shed"]<1 and r["hot_water_min"]>0 and r["cold_latent_max"]>0,"latent heat")
    for k, f in (("saving_th_min", min), ("saving_eq_min", min), ("purity_min", min), ("yield_min", min), ("D_max", max), ("T_peak_max", max)):
        need(c[k] == f(r[k] for r in c["cells"]), "summary " + k)
    need(c["saving_th_best"] == max(r["saving_th_min"] for r in c["cells"]), "summary best")
    for r in c["cells"]:
        m = memo(cell, ph, z, s, *r["cell"])
        need(set(m) == set(r) - {"cell"}, "cell fields")
        for k, (v, u) in m.items():
            bound(r[k], v, bool(u), TOL3.get(k, F(2, 5)), "cell %s %s" % (r["cell"], k))


    return sum(memo(evolve,ph,z,s,i,j)[-1] for i,j,k in want if k==0)


def floor_cell(ph,z,s,i,j):
    # A design is indexed by its hottest wall/zone and its fixed hot CO2
    # pressure. Prove the scheduled cycle belongs to the comparison class.
    d = s["design"]
    raw = {k:v for k,v in s.items() if k!="design"}
    qc,qw,pw,_,cold,tc,hot,_,peak,_ = memo(evolve,ph,z,raw,i,j)
    ta,tb = s["T_amb"][j:j+2]
    low,high,n = d["T_des"]
    wall = s["staged"]["T_wall"][j]
    need(low<=wall<=max(peak,wall)<=high and min(wall,F(min(a for a,_ in hot[0]),ONE))
         >=max(peak,wall)-d["hot_approach"],"temperature approach")
    need(max(b for _,b in cold[0])<=(ta+d["cold_approach"])*ONE,"cold approach")
    need(d["p_des"][0]<=s["p_CO2_des"]<=d["p_des"][-1],"pressure membership")
    need(s["staged"]["eta_rec"]<=d["recup_max"]<1,"recuperation membership")
    ca,ha = d["cold_activity_min"],d["hot_activity_max"]
    need(pw>=ca*saturation(ph,tc,1) and s["x_cap_purge"]>=ca>ha>=s["x_cap_staged"],"humidity envelope")
    need(s["staged"]["hold"]*s["k_hot"]>=d["contact_min"]>0,"hot contact")
    def uptake(x):
        z = ph["gab_K"]*x
        need(0<z<1,"water domain")
        return ph["gab_qm"]/(1-z)/(1+(1-z)/(ph["gab_c"]*z))
    wet = min(qw[0],uptake(ca))
    released = (wet-uptake(ha))*(1-F(exp_iv(-d["contact_min"])[1],1<<48))
    need(released>0,"unavoidable latent load")
    rt = RG*(ta+ZK)
    rev = rt*ln_iv(s["p_product"]/s["p_CO2_air"])[0]
    need(s["blower"]>=RG*(tb+ZK)*ln_iv(s["p_product"]/s["p_CO2_air"])[1],"work budget")
    need(saturation(ph,ta,0)*s["RH"][i]>=pw, "purge pressure")
    cold_min = s["elec_factor"]*rt*ln_iv(1/s["RH"][i+1])[0]/s["eta_pump"]
    keep = 1-d["recup_max"]
    needed = []
    cuts = [low+(high-low)*k/n for k in range(int(n)+1)]
    cover(cuts,low,high,"design edges")
    area = 0
    for a,b in zip(cuts,cuts[1:]):
        shell = a-d["hot_approach"]-tb
        swing = shell-d["cold_approach"]
        need(swing>0, "necessary sensible swing")
        sens = keep*(ph["C_shell"]*shell + ph["C_dry"]*swing) + ph["c_water"]*wet*swing
        h = ph["dH_CO2"]*1000
        k = h/RG*(1/(ZK+b)-1/(ZK+ph["T_ref_iso"]))
        affinity = ph["b_CO2"]*F(exp_iv(k)[0],1<<48)
        # Minimise the linear water ledger over the two endpoints of
        # [wet, air loading]. Above that interval hot duty only increases.
        all_hot = (qw[0]-uptake(ha))*(1-F(exp_iv(-d["contact_min"])[1],1<<48))
        mixed = released*ph["dH_H2O"]*1000+(qw[0]-wet)*cold_min
        retained = all_hot*ph["dH_H2O"]*1000+(qw[0]-wet)*ph["c_water"]*swing
        water_charge = min(mixed,retained)
        need(water_charge>0, "water floor")
        for p,q in zip(d["p_des"],d["p_des"][1:]):
            area += (q-p)*(b-a)
            # Net release in a zone is at most max(0, q_ads - q_eq_min)
            # even if its cold loading starts below equilibrium.
            cap = qc[1]-ph["q_CO2_max"]/(1+1/(affinity*p))
            if cap<=0:
                continue
            pump = rt*ln_iv(s["p_product"]/q)[0]/s["eta_pump"]
            required = max(rev,s["blower"]+pump)*s["elec_factor"]
            needed.append(h+required+(sens+water_charge)/cap)
    need(area==(high-low)*(d["p_des"][-1]-d["p_des"][0]) and needed,"design coverage")
    unit = 1/(10**6*ph["M_CO2"])
    return min(needed)*unit,rev*unit


def cert4(b):
    ph,z,s,c = b["physics"],b["zones"],b["scenario"],b["claims"]
    need(set(c)=={"cells","floor_min","gap_ratio_min","gap_ratio_max","gap_max","staged_eq_max"},"floor claims")
    cover(s["design"]["T_des"][:2],F(70),F(110),"design temperature")
    cover(s["design"]["p_des"],F(3,2),F(100),"design pressure")
    n = s["design"]["T_des"][2]
    need(n.denominator==1 and n>0,"design count")
    for k,(x,y) in BOX.items():
        cover(s[k],x,y,k)
    grid = [[i,j] for i in range(len(s["RH"])-1) for j in range(len(s["T_amb"])-1)]
    need([r["cell"] for r in c["cells"]]==grid,"floor grid")
    nl = len(s["leak"])-1
    need(len(c["staged_eq_max"])==nl*len(grid),"staged list")
    need(c["floor_min"]==min(r["floor_min"] for r in c["cells"])>0,"floor summary")
    ratios, excess = [], []
    raw = {k:v for k,v in s.items() if k!="design"}
    for pos,r in enumerate(c["cells"]):
        need(set(r)=={"cell","floor_min","separation_work_min"},"floor fields")
        f,w = memo(floor_cell,ph,z,s,*r["cell"])
        bound(r["floor_min"],f,False,F(3,1000),"floor")
        bound(r["separation_work_min"],w,False,F(1,5000),"separation work")
        need(r["floor_min"]>s["elec_factor"]*w,"work order")
        for k in range(nl):
            v = c["staged_eq_max"][nl*pos+k]
            m = memo(cell,ph,z,raw,*r["cell"],k)["staged_eq_max"][0]
            bound(v,m,True,F(1,5),"staged energy")
            ratios.append(v/r["floor_min"])
            excess.append(v-r["floor_min"])
    need(c["gap_max"]==max(excess),"absolute gap")
    need(c["gap_ratio_max"]==max(ratios) and c["gap_ratio_min"]==min(ratios)>1,"gap arithmetic")
    return int(n)*len(grid)*(len(s["design"]["p_des"])-1)


CHECK = dict(zip(NAMES, (cert1, cert2, cert3, cert4)))


def seal(body):
    return hashlib.sha256(json.dumps(body, sort_keys=True, separators=(",", ":")).encode()).hexdigest()



def param_digest(cert):
    return seal({k: cert.get(k) for k in ("physics", "zones", "limits", "scenario")})


# Only the problem is fixed here. No answer digests enter unpinned verification.
PROBLEM = dict(zip(NAMES, (
    "50c75e34746fdb110c5b686f4e9111466f02936b50ad10d84a6dbed065dfe041",
    "4f93d92abc8d9e5f0b52adc70a1914dac47753735d2003bba85f14940b215a88",
    "53839df7aa1173753643b476814ccd47b3709e18a22188daabc8a998351d9daa",
    "8c5053b23f37b1cd9766c1e50bc9e32d534e72fc165291558287dbe8e978c03f",
)))


def claim_types(x,key=""):
    if type(x) is dict:
        for k,v in x.items():
            claim_types(v,k)
    elif type(x) is list:
        for v in x:
            claim_types(v,key)
    elif key in ("zone","cell"):
        need(type(x) is int, "integer index")
    else:
        need(type(x) is str and 0<len(x)<=80 and all(ch in "0123456789-/" for ch in x)
             and str(F(x))==x, "canonical rational")


def inspect(cert,pins,params):
    need(type(cert) is dict and type(cert.get("name")) is str and cert["name"] in CHECK,"name")
    name = cert["name"]
    body = {k:v for k,v in cert.items() if k!="sha256"}
    need(set(body)=={"name","physics","zones","limits","scenario","claims"},"schema")
    need(seal(body)==cert.get("sha256"),"digest")
    if pins is not None:
        need(pins.get(name)==cert["sha256"],"pinned digest")
    need((params is None or params==PROBLEM) and param_digest(cert)==PROBLEM[name],"problem statement changed")
    claim_types(body["claims"])
    return parse(body)


def verify(cert,pins=None,params=None):
    """Optional answer pins. Both modes verify the same physical problem."""
    try:
        data = inspect(cert,pins,params)
        return CHECK[data["name"]](data)
    except (KeyError,TypeError,IndexError,ValueError,ArithmeticError,AttributeError,RecursionError) as e:
        raise Reject("malformed: "+repr(e)) from e


def warm_job(a):
    fn, args = a
    try:
        return frozen(args), fn.__name__, (True, fn(*args))
    except (Reject, ZeroDivisionError) as e:
        return frozen(args), fn.__name__, (False, repr(e))


def warm(certs, workers=14):
    """Fill the recomputation cache in parallel."""
    jobs = []
    b1, b2, b3 = (parse(certs[n]) for n in NAMES[:3])
    p, z, l = b1["physics"], b1["zones"], b1["limits"]
    s = b1["scenario"]
    for mode in ("cliff","safe","runaway","inert","purged","air","mean","lumped"):
        jobs.append((hot_solve,(p,z,b2["scenario"] if mode in ("cliff","safe") else s,l,mode)))
    s = b3["scenario"]
    jobs += [(evolve,(p,z,s,i,j)) for i in range(len(s["RH"])-1) for j in range(len(s["T_amb"])-1)]
    with multiprocessing.get_context("fork").Pool(workers) as pool:
        for k, n, v in pool.imap_unordered(warm_job, jobs, chunksize=1):
            _MEMO[(n, k)] = v


def unique(pairs):
    out = dict(pairs)
    need(len(out)==len(pairs),"duplicate JSON key")
    return out


def forbidden(token):
    raise Reject("inexact token "+token)


def decode(raw):
    return json.loads(raw,parse_float=forbidden,parse_constant=forbidden,object_pairs_hook=unique)


def read(folder,name):
    with open(os.path.join(folder,name+".json"),encoding="utf-8") as f:
        return decode(f.read())


def load(folder):
    return {n:read(folder,n) for n in NAMES}


def load_pins(folder):
    pins = read(folder,"PINS")
    need(set(pins)=={"certs","params"} and set(pins["certs"])==set(NAMES) and pins["params"]==PROBLEM,"pin schema")
    return pins


def links(certs):
    for name in NAMES:
        need(certs[name]["name"]==name,"filename")
    three,four = (certs[n] for n in NAMES[2:])
    need(three["scenario"]=={k:v for k,v in four["scenario"].items() if k!="design"},"design link")
    need([r["staged_eq_max"] for r in three["claims"]["cells"]]==four["claims"]["staged_eq_max"],"energy link")


def audit(certs,pins):
    for n in NAMES:
        inspect(certs[n],pins["certs"],pins["params"])
    links(certs)
    warm(certs)
    counts = []
    for n in NAMES:
        counts.append(verify(certs[n],pins["certs"],pins["params"]))
        print("ACCEPT",n,certs[n]["sha256"][:16],counts[-1])
    print("continuous steps",sum(counts[:3]),"design boxes",counts[3],"climate cells",50,"internal faces",105)
    return counts


def main():
    folder = os.path.join(os.path.dirname(os.path.abspath(__file__)),"certs")
    try:
        audit(load(folder),load_pins(folder))
    except (Reject,ValueError,ArithmeticError,KeyError,TypeError,OSError,RecursionError) as e:
        print("REJECT",e)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
