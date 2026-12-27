"""Exact-rational multi-zone TVSA direct-air-capture engine.

Every number is an int or a fractions.Fraction. Trajectories are enclosed by a
Mueller-type differential-inequality tube with outward-rounded integer
arithmetic, so the bounds hold for the continuous-time ODE, not for a
discretisation of it. See README.md for the model and the proof obligations.
"""
import os
from functools import lru_cache
from fractions import Fraction as Q
from hashlib import sha256
import json
import multiprocessing

SB = 40            # state fixed-point bits
S = 1 << SB
CB = 48            # rate-coefficient fixed-point bits
TB = 40            # table bits
TS = 1 << TB
GRID = 32          # Arrhenius table nodes per kelvin
RGAS = Q(8314, 1000)
KELV = Q(27315, 100)


class EngineError(Exception):
    pass


def fl(x):
    return x.numerator // x.denominator


def ce(x):
    return -((-x.numerator) // x.denominator)


def exp_fixed(x):
    """Outward enclosure of exp(x) * 2^TB by halving and Taylor."""
    x = Q(x)
    if x == 0:
        return TS, TS
    if x < 0:
        # reciprocal of a positive-argument enclosure
        lo, hi = _exp_pos(-x)
        w = 1 << 200
        return (w * TS) // hi, -((-w * TS) // lo)
    lo, hi = _exp_pos(x)
    return (lo * TS) >> 200, -((-hi * TS) >> 200)


def _exp_pos(x):
    """Enclosure of exp(x), x>0, scaled by 2^200."""
    p = 200
    k = 0
    while x > Q(1 << k, 16):
        k += 1
    y = x / (1 << k)
    a, b = fl(y * (1 << p)), ce(y * (1 << p))
    slo = shi = tlo = thi = 1 << p
    n = 24
    for i in range(1, n + 1):
        tlo = (tlo * a >> p) // i
        thi = cdiv(thi * b, i << p)
        slo += tlo
        shi += thi
    shi += thi  # y <= 1/16: geometric tail is below the last kept term
    for _ in range(k):
        slo = slo * slo >> p
        shi = -((-shi * shi) >> p)
    return slo, shi


class Arr:
    """Certified envelopes of exp(sgn * (E/R) * (1/T0 - 1/T)); convex on range."""

    def __init__(self, energy, t0, sgn):
        self.er = Q(energy) / RGAS
        self.i0 = 1 / (KELV + t0)
        self.sgn = sgn
        self.lo = {}
        self.hi = {}
        if sgn > 0 and not self.er > 2 * (KELV + 460):
            raise EngineError("convexity domain")

    def node(self, i):
        if i not in self.lo:
            if not -1280 <= i <= 460 * GRID:
                raise EngineError("temperature table range")
            x = self.sgn * self.er * (self.i0 - 1 / (KELV + Q(i, GRID)))
            self.lo[i], self.hi[i] = exp_fixed(x)
        return self.lo[i], self.hi[i]

    def bounds(self, t, want_hi):
        """Bound at fixed-point temperature t (scale S)."""
        g = t * GRID
        i = g >> SB
        s = g - (i << SB)
        a_lo, a_hi = self.node(i)
        b_lo, b_hi = self.node(i + 1)
        if want_hi:            # chord lies above a convex function
            return a_hi + -((-(b_hi - a_hi) * s) >> SB)
        if self.sgn > 0:       # extended left chord lies below
            c_lo, c_hi = self.node(i - 1)
            return a_lo + ((a_lo - c_hi) * s >> SB)
        c_lo, c_hi = self.node(i + 2)
        return b_lo + ((b_lo - c_hi) * (S - s) >> SB)


_ARR = {}


def arr(energy, t0, sgn):
    key = (energy, t0, sgn)
    if key not in _ARR:
        _ARR[key] = Arr(energy, t0, sgn)
    return _ARR[key]


def mlo(cl, ch, v):
    return ((cl if v >= 0 else ch) * v) >> CB


def mhi(cl, ch, v):
    return -((-(ch if v >= 0 else cl) * v) >> CB)


def iv(x):
    return (Q(x[0]), Q(x[1])) if isinstance(x, (list, tuple)) else (Q(x), Q(x))


def im(a, b, sh):
    """Outward-rounded interval product with right shift."""
    p, q, r, t = a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]
    return min(p, q, r, t) >> sh, -((-max(p, q, r, t)) >> sh)


def cdiv(a, b):
    return -((-a) // b)


class Tube:
    """Interval tube for one contactor. phys holds Fractions."""

    def __init__(self, phys, zones):
        self.ph = phys
        self.M = len(zones["U"])
        self.U = [Q(u) for u in zones["U"]]
        self.w = [Q(u) for u in zones["leak_weight"]]
        self.G = Q(zones["G"])
        self.Gp = Q(zones["Gp"])
        self.aa = arr(phys["E_stab"], phys["T_ref_ox"], 1)
        self.ad = arr(phys["E_site"], phys["T_ref_ox"], 1)
        self.bc = arr(phys["dH_CO2"] * 1000, phys["T_ref_iso"], -1)
        self.ps = arr(phys["dH_H2O"] * 1000, phys["T_ref_iso"], 1)
        self.steps = 0

    def start(self, box):
        """box: dict var -> (lo, hi) or list of per-zone pairs."""
        self.x = []
        self.guess = None
        for v in ("T", "p", "L", "qc", "qw"):
            b = box[v]
            if not isinstance(b[0], (list, tuple)):
                b = [b] * self.M
            self.x.append(([fl(Q(z[0]) * S) for z in b], [ce(Q(z[1]) * S) for z in b]))
        self.peak = list(self.x[0][1])
        self.peak_lo = list(self.x[0][0])
        self.mean_peak = sum(self.x[0][1])
        self.t = Q(0)

    def prep(self, st):
        ph = self.ph
        dt = Q(st["dt"])
        k = 1 << CB

        def pair(a, b=None):
            b = a if b is None else b
            return fl(a * dt * k), ce(b * dt * k)
        us = iv(st.get("U_scale", 1))
        lam = iv(st["leak"])
        c = {}
        c["U"] = [pair(u * us[0], u * us[1]) for u in self.U]
        c["G"] = pair(self.G)
        c["Us"] = pair(Q(st.get("U_sweep", 0)))
        vent = Q(st.get("vent", 0))
        c["lam"] = [pair(w * lam[0] + vent, w * lam[1] + vent) for w in self.w]
        c["kap"] = pair(Q(st["pump"]))
        c["Gp"] = pair(self.Gp)
        hx = ph["dH_ox"] * 1000
        # k_ref values are mol O2/(kg s) at T_ref_ox; table value has scale TS
        c["hA"] = pair(hx * ph["k_stab"])
        c["hD"] = pair(hx * ph["k_site"])
        c["cA"] = pair(ph["alpha_gas"] * ph["k_stab"])
        c["cD"] = pair(ph["alpha_gas"] * ph["k_site"])
        c["dD"] = pair(ph["k_site"] / ph["N_site"])
        c["kc"] = pair(Q(st["k_CO2"]))
        c["kw"] = pair(Q(st["k_H2O"]))
        c["Hc"] = pair(ph["dH_CO2"] * 1000 * Q(st["k_CO2"]))
        c["Hw"] = pair(ph["dH_H2O"] * 1000 * Q(st["k_H2O"]))
        tw = iv(st["T_wall"])
        ts = iv(st.get("T_sweep", 0))
        c["Tw"] = (fl(tw[0] * S), ce(tw[1] * S))
        c["Ts"] = (fl(ts[0] * S), ce(ts[1] * S))
        c["pa"] = (fl(ph["p_O2_air"] * S), ce(ph["p_O2_air"] * S))
        c["KO"] = (fl(ph["K_O2"] * S), ce(ph["K_O2"] * S))
        bp = ph["b_CO2"] * Q(st["p_CO2"])
        c["bp"] = (fl(bp * S), ce(bp * S))
        pw = iv(st["p_H2O"])
        c["xw"] = (fl(pw[0] / ph["p_sat_ref"] * S), ce(pw[1] / ph["p_sat_ref"] * S))
        xc = iv(st["x_cap"])
        c["xc"] = (fl(xc[0] * S), ce(xc[1] * S))
        c["qm"] = (fl(ph["q_CO2_max"] * S), ce(ph["q_CO2_max"] * S))
        c["om"] = (fl(ph["omega_hum"] * S), ce(ph["omega_hum"] * S))
        c["qh"] = (fl(ph["q_half_hum"] * S), ce(ph["q_half_hum"] * S))
        c["Kg"] = (fl(ph["gab_K"] * S), ce(ph["gab_K"] * S))
        c["cg"] = (fl(ph["gab_c"] * S), ce(ph["gab_c"] * S))
        c["mg"] = (fl(ph["gab_qm"] * S), ce(ph["gab_qm"] * S))
        c["Cd"] = (fl(ph["C_dry"] * S), ce(ph["C_dry"] * S))
        return c

    def qw_eq(self, c, T, hi):
        """GAB uptake at temperature T; decreasing in T."""
        f = 1 if hi else 0
        ps = self.ps.bounds(T, not hi)
        if hi:
            x = min(-((-c["xw"][1] * TS) // ps), c["xc"][1])
            y = -((-x * c["Kg"][1]) >> SB)
            if y >= S:
                raise EngineError("GAB domain")
            num = -((-c["cg"][1] * y) >> SB)
        else:
            x = min((c["xw"][0] * TS) // ps, c["xc"][0])
            y = x * c["Kg"][0] >> SB
            num = c["cg"][0] * y >> SB
        # c*y / ((1-y) * (1 + (c-1) y)) increases in both y and c
        den = (S - y) * (S - y + num)
        if hi:
            return -((-c["mg"][1] * num * S) // den)
        return c["mg"][f] * num * S // den

    def qc_eq(self, c, T, qw, hi):
        """Humidity-enhanced Langmuir uptake; decreasing in T, increasing in q_w."""
        b = self.bc.bounds(T, hi)
        if hi:
            z = -((-c["bp"][1] * b) >> TB)
            th = -((-z * S) // (S + z))
            en = S - ((-c["om"][1] * qw) // (qw + c["qh"][0]))
            return -((-(-((-c["qm"][1] * th) >> SB)) * en) >> SB)
        z = c["bp"][0] * b >> TB
        th = z * S // (S + z)
        en = S + c["om"][0] * qw // (qw + c["qh"][1])
        return (c["qm"][0] * th >> SB) * en >> SB

    def rates(self, c, a1, a2, b1, b2):
        """Increment bounds. a1..a2 is the band of each lower face over the
        step, b1..b2 the band of each upper face; [a1, b2] is the hull."""
        M = self.M
        Ta1, pa1, Da1, ca1, wa1 = a1
        Ta2, pa2, Da2, ca2, wa2 = a2
        Tb1, pb1, Db1, cb1, wb1 = b1
        Tb2, pb2, Db2, cb2, wb2 = b2
        il = [[0] * M for _ in range(5)]
        ih = [[0] * M for _ in range(5)]
        KOl, KOh = c["KO"]
        kcl, kch = c["kc"]
        kwl, kwh = c["kw"]
        Gl, Gh = c["G"]
        Pl, Ph = c["Gp"]
        kpl, kph = c["kap"]
        for j in range(M):
            L = j - 1 if j else 0
            R = j + 1 if j < M - 1 else j
            Aal = self.aa.bounds(Ta1[j], False)
            Aah = self.aa.bounds(Tb2[j], True)
            Adl = self.ad.bounds(Ta1[j], False)
            Adh = self.ad.bounds(Tb2[j], True)
            fl_ = pa1[j] * S // (pa1[j] + KOh)
            fh_ = -((-pb2[j] * S) // (pb2[j] + KOl))
            gl, gh = fl_, fh_
            # oxidation heat, J/kg per step, scale S
            hl = (c["hA"][0] * Aal + c["hD"][0] * Adl) * gl >> (CB + TB)
            hh = -((-(c["hA"][1] * Aah + c["hD"][1] * Adh) * gh) >> (CB + TB))
            # equilibrium loadings on faces and hull
            wT_l = self.qw_eq(c, Ta2[j], False)
            wT_h = self.qw_eq(c, Tb1[j], True)
            wH_l = self.qw_eq(c, Tb2[j], False)
            wH_h = self.qw_eq(c, Ta1[j], True)
            cT_l = self.qc_eq(c, Ta2[j], wa1[j], False)
            cT_h = self.qc_eq(c, Tb1[j], wb2[j], True)
            cH_l = self.qc_eq(c, Tb2[j], wa1[j], False)
            cH_h = self.qc_eq(c, Ta1[j], wb2[j], True)
            # temperature
            t = Ta2[j]
            e = (mlo(*c["U"][j], c["Tw"][0] - t) + mlo(*c["Us"], c["Ts"][0] - t)
                 + mlo(Gl, Gh, (Ta1[L] - t if L != j else 0) + (Ta1[R] - t if R != j else 0))
                 + hl + mlo(*c["Hc"], cT_l - cb2[j]) + mlo(*c["Hw"], wT_l - wb2[j]))
            Cl, Ch = c["Cd"]
            il[0][j] = e * S // (Ch if e >= 0 else Cl)
            t = Tb1[j]
            e = (mhi(*c["U"][j], c["Tw"][1] - t) + mhi(*c["Us"], c["Ts"][1] - t)
                 + mhi(Gl, Gh, (Tb2[L] - t if L != j else 0) + (Tb2[R] - t if R != j else 0))
                 + hh + mhi(*c["Hc"], cT_h - ca1[j]) + mhi(*c["Hw"], wT_h - wa1[j]))
            ih[0][j] = -((-e * S) // (Cl if e >= 0 else Ch))
            # oxygen
            t = pa2[j]
            f = -((-t * S) // (t + KOl))
            cons = -((-(c["cA"][1] * Aah + c["cD"][1] * Adh) * f) >> (CB + TB))
            il[1][j] = (mlo(*c["lam"][j], c["pa"][0] - t) + mlo(kpl, kph, -t)
                        + mlo(Pl, Ph, (pa1[L] - t if L != j else 0) + (pa1[R] - t if R != j else 0)) - cons)
            t = pb1[j]
            f = t * S // (t + KOh)
            cons = (c["cA"][0] * Aal + c["cD"][0] * Adl) * f >> (CB + TB)
            ih[1][j] = (mhi(*c["lam"][j], c["pa"][1] - t) + mhi(kpl, kph, -t)
                        + mhi(Pl, Ph, (pb2[L] - t if L != j else 0) + (pb2[R] - t if R != j else 0)) - cons)
            # site loss
            il[2][j] = c["dD"][0] * Adl * fl_ >> (CB + TB)
            ih[2][j] = -((-c["dD"][1] * Adh * fh_) >> (CB + TB))
            # loadings
            il[3][j] = mlo(kcl, kch, cH_l - ca2[j])
            ih[3][j] = mhi(kcl, kch, cH_h - cb1[j])
            il[4][j] = mlo(kwl, kwh, wH_l - wa2[j])
            ih[4][j] = mhi(kwl, kwh, wH_h - wb1[j])
        return il, ih

    def step(self, c):
        M = self.M
        lo = [v[0] for v in self.x]
        hi = [v[1] for v in self.x]
        il, ih = self.guess if self.guess is not None else self.rates(c, lo, lo, hi, hi)
        pad = 2
        for _ in range(12):
            a1, a2, b1, b2 = [], [], [], []
            bl, bh = [], []
            for v in range(5):
                A1, A2, B1, B2, BL, BH = [], [], [], [], [], []
                for j in range(M):
                    x, y = lo[v][j], hi[v][j]
                    g, h = x + il[v][j], y + ih[v][j]
                    dl = (abs(il[v][j]) * pad >> 5) + 4096
                    dh = (abs(ih[v][j]) * pad >> 5) + 4096
                    BL.append((g - dl, g + dl))
                    BH.append((h - dh, h + dh))
                    p1, p2 = min(x, g - dl), max(x, g + dl)
                    q1, q2 = min(y, h - dh), max(y, h + dh)
                    if v:
                        p1 = max(p1, 0)
                    A1.append(p1)
                    A2.append(max(p2, 0))
                    B1.append(max(q1, 0))
                    B2.append(q2)
                a1.append(A1); a2.append(A2); b1.append(B1); b2.append(B2)
                bl.append(BL); bh.append(BH)
            jl, jh = self.rates(c, a1, a2, b1, b2)
            ok = True
            for v in range(5):
                for j in range(M):
                    if not (bl[v][j][0] <= lo[v][j] + jl[v][j] <= bl[v][j][1]
                            and bh[v][j][0] <= hi[v][j] + jh[v][j] <= bh[v][j][1]):
                        ok = False
            if ok:
                break
            il, ih = jl, jh
            pad *= 2
        else:
            raise EngineError("step enclosure did not close; reduce dt")
        nx = []
        for v in range(5):
            nl = [lo[v][j] + jl[v][j] for j in range(M)]
            nh = [hi[v][j] + jh[v][j] for j in range(M)]
            if v:
                nl = [max(z, 0) for z in nl]     # physical invariant region
            nx.append((nl, nh))
        for j in range(M):
            if any(low[j] > high[j] for low, high in nx):
                raise EngineError("crossed tube")
            self.peak[j] = max(self.peak[j], nx[0][1][j])   # faces are linear in time
            self.peak_lo[j] = max(self.peak_lo[j], nx[0][0][j])
        self.mean_peak = max(self.mean_peak, sum(nx[0][1]))
        self.x = nx
        self.guess = (jl, jh)
        self.steps += 1

    def refine(self):
        """Step subdivision exponent from the hottest certified upper face."""
        h = max(self.x[0][1]) >> SB
        for k, lim in enumerate((106, 116, 126, 136, 150, 170)):
            if h < lim:
                return k
        return 6

    def run(self, st, stop=None):
        """Advance one stage; stop(tube) may end it early. Returns True if stopped."""
        dt = Q(st["dt"])
        n = Q(st["duration"]) / dt
        if n.denominator != 1:
            raise EngineError("duration not a multiple of dt")
        coef = {}
        last = None
        for _ in range(int(n)):
            k = self.refine()
            left = Q(1)                      # fraction of this macro step to go
            while left:
                if k != last:
                    self.guess = None
                    last = k
                if k not in coef:
                    coef[k] = self.prep(dict(st, dt=dt / (1 << k)))
                try:
                    self.step(coef[k])
                    left -= Q(1, 1 << k)
                except EngineError:          # state untouched: halve and retry
                    k += 1
                    if k > 10:
                        raise
            self.t += dt
            if stop is not None and stop(self):
                return True
        return False

    def box(self):
        names = ("T", "p", "L", "qc", "qw")
        return {n: [(Q(a, S), Q(b, S)) for a, b in zip(*self.x[i])] for i, n in enumerate(names)}


class OneSided(Tube):
    """Sub-solution (hi=False) or super-solution (hi=True) of the cooperative
    form of the same ODE.  With z = T + beta*p the reaction cancels from z',
    and (T, z, -qc, -qw) is quasi-monotone whenever gate() is nonnegative,
    so each side propagates without reference to the other."""

    def __init__(self, phys, zones, hi):
        super().__init__(phys, zones)
        self.hi = hi
        self.K0 = (fl(KELV * S), ce(KELV * S))
        self.erA, self.erD, self.erW, self.erC = (
            (fl(a.er * S), ce(a.er * S)) for a in (self.aa, self.ad, self.ps, self.bc))
        self.beta = phys["dH_ox"] * 1000 / (phys["C_dry"] * phys["alpha_gas"])

    def start(self, point):
        """point: exact scalar initial values, equal in all zones."""
        rnd = ce if self.hi else fl
        anti = fl if self.hi else ce
        T0, p0 = Q(point["T"]), Q(point["p"])
        self.tmin = Q(20)
        self.pmax = p0
        self.account = [0] * self.M
        self.guess = None
        self.y = [[rnd(T0 * S)] * self.M, [rnd((T0 + self.beta * p0) * S)] * self.M,
                  [0] * self.M, [anti(Q(point["qc"]) * S)] * self.M,
                  [anti(Q(point["qw"]) * S)] * self.M]
        self.t = Q(0)
        self.peak = list(self.y[0])
        self.mean_peak = sum(self.y[0])
        self.ox = [0] * self.M

    def gate(self, st):
        """Exact slack of the quasi-monotonicity inequalities (must be >= 0)."""
        ph, C = self.ph, self.ph["C_dry"]
        lam, vent = Q(st["leak"]), Q(st.get("vent", 0))
        tk = KELV + min(self.tmin, Q(st["T_wall"]), Q(st.get("T_sweep", st["T_wall"])))
        g = self.G / C - self.Gp
        kc, kw = Q(st["k_CO2"]), Q(st["k_H2O"])
        ec, ew = ph["dH_CO2"] * 1000, ph["dH_H2O"] * 1000
        cg, y = ph["gab_c"], ph["gab_K"] * Q(st["x_cap"])
        n, top = 64, Q(0)
        for i in range(n):
            a, b = y * i / n, y * (i + 1) / n
            top = max(top, cg * b * (1 + (cg - 1) * b * b) / ((1 - b) * (1 + (cg - 1) * a)) ** 2)
        sw = ph["gab_qm"] * top * ew / (RGAS * tk * tk)
        sc = ph["q_CO2_max"] * (1 + ph["omega_hum"]) / 4 * ec / (RGAS * tk * tk)
        kin = (ec * kc * sc + ew * kw * sw) / C
        out = [g, ew * kw - ec * kc * ph["q_CO2_max"] * ph["omega_hum"] / ph["q_half_hum"]]
        for j in range(self.M):
            deg = (j > 0) + (j < self.M - 1)
            out.append(lam * self.w[j] + vent + Q(st["pump"])
                       - (self.U[j] + Q(st.get("U_sweep", 0))) / C - deg * g - kin)
        return min(out)

    def prep(self, st):
        if self.gate(st) < 0:
            raise EngineError("cooperativity gate")
        c = super().prep(st)
        dt = Q(st["dt"])
        k = 1 << CB
        C = self.ph["C_dry"]

        def pair(a):
            return fl(a * dt * k), ce(a * dt * k)
        us = Q(st.get("U_sweep", 0))
        lam = [w * Q(st["leak"]) + Q(st.get("vent", 0)) for w in self.w]
        g = self.G / C - self.Gp
        kap = Q(st["pump"])
        # At this pressure all leakage sources are dominated by the pump.
        pa = self.ph["p_O2_air"]
        self.pmax = max(self.pmax, max(lam) * pa / (max(lam) + kap))
        c["fmax"] = ce(S * self.pmax / (self.pmax + self.ph["K_O2"]))
        c["TU"] = [pair(u / C) for u in self.U]
        c["TG"] = pair(self.G / C)
        c["TS"] = pair(us / C)
        c["THc"] = pair(self.ph["dH_CO2"] * 1000 * Q(st["k_CO2"]) / C)
        c["THw"] = pair(self.ph["dH_H2O"] * 1000 * Q(st["k_H2O"]) / C)
        c["ThA"] = pair(self.ph["dH_ox"] * 1000 * self.ph["k_stab"] / C)
        c["ThD"] = pair(self.ph["dH_ox"] * 1000 * self.ph["k_site"] / C)
        c["zg"] = pair(g)
        c["zP"] = pair(self.Gp)
        c["zT"], c["zz"], c["z0"] = [], [], []
        for j in range(self.M):
            deg = (j > 0) + (j < self.M - 1)
            c["zT"].append(pair(lam[j] + kap - (self.U[j] + us) / C - deg * g))
            c["zz"].append(pair(lam[j] + kap + deg * self.Gp))
            f = dt * S * ((self.U[j] * Q(st["T_wall"]) + us * Q(st.get("T_sweep", 0))) / C
                          + self.beta * lam[j] * self.ph["p_O2_air"])
            c["z0"].append(ce(f) if self.hi else fl(f))
        bi = 1 / self.beta
        c["bi"] = (fl(bi * k), ce(bi * k))
        return c

    def side(self, c, y1, y2):
        """Increments on the band [y1, y2] swept by the face over the step."""
        M, hi = self.M, self.hi
        m = mhi if hi else mlo
        Te, Ta = (y2[0], y1[0]) if hi else (y1[0], y2[0])
        ze, za = (y2[1], y1[1]) if hi else (y1[1], y2[1])
        co, ci = (y1[3], y2[3]) if hi else (y2[3], y1[3])   # q faces are flipped
        wo, wi = (y1[4], y2[4]) if hi else (y2[4], y1[4])
        KO = c["KO"][0] if hi else c["KO"][1]
        i = 1 if hi else 0
        sg = -1 if hi else 1
        sh = CB + TB
        out = [[0] * M for _ in range(5)]
        for j in range(M):
            nb = [n for n in (j - 1, j + 1) if 0 <= n < M]
            aa = self.aa.bounds(Te[j], hi)
            ad = self.ad.bounds(Te[j], hi)
            p = max(m(c["bi"][0], c["bi"][1], ze[j] - Ta[j]), 0)
            f = sg * ((sg * p * S) // (p + KO))
            ox = sg * ((sg * (c["ThA"][i] * aa + c["ThD"][i] * ad) * f) >> sh)
            wq = m(*c["THw"], self.qw_eq(c, Ta[j], hi) - wo[j])
            cq = m(*c["THc"], self.qc_eq(c, Ta[j], wi[j], hi) - co[j])
            tn = sum(Te[n] for n in nb)
            out[0][j] = (m(*c["TU"][j], c["Tw"][i] - Ta[j]) + m(*c["TS"], c["Ts"][i] - Ta[j])
                         + m(*c["TG"], tn - len(nb) * Ta[j]) + ox + wq + cq)
            out[1][j] = (c["z0"][j] + m(*c["zg"], tn) + m(*c["zT"][j], Te[j])
                         + m(*c["zz"][j], -za[j]) + m(*c["zP"], sum(ze[n] for n in nb)) + wq + cq)
            # loading faces move on the opposite side of the order cone
            o = mlo if hi else mhi
            out[3][j] = o(*c["kc"], self.qc_eq(c, Te[j], wo[j], not hi) - ci[j])
            out[4][j] = o(*c["kw"], self.qw_eq(c, Te[j], not hi) - wi[j])
        return out

    def slope(self, c, y1, y2, s1, s2):
        """Enclosure of d/ds of the right-hand side along any path that stays
        in the band [y1, y2] with velocity in [s1, s2] (per-step units)."""
        M = self.M
        out = [[0] * M for _ in range(5)]
        KOl, KOh = c["KO"]
        for j in range(M):
            nb = [n for n in (j - 1, j + 1) if 0 <= n < M]
            T1, T2 = y1[0][j], y2[0][j]
            dT = (s1[0][j], s2[0][j])
            dz = (s1[1][j], s2[1][j])
            k1, k2 = (T1 + self.K0[0]) ** 2, (T2 + self.K0[1]) ** 2

            def lg(er):
                return er[0] * S * S // k2, cdiv(er[1] * S * S, k1)
            aa = (self.aa.bounds(T1, False), self.aa.bounds(T2, True))
            ad = (self.ad.bounds(T1, False), self.ad.bounds(T2, True))
            p1 = max(mlo(*c["bi"], y1[1][j] - T2), 0)
            p2 = max(mhi(*c["bi"], y2[1][j] - T1), 0)
            f = (p1 * S // (p1 + KOh), cdiv(p2 * S, p2 + KOl))
            ps = (KOl * S * S // (KOh + p2) ** 2, cdiv(KOh * S * S, (KOl + p1) ** 2))
            dp = im(c["bi"], (dz[0] - dT[1], dz[1] - dT[0]), CB)
            e = im(ps, dp, SB)
            if y1[1][j] <= T2:
                e = min(e[0], 0), max(e[1], 0)  # positive part at zero
            if T1 < 20 * S or y1[4][j] < 0:
                raise EngineError("outside comparison domain")
            u = im(im(f, lg(self.erA), SB), dT, SB)
            wA = (u[0] + e[0], u[1] + e[1])
            u = im(im(f, lg(self.erD), SB), dT, SB)
            wD = (u[0] + e[0], u[1] + e[1])
            ox = im((c["ThA"][0] * aa[0], c["ThA"][1] * aa[1]), wA, CB + TB)
            u = im((c["ThD"][0] * ad[0], c["ThD"][1] * ad[1]), wD, CB + TB)
            ox = (ox[0] + u[0], ox[1] + u[1])
            # GAB branch
            hi1, lo1 = self.ps.bounds(T2, True), self.ps.bounds(T1, False)
            xl, xh = c["xw"][0] * TS // hi1, cdiv(c["xw"][1] * TS, lo1)
            if xl >= c["xc"][1]:
                dw = (0, 0)
            else:
                yl = min(xl, c["xc"][0]) * c["Kg"][0] >> SB
                yh = -((-min(xh, c["xc"][1]) * c["Kg"][1]) >> SB)
                g0, g1 = c["cg"][0] - S, c["cg"][1] - S
                q = (self.qw_eq(c, T2, False), self.qw_eq(c, T1, True))
                nl = S + (g0 * (yl * yl >> SB) >> SB)
                nh = S - ((-g1 * -((-yh * yh) >> SB)) >> SB)
                dl = (S - yh) * (S + (g0 * yl >> SB))
                dh = (S - yl) * (S - ((-g1 * yh) >> SB))
                r = (q[0] * nl * S // dh, cdiv(q[1] * nh * S, dl))
                u = im(im(r, lg(self.erW), SB), dT, SB)
                dw = (-u[1], -u[0])
                if xh > c["xc"][0]:
                    dw = (min(dw[0], 0), max(dw[1], 0))
            # Langmuir with humidity enhancement
            b = (self.bc.bounds(T2, False), self.bc.bounds(T1, True))
            zz = (c["bp"][0] * b[0] >> TB, -((-c["bp"][1] * b[1]) >> TB))
            th = (zz[0] * S // (S + zz[0]), cdiv(zz[1] * S, S + zz[1]))
            w1, w2 = y1[4][j], y2[4][j]
            en = (S + c["om"][0] * w1 // (w1 + c["qh"][1]), S + cdiv(c["om"][1] * w2, w2 + c["qh"][0]))
            qt = im(c["qm"], th, SB)
            u = im(im(im(qt, en, SB), (S - th[1], S - th[0]), SB), lg(self.erC), SB)
            u = im(u, dT, SB)
            h = (c["om"][0] * c["qh"][0] * S // (w2 + c["qh"][1]) ** 2,
                 cdiv(c["om"][1] * c["qh"][1] * S, (w1 + c["qh"][0]) ** 2))
            v = im(im(qt, h, SB), (s1[4][j], s2[4][j]), SB)
            dc = (v[0] - u[1], v[1] - u[0])
            rc = (dc[0] - s2[3][j], dc[1] - s1[3][j])
            rw = (dw[0] - s2[4][j], dw[1] - s1[4][j])
            hc, hw = im(c["THc"], rc, CB), im(c["THw"], rw, CB)
            nT = (-dT[1], -dT[0])
            a1 = im(c["TU"][j], nT, CB)
            a2 = im(c["TS"], nT, CB)
            tn = (sum(s1[0][n] for n in nb), sum(s2[0][n] for n in nb))
            zn = (sum(s1[1][n] for n in nb), sum(s2[1][n] for n in nb))
            a3 = im(c["TG"], (tn[0] - len(nb) * dT[1], tn[1] - len(nb) * dT[0]), CB)
            b1 = im(c["zg"], tn, CB)
            b2 = im(c["zT"][j], dT, CB)
            b3 = im(c["zz"][j], (-dz[1], -dz[0]), CB)
            b4 = im(c["zP"], zn, CB)
            i = 1 if self.hi else 0
            out[0][j] = a1[i] + a2[i] + a3[i] + ox[i] + hc[i] + hw[i]
            out[1][j] = b1[i] + b2[i] + b3[i] + b4[i] + hc[i] + hw[i]
            out[3][j] = im(c["kc"], rc, CB)[1 - i]
            out[4][j] = im(c["kw"], rw, CB)[1 - i]
        return out

    def step(self, c):
        """Quadratic one-sided step: y(s) = y + a s + b s^2/2 with a bounded by
        the right-hand side at the node and b by its slope along the path."""
        y, M = self.y, self.M
        a = self.side(c, y, y)
        g = self.guess if self.guess is not None else [[0] * M for _ in range(5)]
        pad = 2
        for _ in range(14):
            y1, y2, s1, s2, b1, b2 = [], [], [], [], [], []
            for v in range(5):
                r = [[], [], [], [], [], []]
                for j in range(M):
                    d = ((abs(g[v][j]) + (abs(a[v][j]) >> 5)) * pad >> 5) + 4096
                    l, h, x, w = g[v][j] - d, g[v][j] + d, y[v][j], a[v][j]
                    big = max(abs(l), abs(h))
                    r[0].append(x + min(0, w) - (big >> 1) - 1)
                    r[1].append(x + max(0, w) + (big >> 1) + 1)
                    r[2].append(w + min(0, l))
                    r[3].append(w + max(0, h))
                    r[4].append(l)
                    r[5].append(h)
                for q, t in zip((y1, y2, s1, s2, b1, b2), r):
                    q.append(t)
            n = self.slope(c, y1, y2, s1, s2)
            if all(b1[v][j] <= n[v][j] <= b2[v][j] for v in range(5) for j in range(M)):
                break
            g = n
            pad *= 2
        else:
            raise EngineError("step enclosure did not close; reduce dt")
        rn = [-1 if (self.hi == (v < 3)) else 1 for v in range(5)]
        nx = [[y[v][j] + a[v][j] + rn[v] * ((rn[v] * n[v][j]) >> 1) for j in range(M)] for v in range(5)]
        self.band = (y1,y2)
        self.y = nx
        self.guess = n
        ext = [max(p, q) + (abs(r) >> 3) + 1 for p, q, r in zip(y[0], nx[0], n[0])] if self.hi else [max(p, q) for p, q in zip(y[0], nx[0])]
        self.peak = [max(p, q) for p, q in zip(self.peak, ext)]
        self.mean_peak = max(self.mean_peak, sum(ext))
        if self.hi:
            # L and uptake are not cooperative in (T,z). Bound both directly.
            for j, top in enumerate(ext):
                ad = self.ad.bounds(top, True)
                aa = self.aa.bounds(top, True)
                self.account[j] += cdiv(c["dD"][1] * ad * c["fmax"], 1 << (TB + CB))
                self.ox[j] += cdiv((c["cD"][1] * ad + c["cA"][1] * aa) * c["fmax"], 1 << (TB + CB))
        self.steps += 1

    def refine(self):
        h = max(self.y[0]) >> SB
        for k, lim in enumerate((106, 111, 116, 121, 129, 137, 148, 160)):
            if h < lim:
                return k
        return 8


# ---------------------------------------------------------------- parameters
PHYS = {
    "E_stab": "150000", "E_site": "280000", "T_ref_ox": "95", "k_stab": "9/25000",
    "k_site": "1/50000000", "dH_ox": "450", "alpha_gas": "600", "N_site": "5",
    "K_O2": "20", "p_O2_air": "106/5", "dH_CO2": "85", "b_CO2": "140", "T_ref_iso": "25",
    "q_CO2_max": "8/5", "omega_hum": "1/4", "q_half_hum": "3", "dH_H2O": "45",
    "p_sat_ref": "3169/1000", "gab_K": "4/5", "gab_c": "8", "gab_qm": "11/5",
    "C_dry": "1200", "C_shell": "800", "c_water": "753/10", "M_CO2": "4401/100000",
}
ZONES = {
    "U": ["8", "8", "5", "4", "7", "8"],
    "leak_weight": ["1/5", "3/5", "8/5", "11/5", "4/5", "3/5"],
    "G": "3/4", "Gp": "1/2000",
}
LIMITS = {"T_safe": "105", "T_runaway": "115", "T_alarm": "98", "T_mean": "95",
          "D_cycle": "1/50000", "D_runaway": "1/1000", "purity": "19/20", "dn_min": "1/4"}


def dec(d):
    if isinstance(d, str):
        return Q(d)
    if isinstance(d, dict):
        return {k: dec(v) for k, v in d.items()}
    if isinstance(d, (list, tuple)):
        return [dec(v) for v in d]
    return d


def enc(d):
    if isinstance(d, Q):
        return str(d)
    if isinstance(d, dict):
        return {k: enc(v) for k, v in d.items()}
    if isinstance(d, (list, tuple)):
        return [enc(v) for v in d]
    return d


def lumped(z):
    n = len(z["U"])
    return {"U": [sum(z["U"]) / n], "leak_weight": [sum(z["leak_weight"]) / n], "G": Q(0), "Gp": Q(0)}


def up(x, n=1000):
    """Publish an upper bound, weakened by 2 units plus 1/2000 and rounded."""
    return Q(ce((x + abs(x) / 2000) * n) + 2, n)


def dn(x, n=1000):
    return Q(fl((x - abs(x) / 2000) * n) - 2, n)


@lru_cache(None)
def log_bound(x, hi, n=65536):
    """Rational bound on ln(x), x >= 1, checked through the exp enclosure."""
    x = Q(x)
    if x < 1:
        raise EngineError("log domain")
    a, b = 0, 64 * n
    while b - a > 1:
        m = (a + b) // 2
        if exp_fixed(Q(m, n))[1] <= x * TS:
            a = m
        else:
            b = m
    if hi:
        while exp_fixed(Q(b, n))[0] < x * TS:
            b += 1
        return Q(b, n)
    return Q(a, n)


# ------------------------------------------------------------ certificates 1, 2
HOT = {"T0": "25", "p0": "5", "qc0": "5/4", "qw0": "3", "T_wall": "88", "pump": "1/20",
       "p_CO2": "3/2", "p_H2O": "4", "x_cap": "1/2", "k_CO2": "1/1500", "k_H2O": "1/1500",
       "ramp": "3600", "dt_ramp": "4", "dt_hold": "8"}


def hot_stage(h, leak, duration, dt):
    st = {k: h[k] for k in ("T_wall", "pump", "p_CO2", "p_H2O", "x_cap", "k_CO2", "k_H2O")}
    st.update(leak=leak, duration=duration, dt=dt)
    return st


def hot_start(tb, h, p0=None):
    tb.start({"T": h["T0"], "p": h["p0"] if p0 is None else p0, "qc": h["qc0"], "qw": h["qw0"]})


C1 = {"leak": "7/500", "hold": "10800", "alarm_sample": "9272", "cross_sample": "10084",
      "lock": "10256", "dwell": "1200",
      "air": {"flush": "1/20", "gas_heat": "11/2", "T_sweep": "25", "duration": "1800", "dt": "4",
              "lock": "9476", "dwell": "600"},
      "inert": {"flush": "1/20", "gas_heat": "11/2", "T_sweep": "25", "duration": "3600", "dt": "4"},
      "purge": {"p0": "1/2", "leak": "1/100"}}
C2 = {"leak_safe": "99801/10000000", "leak_runaway": "10019/1000000", "hold": "9072",
      "k_CO2": "1/200000", "k_H2O": "1/200000", "dt_hold": "12",
      "cross_sample": "11448", "lock": "11892", "dwell": "780"}
FAST = {"T": "138", "dz": "1/4", "edge": "82", "qc": "2/5", "qw": "1/2", "outer_c": "1", "outer_w": "1"}
SLOW = {"T": "146", "dz": "1/10", "edge": "86", "qc": "2", "qw": "4", "outer_c": "2", "outer_w": "4"}
C1["barrier"], C2["barrier"] = FAST, SLOW


def lock_loss(t, st, h, dwell):
    """A constant lower solution holds the hot zone up throughout the dwell."""
    j = t.y[0].index(max(t.y[0]))
    b, ph = h["barrier"], t.ph
    T = [b["edge"]] * t.M
    T[j] = b["T"]
    Z = T.copy()
    Z[j] += b["dz"]
    co, wa = [b["outer_c"]] * t.M, [b["outer_w"]] * t.M
    co[j], wa[j] = b["qc"], b["qw"]
    y = [[fl(v * S) if i < 3 else ce(v * S) for v in vals]
         for i, vals in enumerate([T, Z, [0]*t.M, co, wa])]
    g = t.side(t.prep(dict(st, dt=Q(1))), y, y)
    for v in (0, 1, 3, 4):
        sign = 1 if v < 2 else -1
        if any(sign * (x - a) < 0 or sign * u < 0 for x,a,u in zip(t.y[v], y[v], g[v])):
            raise EngineError("stationary barrier")
    # r >= m p. Integrate p' >= lam*pa - d*p - alpha*r.
    a = ph["k_stab"] * Q(t.aa.bounds(y[0][j], False), TS)
    ah = ph["k_stab"] * Q(t.aa.bounds(y[0][j], True), TS)
    site = ph["k_site"] * Q(t.ad.bounds(y[0][j], False), TS)
    pa = ph["p_O2_air"]
    m = (a + site) / (pa + ph["K_O2"])
    lam = t.w[j] * st["leak"] + st.get("vent", 0)
    d = lam + st["pump"] + 2 * t.Gp
    loss = pa * (lam * dwell - 1) / (ph["alpha_gas"] + d / m) * site / (site + ah) / ph["N_site"]
    return {"zone": j, "T_peak_min": dn(Q(t.y[0][j], S)), "D_min": dn(loss / (1 + loss), 10**8),
            "t_loss": t.t + dwell}


def job_hot(kind):
    second = kind in ("safe", "cliff")
    h = dec(dict(HOT, **(C2 if second else C1)))
    z, ph = dec(ZONES), dec(PHYS)
    up_side = kind in ("mean", "lumped", "purged", "safe", "inert")
    leak = h["leak_safe" if up_side else "leak_runaway"] if second else h["leak"]
    if kind == "purged":
        leak = h["purge"]["leak"]
    t = OneSided(ph, lumped(z) if kind == "lumped" else z, up_side)
    hot_start(t, h, h["purge"]["p0"] if kind == "purged" else None)
    st = hot_stage(h, leak, h["ramp"], h["dt_ramp"])
    t.run(st)

    def until(end, dt):
        span = end - t.t
        if span >= dt:
            t.run(dict(st, duration=span - span % dt, dt=dt))
        if t.t < end:
            t.run(dict(st, duration=end - t.t, dt=end - t.t))

    dt = h["dt_hold"]
    if kind in ("lumped", "purged", "safe"):
        until(h["ramp"] + h["hold"], dt)
        return {"t_end":t.t, "T_peak_max":up(Q(max(t.peak), S)) + Q(1,20), "D_max":up(Q(max(t.account), S), 10**8) + Q(1, 20000000),
                "O2_uptake_max":up(Q(max(t.ox), S) / ph["alpha_gas"], 10**4) + Q(1,1000)}
    if kind in ("air", "inert"):
        until(h["alarm_sample"] - dt, dt)
        before = Q(max(t.peak), S)
        old_steps = t.steps
        until(h["alarm_sample"], dt)
        alarm = Q(max(t.y[0]), S)
        if t.steps!=old_steps+1:
            raise EngineError("alarm band spans multiple steps")
        # Start from the most adverse corner over the entire event band.
        t.y = [t.band[int(up_side == (v<3))][v] for v in range(5)]
        t.guess = None
        t.peak = [max(x,y) for x,y in zip(t.peak,t.y[0])]
        q = h[kind]
        st.update(T_sweep=q["T_sweep"], U_sweep=q["gas_heat"] * q["flush"])
        if kind == "air":
            st.update(vent=q["flush"], pump=Q(0))
            until(q["lock"], q["dt"])
            return dict(lock_loss(t, st, h, q["dwell"]), t_alarm_hi=h["alarm_sample"],t_alarm_lo=h["alarm_sample"]-dt,
                        T_alarm_min=Q(fl(alarm*1000),1000))
        st.update(pump=q["flush"])
        until(t.t + q["duration"], q["dt"])
        return {"t_alarm_hi":h["alarm_sample"],"t_alarm_lo":h["alarm_sample"]-dt, "T_before_max":Q(ce(before*1000),1000),
                "T_peak_max":up(Q(max(t.peak), S)), "T_end_max":up(Q(max(t.y[0]), S)),
                "D_max":up(Q(max(t.account), S), 10**8) + Q(1, 20000000)}
    if kind == "mean":
        until(h["air"]["lock"]+dt,dt)
        early = up(Q(max(t.peak),S))
    until(h["cross_sample"], dt)
    if kind == "mean":
        return {"T_unswept_max":early,"T_mean_max":Q(ce(Q(t.mean_peak, S*t.M)*1000)+5,1000)}
    cross = Q(max(t.y[0]), S)
    until(h["lock"], dt)
    return dict(lock_loss(t, st, h, h["dwell"]), t_cross=h["cross_sample"],
                T_cross_min=Q(fl(cross*1000)-5,1000))


# --------------------------------------------------------------- certificate 3
C3 = {
    "RH": ["3/10", "2/5", "1/2", "3/5", "27/40", "3/4"],
    "T_amb": ["12", "16", "20", "24", "28", "32"],
    "leak": ["0", "1/100000", "1/50000"],
    "p_CO2_air": "21/500", "ads_time": "14400", "ads_k": "1/4000", "p_total": "1013/10",
    "pump": "1/100", "k_hot": "1/1500", "k_cold_CO2": "1/240000", "k_cold_H2O": "1/1500", "x_cap_purge": "4/5", "x_cap_staged": "1/24", "p_CO2_des": "3/2",
    "p_H2O_des": "4", "p_CO2_purge": "1/25", "p_H2O_purge": ["3/20", "3/20", "1/5", "1/4", "3/10"],
    "base": {"T_wall": "95", "hold": "7200"},
    "staged": {"T_wall": ["92", "92", "91", "90", "90"], "purge_rh_factor": ["1", "1", "5/4", "2", "5/2"],
               "purge": ["5400", "7200", "9000", "10800", "10800"],
               "hold": "7200", "cool": "1800", "eta_rec": "3/5", "stores": "3", "hx_eff": "4/5"},
    "dt": "30", "eta_pump": "5/6", "blower": "29000", "elec_factor": "5/2", "p_product": "100",
}


def pt(x):
    return (x, x)


def ads_end(ph, c, T, RH):
    """Isothermal adsorption with both initial loadings in [0, q*]."""
    tb = Tube(ph, dec(ZONES))
    k = {n: (fl(ph[m] * S), ce(ph[m] * S)) for n, m in (
        ("Kg", "gab_K"), ("cg", "gab_c"), ("mg", "gab_qm"), ("qm", "q_CO2_max"),
        ("om", "omega_hum"), ("qh", "q_half_hum"))}
    b = ph["b_CO2"] * c["p_CO2_air"]
    k["bp"] = (fl(b * S), ce(b * S))
    k["xw"] = (S << 20, S << 20)
    k["xc"] = (fl(RH[0] * S), ce(RH[1] * S))
    Tl, Th = fl(T[0] * S), ce(T[1] * S)
    wl, wh = tb.qw_eq(k, Th, False), tb.qw_eq(k, Tl, True)
    cl, ch = tb.qc_eq(k, Th, wl, False), tb.qc_eq(k, Tl, wh, True)
    rem = Q(exp_fixed(-c["ads_time"] * c["ads_k"])[1], TS)
    # With w(t) >= w* (1-exp(-kt)), concavity gives a chord lower
    # bound for the enhancement, integrated against k exp(-k(t_end-t)).
    dry = tb.qc_eq(k, Th, 0, False)
    lower = (cl*(1-rem) - (cl-dry)*c["ads_time"]*c["ads_k"]*rem)/S
    return (lower, Q(ch, S)), (Q(wl, S) * (1 - rem), Q(wh, S))


def mean_box(b):
    n = len(b)
    return sum(x[0] for x in b) / n, sum(x[1] for x in b) / n


def latent_heat(enthalpy,moles):
    return enthalpy*moles


def slice_job(a):
    i, j = a
    ph, z, c = dec(PHYS), dec(ZONES), dec(C3)
    RH = (c["RH"][i], c["RH"][i + 1])
    TA = (c["T_amb"][j], c["T_amb"][j + 1])
    LK = (c["leak"][0], c["leak"][-1])
    qc, qw = ads_end(ph, c, TA, RH)
    M, f = ph["M_CO2"], c["elec_factor"]
    Hc, Hw = ph["dH_CO2"] * 1000, ph["dH_H2O"] * 1000
    pa = pt(ph["p_O2_air"])
    common = {"leak": LK, "pump": c["pump"], "x_cap": RH, "dt": c["dt"], "k_H2O": c["k_hot"]}
    hot = dict(common, p_CO2=c["p_CO2_des"], p_H2O=c["p_H2O_des"], k_CO2=c["k_hot"])
    wbar = sum(z["leak_weight"]) / len(z["leak_weight"])
    Kh, Kl = KELV + TA[1], KELV + TA[0]
    lnp = log_bound(c["p_product"] / c["p_CO2_des"], True), log_bound(c["p_product"] / c["p_CO2_des"], False)
    # baseline
    tb = Tube(ph, z)
    tb.start({"T": TA, "p": pa, "L": pt(Q(0)), "qc": qc, "qw": qw})
    tb.run(dict(hot, T_wall=c["base"]["T_wall"], duration=c["base"]["hold"]))
    b = tb.box()
    ce_, we, te = mean_box(b["qc"]), mean_box(b["qw"]), mean_box(b["T"])
    dc_hi, dw_lo = qc[1] - ce_[0], qw[0] - we[1]
    q_lo = (ph["C_dry"] + ph["c_water"] * qw[0]) * (te[0] - TA[1]) + ph["C_shell"] * (c["base"]["T_wall"] - TA[1]) + Hw * dw_lo
    base_th = (Hc + q_lo / dc_hi) / M / 10 ** 6
    w_lo = RGAS * Kl * lnp[1] / c["eta_pump"] + c["blower"]
    base_eq = base_th + f * w_lo / M / 10 ** 6
    # staged
    s = c["staged"]
    pwp = c["p_H2O_purge"][j] * s["purge_rh_factor"][i]
    tb = Tube(ph, z)
    tb.start({"T": TA, "p": pa, "L": pt(Q(0)), "qc": qc, "qw": qw})
    tb.run(dict(common, T_wall=TA, p_CO2=c["p_CO2_purge"], p_H2O=pwp,
                k_CO2=c["k_cold_CO2"], k_H2O=c["k_cold_H2O"], x_cap=c["x_cap_purge"],
                duration=s["purge"][i]))
    b0 = tb.box()
    hot = dict(hot, x_cap=c["x_cap_staged"])
    tb.run(dict(hot, T_wall=s["T_wall"][j], duration=s["hold"]))
    b1 = tb.box()
    tb.run(dict(hot, T_wall=TA, k_CO2=Q(0), k_H2O=Q(0), duration=s["cool"]))
    c0, w0, t0 = (mean_box(b0[v]) for v in ("qc", "qw", "T"))
    c1, w1, t1 = (mean_box(b1[v]) for v in ("qc", "qw", "T"))
    dc_lo = sum(min(x,qc[0]) for x,_ in b0["qc"])/tb.M - c1[1]
    dw_hi = w0[1] - w1[0]
    co_feed = min(sum(max(0,x-qc[0]) for _,x in b0["qc"])/tb.M, (ph["q_CO2_max"]*(1+ph["omega_hum"])-qc[0])*
                  (1-Q(exp_fixed(-s["purge"][i]*c["k_cold_CO2"])[0],TS)))
    shed = qw[1] - w0[0]
    if dc_lo <= 0:
        raise EngineError("no certified yield")
    opened = tb.box()["T"]
    eta, C = s["eta_rec"], ph["C_dry"]
    def sensible(a,b,o,w):
        return ((C*(1-eta)+ph["c_water"]*w[1])*(b[1]-a[0]) +
                eta*C*max(0,o[1]-a[0]))
    solid = sum(map(sensible,b0["T"],b1["T"],opened,b0["qw"]))/tb.M
    q_hi = solid + (1-eta)*ph["C_shell"]*(s["T_wall"][j]-TA[0]) + latent_heat(Hw,dw_hi) + Hc*co_feed
    st_th = (Hc + q_hi / dc_lo) / M / 10 ** 6
    ps = ph["p_sat_ref"] * Q(arr(ph["dH_H2O"] * 1000, ph["T_ref_iso"], 1).bounds(ce(TA[1] * S), True), TS)
    lnw = log_bound(ps / pwp, True)
    t_all = s["purge"][i] + s["hold"] + s["cool"]
    lna = log_bound(c["p_total"] / min(c["p_CO2_purge"],c["p_CO2_des"]), True)
    rows = []
    for l,leak_hi in enumerate(c["leak"][1:]):
        air = wbar*leak_hi*c["p_total"]/ph["alpha_gas"]
        w_hi = (RGAS * Kh * lnp[0] / c["eta_pump"] * (1+co_feed/dc_lo) + c["blower"]
                + RGAS * Kh * (shed * lnw + (air * t_all + c["p_total"] / ph["alpha_gas"]) * lna)
                / c["eta_pump"] / dc_lo)
        st_eq = st_th + f * w_hi / M / 10 ** 6
        # Nonreactive tracer. Discarding oxygen consumption cannot decrease
        # the bound on residual noncondensables.
        a = leak_hi*max(z["leak_weight"])
        res = (a/(a+c["pump"]) + Q(exp_fixed(-c["pump"]*s["purge"][i])[1],TS))*c["p_total"]/ph["alpha_gas"]
        # Include site loss over the entire isothermal adsorption interval.
        life = (ph["k_site"]*c["ads_time"]*Q(tb.ad.bounds(ce(TA[1]*S),True),TS)*
                ph["p_O2_air"]/(ph["p_O2_air"]+ph["K_O2"])/ph["N_site"])
        purity = dc_lo / (dc_lo + air * s["hold"] + res)
        raw = {"base_th_min": base_th, "staged_th_max": st_th, "saving_th_min": 1 - st_th / base_th,
               "base_eq_min": base_eq, "staged_eq_max": st_eq, "saving_eq_min": 1 - st_eq / base_eq,
               "yield_min": dc_lo, "purity_min": purity, "T_peak_max": Q(max(tb.peak), S),
               "D_max": Q(max(tb.x[2][1]), S)+life, "T_open_max": Q(max(tb.x[0][1]), S),
               "T_purge_min": min(x[0] for x in b0["T"]), "O2_preheat_max": max(x[1] for x in b0["p"]),
               "water_shed": 1 - w0[1] / qw[0], "elec_max": w_hi / M / 10 ** 6,
               "hot_water_min":w0[0]-w1[1],
               "cold_latent_max":Hw*shed/dc_lo/M/10**6}
        out = {"cell": [i, j, l]}
        for k, v in raw.items():
            m, n = MARGIN[k]
            out[k] = Q(ce((v + Q(m)) * n), n) if k.endswith("max") else Q(fl((v - Q(m)) * n), n)
        rows.append(out)
    return rows


def cell_job(a):
    i,j,l = a
    return slice_job((i,j))[l]


# Published climate-box bounds are weakened by these margins so that a second
# implementation with different rounding and step control can confirm them.
MARGIN = {"hot_water_min":("1/100",1000),"cold_latent_max":("1/25",1000),"base_th_min": ("9/50", 1000), "base_eq_min": ("9/50", 1000), "staged_th_max": ("3/50", 1000),
          "staged_eq_max": ("9/100", 1000), "saving_th_min": ("3/200", 10000), "saving_eq_min": ("3/200", 10000),
          "yield_min": ("3/250", 10000), "purity_min": ("1/1000", 10000), "T_peak_max": ("9/5", 1000),
          "D_max": ("1/100000000", 10 ** 9), "T_open_max": ("1/20", 1000), "T_purge_min": ("1/4", 1000),
          "O2_preheat_max": ("1/1000", 10 ** 6), "water_shed": ("1/100", 1000), "elec_max": ("3/200", 1000)}


# --------------------------------------------------------------- certificate 4
C4 = {"T_des": ["70", "110", "20"], "p_des": ["3/2", "2", "3", "5", "10", "30", "100"],
      "recup_max": "3/4", "cold_approach": "5", "hot_approach": "5",
      "cold_activity_min":"1/20", "hot_activity_max":"1/24", "contact_min":"24/5"}


def floor_box(ph, c, f4, TA, RH, Td, pd, qs):
    """Lower bound on GJ_th-equivalent per tonne over a box of designs."""
    (qc_hi, qw_lo) = qs
    b = arr(ph["dH_CO2"] * 1000, ph["T_ref_iso"], -1).bounds(ce(Td[1] * S), False)
    z = ph["b_CO2"] * pd[0] * Q(b, TS)
    dn_hi = qc_hi - ph["q_CO2_max"] * z / (1 + z)
    if dn_hi <= 0:
        return None
    def gab(x):
        y = x*ph["gab_K"]
        return ph["gab_qm"]*ph["gab_c"]*y/((1-y)*(1+(ph["gab_c"]-1)*y))
    wet = min(qw_lo,gab(f4["cold_activity_min"]))
    dw = (wet-gab(f4["hot_activity_max"]))*(1-Q(exp_fixed(-f4["contact_min"])[1],TS))
    dT = Td[0] - f4["hot_approach"] - TA[1]
    keep = 1 - f4["recup_max"]
    heat = keep * ph["C_shell"] * dT + (keep*ph["C_dry"]+wet*ph["c_water"])*(dT-f4["cold_approach"])
    heat += ph["dH_H2O"] * 1000 * dw
    # Every additional mole is either pumped away cold or carried hot.
    cold_cost = c["elec_factor"]*RGAS*(KELV+TA[0])*log_bound(1/RH[1],False)/c["eta_pump"]
    hot_cost = (ph["c_water"]*(dT-f4["cold_approach"]) +
                1000*ph["dH_H2O"]*(1-Q(exp_fixed(-f4["contact_min"])[1],TS)))
    heat += (qw_lo-wet)*min(cold_cost, hot_cost)
    # Separate work accounts. Never charge the same compression twice.
    rt = RGAS*(KELV+TA[0])
    minimum = rt*log_bound(c["p_product"]/c["p_CO2_air"],False)
    shaft = c["blower"]+rt*log_bound(c["p_product"]/pd[1],False)/c["eta_pump"]
    comp = c["elec_factor"]*max(minimum,shaft)
    return (ph["dH_CO2"] * 1000 + heat / dn_hi + comp) / ph["M_CO2"] / 10 ** 6


def floor_job(a):
    i, j = a
    ph, c, f4 = dec(PHYS), dec(C3), dec(C4)
    RH, TA = (c["RH"][i], c["RH"][i + 1]), (c["T_amb"][j], c["T_amb"][j + 1])
    qc, qw = ads_end(ph, c, TA, RH)
    lo, hi, n = f4["T_des"]
    n = int(n)
    P = f4["p_des"]
    best = None
    for k in range(n):
        Td = (lo + (hi - lo) * k / n, lo + (hi - lo) * (k + 1) / n)
        for m in range(len(P) - 1):
            v = floor_box(ph, c, f4, TA, RH, Td, (P[m], P[m + 1]), (qc[1], qw[0]))
            if v is not None and (best is None or v < best):
                best = v
    # Second-law check: reversible work of concentrating CO2 at T_amb
    sep = RGAS * (KELV + TA[0]) * log_bound(c["p_product"] / c["p_CO2_air"], False) / ph["M_CO2"] / 10 ** 6
    return {"cell":[i,j],"floor_min":Q(fl(best*1000)-1,1000),
            "separation_work_min":Q(fl(sep*10000),10000)}


# ---------------------------------------------------------------------- build
def digest(body):
    return sha256(json.dumps(body, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def run_task(t):
    name, a = t
    return {"hot": job_hot, "cell": slice_job, "floor": floor_job}[name](a)


def build(outdir):
    hot = ["runaway", "lumped", "air", "inert", "purged", "safe", "cliff", "mean"]
    nr, nt, nl = len(C3["RH"]) - 1, len(C3["T_amb"]) - 1, len(C3["leak"]) - 1
    grid = [(i, j) for i in range(nr) for j in range(nt)]
    tasks = [("hot", a) for a in hot] + [("cell", a) for a in grid] + [("floor", a) for a in grid]
    with multiprocessing.get_context("fork").Pool(14) as pool:
        res = pool.map(run_task, tasks, chunksize=1)
        h, r4 = res[:8], res[8 + len(grid):]
        r3 = [x for pair in res[8:8+len(grid)] for x in pair]
        mean = h[7]
    a, b = Q(C2["leak_safe"]), Q(C2["leak_runaway"])
    common = {"physics": PHYS, "zones": ZONES, "limits": LIMITS}
    fl4 = {tuple(r["cell"]): r["floor_min"] for r in r4}
    gaps = [r["staged_eq_max"] / fl4[tuple(r["cell"][:2])] for r in r3]
    excess = [r["staged_eq_max"] - fl4[tuple(r["cell"][:2])] for r in r3]
    certs = {
        "cert1_hotspot_and_quench": dict(common, scenario=dict(HOT, **C1), claims={
            "coupled": h[0], "lumped": h[1], "coupled_mean": mean, "air_sweep": h[2],
            "inert_sweep": h[3], "purged": h[4]}),
        "cert2_ignition_cliff": dict(common, scenario=dict(HOT, **C2), claims={
            "safe": h[5], "runaway": h[6], "relative_width": (b - a) / b}),
        "cert3_climate_box": dict(common, scenario=C3, claims={
            "cells": r3, "saving_th_min": min(r["saving_th_min"] for r in r3),
            "saving_th_best": max(r["saving_th_min"] for r in r3),
            "saving_eq_min": min(r["saving_eq_min"] for r in r3),
            "D_max": max(r["D_max"] for r in r3), "T_peak_max": max(r["T_peak_max"] for r in r3),
            "purity_min": min(r["purity_min"] for r in r3), "yield_min": min(r["yield_min"] for r in r3)}),
        "cert4_energy_floor": dict(common, scenario=dict(C3, design=C4), claims={
            "cells": r4, "floor_min": min(r["floor_min"] for r in r4),
            "staged_eq_max": [r["staged_eq_max"] for r in r3],
            "gap_ratio_min": min(gaps), "gap_ratio_max": max(gaps), "gap_max": max(excess)}),
    }
    pins = {"certs":{}, "params":{}}
    os.makedirs(outdir, exist_ok=True)
    for name, body in certs.items():
        body = enc(dict(body, name=name))
        pins["certs"][name] = digest(body)
        pins["params"][name] = digest({k:body[k] for k in ("physics","zones","limits","scenario")})
        with open(os.path.join(outdir, name + ".json"), "w") as f:
            json.dump(dict(body, sha256=digest(body)), f, indent=1, sort_keys=True)
            f.write("\n")
    with open(os.path.join(outdir,"PINS.json"),"w") as f:
        json.dump(pins, f, indent=1, sort_keys=True)
        f.write("\n")
    return certs


if __name__ == "__main__":
    build(os.path.join(os.path.dirname(os.path.abspath(__file__)), "certs"))
