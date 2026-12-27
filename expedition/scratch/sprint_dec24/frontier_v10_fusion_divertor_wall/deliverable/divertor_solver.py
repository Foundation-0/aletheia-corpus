#!/usr/bin/env python3
"""Steady and time-dependent 1D scrape-off-layer model for detachment and X-point collapse.

Pure standard library. Floating point throughout: nothing here is a proof. The script proposes
boxes for steady states; verify_divertor_certs.py checks them with exact rational arithmetic and
shares no code with this file.

Field line: s=0 target, s=Ld X-point, s=Ld+Lm upstream. b(s)=B/B_X is linear in the leg from 1/fR
to 1 and equals 1 above. With Q=q/b, u=T^(7/2), p=n_u*T_u (electron pressure, constant):
    du/ds = 3.5 b Q / (k0 (1-q/q_fl)),   b dQ/ds = f p^2 L_Z(T)/T^2 - S (S only above the X-point)
Target: sheath plus fitted convective-layer losses (Body et al. 2025). Upstream: Q=0, T=T_u.
"""
import json
import math
import os
import sys
from bisect import bisect
from fractions import Fraction
from multiprocessing import Pool

K0 = 2390.0                     # W/m/eV^3.5, Body 2025 eq 18 with kappa_z=1
E = 1.602176634e-19
MI = 2.5 * 1.66053906660e-27    # DT
ME = 9.1093837015e-31
GAMMA = 8.0
TF = 1.0                        # target temperature of the "virtual target" at a detached front, eV

# A. A. Mavrin, J. Fusion Energ. 36, 161 (2017): log10 L_Z = polynomial(log10 T/eV, log10 ne*tau/1e19)
_T3 = {
    "N": ((10, 30, 100, 300, 1000), (
        (-3.5312e01, -5.8692e01, -2.0301e01, -7.7571e01, -2.9401e01, -2.7201e01),
        (7.1926e00, 6.8148e01, -8.8594e00, 5.0488e01, -3.8191e-01, -4.4640e00),
        (7.8200e-03, 3.6209e-01, 6.0500e00, -6.5889e00, 3.5270e00, 7.6960e-01),
        (-3.5696e00, -5.4257e01, -2.7129e00, -1.8187e01, -1.0347e00, 9.2450e-01),
        (-1.2800e-02, 1.4835e-01, -7.6700e00, 6.8691e00, -2.4192e00, -6.7720e-01),
        (1.1180e-02, -1.4700e-03, 1.0705e-01, 8.3119e-01, 3.2269e-01, 2.6185e-01),
        (3.5812e-01, 1.3476e01, 1.9691e00, 2.0259e00, 2.2501e-01, -5.6280e-02),
        (-2.5100e-03, -2.9646e-01, 2.3943e00, -1.7572e00, 3.9511e-01, 1.2014e-01),
        (-2.2020e-02, 2.2706e-01, 1.4088e-01, -2.9376e-01, 2.6510e-02, 4.6870e-02),
        (-1.0000e-03, 5.4220e-02, 4.7450e-02, 1.7200e-02, 7.8930e-02, 7.9250e-02))),
    "Ne": ((10, 70, 300, 1000, 3000), (
        (-3.8610e01, -3.6822e01, -6.6901e00, -1.1261e02, -2.6330e02, -1.1174e02),
        (1.2606e01, 4.9706e00, -2.4212e01, 8.5765e01, 2.1673e02, 6.1907e01),
        (1.7866e-01, -1.5334e00, 7.3589e00, -2.1093e00, 1.2973e00, 4.7967e00),
        (-1.0213e01, 1.1973e00, 5.7352e00, -3.0372e01, -6.7799e01, -1.6289e01),
        (-7.7051e-01, 2.7279e00, -7.4602e00, 2.2928e00, -7.3310e-01, -2.5731e00),
        (2.7510e-02, 9.0090e-02, -7.9030e-02, 7.7055e-01, 4.4883e-01, 4.2620e-01),
        (4.3390e00, -1.3992e00, -8.5020e-02, 3.5346e00, 7.0398e00, 1.4263e00),
        (6.4207e-01, -1.1084e00, 1.8679e00, -5.6062e-01, 9.3190e-02, 3.3443e-01),
        (-3.3560e-02, 1.3620e-02, 2.2507e-01, -1.8569e-01, -1.5390e-02, -9.3734e-04),
        (-1.3333e-04, 2.4300e-02, 7.1420e-02, 3.7550e-02, 7.7660e-02, 8.4220e-02))),
    "Ar": ((10, 50, 150, 500, 1500), (
        (-3.6586e01, -4.8732e01, -2.3157e01, -6.8134e01, 5.5851e01, -6.2758e01),
        (1.2841e01, 3.8185e01, -8.5132e00, 3.6408e01, -7.8618e01, 2.5163e01),
        (2.3080e-02, -7.0622e-01, 1.5617e00, -7.3868e00, 1.0520e01, -7.4717e-01),
        (-1.2087e01, -2.5859e01, 1.5478e00, -1.0735e01, 2.2871e01, -6.8170e00),
        (-9.8000e-03, 1.2850e00, -1.8880e00, 6.8800e00, -7.7061e00, 6.9486e-01),
        (-2.4600e-03, -6.8710e-02, 2.2830e-01, 3.1142e-01, -1.8530e-01, 4.6946e-01),
        (4.8823e00, 5.4372e00, 2.8279e-01, 8.0440e-01, -2.1616e00, 5.9969e-01),
        (-3.7470e-02, -5.2157e-01, 5.5767e-01, -1.5740e00, 1.4123e00, -1.3487e-01),
        (1.1100e-03, 1.4016e-01, -9.9600e-02, -9.9180e-02, 1.8409e-01, -8.1380e-02),
        (1.1100e-03, 1.9120e-02, -1.5280e-02, 9.4500e-03, 6.7470e-02, 2.5840e-02))),
}
Z = {"N": 7, "Ne": 10, "Ar": 18}
EION = {"N": 14.534, "Ne": 21.565, "Ar": 15.760, "D": 13.602}
SPECIES = ("N", "Ne", "Ar")
# Convective-layer fits A(1-exp(-T/w))^s of the retained fractions, Body 2025 Table 1
MOM, POW, DEN = ((0.8858679172531956, 3.8263045353064467, 0.8282347762381935),
                 (0.8532115334413933, 5.195481324376164, 0.9642427916765323),
                 (0.5587910467003282, 2.020427078509838, 0.9600157520406738))

# q_X [W/m2], n_u [m-3], Lm, Ld [m]. Ld/L = 0.2 is the reference value of Lipschultz 2016.
CASES = {
    "ITER-A": (3.0e8, 4.0e19, 80.0, 20.0),   # SOLPS-4.3 ring 3 range, Moulton 2021 fig 2
    "ITER-B": (1.0e9, 4.0e19, 80.0, 20.0),   # narrow-width design point
    "SPARC": (2.0e9, 1.0e20, 19.2, 4.8),     # L=24 m, n_u=1e20, Kuang 2020 sec 4
    "DEMO": (1.2e9, 4.2e19, 94.4, 23.6),     # L=118 m, 1.2 GW/m2, n<4.2e19, Jaervinen 2022
}
FRS = (1.0, 1.25, 1.5, 2.0, 3.0)
NG, HG = 6000, math.log(3000.0) / 6000


def cooling(sp, T, ntau=5e16):
    edges, c = _T3[sp]
    i = sum(1 for e in edges if T > e)
    x, y = math.log10(T), math.log10(ntau / 1e19)
    a = [r[i] for r in c]
    return 10 ** (a[0] + a[1] * x + a[2] * y + a[3] * x * x + a[4] * x * y + a[5] * y * y
                  + a[6] * x ** 3 + a[7] * x * x * y + a[8] * x * y * y + a[9] * y ** 3)


_TAB = {}


def table(sp, ntau):
    if (sp, ntau) not in _TAB:
        _TAB[sp, ntau] = [cooling(sp, max(1.0, math.exp(i * HG)), ntau) for i in range(NG + 2)]
    return _TAB[sp, ntau]


def fit(T, k):
    return k[0] * (-math.expm1(-T / k[1])) ** k[2]


def layer(T):
    """Temperature at the hot edge of the convective layer and q_cc/p there (W/m2 per eV/m3)."""
    m = fit(T, MOM)
    return 2 * T * fit(T, DEN) / m, GAMMA / 2 * m / fit(T, POW) * E * math.sqrt(2 * E * T / MI)


def q_perp(p, Tt, sin_angle=math.sin(math.radians(3))):
    """Surface heat load including 15.8 eV per ion of recombination energy."""
    q = GAMMA / 2 * fit(Tt, MOM) * p * E * math.sqrt(2 * E * Tt / MI)
    return q * (1 + 15.8 / (GAMMA * Tt)) * sin_angle


class Tube:
    def __init__(self, case, fR=1.0, mix=None, zeta=1.0, alpha=None, k0=K0, ntau=5e16, scale=(1, 1), legs=None):
        q, n, Lm, Ld = CASES[case]
        self.q, self.n = q * scale[0], n * scale[1]
        self.Lm, self.Ld = legs or (Lm, Ld)
        self.bt, self.mix, self.zeta, self.alpha, self.k = 1 / fR, mix or {"N": 1.0}, zeta, alpha, k0
        ts = [(w, table(sp, ntau)) for sp, w in sorted(self.mix.items())]
        self.tab = [sum(w * t[i] for w, t in ts) for i in range(NG + 2)]
        self.hint = {}

    def lz(self, T):
        x = math.log(T) / HG if T > 1 else 0.0
        i = min(int(x), NG)
        return self.tab[i] + (x - i) * (self.tab[i + 1] - self.tab[i])

    def march(self, f, p, sf, Tt, rec=None):
        """Adaptive Bogacki-Shampine integration to s=L. Returns Q(L)/q_X and T(L)."""
        Tcc, kq = layer(Tt)
        L, Ld, bt, g, S, k = self.Lm + self.Ld, self.Ld, self.bt, (1 - self.bt) / self.Ld, self.q / self.Lm, self.k
        c, lz, zeta = f * p * p, self.lz, self.zeta
        fl = self.alpha * p * E * math.sqrt(E / ME) if self.alpha else None

        def rhs(x, u, Q, up):
            T = max(u, 1e-3) ** (2 / 7)
            b = 1.0 if up else bt + g * x
            r = c * lz(T) / (T * T)
            d = 3.5 * b * Q / k
            if fl:
                d /= max(1 - b * Q / (fl * math.sqrt(T)), 0.02)
            return d, (r * zeta - S) if up else r / b

        x, u, Q, h = sf, Tcc ** 3.5, kq * p / (bt + g * min(sf, Ld)), 1e-6
        for end, up in ([(Ld, False)] if sf < Ld else []) + [(L, True)]:
            k1 = None
            while x < end - 1e-12:
                h = min(h, end - x)
                k1 = k1 or rhs(x, u, Q, up)
                k2 = rhs(x + h / 2, u + h / 2 * k1[0], Q + h / 2 * k1[1], up)
                k3 = rhs(x + 0.75 * h, u + 0.75 * h * k2[0], Q + 0.75 * h * k2[1], up)
                un = u + h * (2 * k1[0] + 3 * k2[0] + 4 * k3[0]) / 9
                Qn = Q + h * (2 * k1[1] + 3 * k2[1] + 4 * k3[1]) / 9
                k4 = rhs(x + h, un, Qn, up)
                eu = abs(h * (-5 * k1[0] / 72 + k2[0] / 12 + k3[0] / 9 - k4[0] / 8)) / (abs(un) + 1)
                eq = abs(h * (-5 * k1[1] / 72 + k2[1] / 12 + k3[1] / 9 - k4[1] / 8)) / (abs(Qn) + 1e-3 * self.q)
                er = max(eu, eq) / 1e-6
                if er <= 1:
                    x, u, Q, k1 = x + h, un, Qn, k4
                    if rec is not None:
                        rec.append((x, u))
                    if u <= 0 or Q < -self.q:
                        return Q / self.q, 1e-3
                h *= min(4.0, max(0.2, 0.9 * (er + 1e-30) ** (-1 / 3)))
        return Q / self.q, max(u, 1e-9) ** (2 / 7)

    def guess(self, sf, Tt):
        """Reduced (thin or hot-tail Lengyel) estimate used to start Newton."""
        Ld, Lm = self.Ld, self.Lm
        bf = min(1.0, self.bt + (1 - self.bt) * sf / Ld)
        ell = Lm / 2 + max(0.0, Ld - sf) * (1 + bf) / 2
        Tcc, kq = layer(Tt)
        Tu = (Tcc ** 3.5 + 3.5 * self.q * ell / self.k) ** (2 / 7)
        m, h = 0.0, math.log(Tu / Tcc) / 400
        for i in range(400):
            T = Tcc * math.exp(h * (i + 0.5))
            m += T ** 1.5 * self.lz(T) * h
        p = self.n * Tu
        return max(1e-5, (self.q ** 2 * bf ** 2 - (kq * p) ** 2) / (2 * self.k * p * p * m)), p

    def steady(self, sf=0.0, Tt=TF, start=None):
        """Newton for (f, p) such that Q(L)=0 and T(L)=p/n_u."""
        f, p = start or self.guess(sf, Tt)

        def F(f, p):
            a, T = self.march(f, p, sf, Tt)
            return a, T * self.n / p - 1
        for it in range(40):
            r = F(f, p)
            tol = 2e-5 if it < 8 else 1e-4      # integration noise reaches 3e-5 in places
            if abs(r[0]) < tol and abs(r[1]) < tol:
                return f, p
            e = 1e-3
            a1, a2 = F(f * (1 + e), p), F(f, p * (1 + e))
            a, b, c, d = (a1[0] - r[0]) / e, (a2[0] - r[0]) / e, (a1[1] - r[1]) / e, (a2[1] - r[1]) / e
            D = a * d - b * c
            if D == 0:
                break
            df, dp = -(r[0] * d - b * r[1]) / D, -(a * r[1] - c * r[0]) / D
            m = max(abs(df) / 0.5, abs(dp) / 0.2, 1.0)
            f, p = f * (1 + df / m), p * (1 + dp / m)
        raise ArithmeticError("no steady state found")

    def f(self, sf=0.0, Tt=TF):
        """Impurity fraction of the steady state; 0 when the target is that cold without impurity."""
        try:
            return self.steady(sf, Tt)[0]
        except ArithmeticError:
            f, p = self.guess(sf, Tt)
            bf = min(1.0, self.bt + (1 - self.bt) * sf / self.Ld)
            if (layer(Tt)[1] * p) ** 2 > 0.6 * (self.q * bf) ** 2:
                return 0.0
            raise

    def front_for(self, f):
        """Front position in the leg for a given f by bisection on the stable part."""
        a, b, g = 0.0, self.Ld, None
        for _ in range(18):
            c = (a + b) / 2
            g = self.steady(c, TF, g)
            a, b = (c, b) if g[0] < f else (a, c)
        return (a + b) / 2

    def profile(self, f, p, sf, Tt, xs):
        """u=T^3.5 on xs, non-radiating 1 eV plasma below the front."""
        rec = [(sf, layer(Tt)[0] ** 3.5)]
        self.march(f, p, sf, Tt, rec)
        rx, out = [r[0] for r in rec], []
        for x in xs:
            i = min(max(bisect(rx, x), 1), len(rx) - 1)
            w = min(1.0, (x - rx[i - 1]) / (rx[i] - rx[i - 1]))
            out.append(1.0 if x <= sf else rec[i - 1][1] + w * (rec[i][1] - rec[i - 1][1]))
        return out

    def attached(self, ratio=1.06):
        """Attached branch f(T_t) on a geometric temperature grid until f reaches zero."""
        out, start, T = [], None, TF
        while T < 600:
            new = None
            for tries in (1, 0, 4, 16):      # from the last point, from the reduced model, then in smaller steps
                try:
                    if tries == 0 or not out:
                        new = self.steady(0.0, T)
                    else:
                        new = start
                        for j in range(1, tries + 1):
                            new = self.steady(0.0, out[-1][0] * (T / out[-1][0]) ** (j / tries), new)
                    break
                except ArithmeticError:
                    new = None
            if new is None:
                # legitimate only where convection alone carries the power, so that no impurity is needed
                if (layer(T)[1] * self.guess(0.0, T)[1]) ** 2 > 0.6 * (self.q * self.bt) ** 2:
                    break
                raise RuntimeError("attached branch lost at %.3g eV" % T)
            start = new
            if start[0] <= 1e-6:
                break
            out.append((T, start[0], start[1]))
            T *= ratio
        return out

    def hot(self):
        """Largest f on the attached branch, 0 if the target is cold without any impurity."""
        a = [x[1] for x in self.attached(1.12)]
        if not a:
            return 0.0
        i = max(range(len(a)), key=a.__getitem__)
        if not 0 < i < len(a) - 1:
            return a[i]
        d = a[i - 1] - 2 * a[i] + a[i + 1]
        return a[i] - (a[i + 1] - a[i - 1]) ** 2 / (8 * d) if d < 0 else a[i]

    def folds(self):
        att = self.attached()

        def refine(i, sign):
            if not 0 < i < len(att) - 1:
                return att[i][0], att[i][1]
            (x0, y0), (x1, y1), (x2, y2) = [(math.log(a[0]), a[1]) for a in att[i - 1:i + 2]]
            h, d2 = x1 - x0, y0 - 2 * y1 + y2
            t = (y0 - y2) / (2 * d2) if sign * d2 < 0 else 0.0
            return math.exp(x1 + t * h), y1 + (y2 - y0) * t / 2 + d2 * t * t / 2
        hot = max(range(len(att)), key=lambda i: att[i][1])
        cold = min(range(hot + 1) if hot else range(len(att)), key=lambda i: att[i][1])
        f5, p5 = self.steady(0.0, 5.0)
        f1, _ = self.steady(0.0, TF)
        fX, pX = self.steady(self.Ld, TF)
        Tc, fc = refine(cold, -1)
        Th, fh = refine(hot, 1)
        lo = fc if Tc <= 5 else f5        # least f with T_t <= 5 eV
        return {"f_target_front": f1, "f_5eV": f5, "T_cold_fold": Tc, "f_cold_fold": fc, "f_lo": lo, "f_X": fX,
                "has_hot_fold": Th > 5, "T_hot_fold": Th, "f_hot": fh, "window": fX / lo - 1, "access": fh / fX,
                "Tu_5eV": p5 / self.n, "Tu_X": pX / self.n, "q_perp_5eV_MW": q_perp(p5, 5.0) / 1e6}


def thin(Lm, Ld, fR):
    return fR ** 2 * (1 + Ld * (1 + 1 / fR) / Lm) ** (4 / 7)


def bisect_root(g, a, b, n=30):
    ga = g(a)
    if ga * g(b) > 0:
        return None
    for _ in range(n):
        c = math.sqrt(a * b)
        gc = g(c)
        if ga * gc > 0:
            a, ga = c, gc
        else:
            b = c
        if b / a - 1 < 2e-5:
            break
    return math.sqrt(a * b)


# ---------------------------------------------------------------- jobs

def job_fold(a):
    case, fR, mix, opt = a
    t = Tube(case, fR, dict(mix), **dict(opt))
    r = t.folds()
    r["thin_window"] = thin(t.Lm, t.Ld, fR) - 1
    return r


def job_critical_fR(a):
    """Least fR for which the attached branch ends below the X-point limit."""
    case, sp = a

    def g(fR):
        t = Tube(case, fR, {sp: 1.0})
        return t.hot() / t.f(t.Ld) - 1
    return 1.0 if g(1.0) < 0 else bisect_root(g, 1.0, 3.0, 14)


def job_critical_q(a):
    """Power scale at fR=1 below which fixed-power seeding can reach the detached window."""
    case, sp = a

    def g(m):
        t = Tube(case, 1.0, {sp: 1.0}, scale=(m, 1))
        h = t.hot()
        return h / t.f(t.Ld) - 1 if h else -1.0
    return bisect_root(g, 0.15, 3.0, 12)


def job_step(a):
    """Largest quasi-static power step from the X-point edge of the window that keeps T_t <= 5 eV."""
    case, sp, fR = a
    f = Tube(case, fR, {sp: 1.0}).f(CASES[case][3])

    def lo(m):
        t = Tube(case, fR, {sp: 1.0}, scale=(m, 1))
        return min(t.f(0.0, T) for T in (2.5, 3.0, 3.5, 4.0, 4.5, 5.0))
    m = bisect_root(lambda m: lo(m) - f, 1.0, 12.0)
    n = bisect_root(lambda s: Tube(case, fR, {sp: 1.0}, scale=(1, s)).f(0.0, 5.0) - f, 0.05, 1.0)
    return {"m_max": m, "density_window": 1 / n - 1, "thin_m_max": thin(*CASES[case][2:], fR) ** 0.7}


def job_step_fR(a):
    case, sp, m = a
    fX = Tube(case, 1.0, {sp: 1.0}).f(CASES[case][3])   # independent of fR
    return bisect_root(lambda R: Tube(case, R, {sp: 1.0}, scale=(m, 1)).f(0.0, 5.0) - fX, 1.0, 12.0, 24)


def job_front(a):
    case, sp, fR = a
    t = Tube(case, fR, {sp: 1.0})
    fx = t.f(t.Ld)
    out = []
    for z in (0.0, 0.25, 0.5, 0.75, 0.9, 1.0, 1.05, 1.2, 1.4):
        f = t.f(z * t.Ld)
        y = (z - 1) * t.Ld / t.Lm
        b = min(1.0, t.bt + (1 - t.bt) * z)
        ell = 1 + 2 * max(0.0, 1 - z) * t.Ld * (1 + b) / 2 / t.Lm
        out.append([z, f / fx, (1 - y) ** (6 / 7) if z >= 1 else b * b / ell ** (4 / 7)])
    return out


# ---------------------------------------------------------------- time-dependent solver

class Pde:
    """5(p/T) dT/dt = div Q - f p^2 L/T^2 + S, plus a latent heat eps for re-ionisation between 1 and 6 eV.

    Implicit Euler in u=T^3.5 on a fixed grid. Radiation in a segment is exact for linear u, split
    equally between its ends, so a front thinner than a cell still removes sqrt(2 k0 f p^2 Lambda).
    A cell holding the cold edge removes at most that amount; without this limit, or on a coarse grid,
    the front pins to a node and a power step looks harmless. The nl comparison below tests for it.
    """

    def __init__(self, tube, eps=0.0, nl=40, nm=25):
        t = self.t = tube
        self.eps, Ld, Lm = eps, t.Ld, t.Lm
        x = [Ld * i / nl for i in range(nl + 1)] + [Ld + Lm * (0.25 * z + 0.75 * z * z) for z in
                                                    (i / nm for i in range(1, nm + 1))]
        self.x, self.J = x, len(x)
        d = [b - a for a, b in zip(x, x[1:])]
        b = [min(1.0, t.bt + (1 - t.bt) * (p + q) / 2 / Ld) for p, q in zip(x, x[1:])]
        self.g = [2 * t.k / 7 / (h * c) for h, c in zip(d, b)]
        self.v = [h / c for h, c in zip(d, b)]
        self.vol = [((self.v[i - 1] if i else 0) + (self.v[i] if i < self.J - 1 else 0)) / 2 for i in range(self.J)]
        self.src = [0.0] * self.J
        for i in range(nl, self.J - 1):
            self.src[i] += d[i] / 2 / Lm
            self.src[i + 1] += d[i] / 2 / Lm
        w = [t.tab[i] * math.exp(1.5 * i * HG) for i in range(NG + 2)]
        self.cum = [0.0]
        for a, c in zip(w, w[1:]):
            self.cum.append(self.cum[-1] + HG / 2 * (a + c))
        z = [layer(math.exp(0.01 * i)) for i in range(620)]
        self.lt, self.lk = [a[0] for a in z], [a[1] for a in z]

    def lam(self, T):
        if T <= 1:
            return 0.0, 0.0
        x = math.log(T) / HG
        i = min(int(x), NG)
        w, tab, c = x - i, self.t.tab, self.cum
        return c[i] + w * (c[i + 1] - c[i]), tab[i] + w * (tab[i + 1] - tab[i])

    def sheath(self, T):
        t, k = self.lt, self.lk
        if T <= t[0]:
            return k[0] * max(0.0, T - 1) / (t[0] - 1)
        i = min(bisect(t, T), len(t) - 1)
        return k[i - 1] + (T - t[i - 1]) / (t[i] - t[i - 1]) * (k[i] - k[i - 1])

    def step(self, u, p, f, m, dt):
        J, g, vol = self.J, self.g, self.vol
        T0, c, qs, e5 = [z ** (2 / 7) for z in u], f * p * p, m * self.t.q, 5 * p * E / dt
        el = self.eps / dt

        def phi(T):
            z = min(1.0, max(0.0, (T - 1) / 5))
            return z * z * (3 - 2 * z)
        v = u[:]
        for it in range(12):
            T = [z ** (2 / 7) for z in v]
            la = [self.lam(z) for z in T]
            du = [2 / 7 * a / z for a, z in zip(T, v)]
            lo, di, up, r = [0.0] * J, [0.0] * J, [0.0] * J, [0.0] * J
            for i in range(J):
                a = vol[i] * e5
                r[i] = a * (1 - T0[i] / T[i]) - qs * self.src[i]
                di[i] = a * T0[i] / T[i] ** 2 * du[i]
                if el:
                    r[i] += vol[i] * el * (phi(T[i]) - phi(T0[i]))
                    if 1 < T[i] < 6:
                        z = (T[i] - 1) / 5
                        di[i] += vol[i] * el / 5 * 6 * z * (1 - z) * du[i]
            for i in range(J - 1):
                d = v[i + 1] - v[i]
                F = g[i] * d
                if T0[i] <= 1.5 and T[i + 1] > T[i]:
                    top = 7 * c * self.v[i] * g[i] * (la[i + 1][0] - la[i][0])
                    if 4 * F * F < top:         # the cold edge lies inside this cell: Q_top^2 = 2 k0 f p^2 Lambda/b^2
                        top = math.sqrt(top)
                        r[i + 1] += top
                        di[i + 1] += c * self.v[i] * g[i] * la[i + 1][1] / T[i + 1] ** 2 / top
                        continue
                r[i] -= F
                r[i + 1] += F
                di[i] += g[i]
                di[i + 1] += g[i]
                up[i] -= g[i]
                lo[i + 1] -= g[i]
                t1, t2, w = la[i][1] / T[i] ** 2, la[i + 1][1] / T[i + 1] ** 2, 0.5 * c * self.v[i]
                if abs(d) > 1e-6 * (v[i] + v[i + 1]):
                    S = 3.5 * (la[i + 1][0] - la[i][0]) / d
                    d1, d2 = (S - t1) / d, (t2 - S) / d
                else:
                    S, d1, d2 = (t1 + t2) / 2, 0.0, 0.0
                r[i] += w * S
                r[i + 1] += w * S
                di[i] += w * d1
                up[i] += w * d2
                lo[i + 1] += w * d1
                di[i + 1] += w * d2
            q0, h = p * self.sheath(T[0]) / self.t.bt, 1e-4 * T[0]
            r[0] += q0
            di[0] += (p * self.sheath(T[0] + h) / self.t.bt - q0) / h * du[0]
            for i in range(1, J):
                a = lo[i] / di[i - 1]
                di[i] -= a * up[i - 1]
                r[i] -= a * r[i - 1]
            y = [0.0] * J
            y[-1] = r[-1] / di[-1]
            for i in range(J - 2, -1, -1):
                y[i] = (r[i] - up[i] * y[i + 1]) / di[i]
            err = 0.0
            for i in range(J):
                z = min(max(v[i] - y[i], 0.35 * v[i], 0.02), 3 * v[i] + 0.1)
                err = max(err, abs(z - v[i]) / (v[i] + 1))
                v[i] = z
            if err < 1e-6:
                return v, it
        return None, 12

    def front(self, u, T=10.0):
        k = T ** 3.5
        if u[0] >= k:
            return 0.0
        for i in range(1, self.J):
            if u[i] >= k:
                return self.x[i - 1] + (k - u[i - 1]) / (u[i] - u[i - 1]) * (self.x[i] - self.x[i - 1])
        return self.x[-1]

    def hot_start(self, T=150.0):
        t = self.t
        return [T ** 3.5 + 3.5 * t.q / t.k * (min(x, t.Ld) + max(0, x - t.Ld) * (1 - max(0, x - t.Ld) / 2 / t.Lm))
                for x in self.x]

    def run(self, u, ff, mm, t1, stop=None, cap=6000):
        t, dt, p, log = 0.0, 1e-8, self.t.n * u[-1] ** (2 / 7), []
        for _ in range(cap):
            if t >= t1 * (1 - 1e-12):
                break
            dt = min(dt, t1 - t)
            v, _it = self.step(u, p, ff(t + dt), mm(t + dt), dt)
            ch = max(abs(b - a) / (a + 1e4) for a, b in zip(u, v)) if v else 9.0
            if v is None or (ch > 0.8 and dt > 1e-10):
                dt *= 0.35
                if dt < 1e-14:
                    raise ArithmeticError("time step collapsed")
                continue
            u, t = v, t + dt
            p = self.t.n * u[-1] ** (2 / 7)
            dt = min(dt * (1.6 if ch < 0.2 else 0.8 if ch > 0.5 else 1.0), t1 / 300)
            log.append((t, ff(t), mm(t), u[0] ** (2 / 7), self.front(u), u[-1] ** (2 / 7)))
            if stop and stop(log[-1]):
                break
        return u, log


def job_ramp(a):
    """Raise f linearly at fixed power from an attached plasma."""
    case, sp, fR, Tr, nl = a
    t = Tube(case, fR, {sp: 1.0})
    fh, fx = t.hot(), t.f(t.Ld)
    top, P = 1.25 * max(fh, fx), Pde(t, nl=nl)
    u, _ = P.run(P.hot_start(), lambda s: 0.3 * fh, lambda s: 1.0, 0.01)
    u, log = P.run(u, lambda s: 0.3 * fh + (top - 0.3 * fh) * s / Tr, lambda s: 1.0, Tr,
                   lambda r: r[4] > t.Ld + 0.05 * t.Lm)
    lost = next((r for r in log if r[4] > 0.02 * t.Ld), None)
    coll = next((r for r in log if r[4] > t.Ld), None)
    # "completed" is false when the step cap ended the run before the front passed the X-point or the ramp finished
    return {"f_hot": fh, "f_X": fx, "ramp_ms": 1e3 * Tr, "f_leaves_target": lost and lost[1], "f_passes_X": coll and coll[1],
            "ms_in_leg": 1e3 * (coll[0] - lost[0]) if coll else None, "passed_X": coll is not None,
            "completed": coll is not None or log[-1][0] > 0.999 * Tr}


def job_coramp(a):
    """Detach at low power, then raise power and seeding together inside the window."""
    case, sp, fR = a
    q0, Tr, pts = 0.15, 0.04, []
    for i in range(5):
        m = q0 ** (1 - i / 4)
        t = Tube(case, fR, {sp: 1.0}, scale=(m, 1))
        pts.append((m, t.f(0.0, 5.0), t.f(t.Ld)))

    def target(m, z=0.7):
        for (a0, l0, x0), (a1, l1, x1) in zip(pts, pts[1:]):
            if m <= a1 * (1 + 1e-12):
                w = math.log(m / a0) / math.log(a1 / a0)
                return (l0 * (l1 / l0) ** w) ** (1 - z) * (x0 * (x1 / x0) ** w) ** z
        return pts[-1][1] ** (1 - z) * pts[-1][2] ** z
    t = Tube(case, fR, {sp: 1.0})
    P = Pde(t)
    fh = Tube(case, fR, {sp: 1.0}, scale=(q0, 1)).hot()
    fa = math.sqrt(fh * pts[0][2])          # between the hot fold and the X-point limit at low power
    u, _ = P.run(P.hot_start(60.0), lambda s: 0.1 * fa, lambda s: q0, 0.02)
    u, l1 = P.run(u, lambda s: fa * min(1.0, 0.1 + s / 0.02), lambda s: q0, 0.04)
    ramp = (lambda s: q0 ** (1 - min(1.0, s / Tr)))
    u, l2 = P.run(u, lambda s: target(ramp(s)), ramp, 1.5 * Tr, lambda r: r[4] > t.Ld * 1.2)
    return {"start_scale": q0, "f_hot_over_f_X_at_start": fh / pts[0][2], "front_m_at_start": l1[-1][4],
            "f_end": target(1.0), "f_X_end": pts[-1][2], "front_m_end": l2[-1][4], "Tt_end": l2[-1][3],
            "detached_in_leg": 0.02 * t.Ld < l2[-1][4] <= t.Ld and l2[-1][3] < 5}


def job_dynamic_step(a):
    """Step the power on a detached steady state with f fixed, 85% of the way (in log f) to the X-point limit."""
    case, sp, fR, eps, x, nl = a
    t = Tube(case, fR, {sp: 1.0})
    f = t.f(0.0, 5.0) ** 0.15 * t.f(t.Ld) ** 0.85
    lim = bisect_root(lambda m: Tube(case, fR, {sp: 1.0}, scale=(m, 1)).f(0.0, 5.0) - f, 0.5, 12.0)
    m = x if x > 1.2 else lim * x
    sf = t.front_for(f)
    f1, p = t.steady(sf, TF)
    P = Pde(t, eps, nl)
    u, l0 = P.run(t.profile(f1, p, sf, TF, P.x), lambda s: f, lambda s: 1.0, 0.004)
    _, l1 = P.run(u, lambda s: f, lambda s: m, 0.012, lambda r: r[3] > 5, 12000)
    A = 5 * p * E * math.log(100)
    # closed-form single-pass bounds with energy density eps (neutrals only) at fixed upstream density
    vol = sum(sf / 400 / (t.bt + (1 - t.bt) * sf * (i + 0.5) / 400 / t.Ld) for i in range(400))
    after = Tube(case, fR, {sp: 1.0}, scale=(m, 1)).front_for(f) if m < lim else None
    return {"m": m, "steady_limit": lim, "f": f, "front_m_after_steady_theory": after, "front_m": sf, "front_m_before": l0[-1][4],
            "reattached": l1[-1][3] > 5, "completed": l1[-1][3] > 5 or l1[-1][0] > 0.999 * 0.012, "ms": 1e3 * l1[-1][0], "front_m_after": l1[-1][4],
            "neutral_only_lower_bound_ms": 1e3 * eps * vol / (t.q * (m - m ** (2 / 7))) if m > 1 else None,
            "with_plasma_heating_ms": 1e3 * (eps + A) * vol / (t.q * (m - m ** (2 / 7))) if m > 1 else None}


# ---------------------------------------------------------------- impurity budget

def enrichment(sp, p0=10.0):
    """Kallenbach et al. 2024 regression, quoted accuracy a factor of two."""
    return 41.0 * Z[sp] ** -0.5 * p0 ** -0.4 * (EION[sp] / EION["D"]) ** -5.8


# ---------------------------------------------------------------- certificate proposals

def rat(x, digits=9):
    return str(Fraction("%.*g" % (digits, x)))


def job_box(a):
    """Centre and preconditioner for a two-dimensional sign-change test in (f, T_u) at m times the nominal power."""
    case, sp, fR, Tt, m = a
    t = Tube(case, fR, {sp: 1.0}, scale=(m, 1))
    f, p = t.steady(0.0, Tt)
    Tu = p / t.n

    def F(f, Tu):
        a, T = residual(t, f, Tu, Tt)
        return a, T
    e = 1e-3
    c1, c0, d1, d0 = F(f * (1 + e), Tu), F(f * (1 - e), Tu), F(f, Tu * (1 + e)), F(f, Tu * (1 - e))
    J = [(c1[0] - c0[0]) / 2 / e, (d1[0] - d0[0]) / 2 / e, (c1[1] - c0[1]) / 2 / e, (d1[1] - d0[1]) / 2 / e]
    D = J[0] * J[3] - J[1] * J[2]
    r = F(f, Tu)
    f -= f * (J[3] * r[0] - J[1] * r[1]) / D
    Tu -= Tu * (-J[2] * r[0] + J[0] * r[1]) / D
    M = [J[3] / D, -J[1] / D, -J[2] / D, J[0] / D]
    return {"case": case, "species": sp, "fR": str(Fraction(fR)), "Tt": str(Fraction(Tt)), "m": str(Fraction(m)), "f": rat(f), "Tu": rat(Tu),
            "M": [rat(m, 5) for m in M]}


def residual(t, f, Tu, Tt):
    """Mismatch of Q^2 and of s where the leg solution meets the exact upstream solution."""
    p, n = t.n * Tu, 4000
    c = 2 * t.k / 3.5 * f * p * p
    A = 4 / 7 * t.k * t.q / t.Lm
    uu, s, y, u = Tu ** 3.5, 0.0, 0.0, Tu ** 3.5
    h = math.log(1.5) / n
    T = Tu
    while True:
        T1 = T * math.exp(-h)
        u1 = T1 ** 3.5
        m = A - c * t.lz(math.sqrt(T * T1)) / (T * T1)
        y1 = y + m * (u - u1)
        ds = t.k / 3.5 * 2 * (u - u1) / (math.sqrt(y) + math.sqrt(y1))
        if s + ds >= t.Lm:
            w = (t.Lm - s) / ds
            TX, yX = T * (T1 / T) ** w, y + w * (y1 - y)
            break
        s, y, T, u = s + ds, y1, T1, u1
    Tcc, kq = layer(Tt)
    T, y, s, u = Tcc, (kq * p / t.bt) ** 2, 0.0, Tcc ** 3.5
    N = 3000
    h = math.log(TX / Tcc) / N
    for i in range(N):
        T1 = T * math.exp(h)
        u1 = T1 ** 3.5
        b = min(1.0, t.bt + (1 - t.bt) * s / t.Ld)
        r = c * t.lz(math.sqrt(T * T1)) / (T * T1)
        y1 = y + r / b ** 2 * (u1 - u)
        ds = t.k / 3.5 * 2 * (u1 - u) / (math.sqrt(y) + math.sqrt(y1)) / b
        bm = min(1.0, t.bt + (1 - t.bt) * (s + ds / 2) / t.Ld)
        y1 = y + r / bm ** 2 * (u1 - u)
        s += t.k / 3.5 * 2 * (u1 - u) / (math.sqrt(y) + math.sqrt(y1)) / bm
        T, y, u = T1, y1, u1
    return (y - yX) / t.q ** 2, s / t.Ld - 1


def job_xbox(a):
    case, sp = a
    t = Tube(case, 1.0, {sp: 1.0})
    f, p = t.steady(t.Ld, TF)
    return {"case": case, "species": sp, "f": rat(f, 6), "Tu_lo": rat(p / t.n * 0.9994, 7), "Tu_hi": rat(p / t.n * 1.0006, 7)}


# ---------------------------------------------------------------- driver

def tidy(x):
    if isinstance(x, bool) or x is None or isinstance(x, (str, int)):
        return x
    if isinstance(x, float):
        return float("%.5g" % x)
    if isinstance(x, dict):
        return {str(k): tidy(v) for k, v in x.items()}
    return [tidy(v) for v in x]


def call(a):
    return globals()[a[0]](a[1])


STEPS = ((2, 1), (2, 2), (3, 2), (3, 3))      # (power factor, fR) pairs with a certified steady state at 5 eV


def down(x):
    """Round down to 0.01 after giving away 0.005, as a rational string."""
    return str(Fraction(math.floor(100 * (x - 0.005)), 100))


def make_claims(certs):
    """Statements about pairs of certified intervals. The verifier recomputes the intervals and decides each one."""
    def band(ct, eps):
        f, r = float(Fraction(ct["f"])), eps * sum(abs(float(Fraction(z))) for z in ct["M"][:2])
        return f * (1 - r), f * (1 + r)
    f5 = {(c["case"], c["species"], c["fR"], c["m"]): band(c, 0.02) for c in certs["steady_leg"]}
    fX = {(c["case"], c["species"]): float(Fraction(c["f"])) for c in certs["steady_x"]}
    out = []
    for (c, sp), x in fX.items():
        for R in ("1", "2"):
            out.append({"kind": "window", "case": c, "species": sp, "fR": R, "at_least": down(x * 0.99 / f5[c, sp, R, "1"][1] - 1)})
            need = f5[c, sp, R, "1"][0] * Z[sp] * (Z[sp] - 1) / ({"DEMO": 5.0}.get(c, 4.3) * 0.6)
            out.append({"kind": "enrichment", "case": c, "species": sp, "fR": R, "at_least": down(need)})
        out.append({"kind": "widening", "case": c, "species": sp, "at_least": down(f5[c, sp, "1", "1"][0] / f5[c, sp, "2", "1"][1])})
        out.append({"kind": "hysteresis", "case": c, "species": sp})
        for m, R in STEPS:
            out.append({"kind": "step", "case": c, "species": sp, "fR": str(R), "m": str(m), "fits": f5[c, sp, str(R), str(m)][1] < x})
    for R in FRS:
        w = math.floor(1000 * (thin(4, 1, R) - 1))
        out.append({"kind": "thin_window", "fR": str(Fraction(R)), "at_least": str(Fraction(w, 1000)), "at_most": str(Fraction(w + 1, 1000))})
    for m, a, b in ((2, "29/20", "3/2"), (3, "2", "201/100")):
        out.append({"kind": "thin_step", "m": str(m), "fR_above": a, "fR_below": b})
    return out


def main(path):
    J, S1 = {}, SPECIES
    for c in CASES:
        for sp in S1:
            for R in FRS:
                J["folds", c, sp, "%g" % R] = ("job_fold", (c, R, ((sp, 1.0),), ()))
            J["critical_fR", c, sp] = ("job_critical_fR", (c, sp))
            J["critical_q_scale", c, sp] = ("job_critical_q", (c, sp))
            for R in (1.0, 1.5, 2.0):
                J["power_step", c, sp, "%g" % R] = ("job_step", (c, sp, R))
            for m in (2.0, 3.0):
                J["fR_for_power_step", c, sp, "%g" % m] = ("job_step_fR", (c, sp, m))
    for c, sp in (("ITER-B", "N"), ("ITER-B", "Ne"), ("ITER-B", "Ar")):
        for R in (1.0, 2.0):
            J["front_position", c, sp, "%g" % R] = ("job_front", (c, sp, R))
    for sp in S1:
        for name, opt in (("flux limit 0.2", {"alpha": 0.2}), ("kappa0 1500", {"k0": 1500.0}),
                          ("kappa0 2600", {"k0": 2600.0}), ("ne tau 2e16", {"ntau": 2e16}),
                          ("ne tau 1e17", {"ntau": 1e17}), ("upstream impurity 0.5", {"zeta": 0.5}),
                          ("upstream impurity 0.25", {"zeta": 0.25}), ("Ld/L 0.1", {"legs": (90.0, 10.0)}),
                          ("Ld/L 0.4", {"legs": (60.0, 40.0)}), ("n_u x1.5", {"scale": (1, 1.5)})):
            for R in (1.0, 2.0):
                J["sensitivity", name, sp, "%g" % R] = ("job_fold", ("ITER-B", R, ((sp, 1.0),), tuple(opt.items())))
    for a, b in (("N", "Ne"), ("N", "Ar"), ("Ne", "Ar")):
        for w in (0.25, 0.5, 0.75):
            J["mixtures", a + "+" + b, "%g" % w] = ("job_mix", (a, b, w))
    for c, sp in (("ITER-B", "N"), ("ITER-B", "Ne"), ("SPARC", "N"), ("SPARC", "Ar"), ("DEMO", "Ar")):
        for R in (1.0, 2.0):
            J["pde_seeding_ramp", c, sp, "%g" % R] = ("job_ramp", (c, sp, R, 0.03, 40))
    J["pde_seeding_ramp", "ITER-B", "N", "2 slow"] = ("job_ramp", ("ITER-B", "N", 2.0, 0.06, 40))
    J["pde_seeding_ramp", "ITER-B", "N", "2 fine grid"] = ("job_ramp", ("ITER-B", "N", 2.0, 0.03, 80))
    J["pde_co_ramp", "ITER-B", "N", "1"] = ("job_coramp", ("ITER-B", "N", 1.0))
    for R in (1.0, 2.0):
        for lab, x in (("0.93 of limit", 0.93), ("1.07 of limit", 1.07), ("2x", 2.0), ("3x", 3.0)):
            J["pde_power_step", "ITER-B", "N", "%g" % R, lab] = ("job_dynamic_step", ("ITER-B", "N", R, 4806.5, x, 80))
    J["pde_power_step", "ITER-B", "N", "2", "3x coarse grid"] = ("job_dynamic_step", ("ITER-B", "N", 2.0, 4806.5, 3.0, 40))
    for c in ("ITER-B", "SPARC", "DEMO"):
        for sp in S1:
            J["cert_x", c, sp] = ("job_xbox", (c, sp))
            for R in (1.0, 2.0):
                J["cert_leg", c, sp, "%g" % R, "5"] = ("job_box", (c, sp, R, 5, 1))
            J["cert_leg", c, sp, "1", "hot"] = ("job_box", (c, sp, 1.0, 80 if sp != "Ar" else 60, 1))
            for m, R in STEPS:
                J["cert_leg", c, sp, "%g" % R, "step%d" % m] = ("job_box", (c, sp, float(R), 5, m))
    keys = list(J)
    cost = {"job_step": 5, "job_critical_fR": 9, "job_critical_q": 9, "job_dynamic_step": 12, "job_ramp": 20, "job_coramp": 30}
    order = sorted(keys, key=lambda k: (-cost.get(J[k][0], 1), k))
    with Pool(min(4, os.cpu_count() or 1)) as pool:
        res = dict(zip(order, pool.imap(call, [J[k] for k in order], chunksize=1)))
    out = {}
    for k in keys:
        d = out
        for x in k[:-1]:
            d = d.setdefault(x, {})
        d[k[-1]] = res[k]
    budget = {}
    for c, cal in (("ITER-A", 4.3), ("ITER-B", 4.3), ("SPARC", 4.3), ("DEMO", 5.0)):
        for sp in S1:
            for R in FRS:
                f = out["folds"][c][sp]["%g" % R]["f_lo"] / cal
                need = f * Z[sp] * (Z[sp] - 1) / 0.6
                budget.setdefault(c, {}).setdefault(sp, {})["%g" % R] = {
                    "f_divertor": f, "enrichment_needed": need, "enrichment_scaling": enrichment(sp),
                    "delta_Zeff": f * Z[sp] * (Z[sp] - 1) / enrichment(sp), "dilution": f * Z[sp] / enrichment(sp)}
    out["impurity_budget"] = budget
    leg, hot = [], []
    for c in out["cert_leg"]:
        for sp in S1:
            x = out["cert_leg"][c][sp]
            leg += [x["1"]["5"], x["2"]["5"]] + [x["%d" % R]["step%d" % m] for m, R in STEPS]
            hot.append(x["1"]["hot"])
    certs = {"schema": "divertor-certs-2", "steady_leg": leg, "steady_hot": hot,
             "steady_x": [out["cert_x"][c][sp] for c in out["cert_x"] for sp in S1]}
    certs["claims"] = make_claims(certs)
    del out["cert_leg"], out["cert_x"]
    receipt = {"model": {"cases": {k: dict(zip(("q_X", "n_u", "L_main", "L_leg"), v)) for k, v in CASES.items()},
                         "kappa0": K0, "ne_tau": 5e16, "gamma": GAMMA, "delta_Zeff_budget": 0.6,
                         "calibration": {"ITER": 4.3, "SPARC": 4.3, "DEMO": 5.0}},
               "results": tidy(out), "certificates": certs}
    with open(path, "w", encoding="utf-8") as h:
        json.dump(receipt, h, indent=1, sort_keys=True)
        h.write("\n")


def job_mix(a):
    x, y, w = a
    pure = [Tube("ITER-B", 1.0, {s: 1.0}).f(0.0, 5.0) for s in (x, y)]
    # w is the share of the radiating capacity supplied by y
    m = {x: (1 - w) * pure[0], y: w * pure[1]}
    r = {}
    for R in (1.0, 2.0):
        o = job_fold(("ITER-B", R, tuple(m.items()), ()))
        r["%g" % R] = {k: o[k] for k in ("f_lo", "f_X", "f_hot", "window", "access")}
    r["harmonic_error"] = r["1"]["f_lo"] - 1
    return r


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), "divertor_certificates.json"))
