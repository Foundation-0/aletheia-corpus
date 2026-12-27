#!/usr/bin/env python3
"""Coupled concentration-polarization / porous-support transport solver and head-to-head
benchmark for seawater (35 g/L) to near-saturated brine (250 g/L) NaCl concentration.

Thermodynamics  Pitzer NaCl at 25 C, constant partial molar volumes (so the hydraulic work
                P*V, the osmotic pressure and the Gibbs energy are mutually consistent exactly).
Membrane        J  = A (dP - pi_fm + pi_i),   Js = B (c_fm - c_i)
                film theory on both faces, Loeb-Manjikian support resistance S/D on the sweep face.
Modules         counterflow boundary-value problems, marched in feed molality from the brine end;
                hydraulic end pressures closed by fixed-point iteration.
Batch RO        tank balance in time, each instant with its own axially resolved module.
Every loss is integrated from its own local entropy-production formula, NOT by difference.
SI units: flows kg water/s and mol salt/s, pressure Pa (gauge), flux m/s.
"""
import json, math, sys, os
from pathlib import Path
from math import sqrt, exp, log

# ---------------------------------------------------------------- physical constants
R, T0, MW, VW = 8.314462618, 298.15, 0.01801528, 18.07e-6
VSALT = 20.0e-6                 # constant partial molar volume of NaCl, m3/mol
VKG = VW / MW                   # m3 per kg water
MNACL = 58.443e-3
AP, BP, B0, B1, CP = 0.3915, 1.2, 0.0765, 0.2664, 0.00127
RT2 = 2 * R * T0
KWH = 3.6e6
LMH = 1e-3 / 3600


class Infeasible(Exception):
    pass


def phi(m):
    s = sqrt(m)
    return 1 - AP * s / (1 + BP * s) + m * (B0 + B1 * exp(-2 * s)) + CP * m * m


def lngam(m):
    s = sqrt(m); e = exp(-2 * s)
    return (-AP * (s / (1 + BP * s) + 2 / BP * log(1 + BP * s))
            + 2 * B0 * m + 0.5 * B1 * (1 - e * (1 + 2 * s - 2 * m)) + 1.5 * CP * m * m)


PIK = RT2 * MW / VW


def pi_m(m):
    """Osmotic pressure (Pa) = -RT ln(a_w)/Vw at molality m."""
    if m <= 0:
        return 0.0
    return PIK * m * phi(m)


def gsol(m):
    """Mixing Gibbs energy per kg water (J/kg), reference states drop out of every balance."""
    return RT2 * m * (log(m) + lngam(m) - phi(m)) if m > 0 else 0.0


def mus(m):
    return RT2 * (log(m) + lngam(m))


def c_of_m(m):
    return m / (VKG + VSALT * m)


def m_of_c(c):
    return c * VKG / (1 - VSALT * c)


def m_of_gL(g):
    return m_of_c(g / MNACL)          # g/L = kg/m3, so (kg/m3)/(kg/mol) = mol/m3


def gL_of_m(m):
    return c_of_m(m) * MNACL


def vol(w, s):
    return w * VKG + s * VSALT


# ---------------------------------------------------------------- shared membrane, machine and channel data
class Phys:
    """One membrane, one channel, one set of machines, used by every architecture."""

    def __init__(self, A_lmh_bar=1.5, B_lmh=0.10, S_um=400.0, km=2.2e-5, D=1.5e-9,
                 u=0.08, h=0.8e-3, dpdz=3460.0, eta_p=0.85, eta_erd=0.96, Pmax=75e5,
                 mvr_dT=4.0, mvr_eta=0.75, mvr_T=373.15, mvr_h=2.257e6, mvr_U=2500.0):
        self.__dict__.update(A_lmh_bar=A_lmh_bar, B_lmh=B_lmh, S_um=S_um, km=km, D=D, u=u, h=h,
                             dpdz=dpdz, eta_p=eta_p, eta_erd=eta_erd, Pmax=Pmax, mvr_dT=mvr_dT,
                             mvr_eta=mvr_eta, mvr_T=mvr_T, mvr_h=mvr_h, mvr_U=mvr_U)
        self.A = A_lmh_bar * LMH / 1e5
        self.B = B_lmh * LMH
        self.K = S_um * 1e-6 / D                 # support resistance to diffusion, s/m
        self.wf = dpdz * u * h / 2               # channel friction power per membrane area, W/m2

    def asdict(self):
        keys = ("A_lmh_bar B_lmh S_um km D u h dpdz eta_p eta_erd Pmax mvr_dT mvr_eta mvr_T "
                "mvr_h mvr_U").split()
        return {k: self.__dict__[k] for k in keys}


def flux(ph, mf, ms, dP, J0=None):
    """Solve the local coupled water/salt flux problem. ms=None means RO (permeate side is the
    local permeate itself). Returns (J, Js, c_fm, c_i, c_x, q)."""
    A, B, k, K = ph.A, ph.B, ph.km, ph.K
    cf = c_of_m(mf)
    cs = c_of_m(ms) if ms is not None else None

    def res(J):
        E = exp(J / k)
        if cs is None:
            # J is solvent volume flux. The salt in the permeate also occupies volume.
            # Solve q J/B = cf E + (1-E)q - q/(1+Vs q) for its positive root.
            a = J/B + E - 1
            b = 1 + a - VSALT*cf*E
            q = 2*cf*E/(b + sqrt(b*b + 4*VSALT*a*cf*E))
            cfm = q + (cf - q) * E
            ci = q/(1 + VSALT*q); cx = ci
        else:
            g1 = exp(-J / k); G = g1 * exp(-J * K)
            q = (cf * E - cs * G) / (J / B + E - G)
            cfm = q + (cf - q) * E
            cx = q + (cs - q) * g1
            ci = q + (cs - q) * G
        return J - A * (dP - pi_m(m_of_c(cfm)) + pi_m(m_of_c(ci))), cfm, ci, cx, q

    drive = dP - pi_m(mf) + (pi_m(ms) if ms is not None else 0.0)
    if drive <= 0:
        raise Infeasible("no driving force")
    # RO: the local permeate is itself salty, so the flux can exceed A*(dP - pi_f); bracket with A*dP
    hi = A * (dP if cs is None else drive * 1.05) + 1e-12
    lo = 1e-13
    x0 = J0 if (J0 is not None and lo < J0 < hi) else min(0.2 * hi, A * drive)
    f0 = res(x0)[0]
    if f0 > 0: hi = x0
    else: lo = x0
    x1 = x0 * (1.02 if f0 < 0 else 0.98)
    for _ in range(80):
        r = res(x1); f1 = r[0]
        if f1 > 0: hi = min(hi, x1)
        else: lo = max(lo, x1)
        if abs(f1) < 1e-15 * 1e-2 or abs(x1 - x0) < 1e-14 * x1:
            break
        x2 = x1 - f1 * (x1 - x0) / (f1 - f0) if f1 != f0 else 0.5 * (lo + hi)
        if not (lo < x2 < hi):
            x2 = 0.5 * (lo + hi)
        x0, f0, x1 = x1, f1, x2
    J, (_, cfm, ci, cx, q) = x1, r
    return J, q * J, cfm, ci, cx, q


LOC = ["visc", "salt", "ecp_feed", "icp", "ecp_sweep"]


def local_loss(ph, J, Js, mf, ms, dP, cfm, ci, cx):
    """T0 * local entropy production by layer, W/m2 (each from its own flux-force product)."""
    mfm, mi = m_of_c(cfm), m_of_c(ci)
    pf, pfm, pi_ = pi_m(mf), pi_m(mfm), pi_m(mi)
    uf, ufm, ui = mus(mf), mus(mfm), mus(mi)
    visc = J * J / ph.A
    salt = Js * (VSALT * dP + ufm - ui)
    ecpf = J * (pfm - pf) - Js * (ufm - uf)
    if ms is None:
        return visc, salt, ecpf, 0.0, 0.0
    mx = m_of_c(cx)
    px, ux, ps, us = pi_m(mx), mus(mx), pi_m(ms), mus(ms)
    icp = J * (px - pi_) - Js * (ux - ui)
    ecps = J * (ps - px) - Js * (us - ux)
    return visc, salt, ecpf, icp, ecps


# ---------------------------------------------------------------- loss ledger
CATS = ["viscous_mean_flux", "overpressure_nonuniform_flux", "salt_back_diffusion", "ecp_feed",
        "icp_support", "ecp_sweep", "channel_friction", "stream_mixing", "erd", "pump",
        "mvr_compressor", "mvr_heat_transfer", "mvr_level_and_composition"]


class Ledger:
    def __init__(self):
        self.loss = dict.fromkeys(CATS, 0.0)
        self.visc = 0.0; self.area = 0.0; self.JA = 0.0
        self.hyd = 0.0; self.rec = 0.0; self.elec_mvr = 0.0
        self.perm_w = 0.0; self.perm_s = 0.0; self.perm_g = 0.0
        self.dist_w = 0.0; self.heat_area = 0.0
        self.modules = []; self.streams = {}; self.minJ = 1.0; self.Pmaxseen = 0.0
        self.hyd_items = []

    def add_local(self, Y):
        self.visc += Y[0]
        for i, k in enumerate(["salt_back_diffusion", "ecp_feed", "icp_support", "ecp_sweep"]):
            self.loss[k] += Y[i + 1]
        self.loss["channel_friction"] += Y[5]

    def pump(self, V, dP, name):
        self.hyd += V * dP; self.hyd_items.append([name, "pump", V, dP])

    def erd(self, V, dP, name, ph):
        self.rec += ph.eta_erd * V * dP
        self.loss["erd"] += (1 - ph.eta_erd) * V * dP
        self.hyd_items.append([name, "erd", V, dP])


# ---------------------------------------------------------------- marched module segments
def march(ph, m_hi, m_lo, Lw, Dw, Ds, Ph, Ps, n, kind, rec=None, audit=True):
    """RK4 from the concentrated end (m_hi) to the dilute end (m_lo) with feed molality as the
    independent variable. kind 'oaro' or 'ro'. For oaro: sweep water = Lw-Dw, salt = m*Lw-Ds, which
    makes water and salt conservation exact invariants of the discretisation."""
    span = m_hi - m_lo; h = 1.0 / n
    y = [Lw, 0.0, Ph, Ps] + [0.0] * 6 + [0.0, 0.0]
    Jg = [None]
    ro = kind == "ro"

    def rhs(m, y):
        Lw, Ph, Ps = y[0], y[2], y[3]
        if ro:
            ms = None; Vw = Vs = 0.0
        else:
            Vw = Lw - Dw; Vs = m * Lw - Ds
            if Vw <= 0 or Vs <= 0:
                raise Infeasible("sweep exhausted")
            ms = Vs / Vw
            if ms > 6.2:
                raise Infeasible("sweep above saturation")
        dP = Ph - Ps
        J, Js, cfm, ci, cx, q = flux(ph, m, ms, dP, Jg[0])
        Jg[0] = J
        Jk = J / VKG
        den = m * Jk - Js
        if den <= 0:
            raise Infeasible("salt leak exceeds water flux")
        a = Lw / den
        d = [Jk * a, a, ph.wf / vol(Lw, m * Lw) * a, 0.0]
        if not ro:
            d[3] = -ph.wf / vol(Vw, Vs) * a
        if audit:
            l = local_loss(ph, J, Js, m, ms, dP, cfm, ci, cx)
            d += [x * a for x in l] + [ph.wf * a * (1 if ro else 2)]
            d += [J * a, (Jk * gsol(Js / Jk) * a if ro else 0.0)]
        else:
            d += [0.0] * 6 + [J * a, 0.0]
        return d, (J, Js, cfm, ci, cx, ms)

    def f(t, y):                                            # graded: m = m_hi - span*t^2 resolves the pinch
        d, e = rhs(m_hi - span * t * t, y)
        w = 2 * span * t
        return [w * x for x in d], e

    for i in range(n):
        t = i * h
        k1, e = f(t, y)
        if rec is not None:
            rec.append([m_hi - span * t * t, y[0], y[1], y[2], y[3], e[0], e[1]])
        k2, _ = f(t + h / 2, [a + h / 2 * b for a, b in zip(y, k1)])
        k3, _ = f(t + h / 2, [a + h / 2 * b for a, b in zip(y, k2)])
        k4, _ = f((i + 1) * h, [a + h * b for a, b in zip(y, k3)])
        y = [a + h / 6 * (p + 2 * q + 2 * r + s) for a, p, q, r, s in zip(y, k1, k2, k3, k4)]
    if rec is not None:
        _, e = rhs(m_lo, y)
        rec.append([m_lo, y[0], y[1], y[2], y[3], e[0], e[1]])
    return y


def oaro_section(ph, led, name, m_hi, m_lo, Lw, V0, sweeps, Pin, n, audit=True, fp=14):
    """One pressure section of a counterflow module, brine end m_hi, dilute end m_lo.
    V0=(w,s) is sweep already flowing in at the brine end; sweeps=[(w, m_tap)] are pending flows that
    are drawn from the pressurised channel where its molality equals m_tap (matched composition).
    Returns (Lw_dilute, (Vw,Vs), draw list, P_out, P_sweep_in)."""
    taps = sorted([t for t in sweeps if m_lo < t[1] < m_hi], key=lambda t: -t[1])
    pts = [m_hi] + [t[1] for t in taps] + [m_lo]
    Pout, Psin = Pin - 1e5, 0.5e5
    Vw0 = V0[0]; Vs0 = V0[1]
    best = None
    for it in range(fp):
        Lk = Lw; Dw = Lw - Vw0; Ds = m_hi * Lw - Vs0
        Ph, Ps = Pout, Psin
        segs = []; draws = []
        last = it == fp - 1 or (best is not None and best < 1e-9)
        tot = [0.0] * 8; area = 0.0
        for j in range(len(pts) - 1):
            nn = max(4, int(round(n * (pts[j] - pts[j + 1]) / (m_hi - m_lo))))
            rec = [] if last else None
            y = march(ph, pts[j], pts[j + 1], Lk, Dw, Ds, Ph, Ps, nn, "oaro", rec, audit and last)
            segs.append(dict(name=name, kind="oaro", Dw=Dw, Ds=Ds, area0=area, rec=rec))
            Lk, Ph, Ps = y[0], y[2], y[3]
            area += y[1]
            tot = [a + b for a, b in zip(tot, y[4:])]
            if j < len(taps):                                # w>0: sweep drawn here; w<0: return injected here
                w, mt = taps[j]
                Lk += w; Dw += w; Ds += w * mt
                draws.append((w, mt, Ph))
        eh, es = Ph - Pin, Ps - 0.0
        Pout -= eh; Psin -= es
        best = max(abs(eh), abs(es)) / Pin
        if last:
            break
    led.add_local(tot[:6]); led.JA += tot[6]; led.area += area
    led.modules += segs
    led.Pmaxseen = max(led.Pmaxseen, Pin)
    return Lk, (Lk - Dw, m_lo * Lk - Ds), draws, Pout + eh, Psin + es


def ro_continuous(ph, led, m_out, Lw, Pin, V1, m_feed, n, audit=True, name="RO"):
    """Single-stage continuous RO delivering Lw kg water at m_out. The inlet is feed plus the return
    stream V1=(w,s), mixed. Inlet molality solved so that the implied raw feed has molality m_feed."""
    def run(m_in, Pout, rec=None, aud=False):
        return march(ph, m_out, m_in, Lw, 0, 0, Pout, 0.0, n, "ro", rec, aud)

    Pout = Pin - 1e5

    def close(m_in):
        nonlocal Pout
        for _ in range(12):
            y = run(m_in, Pout)
            e = y[2] - Pin; Pout -= e
            if abs(e) < 1e-8 * Pin: break
        return y, (m_in * y[0] - V1[1]) - m_feed * (y[0] - V1[0])

    a, b = m_feed, m_feed * 1.05 + 0.02
    if V1[0] == 0:
        m_in = m_feed
        close(m_in)
    else:
        fa, fb = close(a)[1], close(b)[1]
        for _ in range(40):
            c = b - fb * (b - a) / (fb - fa)
            if not c > 0.05 or c >= m_out: raise Infeasible("RO inlet closure")
            a, fa, b = b, fb, c
            if abs(b - a) < 1e-13: break
            fb = close(b)[1]
            if fb == fa: break
        m_in = b; close(m_in)
    rec = []
    y = run(m_in, Pout, rec, audit)
    led.add_local(y[4:10]); led.JA += y[10]; led.area += y[1]; led.perm_g += y[11]
    led.modules.append(dict(name=name, kind="ro", Dw=0.0, Ds=0.0, area0=0.0, rec=rec))
    led.perm_w += y[0] - Lw; led.perm_s += m_in * y[0] - m_out * Lw
    led.Pmaxseen = max(led.Pmaxseen, Pin)
    F = (y[0] - V1[0], m_in * y[0] - V1[1])
    led.loss["stream_mixing"] += (F[0] * gsol(F[1] / F[0]) + (V1[0] * gsol(V1[1] / V1[0]) if V1[0] else 0)
                                  - y[0] * gsol(m_in))
    led.pump(vol(y[0], m_in * y[0]), Pin, name + " feed")
    return F, Pout


# ---------------------------------------------------------------- batch RO
class BatchModule:
    """Axially resolved module at one instant of the batch, per m2 of membrane."""

    def __init__(self, ph, jset, ypass=0.1, na=6):
        self.ph, self.j, self.y, self.na = ph, jset, ypass, na
        self.P = None
        self.kink = 1e9                                     # tank molality above which the cap binds
        self.cache = {}

    def axial(self, mT, Pin, jref):
        ph = self.ph; n = self.na; da = 1.0 / n
        Q = jref / self.y                                   # recirculation, m3/s per m2
        w0 = Q / (VKG + VSALT * mT)
        y = [w0, mT * w0, Pin] + [0.0] * 7
        Jg = [None]

        def rhs(y):
            m = y[1] / y[0]
            J, Js, cfm, ci, cx, q = flux(ph, m, None, y[2], Jg[0]); Jg[0] = J
            Jk = J / VKG
            l = local_loss(ph, J, Js, m, None, y[2], cfm, ci, cx)
            return [-Jk, -Js, -ph.wf / vol(y[0], y[1])] + list(l[:3]) + [ph.wf, J, Jk * gsol(Js / Jk), J * J]
        for _ in range(n):
            k1 = rhs(y); k2 = rhs([a + da / 2 * b for a, b in zip(y, k1)])
            k3 = rhs([a + da / 2 * b for a, b in zip(y, k2)]); k4 = rhs([a + da * b for a, b in zip(y, k3)])
            y = [a + da / 6 * (p + 2 * q + 2 * r + s) for a, p, q, r, s in zip(y, k1, k2, k3, k4)]
        return w0, y

    def state(self, mT):
        """Pressure for the set mean flux, or Pmax with declining flux once the cap binds."""
        if mT in self.cache:
            return self.cache[mT]
        ph = self.ph; js = self.j
        P0 = self.P or min(ph.Pmax, pi_m(mT) * 1.1 + js / ph.A + 2e5)
        w0, y = self.axial(mT, ph.Pmax, js)                 # recirculation is set by velocity, not flux
        if mT >= self.kink - 1e-12:
            Pin = ph.Pmax
        else:
            a, b = P0, P0 * 1.003
            lo = pi_m(mT) + 0.3e5
            a = max(a, lo); b = max(b, lo * 1.001)
            fa = self.axial(mT, a, js)[1][7] - js
            for _ in range(40):
                w0, y = self.axial(mT, b, js); fb = y[7] - js
                if abs(fb) < 1e-13 * js or fb == fa: break
                c = max(b - fb * (b - a) / (fb - fa), lo)
                a, fa, b = b, fb, c
            Pin = b
            self.P = b
        w1, s1, PT = y[0], y[1], y[2]
        m1 = s1 / w1
        # mixing of the module return (m1) into the tank (mT): exergy destroyed, W/m2
        muw = gsol(mT) - mT * mus(mT)
        mix = w1 * (gsol(m1) - muw - m1 * mus(mT))
        jk, jsalt = w0 - w1, mT * w0 - s1
        Q = vol(w0, mT * w0)
        hyd = PT * vol(jk, jsalt) + Q * (Pin - PT)
        self.cache[mT] = out = dict(
            Pin=Pin, PT=PT, jk=jk, js=jsalt, J=y[7], hyd=hyd, mix=mix,
            loc=(y[9] / ph.A, y[4], y[5], 0.0, 0.0, y[6]), gperm=y[8])
        return out


def batch_ro(ph, led, m_f, Lw, returns, m_feed, jset, hold, n, na, ypass=0.1, isohaline=True, down=0.05,
             name="batch RO"):
    """Tank balance marched backwards from the discharge composition m_f. Diluted sweep streams
    returns=[(w,s)] are injected when the tank molality equals their own (isohaline), otherwise, or if
    they are more dilute than the cycle-start blend, they are mixed with the feed at cycle start."""
    mod = BatchModule(ph, jset, ypass, na)
    ret = hold * Lw                                         # brine retained in the module between cycles
    KEYS = 12
    returns = [r for r in returns if r[0] > 0]
    pend = sorted(returns, key=lambda r: -r[1] / r[0])
    brk = [r[1] / r[0] for r in pend if m_feed < r[1] / r[0] < m_f] if isohaline else []
    pts = [m_f] + brk + [0.97 * min([m_feed] + [r[1] / r[0] for r in pend])]
    a, b = 0.5 * m_feed, m_f                                # composition at which the pressure cap binds
    capped = lambda m: mod.axial(m, ph.Pmax, jset)[1][7] - jset
    if capped(b) < 0:
        fa, fb = capped(a), capped(b)
        for _ in range(60):
            c = 0.5 * (a + b); fc = capped(c)
            if fc > 0: a = c
            else: b = c
            if b - a < 1e-13: break
        if all(abs(b - x) > 1e-6 for x in pts): pts = sorted(pts + [b], reverse=True)
        mod.kink = b

    def rhs(m, W):
        s = mod.state(m)
        th = W / (m * s["jk"] - s["js"])
        return [s["jk"] * th, th, s["hyd"] * th, s["mix"] * th] + [x * th for x in s["loc"]] + \
               [s["J"] * th, s["gperm"] * th]

    def step(m, Y, ds):
        k1 = rhs(m, Y[0]); k2 = rhs(m - ds / 2, Y[0] + ds / 2 * k1[0])
        k3 = rhs(m - ds / 2, Y[0] + ds / 2 * k2[0]); k4 = rhs(m - ds, Y[0] + ds * k3[0])
        return [a + ds / 6 * (p + 2 * q + 2 * r + t) for a, p, q, r, t in zip(Y, k1, k2, k3, k4)]

    def blend(m, W, E):                                     # zero when tank = feed + retained + pending returns
        return (m * W - ret * m_f - sum(e[1] for e in E)) - m_feed * (W - ret - sum(e[0] for e in E))

    def node(m, Y):
        s = mod.state(m)
        return [m, Y[0], Y[1], s["Pin"], s["PT"], s["J"], s["js"], s["jk"]]

    Y = [Lw + ret] + [0.0] * (KEYS - 1); m = m_f; recs = []; done = False
    for j in range(len(pts) - 1):
        nn = max(4, int(round(n * (pts[j] - pts[j + 1]) / (pts[0] - pts[-1])))); rec = [node(m, Y)]
        sp = pts[j] - pts[j + 1]; first = j == 0 and nn >= 4
        if first: nn = max(nn, n // 2)
        g = (lambda i: sp * (i / nn) ** 2) if first else (lambda i: sp * i / nn)
        for i in range(nn):
            ds = g(i + 1) - g(i)
            Yn = step(m, Y, ds)
            if blend(m - ds, Yn[0], pend) <= 0:             # cycle start lies inside this step
                x0, f0, x1 = 0.0, blend(m, Y[0], pend), ds
                f1 = blend(m - ds, Yn[0], pend)
                for _ in range(60):
                    x2 = x1 - f1 * (x1 - x0) / (f1 - f0) if f1 != f0 else x1
                    x2 = min(max(x2, 0.0), ds)
                    Yn = step(m, Y, x2); f2 = blend(m - x2, Yn[0], pend)
                    x0, f0, x1, f1 = x1, f1, x2, f2
                    if abs(x1 - x0) < 1e-15 or abs(f1) < 1e-15 * Lw: break
                m, Y = m - x1, Yn; rec.append(node(m, Y)); done = True
                break
            m = pts[j] - g(i + 1); Y = Yn; rec.append(node(m, Y))
        recs.append(rec)
        if done: break
        if pend and isohaline and abs(m - pend[0][1] / pend[0][0]) < 1e-12:
            r = pend.pop(0); Y[0] -= r[0]
            led.streams.setdefault("isohaline_injections", []).append([m, r[0], r[1]])
    if not done: raise Infeasible("batch start not reached")
    tot = Y; Ws = Y[0]; ms = m
    F = (Ws - ret - sum(e[0] for e in pend), ms * Ws - ret * m_f - sum(e[1] for e in pend))
    led.loss["stream_mixing"] += (F[0] * gsol(F[1] / F[0]) + ret * gsol(m_f)
                                  + sum(e[0] * gsol(e[1] / e[0]) for e in pend) - Ws * gsol(ms) + tot[3])
    led.add_local(tot[4:10]); led.JA += tot[10]; led.area += tot[1]; led.perm_g += tot[11]
    led.down_area = tot[1] * down / (1 - down)              # idle membrane during valve switching
    led.perm_w += F[0] + sum(r[0] for r in returns) - Lw
    led.perm_s += F[1] + sum(r[1] for r in returns) - m_f * Lw
    led.hyd += tot[2]; led.hyd_items.append([name, "batch", tot[2], 1.0])
    for r in recs:
        led.modules.append(dict(name=name, kind="batch", Dw=0.0, Ds=0.0, area0=0.0, rec=r))
        led.Pmaxseen = max(led.Pmaxseen, max(x[3] for x in r))
    return F


def mvr(ph, led, Lw, m_in, m_out):
    D = Lw * (1 - m_in / m_out)
    lnaw = -2 * m_out * phi(m_out) * MW
    rev_T = R * ph.mvr_T / MW * (-lnaw) * D
    dg = Lw * (m_in / m_out) * gsol(m_out) - Lw * gsol(m_in)
    ht = ph.mvr_h * ph.mvr_dT / ph.mvr_T * D
    W = (rev_T + ht) / ph.mvr_eta
    led.elec_mvr += W; led.dist_w += D
    led.loss["mvr_compressor"] += (1 - ph.mvr_eta) * W
    led.loss["mvr_heat_transfer"] += ht
    led.loss["mvr_level_and_composition"] += rev_T - dg
    led.heat_area += D * ph.mvr_h / (ph.mvr_U * ph.mvr_dT)
    return D


# ---------------------------------------------------------------- closing the ledger
def finish(ph, led, F, B, name):
    P = (led.perm_w + led.dist_w, led.perm_s)
    Vp = vol(*P)
    area = led.area + getattr(led, "down_area", 0.0)
    elec_h = (led.hyd - led.rec) / ph.eta_p
    led.loss["pump"] = (1 - ph.eta_p) * elec_h
    elec = elec_h + led.elec_mvr
    # permeate blending (and blending with distillate)
    led.loss["stream_mixing"] += led.perm_g - P[0] * gsol(P[1] / P[0])
    # finite-flux friction split: mean-flux part and the excess caused by non-uniform overpressure
    if led.area > 0:
        led.loss["viscous_mean_flux"] = led.JA ** 2 / led.area / ph.A
        led.loss["overpressure_nonuniform_flux"] = led.visc - led.loss["viscous_mean_flux"]
    wmin = B[0] * gsol(B[1] / B[0]) + P[0] * gsol(P[1] / P[0]) - F[0] * gsol(F[1] / F[0])
    u = 1 / Vp / KWH
    out = dict(name=name, SEC=elec * u, wmin=wmin * u, eta_II=wmin / elec,
               membrane_area=area / Vp / 86400, heat_exchanger_area=led.heat_area / Vp / 86400,
               water_recovery=P[0] / F[0], permeate_gL=gL_of_m(P[1] / P[0]),
               mean_flux_LMH=(led.JA / led.area / LMH) if led.area else None,
               passes=led.JA / (led.perm_w * VKG) if led.perm_w else None,
               mvr_share=led.dist_w / P[0], Pmax_bar=led.Pmaxseen / 1e5,
               loss={k: v * u for k, v in led.loss.items()})
    out["loss_sum"] = sum(out["loss"].values())
    gap = out["SEC"] - out["wmin"]
    out["closure"] = abs(out["loss_sum"] - gap) / gap
    out["water_residual"] = abs(F[0] - B[0] - P[0]) / F[0]
    out["salt_residual"] = abs(F[1] - B[1] - P[1]) / F[1]
    out["_streams"] = dict(F=F, B=B, P=P, perm=(led.perm_w, led.perm_s), dist=led.dist_w)
    out["_led"] = led
    return out


M_FEED, M_BRINE = m_of_gL(35.0), m_of_gL(250.0)


def arch_ro_mvr(ph, d, n=60, **k):
    """Baseline 1: continuous single-stage SWRO at fixed pressure, then MVR."""
    led = Ledger(); Lw = M_BRINE / d["m_ro"]
    F, Pout = ro_continuous(ph, led, d["m_ro"], Lw, d["P"] * 1e5, (0.0, 0.0), M_FEED, n)
    led.erd(vol(Lw, Lw * d["m_ro"]), Pout, "RO brine", ph)
    D = mvr(ph, led, Lw, d["m_ro"], M_BRINE)
    return finish(ph, led, F, (Lw - D, Lw * d["m_ro"]), "SWRO + MVR")


def arch_batch_mvr(ph, d, n=60, na=6, **k):
    """Baseline 3: batch RO to the pressure cap, then MVR."""
    led = Ledger(); Lw = M_BRINE / d["m_ro"]
    F = batch_ro(ph, led, d["m_ro"], Lw, [], M_FEED, d["j"] * LMH, d["hold"], n, na)
    D = mvr(ph, led, Lw, d["m_ro"], M_BRINE)
    return finish(ph, led, F, (Lw - D, Lw * d["m_ro"]), "Batch RO + MVR")


def arch_cascade(ph, d, n=60, **k):
    """Baseline 2: continuous RO + N split-feed counterflow stages at one pressure with one common
    sweep ratio. Every stage draws its sweep from its own retentate; diluted sweep of stage k+1 is
    returned to the inlet of stage k (stage 1 sweep returns to the RO inlet)."""
    led = Ledger(); P = d["P"] * 1e5; s = d["sweep_ratio"]
    mout = M_BRINE; f = 1.0; Vup = (0.0, 0.0)
    N = len(d["m_in"])
    for k in range(N, 0, -1):
        m_in = d["m_in"][k - 1]
        if not m_in < mout - 1e-3: raise Infeasible("stage order")
        sig = f * s / (1 - s); Lout = f + sig
        Lin, V, _, Pout, Psin = oaro_section(ph, led, f"OARO stage {k}", mout, m_in, Lout,
                                             (sig, sig * mout), [], P, n)
        led.erd(vol(sig, sig * mout), Pout - Psin, f"stage {k} sweep let-down", ph)
        if k == N: led.erd(vol(f, f * mout), Pout, "brine let-down", ph)
        else: led.pump(vol(f, f * mout), P - Pout, f"booster {k}")
        fw = Lin - Vup[0]; fs = Lin * m_in - Vup[1]
        if fw <= 0 or fs <= 0: raise Infeasible("stage balance")
        if Vup[0] > 0:
            led.pump(vol(*Vup), P, f"stage {k + 1} diluted sweep")
            led.loss["stream_mixing"] += fw * gsol(fs / fw) + Vup[0] * gsol(Vup[1] / Vup[0]) - Lin * gsol(m_in)
        mout, f, Vup = fs / fw, fw, V
    F, Pout = ro_continuous(ph, led, mout, f, P, Vup, M_FEED, n)
    led.pump(vol(f, f * mout), P - Pout, "booster RO")
    return finish(ph, led, F, (1.0, M_BRINE), f"{N}-stage OARO cascade")


def arch_hybrid(ph, d, n=60, na=6, **k):
    """Batch RO + one counterflow column whose sweep inventory is tapered in both directions.
    d: m_top (column brine composition; MVR finishes to 250 g/L if lower), m_bot = last section m_lo
    (batch discharge = column inlet), sections from the brine end down, each
      {m_lo, P, sweeps:[[kg/kg brine water, m_tap],...], bleed}
    sweeps are drawn from the pressurised channel at the point where its composition is m_tap; 'bleed'
    is the fraction of the sweep leaving the section that is taken out and put back into the
    pressurised channel (or the batch tank) at the point/time where that has the same composition."""
    led = Ledger(); m_top = d["m_top"]
    if m_top < M_BRINE - 1e-12:
        Lw = M_BRINE / m_top
        D = mvr(ph, led, Lw, m_top, M_BRINE)
    else:
        Lw = 1.0; D = 0.0
    B = (Lw - D, Lw * m_top)
    V = (0.0, 0.0); L = Lw; mh = m_top; Pnext = None; rets = []
    nsec = len(d["sections"])
    for i, sec in enumerate(d["sections"]):
        P = sec["P"] * 1e5; mlo = sec["m_lo"]
        if not mlo < mh - 1e-3: raise Infeasible("section order")
        add_w = add_s = 0.0; sw = []; topdraw = 0.0; gin = 0.0
        for w, mt in sec["sweeps"]:
            w = w * Lw
            if w <= 0: continue
            if mt >= mh - 1e-9: mt = mh; topdraw += w       # draw from the section's own retentate
            elif mt <= mlo: raise Infeasible("tap outside section")
            else: sw.append((w, mt))
            add_w += w; add_s += w * mt; gin += w * gsol(mt)
        Vin = (V[0] + add_w, V[1] + add_s)
        if Vin[0] <= 0: raise Infeasible("no sweep")
        if V[0] > 0 and add_w > 0:                         # sweep blending
            led.loss["stream_mixing"] += V[0] * gsol(V[1] / V[0]) + gin - Vin[0] * gsol(Vin[1] / Vin[0])
        elif add_w > 0:
            led.loss["stream_mixing"] += gin - Vin[0] * gsol(Vin[1] / Vin[0])
        Ltop = L; L = L + topdraw
        here = [r for r in rets if mlo < r[1] / r[0] < mh]
        rets = [r for r in rets if r not in here]
        taps = sw + [(-r[0], r[1] / r[0]) for r in here]
        Lin, Vout, draws, Pout, Psin = oaro_section(ph, led, f"column section {i + 1}", mh, mlo, L, Vin,
                                                    taps, P, n)
        if V[0] > 0: led.pump(vol(*V), Psin, "sweep booster")
        if topdraw > 0: led.erd(vol(topdraw, topdraw * mh), Pout - Psin, f"section {i + 1} top draw", ph)
        for w, mt, Pd in draws:
            if w > 0: led.erd(vol(w, w * mt), Pd - Psin, f"section {i + 1} side draw", ph)
            else: led.pump(vol(-w, -w * mt), Pd, f"section {i + 1} matched return")
        if i == 0: led.erd(vol(Lw, Lw * m_top), Pout, "column brine let-down", ph)
        elif Pnext >= Pout: led.pump(vol(Ltop, Ltop * mh), Pnext - Pout, "section booster")
        else: led.erd(vol(Ltop, Ltop * mh), Pout - Pnext, "section let-down", ph)
        bl = sec.get("bleed", 0.0)
        if i < nsec - 1 and bl > 0:
            r = (bl * Vout[0], bl * Vout[1]); rets.append(r)
            Vout = (Vout[0] - r[0], Vout[1] - r[1])
        V, L, mh, Pnext = Vout, Lin, mlo, P
    led.pump(vol(L, L * mh), Pnext, "column feed")
    rets = rets + [V]
    if any(r[1] / r[0] >= mh for r in rets): raise Infeasible("return more concentrated than column feed")
    if d.get("front", "batch") == "batch":
        F = batch_ro(ph, led, mh, L, rets, M_FEED, d["j"] * LMH, d["hold"], n, na,
                     isohaline=d.get("isohaline", True))
    else:
        R1 = (sum(r[0] for r in rets), sum(r[1] for r in rets))
        led.loss["stream_mixing"] += sum(r[0] * gsol(r[1] / r[0]) for r in rets) - R1[0] * gsol(R1[1] / R1[0])
        F, Pout = ro_continuous(ph, led, mh, L, d["P_ro"] * 1e5, R1, M_FEED, n)
        led.erd(vol(L, L * mh), Pout, "RO brine", ph)
    return finish(ph, led, F, B, "Batch RO + tapered column" + (" + MVR" if D else ""))


ARCH = dict(ro_mvr=arch_ro_mvr, batch_mvr=arch_batch_mvr, cascade=arch_cascade, hybrid=arch_hybrid)


# ---------------------------------------------------------------- theorem audit on computed profiles
def floor_audit(ph, r):
    """Area/pressure/ICP floor applied to every counterflow module of a solved design. The local loss
    per area is bounded below by Rmin*J^2 + beta with Rmin, beta the infima over that module, so the
    module's transmembrane work must be at least P*X_minus (Theorem 2)."""
    rows = []
    for md in r["_led"].modules:
        if md["kind"] != "oaro" or not md["rec"]: continue
        rec = md["rec"]; Rm, be = 1e99, 1e99
        for m, L, a, Ph, Ps, J, Js in rec:
            ms = (m * L - md["Ds"]) / (L - md["Dw"])
            f = flux(ph, m, ms, Ph - Ps, J)
            v, sa, e1, ic, e2 = local_loss(ph, f[0], f[1], m, ms, Ph - Ps, f[2], f[3], f[4])
            Rm = min(Rm, (v + e1 + ic + e2) / J ** 2); be = min(be, sa)
        a0, a1 = rec[0], rec[-1]
        A = a1[2] - a0[2]
        side = lambda x: (x[1] * gsol(x[0]), (x[1] - md["Dw"]) * gsol((x[0] * x[1] - md["Ds"]) / (x[1] - md["Dw"])))
        g0, g1 = side(a0), side(a1)
        G = (g0[0] - g1[0]) + (g1[1] - g0[1])                # Gibbs energy gained by the two streams
        hyd = lambda x: (vol(x[1], x[0] * x[1]) * x[3], vol(x[1] - md["Dw"], x[0] * x[1] - md["Ds"]) * x[4])
        h0, h1 = hyd(a0), hyd(a1)
        W = (h1[0] - h0[0]) + (h0[1] - h1[1])                # hydraulic power consumed by the module
        P = max(x[3] - x[4] for x in rec) * (1 + VSALT * max(x[6] / x[5] for x in rec))
        Phi = 4 * Rm * (G + be * A) / (P * P * A)
        if Phi > 1 + 1e-12: rows.append(dict(name=md["name"], ok=False, Phi=Phi)); continue
        s = sqrt(max(0.0, 1 - Phi)); fl = 2 * (G + be * A) / (1 + s) + 2 * ph.wf * A   # channel friction is paid on top
        rows.append(dict(name=md["name"], Phi=Phi, G=G, work=W, floor=fl, ratio=W / fl, ok=W >= fl * (1 - 1e-9),
                         eff=G / W, eff_cap=G / fl))
    return rows


# ---------------------------------------------------------------- benchmark driver
def clean(r):
    return {k: v for k, v in r.items() if k[0] != "_"}


def _job(a):
    key, arch, phk, design, n, na = a
    ph = Phys(**phk)
    try:
        r = ARCH[arch](ph, design, n=n, na=na)
    except Infeasible as e:
        return key, None, str(e), None, None
    st = {k: v for k, v in r["_streams"].items()}
    prof = [dict(name=m["name"], kind=m["kind"], Dw=m["Dw"], Ds=m["Ds"], nodes=m["rec"]) for m in r["_led"].modules]
    return key, clean(r), floor_audit(ph, r), dict(streams=st, hydraulic=r["_led"].hyd_items, modules=prof), \
        r["_led"].streams.get("isohaline_injections")


def main():
    from concurrent.futures import ProcessPoolExecutor
    here = os.path.dirname(os.path.abspath(__file__))
    out = sys.argv[1] if len(sys.argv) > 1 else here
    D = json.loads((Path(here) / "architectures.json").read_text())
    jobs = []
    for sec in ("main", "ablation", "area_pareto", "S_sweep", "fouling"):
        for i, d in enumerate(D[sec]):
            jobs.append(((sec, i, "coarse"), d["arch"], d["phys"], d["design"], *( (96, 8) if sec == "main" else (48, 6) )))
            if sec == "main":
                jobs.append(((sec, i, "fine"), d["arch"], d["phys"], d["design"], 192, 16))
    with ProcessPoolExecutor(max_workers=min(8, os.cpu_count() or 1)) as ex:
        res = {k: v for k, *v in ex.map(_job, jobs)}
    R = {}; profiles = {}; ok = True
    for sec in ("main", "ablation", "area_pareto", "S_sweep", "fouling"):
        R[sec] = []
        for i, d in enumerate(D[sec]):
            c = res[(sec, i, "coarse")]
            row = dict(label=d["label"], phys=d["phys"])
            use = c
            if sec == "main":
                f = res[(sec, i, "fine")]; use = f
                g = {k: abs(c[0][k] / f[0][k] - 1) for k in ("SEC", "eta_II", "membrane_area")}
                row["grid_2x_relative_change"] = g; ok &= max(g.values()) < 1e-4
                profiles[d["label"]] = dict(phys=Phys(**d["phys"]).asdict(), arch=d["arch"], design=d["design"],
                                            reported=f[0], **f[2])
                row["isohaline_injections"] = f[3]
            if use[0] is None:
                row["infeasible"] = use[1]; ok = False
            else:
                row.update(use[0]); row["floor_audit"] = use[1]
                limit = (float(d["label"].split("cap ")[-1]) if sec == "area_pareto"
                         else D["conventions"]["area_cap_m2_per_m3_per_day"])
                row["area_limit"] = limit
                row["within_area_limit"] = row["membrane_area"] <= limit
                ok &= min(row["loss"].values()) >= -1e-10
                ok &= row["closure"] < 1e-5 and row["salt_residual"] < 1e-10 and row["water_residual"] < 1e-10
                ok &= all(x["ok"] for x in use[1]) and row["SEC"] > row["wmin"] and row["Pmax_bar"] <= 75.0 * (1 + 1e-12)
            R[sec].append(row)
    R["all_checks"] = bool(ok)
    # Publish model outputs so an external reader can compare potentials without importing this file.
    probe = dict(parameters=[AP, BP, B0, B1, CP], rows=[])
    for gl in range(1, 251):
        m = m_of_gL(gl)
        probe["rows"].append([gl, m, phi(m), exp(lngam(m)), pi_m(m), mus(m), gsol(m)])
    for file, data in [("benchmark_results", R), ("profiles", profiles), ("nacl", probe)]:
        (Path(out) / (file + ".json")).write_text(json.dumps(data, allow_nan=False,
                                                            indent=1 if file == "benchmark_results" else None))
    print(f"{'case':46s} {'SEC':>7s} {'etaII':>6s} {'membr':>6s} {'heatX':>6s} {'mvr%':>5s} {'closure':>8s} {'2x grid':>8s}")
    for sec in R:
        if sec == "all_checks": continue
        print("--", sec)
        for r in R[sec]:
            if "infeasible" in r: print(f"{r['label']:46s} infeasible"); continue
            g = r.get("grid_2x_relative_change", {}).get("SEC")
            print(f"{r['label']:46s} {r['SEC']:7.3f} {r['eta_II']:6.3f} {r['membrane_area']:6.2f} {r['heat_exchanger_area']:6.2f} "
                  f"{100 * r['mvr_share']:5.1f} {r['closure']:8.1e} " + (f"{g:8.1e}" if g is not None else ""))
    print("solver checks", "PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
