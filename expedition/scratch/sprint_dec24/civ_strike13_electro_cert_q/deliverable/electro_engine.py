#!/usr/bin/env python3
"""ElectroCert-Q certificate generator (exact rationals, standard library only).

Builds the four certificates in certs/.  Nothing here is trusted: every number
it writes is re-proved by verify_electro_certs.py, which shares no code with
this file.  Units: mol, cm, s, bar, K, A.

Usage:  python3 -I -B electro_engine.py OUTPUT_DIR     write certificates
        python3 -I -B electro_engine.py --search       recompute critical values
"""
import json
import os
import sys
from fractions import Fraction as Q

# ---------------------------------------------------------------- constants
AVOGADRO = Q(602214076 * 10 ** 15)
FARADAY = Q(1602176634, 10 ** 28) * AVOGADRO          # C/mol, exact SI
GAS_R = Q(1380649, 10 ** 29) * AVOGADRO               # J/(mol K), exact SI
PERM_A = Q(66, 10 ** 9)                               # mol/(cm s bar)
PERM_EA = Q(21030)                                    # J/mol
CONV_K = Q(5, 10 ** 12)                               # mol/(cm s bar)
LFL = Q(1, 25)
TRIP = Q(1, 50)

DEG = 6            # degree of the barrier polynomials
BITS = 90          # dyadic rounding of the stored coefficients
EPS_P = Q(1, 2 ** 30)
EPS_P4 = Q(1, 2 ** 26)   # certificate 4 vents quickly
EPS_T = Q(1, 2 ** 30)
EPS_Y = Q(1, 2 ** 28)
EPS_Y1 = Q(1, 2 ** 26)
EPS_Y2 = Q(1, 2 ** 30)   # certificate 2 resolves one nanometre, so it needs a thinner tube


def floor_to(x, unit):
    return unit * (x // unit)


def ceil_to(x, unit):
    return -floor_to(-x, unit)


def near(x, bits=BITS):
    d = 1 << bits
    return Q((2 * x.numerator * d + x.denominator) // (2 * x.denominator), d)


# ---------------------------------------------------------------- exp by Pade
def pade_exp(x, n):
    """Diagonal [n/n] Pade approximant of exp(x); below exp for even n, above for odd n."""
    c, num, den, xp = Q(1), Q(0), Q(0), Q(1)
    for k in range(n + 1):
        num += c * xp
        den += c * xp if k % 2 == 0 else -c * xp
        c = c * Q(n - k, (2 * n - k) * (k + 1)) if k < n else c
        xp *= x
    if x < 0 or den <= 0:
        raise ValueError("Pade enclosure requires x >= 0 and Q(x) > 0")
    return Q(num, den)


def arrhenius(T):
    """Rational lo <= exp(-Ea/(R T)) <= hi from a Pade sandwich after halving three times."""
    u = Q(1, 2 ** 110)
    x = Q(PERM_EA, GAS_R * T)
    lo = pade_exp(floor_to(Q(x, 8), u), 10)
    hi = pade_exp(ceil_to(Q(x, 8), u), 11)
    for _ in range(3):
        lo, hi = floor_to(lo * lo, u), ceil_to(hi * hi, u)
    g = Q(1, 2 ** 94)
    return floor_to(Q(1, hi), g) - g, ceil_to(Q(1, lo), g) + g


# ---------------------------------------------------------------- model
class Plant:
    def __init__(self, delta, mult, eta, pa, hold):
        self.delta, self.mult, self.eta, self.pa, self.hold = delta, mult, eta, pa, hold

    def kappa(self):
        """R/(p_a V): anode gas inventory is p_a V/(R T); 1 bar cm = 1/10 J/cm^2."""
        return Q(GAS_R * 10, self.pa * self.hold)


def crossover(pl, X, p, y):
    return Q(pl.mult, pl.delta) * (PERM_A * X * (p - y * pl.pa) + CONV_K * (p - pl.pa))


def source(pl, X, p, y, j, purge=Q(0)):
    """G in dy/dt = kappa T G, with a fraction eta of the crossover recombined."""
    n = crossover(pl, X, p, y)
    return n * ((1 - pl.eta) * (1 - y) + pl.eta * y * Q(1, 2)) - y * (Q(j, 4 * FARADAY) + purge)


def equilibrium(pl, X, p, j, bits=40):
    a, b = 0, 1 << bits
    while b - a > 1:
        m = (a + b) // 2
        if source(pl, X, p, Q(m, 1 << bits), j) > 0:
            a = m
        else:
            b = m
    return Q(a, 1 << bits)


def conv(a, b, n):
    return sum((a[i] * b[n - i] for i in range(n + 1)), Q(0))


class Phase:
    """Linear current j0 -> j1 over dur seconds, pressure target ta + tb*j, lag tau."""

    def __init__(self, dur, j0, j1, ta, tb, tau):
        self.dur, self.j0, self.j1, self.ta, self.tb, self.tau = dur, j0, j1, ta, tb, tau


def taylor_cell(pl, th, ph, h, ja, jb, p0, T0, y0):
    """Taylor coefficients in s = (t - t_k)/h of pressure, temperature and mole fraction."""
    kap = pl.kappa()
    g = Q(PERM_EA, GAS_R)
    j = [ja, jb - ja] + [Q(0)] * DEG
    p, T, y = [p0], [T0], [y0]
    W = [sum(arrhenius(T0)) * Q(1, 2)]
    Z = [near(Q(1, T0), 110)]
    N, C, S, dlog = [], [], [], []
    for n in range(DEG):
        one = Q(1) if n == 0 else Q(0)
        p.append(near(Q(h, ph.tau * (n + 1)) * (ph.ta * one + ph.tb * j[n] - p[n])))
        if th is None:
            T.append(Q(0))
        else:
            T.append(near(Q(h, th["tau"] * (n + 1)) *
                          (th["Tc"] * one + th["a1"] * j[n] + th["a2"] * conv(j, j, n) - T[n])))
        diff = [p[i] - pl.pa * y[i] for i in range(n + 1)]
        N.append(Q(pl.mult, pl.delta) * (PERM_A * conv(W, diff, n) + CONV_K * (p[n] - pl.pa * one)))
        C.append((1 - pl.eta) * (one - y[n]) + pl.eta * y[n] * Q(1, 2))
        S.append(conv(N, C, n) - Q(conv(y, j, n), 4 * FARADAY))
        y.append(near(kap * Q(h, n + 1) * conv(T, S, n)))
        Z.append(near(-Q(1, T0) * sum((T[k] * Z[n + 1 - k] for k in range(1, n + 2)), Q(0)), 110))
        dT = [(k + 1) * T[k + 1] for k in range(n + 1)]
        ZZ = [conv(Z, Z, k) for k in range(n + 1)]
        dlog.append(g * conv(ZZ, dT, n))
        W.append(near(Q(conv(W, dlog, n), n + 1), 110))
    return p, T, y


def at(c, s):
    r = Q(0)
    for a in reversed(c):
        r = r * s + a
    return r


def march(pl, th, phases, knots, p0, T0, y0):
    """Step through the sorted knot list; returns [(t, h, p, T, y)]."""
    ends, t = [], Q(0)
    for ph in phases:
        ends.append((t, ph))
        t += ph.dur
    cuts = sorted(set(knots) | {e for e, _ in ends} | {t})
    cuts = [c for c in cuts if 0 <= c <= t and (c <= max(knots))]
    out = []
    for a, b in zip(cuts, cuts[1:]):
        t0, ph = [e for e in ends if e[0] <= a][-1]
        sl = Q(ph.j1 - ph.j0, ph.dur)
        ja, jb = ph.j0 + sl * (a - t0), ph.j0 + sl * (b - t0)
        p, T, y = taylor_cell(pl, th, ph, b - a, ja, jb, p0, T0, y0)
        out.append((a, b - a, p, T, y))
        p0, T0, y0 = sum(p), sum(T), sum(y)
    return out


def first_time(cells, test, unit):
    """Locate a candidate event on the grid. Only the checker proves a crossing."""
    for c in cells:
        if test(c, Q(1)):
            lo, hi = 0, 1 << 40
            while hi - lo > 1:
                m = (lo + hi) // 2
                if test(c, Q(m, 1 << 40)):
                    hi = m
                else:
                    lo = m
            return floor_to(c[0] + c[1] * Q(lo, 1 << 40), unit)
    raise ValueError("event not found by t=%s" % (cells[-1][0] + cells[-1][1]))


def reaches(level):
    return lambda c, s: at(c[4], s) >= level


def steps(a, b, h):
    out, t = [], Q(a)
    while t < b:
        out.append(t)
        t += h
    return out + [Q(b)]


# ---------------------------------------------------------------- encoding
def enc(x):
    if isinstance(x, Q):
        return str(x)
    if isinstance(x, dict):
        return {k: enc(v) for k, v in x.items()}
    if isinstance(x, (list, tuple)):
        return [enc(v) for v in x]
    if isinstance(x, (str, int)):
        return x
    raise AssertionError("unencodable value")


def write_tube(cells, eps, box=None):
    """Attach Arrhenius chord/tangent witnesses.  box = (Tlo, Thi) for constant bounds."""
    rows, u = [], Q(1, 2 ** 20)
    for _, h, p, T, y in cells:
        row = {"h": h, "p": p, "y": y}
        if box is None:
            wob = sum((abs(c) for c in T[2:]), Q(0))
            ends = (T[0], sum(T))
            a = floor_to(min(ends) - wob - eps[1], u) - u
            b = ceil_to(max(ends) + wob + eps[1], u) + u
            m = floor_to(sum(ends) * Q(1, 2), u)
            row.update({"T": T, "Ta": a, "Tb": b, "Tm": m, "Xa": arrhenius(a)[1],
                        "Xb": arrhenius(b)[1], "Xm": arrhenius(m)[0]})
        rows.append(row)
    return {"eps_p": eps[0], "eps_T": eps[1], "eps_y": eps[2], "cells": rows}


def header(name):
    return {"format": "electro-cert-q/1", "certificate": name,
            "limits": {"lfl": LFL, "trip": TRIP},
            "constants": {"faraday": FARADAY, "gas_constant": GAS_R, "perm_prefactor": PERM_A,
                          "perm_activation": PERM_EA, "darcy_coefficient": CONV_K}}


THERMAL = {"Tc": Q(33315, 100), "a1": Q(8), "a2": Q(1), "tau": Q(1800)}


def t_ss(th, j):
    return th["Tc"] + th["a1"] * j + th["a2"] * j * j


def mid_x(T):
    return sum(arrhenius(T)) * Q(1, 2)


# ---------------------------------------------------------------- certificate 1
C1 = {"delta": Q(1602, 10 ** 5), "mult": Q(1), "eta": Q(4, 5), "pa": Q(1), "hold": Q(1)}
S1 = {"j_high": Q(2), "j_low": Q(1, 10), "ramp_s": Q(60), "hold_s": Q(390),
      "set_a": Q(3), "set_b": Q(27, 2), "tau_p": Q(600)}


def ramp_phases(s):
    a = (s["set_a"], s["set_b"], s["tau_p"])
    return [Phase(s["ramp_s"], s["j_high"], s["j_low"], *a), Phase(s["hold_s"], s["j_low"], s["j_low"], *a)]


def ramp_start(pl, th, s):
    p0 = s["set_a"] + s["set_b"] * s["j_high"]
    T0 = t_ss(th, s["j_high"])
    return p0, T0, equilibrium(pl, mid_x(T0), p0, s["j_high"])


RAMP_KNOTS = steps(0, 60, Q(2))
MS = Q(1, 1000)


def cert1():
    pl = Plant(**C1)
    ph = ramp_phases(S1)
    p0, T0, y0 = ramp_start(pl, THERMAL, S1)
    knots = RAMP_KNOTS + steps(60, 450, Q(3))
    cells = march(pl, THERMAL, ph, knots, p0, T0, y0)
    t2, t4 = first_time(cells, reaches(TRIP), MS), first_time(cells, reaches(LFL), MS)
    cells = march(pl, THERMAL, ph, knots + [t2, t2 + MS, t4, t4 + MS], p0, T0, y0)
    k = max(range(len(cells)), key=lambda i: cells[i][4][0])
    peak = cells[k][4][0]
    c = header("static_curve_ramp_blindness")
    c["plant"] = dict(C1, thermal=THERMAL)
    c["scenario"] = S1
    c["proof"] = {"y0": y0, "tube": write_tube(cells, (EPS_P, EPS_T, EPS_Y1))}
    c["claims"] = {"static_max": Q(17, 2000), "static_safe_from_j": Q(1, 20), "linear_max": Q(81, 10000),
                   "trip_window": [t2, t2 + MS], "lfl_window": [t4, t4 + MS],
                   "peak_time": cells[k][0], "peak_lower": floor_to(peak - EPS_Y1, Q(1, 10 ** 6)),
                   "peak_upper": ceil_to(peak + Q(1, 10 ** 5), Q(1, 10 ** 5))}
    return c


# ---------------------------------------------------------------- certificate 2
NM = Q(1, 10 ** 7)
C2 = {"mult": Q(1), "eta": Q(0), "pa": Q(1), "hold": Q(1)}
S2 = {"j_high": Q(2), "j_low": Q(2, 5), "ramp_s": Q(60), "hold_s": Q(240),
      "set_a": Q(2), "set_b": Q(7, 2), "tau_p": Q(120)}
# (delta_nm, coolant_mK) on the surviving side; breach side differs by one unit.
CRIT_DELTA_NM = 163269
CRIT_COOLANT = (165000, 333700)


def cells2(delta_nm, cool_mk, extra=(), end=300):
    pl = Plant(delta=delta_nm * NM, **C2)
    th = dict(THERMAL, Tc=Q(cool_mk, 1000))
    st = ramp_start(pl, th, S2)
    knots = steps(0, 60, Q(1)) + steps(60, end, Q(2)) + list(extra)
    return pl, th, st, march(pl, th, ramp_phases(S2), knots, *st)


def survive2(delta_nm, cool_mk):
    _, _, st, cells = cells2(delta_nm, cool_mk)
    _, _, _, cells = cells2(delta_nm, cool_mk, [peak_time(cells)])
    top = max(c[4][0] for c in cells)
    return {"delta": delta_nm * NM, "coolant": Q(cool_mk, 1000), "y0": st[2],
            "tube": write_tube(cells, (EPS_P, EPS_T, EPS_Y2)),
            "peak_bound": top + 2 * EPS_Y2}


def peak_time(cells, unit=Q(1, 2 ** 14)):
    drop = lambda c, s: at([k * a for k, a in enumerate(c[4])][1:], s) <= 0
    return first_time(cells, drop, unit)


POST_EPS = (Q(1, 64), Q(1, 64), Q(1, 250))


def breach2(delta_nm, cool_mk):
    top = peak_time(cells2(delta_nm, cool_mk, end=150)[3])     # knot at the peak so the crossing is seen
    pl, th, st, cells = cells2(delta_nm, cool_mk, [top], end=150)
    ta = first_time(cells, reaches(TRIP - 2 * EPS_Y2), MS)
    tb = first_time(cells, reaches(TRIP + 2 * EPS_Y2), MS) + MS
    _, _, _, cells = cells2(delta_nm, cool_mk, [ta, tb])
    cells = [c for c in cells if c[0] < tb]
    a = [c for c in cells if c[0] == ta][0]
    p1, T1 = Q(a[2][0] + sum(cells[-1][2]), 2), Q(a[3][0] + sum(cells[-1][3]), 2)
    p1, T1 = near(p1, 30), near(T1, 30)
    stop = [Phase(Q(400), Q(0), Q(0), S2["set_a"], S2["set_b"], S2["tau_p"])]
    post = march(pl, th, stop, steps(0, 400, Q(5)), p1, T1, TRIP)
    n = [i for i, c in enumerate(post) if sum(c[4]) - POST_EPS[2] >= LFL][0]
    post = post[:n + 1]
    X = arrhenius(a[3][0] + EPS_T)[1]
    need = crossover(pl, X, a[2][0] + EPS_P, TRIP) * Q(1 - TRIP, TRIP)
    return {"delta": delta_nm * NM, "coolant": Q(cool_mk, 1000), "y0": st[2],
            "tube": write_tube(cells, (EPS_P, EPS_T, EPS_Y2)), "trip_window": [ta, tb],
            "after_trip": write_tube(post, POST_EPS),
            "lfl_after_trip_s": post[-1][0] + post[-1][1],
            "purge_that_would_hold": ceil_to(need * Q(1001, 1000), Q(1, 10 ** 9))}


def cert2():
    c = header("membrane_aging_thermal_cliff")
    c["plant"] = dict(C2, thermal={k: v for k, v in THERMAL.items() if k != "Tc"})
    c["scenario"] = S2
    d, (dt, mk) = CRIT_DELTA_NM, CRIT_COOLANT
    c["proof"] = {
        "membrane_axis": {"survive": survive2(d, 333150), "breach": breach2(d - 1, 333150)},
        "coolant_axis": {"survive": survive2(dt, mk), "breach": breach2(dt, mk + 1)}}
    c["claims"] = {"static_max": Q(3, 250), "membrane_shift_cm": NM, "coolant_shift_K": Q(1, 1000),
                   "survive_max": TRIP, "breach_min": LFL}
    return c


# ---------------------------------------------------------------- certificate 3
BOX = {"delta_min_ratio": Q(4, 5), "delta_max_ratio": Q(1), "perm_low": Q(85, 100),
       "perm_high": Q(115, 100), "T_nominal": Q(35315, 100), "T_half_width": Q(5),
       "eta_min": Q(4, 5), "eta_max": Q(1), "p_disturbance": Q(1, 2)}
C3 = {"delta_nominal": Q(178, 10 ** 4), "pa": Q(1), "hold": Q(1), "j_rated": Q(2)}
K3 = {"p_low": Q(4), "p_high": Q(30), "slope": Q(40), "tau_p": Q(30), "ramp_max": Q(1, 300),
      "p_sensor_error": Q(1, 10), "y_design": Q(19, 1000)}


def worst_plant():
    return Plant(delta=C3["delta_nominal"] * BOX["delta_min_ratio"], mult=BOX["perm_high"],
                 eta=BOX["eta_min"], pa=C3["pa"], hold=C3["hold"])


def floor_current(pl, X, p, y):
    """Current at which G(y) = 0."""
    n = crossover(pl, X, p, y)
    return 4 * FARADAY * n * Q((1 - pl.eta) * (1 - y) + pl.eta * y * Q(1, 2), y)


def cert3():
    pl = worst_plant()
    Th = BOX["T_nominal"] + BOX["T_half_width"]
    Tl = BOX["T_nominal"] - BOX["T_half_width"]
    Xlo, Xhi = arrhenius(Th)
    D, K = BOX["p_disturbance"], K3
    u = Q(1, 10 ** 6)
    naive_lo = floor_to(floor_current(pl, Xlo, K["p_high"] + D, TRIP), u) - u
    naive_hi = ceil_to(floor_current(pl, Xhi, K["p_high"] + D, TRIP), u) + u
    j1, j2 = (floor_current(pl, Xhi, p, K["y_design"]) for p in (Q(1), Q(2)))
    c1 = ceil_to(j2 - j1, u)
    c0 = ceil_to(j1 - (j2 - j1), u) + u
    E = D + K["tau_p"] * K["slope"] * K["ramp_max"]
    theta = Q(1, 4)
    jmin = ceil_to(c0 + c1 * (K["p_low"] + E + theta + 2 * K["p_sensor_error"]), Q(1, 200))
    start = K["p_high"] + D - K["p_low"]
    te = Q(0)
    while start > theta * pade_exp(Q(te, 8 * K["tau_p"]), 10) ** 8:
        te += 5
    a, y = 1 - pl.eta, K["y_design"]
    rho = floor_to(pl.kappa() * Tl * a * Q(jmin, 4 * FARADAY * (a * (1 - y) + pl.eta * y * Q(1, 2))),
                   Q(1, 10 ** 6))
    y_in, y_far = Q(195, 10000), Q(3, 100)
    entry = []
    for y_start in (TRIP, y_far):
        t = Q(0)
        while y_start - y > (y_in - y) * pade_exp(Q(rho * t, 8), 10) ** 8:
            t += 5
        entry.append(t)
    c = header("certified_turndown_upgrade")
    c["plant"], c["uncertainty"], c["controller"] = C3, BOX, dict(K3, floor_c0=c0, floor_c1=c1)
    c["proof"] = {"X_low": Xlo, "X_high": Xhi, "tracking_bound": E, "entry_slack": theta}
    c["claims"] = {"naive_floor": [naive_lo, naive_hi], "j_min": jmin,
                   "reduction": floor_to(1 - Q(jmin, naive_lo), Q(1, 10 ** 4)),
                   "decay_rate": rho, "pressure_entry_s": te, "y_inner": y_in,
                   "y_entry_from_trip_s": entry[0], "y_recovery_start": y_far, "y_recovery_s": entry[1],
                   "ride_through_charge": ceil_to(c1 * start * K["tau_p"], Q(1, 100)),
                   "full_pressure_above_j": jmin + Q(K["p_high"] - K["p_low"], K["slope"])}
    return c


# ---------------------------------------------------------------- certificate 4
S4 = {"j": Q(1, 5), "p_set": Q(5), "p_vent": Q(6, 5), "tau_vent": Q(20), "y_start": Q(21, 2000)}
CRIT_DELAY = {"trip": 2780, "lfl": 85680}     # last certified safe delay, milliseconds
# Include the slower crossing and delayed peak of the doubled-holdup test.
FREE_END = Q(200)
VENT_TAIL = Q(120)


def cells4(delay, extra, end):
    """Recombiner dead at t = 0 (eta = 0), venting starts at `delay` (None = never)."""
    pl = worst_plant()
    pl.eta = Q(0)
    D = BOX["p_disturbance"]
    Th = BOX["T_nominal"] + BOX["T_half_width"]
    p0, j = S4["p_set"] + D, S4["j"]
    ph = [Phase(end if delay is None else delay, j, j, p0, Q(0), S4["tau_vent"])]
    if delay is not None:
        ph.append(Phase(end - delay, j, j, S4["p_vent"] + D, Q(0), S4["tau_vent"]))
    knots = steps(0, end, Q(2)) + list(extra)
    return march(pl, None, ph, knots, p0, Th, S4["y_start"])


def box4():
    return (BOX["T_nominal"] - BOX["T_half_width"], BOX["T_nominal"] + BOX["T_half_width"])


def safe4(ms, limit):
    d = Q(ms, 1000)
    cells = cells4(d, [], d + VENT_TAIL)
    te = peak_time(cells, Q(1, 2 ** 16))
    cells = [c for c in cells4(d, [te], d + VENT_TAIL) if c[0] < te]
    return {"delay": d, "bound": near(sum(cells[-1][4]) + 2 * EPS_Y, 40),
            "tube": write_tube(cells, (EPS_P4, Q(0), EPS_Y), box4())}


def late4(ms, limit):
    d = Q(ms, 1000)
    cells = cells4(d, [peak_time(cells4(d, [], d + VENT_TAIL))], d + VENT_TAIL)
    te = first_time(cells, reaches(limit + 2 * EPS_Y), Q(1, 2 ** 14)) + Q(1, 2 ** 14)
    cells = [c for c in cells4(d, [te], d + VENT_TAIL) if c[0] < te]
    return {"delay": d, "breach_time": te, "tube": write_tube(cells, (EPS_P4, Q(0), EPS_Y), box4())}


def cert4():
    cells = cells4(None, [], FREE_END)
    t2, t4 = first_time(cells, reaches(TRIP), MS), first_time(cells, reaches(LFL), MS)
    cells = cells4(None, [t2, t2 + MS, t4, t4 + MS], FREE_END)
    cells = [c for c in cells if c[0] < t4 + MS]
    a, b = CRIT_DELAY["trip"], CRIT_DELAY["lfl"]
    Xlo, Xhi = arrhenius(box4()[1])
    c = header("recombiner_failure_grace_window")
    c["plant"], c["uncertainty"], c["scenario"] = C3, BOX, S4
    c["proof"] = {"X_low": Xlo, "X_high": Xhi,
                  "no_action": write_tube(cells, (EPS_P4, Q(0), EPS_Y), box4()),
                  "vent_in_time_trip": safe4(a, TRIP), "vent_late_trip": late4(a + 10, TRIP),
                  "vent_in_time_lfl": safe4(b, LFL), "vent_late_lfl": late4(b + 10, LFL)}
    c["claims"] = {"grace_to_trip": [t2, t2 + MS], "grace_to_lfl": [t4, t4 + MS],
                   "critical_delay_trip": [Q(a, 1000), Q(a + 10, 1000)],
                   "critical_delay_lfl": [Q(b, 1000), Q(b + 10, 1000)]}
    return c


# ---------------------------------------------------------------- search and main
def last_below(lo, hi, value, limit):
    """Adjacent integers n, n+1 with value(n) <= limit < value(n+1); returns n.

    Bracketed interpolation: both ends of the final bracket have been evaluated.
    """
    a, b = value(lo) - limit, value(hi) - limit
    if a > 0 or b <= 0:
        raise AssertionError("search bracket does not straddle the threshold")
    while hi - lo > 1:
        guess = lo + int(Q(-a * (hi - lo), b - a))
        for m in (guess, guess + 1):
            if lo < m < hi:
                v = value(m) - limit
                if v <= 0:
                    lo, a = m, v
                else:
                    hi, b = m, v
        m = (lo + hi) // 2
        if hi - lo > 64:
            v = value(m) - limit
            if v <= 0:
                lo, a = m, v
            else:
                hi, b = m, v
    return lo


def cell_peak(cells):
    t = peak_time(cells)
    c = [k for k in cells if k[0] <= t][-1]
    return at(c[4], Q(t - c[0], c[1]))


def search2():
    lim, dt = TRIP - 3 * EPS_Y2, 165000
    d = -last_below(-178000, -143000, lambda n: cell_peak(cells2(-n, 333150, end=150)[3]), lim)
    mk = last_below(323150, 342850, lambda m: cell_peak(cells2(dt, m, end=150)[3]), lim)
    return {"CRIT_DELTA_NM": d, "CRIT_COOLANT": (dt, mk)}


def search4():
    peak = lambda n: cell_peak(cells4(Q(n, 100), [], Q(n, 100) + VENT_TAIL))
    a = last_below(1, 3000, peak, TRIP - 4 * EPS_Y)
    b = last_below(1, 20000, peak, LFL - 4 * EPS_Y)
    return {"CRIT_DELAY": {"trip": 10 * a, "lfl": 10 * b}}


FILES = (("cert1_static_curve_ramp_blindness.json", cert1), ("cert2_membrane_aging_thermal_cliff.json", cert2),
         ("cert3_certified_turndown_upgrade.json", cert3), ("cert4_recombiner_failure_grace_window.json", cert4))


def main(argv):
    if argv == ["--search"]:
        print(dict(search2(), **search4()))
        return 0
    if len(argv) != 1:
        print(__doc__)
        return 2
    os.makedirs(argv[0], exist_ok=True)
    for name, build in FILES:
        text = json.dumps(enc(build()), indent=0, sort_keys=True) + "\n"
        with open(os.path.join(argv[0], name), "w", encoding="ascii") as fh:
            fh.write(text)
        print("wrote", name, len(text))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
