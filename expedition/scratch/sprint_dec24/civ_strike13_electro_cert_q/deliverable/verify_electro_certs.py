#!/usr/bin/env python3
"""ElectroCert-Q independent checker (exact integer/rational arithmetic, stdlib only).

Trusts nothing in the certificates.  It imports no generator code, carries its
own copy of the problem statement (SPEC), its own integer Taylor enclosure of
exp, its own polynomial arithmetic and its own model.  See METHODS.md for the
lemmas that turn the checked inequalities into statements for all real t.

Usage:  python3 -I -B verify_electro_certs.py [--unpinned] [CERT_DIR]
"""
import hashlib
import json
import os
import re
import sys
from fractions import Fraction
from operator import mul

ZERO, ONE, HALF = Fraction(0), Fraction(1), Fraction(1, 2)


class Reject(AssertionError):
    """A certificate failed; .code names the failed obligation."""

    def __init__(self, code, detail=""):
        AssertionError.__init__(self, code + (": " + detail if detail else ""))
        self.code = code


class Tally:
    checks = 0


def need(cond, code, detail=""):
    Tally.checks += 1
    if cond is not True:
        raise Reject(code, detail)


def ratio(a, b):
    if b == 0:
        raise Reject("zero-division")
    return Fraction(a) * Fraction(Fraction(b).denominator, Fraction(b).numerator)


# ---------------------------------------------------------------- statement
def _r(text):
    return Fraction(text)


LFL, TRIP = _r("1/25"), _r("1/50")
CONSTANTS = {
    # e*N_A and k_B*N_A from the exact SI definitions
    "faraday": _r("1602176634") * _r("602214076") * Fraction(1, 10 ** 13),
    "gas_constant": _r("1380649") * _r("602214076") * Fraction(1, 10 ** 14),
    "perm_prefactor": _r("66/1000000000"), "perm_activation": _r("21030"),
    "darcy_coefficient": _r("5/1000000000000")}
FAR4 = 4 * CONSTANTS["faraday"]
RGAS, EACT = CONSTANTS["gas_constant"], CONSTANTS["perm_activation"]
PREF, DARCY = CONSTANTS["perm_prefactor"], CONSTANTS["darcy_coefficient"]


def spec(**kw):
    return {k: (spec(**v) if isinstance(v, dict) else _r(v)) for k, v in kw.items()}


PLANT1 = spec(delta="1602/100000", mult="1", eta="4/5", pa="1", hold="1",
              thermal=dict(Tc="33315/100", a1="8", a2="1", tau="1800"))
SCEN1 = spec(j_high="2", j_low="1/10", ramp_s="60", hold_s="390", set_a="3", set_b="27/2", tau_p="600")
PLANT2 = spec(mult="1", eta="0", pa="1", hold="1", thermal=dict(a1="8", a2="1", tau="1800"))
SCEN2 = spec(j_high="2", j_low="2/5", ramp_s="60", hold_s="240", set_a="2", set_b="7/2", tau_p="120")
PLANT3 = spec(delta_nominal="178/10000", pa="1", hold="1", j_rated="2")
BOX = spec(delta_min_ratio="4/5", delta_max_ratio="1", perm_low="85/100", perm_high="115/100",
           T_nominal="35315/100", T_half_width="5", eta_min="4/5", eta_max="1", p_disturbance="1/2")
CONTROL3 = spec(p_low="4", p_high="30", slope="40", tau_p="30", ramp_max="1/300",
                p_sensor_error="1/10", y_design="19/1000")
SCEN4 = spec(j="1/5", p_set="5", p_vent="6/5", tau_vent="20", y_start="21/2000")
BASE_COOLANT = _r("33315/100")
MIN_REDUCTION = _r("2/5")

PINS = {
    "cert1_static_curve_ramp_blindness.json": "e9ae898de43a03365c4e700b4ae6386062f775dc2b992dac08267d0b290e9221",
    "cert2_membrane_aging_thermal_cliff.json": "31b005af652950e03bc9379063390bdaf8ff256d09d5067a578af44b42140014",
    "cert3_certified_turndown_upgrade.json": "a06fe8dd152e0e4180f2b9663a84a2e6d4743dea741e4cc21f916ebfb63c454d",
    "cert4_recombiner_failure_grace_window.json": "fad6c02b40f280ead9bc7cc5685004d624a5ed0b5b3aff9ef8551e087ec823b7",
}

# ---------------------------------------------------------------- parsing
RATIONAL = re.compile(r"(0|-?[1-9][0-9]*)(/[1-9][0-9]*)?\Z")


def no_duplicates(pairs):
    out = {}
    for k, v in pairs:
        if k in out:
            raise Reject("json-duplicate-key", k)
        out[k] = v
    return out


def forbid(token):
    raise Reject("json-number", str(token))


def load(raw):
    try:
        return json.loads(raw.decode("ascii"), object_pairs_hook=no_duplicates,
                          parse_float=forbid, parse_int=forbid, parse_constant=forbid)
    except (UnicodeDecodeError, json.JSONDecodeError, RecursionError):
        raise Reject("json-syntax") from None


def rat(x):
    if not (isinstance(x, str) and len(x) < 400 and RATIONAL.match(x)):
        raise Reject("rational-syntax", repr(x)[:60])
    q = Fraction(x)
    need(str(q) == x, "rational-syntax", "not in lowest terms")
    return q


def fields(obj, names, where):
    need(isinstance(obj, dict) and sorted(obj) == sorted(names), "schema", where)
    return [obj[n] for n in names]


def listing(obj, where):
    need(isinstance(obj, list) and 0 < len(obj) <= 5000, "schema", where)
    return obj


def same(obj, want, code):
    """obj must be exactly the statement data `want` (same keys, same rationals)."""
    fields(obj, list(want), code)
    for k, v in want.items():
        if isinstance(v, dict):
            same(obj[k], v, code)
        else:
            need(rat(obj[k]) == v, code, k)


def pair(obj, where):
    need(isinstance(obj, list) and len(obj) == 2, "schema", where)
    return rat(obj[0]), rat(obj[1])


# ---------------------------------------------------------------- exp enclosure
FIX = 160


def exp_taylor(x):
    """Integers lo, hi with lo <= 2^FIX exp(x) <= hi for rational 0 <= x <= 16."""
    need(0 <= x <= 16, "exp-domain")
    one = 1 << FIX
    xl = (x.numerator * one) // x.denominator
    xh = -((-x.numerator * one) // x.denominator)
    n, tl, th, lo, hi = 80, one, one, one, one
    for k in range(1, n + 1):
        tl = (tl * xl) // (k * one)
        th = -((-th * xh) // (k * one))
        lo += tl
        hi += th
    # x/(k+1) <= 16/81 < 1/2 beyond the last term, so the tail is below that term
    return lo, hi + th + 1


def exp_low(x):
    return Fraction(exp_taylor(x)[0], 1 << FIX)


def boltzmann(T):
    """Rational enclosure of exp(-Ea/(R T))."""
    need(T > 0, "exp-domain")
    lo, hi = exp_taylor(ratio(EACT, RGAS * T))
    return Fraction(1 << FIX, hi), Fraction(1 << FIX, lo)


# ---------------------------------------------------------------- polynomials
class Poly:
    """Polynomial with integer coefficients over one positive common denominator."""
    __slots__ = ("c", "d")

    def __init__(self, c, d=1):
        self.c, self.d = c, d

    @staticmethod
    def of(values):
        d = 1
        for v in values:
            d = d * v.denominator // gcd(d, v.denominator)
        return Poly([v.numerator * (d // v.denominator) for v in values], d)

    def __add__(self, o):
        o = o if isinstance(o, Poly) else Poly.of([Fraction(o)])
        n = max(len(self.c), len(o.c))
        a = [x * o.d for x in self.c] + [0] * (n - len(self.c))
        b = [x * self.d for x in o.c] + [0] * (n - len(o.c))
        return Poly([x + y for x, y in zip(a, b)], self.d * o.d)

    def __mul__(self, o):
        if not isinstance(o, Poly):
            o = Fraction(o)
            return Poly([x * o.numerator for x in self.c], self.d * o.denominator)
        r = [0] * (len(self.c) + len(o.c) - 1)
        for i, x in enumerate(self.c):
            if x:
                for k, y in enumerate(o.c):
                    r[i + k] += x * y
        return Poly(r, self.d * o.d)

    def __neg__(self):
        return Poly([-x for x in self.c], self.d)

    def __sub__(self, o):
        return self + (-o if isinstance(o, Poly) else -Fraction(o))

    def rate(self):
        return Poly([k * x for k, x in enumerate(self.c)][1:] or [0], self.d)

    def start(self):
        return Fraction(self.c[0], self.d)

    def end(self):
        return Fraction(sum(self.c), self.d)


def gcd(a, b):
    while b:
        a, b = b, a % b
    return a


def factorials(n):
    f = [1]
    for k in range(1, n + 1):
        f.append(f[-1] * k)
    return f


FACT = factorials(80)


WEIGHTS = {}


def bernstein(p):
    """Bernstein coefficients on [0,1], scaled by the positive integer n!*d."""
    n = len(p.c) - 1
    if n not in WEIGHTS:
        WEIGHTS[n] = [[FACT[k] * FACT[n - i] // FACT[k - i] for i in range(k + 1)] for k in range(n + 1)]
    return [sum(map(mul, row, p.c)) for row in WEIGHTS[n]]


def nonneg(p, code, detail=""):
    need(min(bernstein(p)) >= 0, code, detail)


def positive(p, code, detail=""):
    need(min(bernstein(p)) > 0, code, detail)


# ---------------------------------------------------------------- model
class Cell:
    """Physical data of one electrolyser cell, per cm^2 of membrane."""

    def __init__(self, thickness, factor, eta, pa, hold):
        need(thickness > 0 and factor > 0 and 0 <= eta <= 1 and pa > 0 and hold > 0, "plant-domain")
        self.per = ratio(factor, thickness)
        self.eta, self.pa = eta, pa
        self.kappa = ratio(10 * RGAS, pa * hold)

    def permeation(self, X, p, y):
        return (p * (X * PREF) - y * (X * (PREF * self.pa)) + (p - self.pa) * DARCY) * self.per

    def slip(self, y):
        """Net H2 supply plus dilution per mole crossing: (1-eta)(1-y) + eta y/2."""
        return y * (self.eta * Fraction(3, 2) - 1) + (1 - self.eta)

    def balance(self, X, p, y, j, purge=ZERO):
        """G with dy/dt = kappa T G."""
        return self.permeation(X, p, y) * self.slip(y) - y * (j * ratio(1, FAR4) + purge)

    def net_outflow(self, n, j):
        return n * (1 - Fraction(3, 2) * self.eta) + ratio(j, FAR4)


def poly1(x):
    return Poly.of([Fraction(x)])


class Leg:
    def __init__(self, t0, t1, j0, j1, sa, sb, tau):
        self.t0, self.t1, self.j0, self.j1, self.sa, self.sb, self.tau = t0, t1, j0, j1, sa, sb, tau

    def current(self, t):
        return self.j0 + ratio((self.j1 - self.j0) * (t - self.t0), self.t1 - self.t0)


def coeffs(obj, where):
    need(isinstance(obj, list) and 1 <= len(obj) <= 12, "schema", where)
    return Poly.of([rat(v) for v in obj])


class Seg:
    """Verified enclosure on one time cell; attributes are polynomials in s in [0,1]."""


def check_tube(tube, cell, legs, init, thermal=None, box=None):
    """Prove p, T, y stay inside center +- eps on every cell (scalar comparison lemma).

    init = (p, T, y) starting intervals.  thermal: coolant/heat data for T(t).
    box = (Tmin, Tmax, Xlow, Xhigh): T is an arbitrary measurable signal in
    [Tmin, Tmax]; the upper barrier covers all of them, the lower barrier is
    for the constant signal Tmax.
    """
    ep, eT, ey, rows = fields(tube, ["eps_p", "eps_T", "eps_y", "cells"], "tube")
    ep, eT, ey = rat(ep), rat(eT), rat(ey)
    need(ep >= 0 and eT >= 0 and ey > 0, "tube-eps")
    need(box is None or eT == 0, "tube-eps")
    names = ["h", "p", "y"] + ([] if box else ["T", "Ta", "Tb", "Tm", "Xa", "Xb", "Xm"])
    t, last, out = ZERO, None, []
    for i, row in enumerate(listing(rows, "cells")):
        tag = "cell %d" % i
        v = dict(zip(names, fields(row, names, tag)))
        h = rat(v["h"])
        need(h > 0, "tube-step", tag)
        leg = [g for g in legs if g.t0 <= t and t + h <= g.t1]
        need(len(leg) == 1, "tube-step", tag + " straddles a breakpoint or leaves the scenario")
        g = leg[0]
        ja, jb = g.current(t), g.current(t + h)
        j = Poly.of([ja, jb - ja])
        p, y = coeffs(v["p"], tag), coeffs(v["y"], tag)
        T = None if box else coeffs(v["T"], tag)
        now = [c.start() for c in ((p, y) if box else (p, y, T))]
        if last is None:
            need(now[0] - ep <= init[0][0] and init[0][1] <= now[0] + ep, "tube-initial", "pressure")
            need(now[1] - ey <= init[2][0] and init[2][1] <= now[1] + ey, "tube-initial", "fraction")
            if not box:
                need(now[2] - eT <= init[1][0] and init[1][1] <= now[2] + eT, "tube-initial", "temperature")
        else:
            need(now == last, "tube-continuity", tag)
        last = [c.end() for c in ((p, y) if box else (p, y, T))]
        z = Seg()
        z.t0, z.t1, z.j = t, t + h, j
        z.pl, z.pu, z.yl, z.yu = p - ep, p + ep, y - ey, y + ey
        hp = ratio(h, g.tau)
        aim = j * g.sb + g.sa
        nonneg(z.pu.rate() - (aim - z.pu) * hp, "ode-pressure", tag)
        nonneg((aim - z.pl) * hp - z.pl.rate(), "ode-pressure", tag)
        nonneg(z.pl - cell.pa, "tube-range", tag + " cathode below anode pressure")
        nonneg(z.yl, "tube-range", tag)
        nonneg(poly1(HALF) - z.yu, "tube-range", tag)
        if box:
            Tmin, Tmax, Xl, Xh = box
            z.Tl, z.Tu = poly1(Tmin), poly1(Tmax)
            Xup, Xdn = poly1(Xh), poly1(Xl)
            z.Xtop = Xh
            low_T = (z.Tu,)
        else:
            z.Tl, z.Tu = T - eT, T + eT
            hT = ratio(h, thermal["tau"])
            aimT = j * j * thermal["a2"] + j * thermal["a1"] + thermal["Tc"]
            nonneg(z.Tu.rate() - (aimT - z.Tu) * hT, "ode-temperature", tag)
            nonneg((aimT - z.Tl) * hT - z.Tl.rate(), "ode-temperature", tag)
            Ta, Tb, Tm, Xa, Xb, Xm = [rat(v[k]) for k in ("Ta", "Tb", "Tm", "Xa", "Xb", "Xm")]
            need(0 < Ta < Tb and Ta <= Tm <= Tb and EACT >= 2 * RGAS * Tb, "arrhenius-range", tag)
            nonneg(z.Tl - Ta, "arrhenius-range", tag)
            nonneg(poly1(Tb) - z.Tu, "arrhenius-range", tag)
            need(Xa >= boltzmann(Ta)[1] and Xb >= boltzmann(Tb)[1], "arrhenius-bound", tag + " upper")
            need(0 < Xm <= boltzmann(Tm)[0], "arrhenius-bound", tag + " lower")
            Xup = (z.Tu - Ta) * ratio(Xb - Xa, Tb - Ta) + Xa
            tangent = (z.Tl - Tm) * ratio(EACT, RGAS * Tm * Tm) + 1
            nonneg(tangent, "arrhenius-range", tag)
            Xdn = tangent * Xm
            z.Xtop = max(Xa, Xb)
            low_T = (z.Tl, z.Tu)
        gu = cell.balance(Xup, z.pu, z.yu, j) * (cell.kappa * h)
        gl = cell.balance(Xdn, z.pl, z.yl, j) * (cell.kappa * h)
        for TT in (z.Tl, z.Tu):
            nonneg(z.yu.rate() - TT * gu, "ode-fraction-upper", tag)
        for TT in low_T:
            nonneg(TT * gl - z.yl.rate(), "ode-fraction-lower", tag)
        # the balance assumes gas leaves the anode: feed + n T'/T > 0
        jm = min(ja, jb)
        ptop, pbot = max(bernstein_values(z.pu)), min(bernstein_values(z.pl))
        n = cell.permeation(z.Xtop, ptop, ZERO) if cell.eta > Fraction(2, 3) else \
            cell.per * DARCY * (pbot - cell.pa)
        flow = cell.net_outflow(n, jm)
        if not box:
            cool = ratio(heat(thermal, jm) - Tb, thermal["tau"])
            flow += ratio(min(cool, ZERO), cell.kappa * Ta * Ta)
        need(flow > 0, "backflow", tag)
        out.append(z)
        t += h
    return out


def bernstein_values(p):
    n = len(p.c) - 1
    return [Fraction(b, FACT[n] * p.d) for b in bernstein(p)]


def bounded_until(segs, level, t, code):
    """y < level on [0, t]; t must be a cell boundary."""
    need(any(z.t1 == t for z in segs), code, "time is not a cell boundary")
    for z in segs:
        if z.t1 <= t:
            positive(poly1(level) - z.yu, code)


def crossing(segs, level, window, code):
    """y first reaches `level` inside `window` (width at most 1/2 s)."""
    a, b = window
    need(0 < a < b <= a + HALF, code, "window")
    bounded_until(segs, level, a, code)
    need([z.yl.end() >= level for z in segs if z.t1 == b] == [True], code, "lower barrier below level")


def forever(z, cell, leg, thermal, bound, code):
    """After the last cell j is constant; {p<=P, T<=Th, y<=bound} is forward invariant."""
    target = leg.sa + leg.sb * leg.j0
    need(leg.j0 == leg.j1 and target >= cell.pa and 0 < bound <= HALF, code)
    P = max(z.pu.end(), target)
    cooling = ZERO
    if thermal is None:
        X = z.Xtop
    else:
        steady = heat(thermal, leg.j0)
        Tmin, Tmax = min(z.Tl.end(), steady), max(z.Tu.end(), steady)
        X = boltzmann(Tmax)[1]
        cooling = ratio(steady - Tmax, thermal["tau"] * cell.kappa * Tmin * Tmin)
    n = cell.permeation(X, P, ZERO) if cell.eta > Fraction(2, 3) else ZERO
    need(cell.net_outflow(n, leg.j0) + cooling > 0, "backflow", "constant-current tail")
    need(z.yu.end() <= bound, code)
    need(cell.balance(X, P, bound, leg.j0) <= 0, code, "level not trapping")


def head(cert, name):
    keys = ["format", "certificate", "limits", "constants", "plant", "scenario", "proof", "claims"]
    if name == "certified_turndown_upgrade":
        keys = keys[:5] + ["uncertainty", "controller", "proof", "claims"]
    if name == "recombiner_failure_grace_window":
        keys = keys[:5] + ["uncertainty", "scenario", "proof", "claims"]
    got = dict(zip(keys, fields(cert, keys, "top level")))
    need(got["format"] == "electro-cert-q/1" and got["certificate"] == name, "schema", "name")
    same(got["limits"], {"lfl": LFL, "trip": TRIP}, "limits")
    same(got["constants"], CONSTANTS, "constants")
    return got


def ramp_legs(s):
    a, b = s["ramp_s"], s["ramp_s"] + s["hold_s"]
    return [Leg(ZERO, a, s["j_high"], s["j_low"], s["set_a"], s["set_b"], s["tau_p"]),
            Leg(a, b, s["j_low"], s["j_low"], s["set_a"], s["set_b"], s["tau_p"])]


def heat(th, j):
    """Steady stack temperature at constant current j."""
    return (th["a2"] * j + th["a1"]) * j + th["Tc"]


def initial_state(cell, th, s, y0):
    """Full-load equilibrium; y0 must be within 2^-39 of the exact root of G."""
    tol = Fraction(1, 1 << 39)
    need(tol < y0 and y0 + tol < TRIP, "initial-equilibrium")
    p0, T0 = s["set_a"] + s["set_b"] * s["j_high"], heat(th, s["j_high"])
    lo, hi = boltzmann(T0)
    need(cell.balance(lo, p0, y0 - tol, s["j_high"]) >= 0, "initial-equilibrium")
    need(cell.balance(hi, p0, y0 + tol, s["j_high"]) <= 0, "initial-equilibrium")
    # The root can lie anywhere in this interval. The first cell must cover it all.
    return (p0, p0), (T0, T0), (y0 - tol, y0 + tol)


def static_curve(cell, th, s, ja, jb, level, code):
    """Steady-state fraction is <= level for every constant current in [ja, jb]."""
    need(0 < level <= TRIP and 0 < ja < jb and th["a1"] >= 0 and th["a2"] >= 0 and s["set_b"] >= 0, code)
    need(s["set_a"] + s["set_b"] * ja >= cell.pa, code)
    a = ja
    while a < jb:
        b = min(jb, a * Fraction(51, 50))
        X = boltzmann(heat(th, b))[1]
        p = s["set_a"] + s["set_b"] * b
        # Positive feed and decreasing crossover imply G is strictly decreasing in y.
        n = cell.permeation(X, p, ZERO) if cell.eta > Fraction(2, 3) else ZERO
        need(cell.net_outflow(n, a) > 0, "backflow", "static curve")
        need(cell.balance(X, p, level, a) <= 0, code)
        a = b


# ---------------------------------------------------------------- certificate 1
def verify_ramp(cert):
    c = head(cert, "static_curve_ramp_blindness")
    same(c["plant"], PLANT1, "plant")
    same(c["scenario"], SCEN1, "scenario")
    th, s = PLANT1["thermal"], SCEN1
    cell = Cell(PLANT1["delta"], PLANT1["mult"], PLANT1["eta"], PLANT1["pa"], PLANT1["hold"])
    y0, tube = fields(c["proof"], ["y0", "tube"], "proof")
    y0 = rat(y0)
    k = dict(zip(CLAIMS1, fields(c["claims"], CLAIMS1, "claims")))
    segs = check_tube(tube, cell, ramp_legs(s), initial_state(cell, th, s, y0), thermal=th)
    # what the operator's tools say
    smax, sfrom, lmax = rat(k["static_max"]), rat(k["static_safe_from_j"]), rat(k["linear_max"])
    need(smax <= HALF * TRIP and sfrom <= HALF * s["j_low"], "static-claim", "too weak")
    static_curve(cell, th, s, s["j_low"], s["j_high"], smax, "static-claim")
    static_curve(cell, th, s, sfrom, s["j_high"], TRIP, "static-claim")
    need(lmax <= HALF * TRIP, "linear-claim", "too weak")
    tol = Fraction(1, 1 << 39)
    X, p0, ytop = boltzmann(heat(th, s["j_high"]))[1], s["set_a"] + s["set_b"] * s["j_high"], y0 + tol
    decay = ratio(s["j_high"], FAR4) - max(Fraction(3, 2) * cell.eta - 1, ZERO) * cell.permeation(X, p0, ZERO)
    need(decay > 0, "linear-claim")
    need(ytop + ytop * ratio(ratio(s["j_high"] - s["j_low"], FAR4), decay) <= lmax, "linear-claim")
    # what the nonlinear system does
    trip, lfl = pair(k["trip_window"], "trip_window"), pair(k["lfl_window"], "lfl_window")
    crossing(segs, TRIP, trip, "trip-window")
    crossing(segs, LFL, lfl, "lfl-window")
    tp, lo, hi = rat(k["peak_time"]), rat(k["peak_lower"]), rat(k["peak_upper"])
    need(segs[-1].t1 == s["ramp_s"] + s["hold_s"], "peak-claim", "tube does not cover the scenario")
    need(lo > LFL and hi - lo <= Fraction(1, 10 ** 4), "peak-claim")
    need([z.yl.start() >= lo for z in segs if z.t0 == tp] == [True], "peak-claim")
    for z in segs:
        nonneg(poly1(hi) - z.yu, "peak-claim")
    forever(segs[-1], cell, ramp_legs(s)[1], th, hi, "peak-claim")
    return {n: k[n] for n in CLAIMS1}


CLAIMS1 = ["static_max", "static_safe_from_j", "linear_max", "trip_window", "lfl_window",
           "peak_time", "peak_lower", "peak_upper"]


# ---------------------------------------------------------------- certificate 2
def verify_cliff(cert):
    c = head(cert, "membrane_aging_thermal_cliff")
    same(c["plant"], PLANT2, "plant")
    same(c["scenario"], SCEN2, "scenario")
    names = ["static_max", "membrane_shift_cm", "coolant_shift_K", "survive_max", "breach_min"]
    k = dict(zip(names, [rat(v) for v in fields(c["claims"], names, "claims")]))
    need(k["survive_max"] == TRIP and k["breach_min"] == LFL, "limits")
    need(0 < k["membrane_shift_cm"] <= Fraction(1, 10 ** 7), "cliff-width")
    need(0 < k["coolant_shift_K"] <= Fraction(1, 1000), "cliff-width")
    need(k["static_max"] <= Fraction(3, 4) * TRIP, "static-claim", "too weak")
    axes = dict(zip(["m", "c"], fields(c["proof"], ["membrane_axis", "coolant_axis"], "proof")))
    report = {}
    for name, axis in axes.items():
        good, bad = fields(axis, ["survive", "breach"], "axis")
        d1, T1 = survive_case(good, k["static_max"])
        d2, T2, info = breach_case(bad, k["static_max"])
        if name == "m":
            need(T1 == T2 == BASE_COOLANT and d1 - d2 == k["membrane_shift_cm"], "cliff-width", name)
        else:
            need(d1 == d2 and T2 - T1 == k["coolant_shift_K"], "cliff-width", name)
        report[name] = [str(d1), str(T1), str(d2), str(T2)] + info
    report["claims"] = c["claims"]
    return report


def cliff_setup(delta, coolant, y0, static_max):
    delta, coolant = rat(delta), rat(coolant)
    need(Fraction(4, 5) * PLANT3["delta_nominal"] <= delta <= PLANT3["delta_nominal"], "plant", "thickness")
    need(323 <= coolant <= 343, "plant", "coolant")
    th = dict(PLANT2["thermal"], Tc=coolant)
    cell = Cell(delta, PLANT2["mult"], PLANT2["eta"], PLANT2["pa"], PLANT2["hold"])
    static_curve(cell, th, SCEN2, SCEN2["j_low"], SCEN2["j_high"], static_max, "static-claim")
    return delta, coolant, th, cell, ramp_legs(SCEN2), initial_state(cell, th, SCEN2, rat(y0))


def survive_case(case, static_max):
    delta, cool, y0, tube, bound = fields(case, ["delta", "coolant", "y0", "tube", "peak_bound"], "survive")
    delta, cool, th, cell, legs, init = cliff_setup(delta, cool, y0, static_max)
    segs = check_tube(tube, cell, legs, init, thermal=th)
    bound = rat(bound)
    need(bound < TRIP, "survive-bound")
    for z in segs:
        nonneg(poly1(bound) - z.yu, "survive-bound")
    need(segs[-1].t0 >= legs[1].t0, "survive-forever", "tube stops during the ramp")
    forever(segs[-1], cell, legs[1], th, bound, "survive-forever")
    return delta, cool


def breach_case(case, static_max):
    names = ["delta", "coolant", "y0", "tube", "trip_window", "after_trip", "lfl_after_trip_s",
             "purge_that_would_hold"]
    delta, cool, y0, tube, window, after, t_lfl, purge = fields(case, names, "breach")
    delta, cool, th, cell, legs, init = cliff_setup(delta, cool, y0, static_max)
    segs = check_tube(tube, cell, legs, init, thermal=th)
    a, b = pair(window, "trip_window")
    need(legs[1].t0 <= a < b <= a + HALF, "trip-window")
    need(segs[-1].t1 == b, "trip-window", "tube must end at the window")
    bounded_until(segs, TRIP, a, "trip-window")
    need(segs[-1].yl.end() >= TRIP, "trip-window", "trip not proved")
    inside = [z for z in segs if z.t1 > a]
    pmin = min(min(bernstein_values(z.pl)) for z in inside)
    pmax = max(max(bernstein_values(z.pu)) for z in inside)
    Tmin = min(min(bernstein_values(z.Tl)) for z in inside)
    Tmax = max(max(bernstein_values(z.Tu)) for z in inside)
    # the trip opens the circuit at the instant y = 2%: j = 0 afterwards, same pressure loop
    dead = [Leg(ZERO, Fraction(3600), ZERO, ZERO, SCEN2["set_a"], SCEN2["set_b"], SCEN2["tau_p"])]
    post = check_tube(after, cell, dead, ((pmin, pmax), (Tmin, Tmax), (TRIP, TRIP)), thermal=th)
    t_lfl, purge = rat(t_lfl), rat(purge)
    need(post[-1].t1 == t_lfl and post[-1].yl.end() >= LFL, "lfl-after-trip")
    need(cell.pa <= SCEN2["set_a"] <= pmax and heat(th, ZERO) <= Tmax, "purge-claim")
    need(cell.balance(boltzmann(Tmax)[1], pmax, TRIP, ZERO, purge) <= 0, "purge-claim")
    # With eta = 0, purge alone suffices to cover the largest cooling loss.
    floor_T = min(Tmin, cool)
    need(purge * th["tau"] * cell.kappa * floor_T * floor_T > Tmax - cool, "backflow", "purge")
    return delta, cool, [str(a), str(b), str(t_lfl), str(purge)]


# ---------------------------------------------------------------- certificate 3
def box_vertices(Xhigh):
    """Vertices of (factor, thickness, eta, X); X is relaxed to [0, Xhigh]."""
    for f in (BOX["perm_low"], BOX["perm_high"]):
        for r in (BOX["delta_min_ratio"], BOX["delta_max_ratio"]):
            for e in (BOX["eta_min"], BOX["eta_max"]):
                cell = Cell(PLANT3["delta_nominal"] * r, f, e, PLANT3["pa"], PLANT3["hold"])
                for X in (ZERO, Xhigh):
                    yield cell, X


def corner_bounds(proof_low, proof_high):
    Tmax = BOX["T_nominal"] + BOX["T_half_width"]
    lo, hi = rat(proof_low), rat(proof_high)
    tl, tu = boltzmann(Tmax)
    need(0 < lo <= tl and hi >= tu, "arrhenius-bound", "corner")
    return lo, hi


def verify_turndown(cert):
    c = head(cert, "certified_turndown_upgrade")
    same(c["plant"], PLANT3, "plant")
    same(c["uncertainty"], BOX, "uncertainty")
    cn = list(CONTROL3) + ["floor_c0", "floor_c1"]
    ctl = dict(zip(cn, fields(c["controller"], cn, "controller")))
    c0, c1 = rat(ctl.pop("floor_c0")), rat(ctl.pop("floor_c1"))
    same(ctl, CONTROL3, "controller")
    u = CONTROL3
    xl, xh, E, theta = fields(c["proof"], ["X_low", "X_high", "tracking_bound", "entry_slack"], "proof")
    xl, xh = corner_bounds(xl, xh)
    E, theta = rat(E), rat(theta)
    names = ["naive_floor", "j_min", "reduction", "decay_rate", "pressure_entry_s", "y_inner",
             "y_entry_from_trip_s", "y_recovery_start", "y_recovery_s", "ride_through_charge",
             "full_pressure_above_j"]
    k = dict(zip(names, fields(c["claims"], names, "claims")))
    na, nb = pair(k["naive_floor"], "naive_floor")
    v = {n: rat(k[n]) for n in names[1:]}
    jmin, D, pa, yd = v["j_min"], BOX["p_disturbance"], PLANT3["pa"], u["y_design"]
    Tmin, Tmax = BOX["T_nominal"] - BOX["T_half_width"], BOX["T_nominal"] + BOX["T_half_width"]
    ptop = u["p_high"] + D

    # (E) any constant floor at full pressure that is safe on the box is above na; nb suffices
    corner = Cell(PLANT3["delta_nominal"] * BOX["delta_min_ratio"], BOX["perm_high"], BOX["eta_min"],
                  pa, PLANT3["hold"])
    line = Poly.of([ZERO, TRIP])
    positive(corner.balance(poly1(xl), poly1(ptop), line, poly1(na)), "naive-floor", "not necessary")
    for cell, X in box_vertices(xh):
        for p in (u["p_high"] - D, ptop):
            need(cell.balance(X, p, TRIP, nb) <= 0, "naive-floor", "not sufficient")
            need(cell.net_outflow(cell.permeation(X, p, ZERO), nb) > 0, "backflow", "static floor")
    need(0 < na < nb <= PLANT3["j_rated"] and nb - na <= Fraction(1, 10 ** 5), "naive-floor", "loose")

    # (A) safety for every measurable load signal when j >= max(jmin, floor(p))
    need(c1 > 0 and 0 < jmin < PLANT3["j_rated"], "floor-law")
    need(pa <= u["p_low"] - D and u["p_low"] < u["p_high"], "floor-law")
    need(c0 + c1 * (ptop + 2 * u["p_sensor_error"]) <= PLANT3["j_rated"], "floor-law", "rating")
    kappa = corner.kappa
    rho = v["decay_rate"]
    need(rho > 0 and yd < TRIP, "decay-rate")
    knee = ratio(jmin - c0, c1)
    need(pa < knee < ptop, "floor-law", "knee outside the pressure range")
    span = Poly.of([yd, LFL - yd])     # basin: every y between the design level and the LFL
    for cell, X in box_vertices(xh):
        for p, j in ((pa, jmin), (knee, jmin), (ptop, c0 + c1 * ptop)):
            slack = -(cell.balance(poly1(X), poly1(p), span, poly1(j)))
            nonneg(slack - (span - yd) * ratio(rho, kappa * Tmin), "floor-law", "not decaying")
            need(cell.net_outflow(cell.permeation(X, p, ZERO), j) > 0, "backflow")

    # (B) no imported power when |dj/dt| <= ramp_max, after (C) the pressure entry time
    need(E >= D + u["tau_p"] * u["slope"] * u["ramp_max"] and theta > 0, "tracking-bound")
    full = v["full_pressure_above_j"]
    need(full == jmin + ratio(u["p_high"] - u["p_low"], u["slope"]) and full <= PLANT3["j_rated"], "full-pressure")
    for j, pset in ((jmin, u["p_low"]), (full, u["p_high"]), (PLANT3["j_rated"], u["p_high"])):
        need(c0 + c1 * (pset + E + theta + 2 * u["p_sensor_error"]) <= j, "no-import")
    need(0 < v["pressure_entry_s"] <= 600, "pressure-entry")
    need(ptop - u["p_low"] <= theta * exp_low(ratio(v["pressure_entry_s"], u["tau_p"])), "pressure-entry")

    # (D) entry into the inner basin and recovery from above the trip level
    yin, far = v["y_inner"], v["y_recovery_start"]
    need(yd < yin < TRIP < far < LFL, "y-entry")
    for y_start, t in ((TRIP, v["y_entry_from_trip_s"]), (far, v["y_recovery_s"])):
        need(0 < t <= 3600, "y-entry")
        need(y_start - yd <= (yin - yd) * exp_low(rho * t), "y-entry")

    # (F) r drops to jmin and stays there. The target is at most p_low + D.
    # Excess above that target decays from at most p_high - p_low.
    need(c0 + c1 * (u["p_low"] + D + 2 * u["p_sensor_error"]) <= jmin, "ride-through")
    need(v["ride_through_charge"] >= c1 * (u["p_high"] - u["p_low"]) * u["tau_p"], "ride-through")

    need(v["reduction"] >= MIN_REDUCTION, "reduction", "below 40%")
    need(jmin <= (1 - v["reduction"]) * na, "reduction")
    need(Tmax > Tmin > 0, "uncertainty")
    return c["claims"]


# ---------------------------------------------------------------- certificate 4
def verify_grace(cert):
    c = head(cert, "recombiner_failure_grace_window")
    same(c["plant"], PLANT3, "plant")
    same(c["uncertainty"], BOX, "uncertainty")
    same(c["scenario"], SCEN4, "scenario")
    s = SCEN4
    names = ["X_low", "X_high", "no_action", "vent_in_time_trip", "vent_late_trip", "vent_in_time_lfl",
             "vent_late_lfl"]
    pr = dict(zip(names, fields(c["proof"], names, "proof")))
    xl, xh = corner_bounds(pr["X_low"], pr["X_high"])
    Tmin, Tmax = BOX["T_nominal"] - BOX["T_half_width"], BOX["T_nominal"] + BOX["T_half_width"]
    box = (Tmin, Tmax, xl, xh)
    thin = PLANT3["delta_nominal"] * BOX["delta_min_ratio"]
    healthy = Cell(thin, BOX["perm_high"], BOX["eta_min"], PLANT3["pa"], PLANT3["hold"])
    dead = Cell(thin, BOX["perm_high"], ZERO, PLANT3["pa"], PLANT3["hold"])
    # Clip the disturbed target at pa. The two high targets are attainable
    # together and dominate every measurable disturbance, including during venting.
    pa, D = PLANT3["pa"], BOX["p_disturbance"]
    p0, pv = max(pa, s["p_set"] + D), max(pa, s["p_vent"] + D)
    need(pa <= pv < p0 and s["tau_vent"] > 0 and Tmin > 0, "scenario")
    need(0 < s["y_start"] < TRIP and 0 < s["j"] <= PLANT3["j_rated"], "scenario")
    # Before failure eta=1 gives the least feed. Afterwards eta=0 gives
    # nonnegative crossover and the strictly positive oxygen source remains.
    need(ratio(s["j"], FAR4) > HALF * healthy.permeation(xh, p0, ZERO), "backflow", "before loss")
    need(healthy.balance(xh, p0, s["y_start"], s["j"]) <= 0, "pre-failure")
    init = ((p0, p0), None, (s["y_start"], s["y_start"]))
    k = dict(zip(CLAIMS4, [pair(x, "claims") for x in fields(c["claims"], CLAIMS4, "claims")]))

    def legs(delay):
        first = Leg(ZERO, delay, s["j"], s["j"], p0, ZERO, s["tau_vent"])
        return [first, Leg(delay, Fraction(3600), s["j"], s["j"], pv, ZERO, s["tau_vent"])]

    free = check_tube(pr["no_action"], dead, legs(Fraction(3600))[:1], init, box=box)
    crossing(free, TRIP, k["grace_to_trip"], "grace-window")
    crossing(free, LFL, k["grace_to_lfl"], "grace-window")
    for name, limit in (("trip", TRIP), ("lfl", LFL)):
        a, b = k["critical_delay_" + name]
        need(0 < a < b <= a + Fraction(1, 100), "critical-delay", "loose bracket")
        need(b < k["grace_to_" + name][0], "critical-delay", "not before the crossing")
        d, bound, tube = fields(pr["vent_in_time_" + name], ["delay", "bound", "tube"], "vent")
        d, bound = rat(d), rat(bound)
        need(d == a, "critical-delay", "safe case is for another delay")
        need(bound < limit, "vent-bound")
        plan = legs(d)
        segs = check_tube(tube, dead, plan, init, box=box)
        for z in segs:
            nonneg(poly1(bound) - z.yu, "vent-bound")
        need(segs[-1].t0 >= d, "vent-forever", "tube stops before venting")
        forever(segs[-1], dead, plan[1], None, bound, "vent-forever")
        d, tb, tube = fields(pr["vent_late_" + name], ["delay", "breach_time", "tube"], "vent")
        d, tb = rat(d), rat(tb)
        need(d == b, "critical-delay", "late case is for another delay")
        segs = check_tube(tube, dead, legs(d), init, box=box)
        need(segs[-1].t1 == tb and segs[-1].yl.end() >= limit, "vent-breach")
    return c["claims"]


CLAIMS4 = ["grace_to_trip", "grace_to_lfl", "critical_delay_trip", "critical_delay_lfl"]

VERIFIERS = {
    "cert1_static_curve_ramp_blindness.json": verify_ramp,
    "cert2_membrane_aging_thermal_cliff.json": verify_cliff,
    "cert3_certified_turndown_upgrade.json": verify_turndown,
    "cert4_recombiner_failure_grace_window.json": verify_grace,
}


def verify_file(name, raw, pinned=True):
    """Returns (report, number of checks); raises Reject."""
    before = Tally.checks
    if pinned:
        need(hashlib.sha256(raw).hexdigest() == PINS[name], "pin", name)
    report = VERIFIERS[name](load(raw))
    return report, Tally.checks - before


def main(argv):
    Tally.checks = 0
    pinned = "--unpinned" not in argv
    rest = [a for a in argv if a != "--unpinned"]
    if len(rest) > 1 or any(a.startswith("-") for a in rest):
        print(__doc__)
        return 2
    where = rest[0] if rest else os.path.join(os.path.dirname(os.path.abspath(__file__)), "certs")
    found = sorted(n for n in os.listdir(where) if n.endswith(".json"))
    lines = []
    try:
        need(found == sorted(VERIFIERS), "file-set", ",".join(found))
        for name in sorted(VERIFIERS):
            with open(os.path.join(where, name), "rb") as fh:
                raw = fh.read()
            report, n = verify_file(name, raw, pinned)
            lines.append("ACCEPT %s checks=%d sha256=%s" % (name, n, hashlib.sha256(raw).hexdigest()))
            lines.append("  " + json.dumps(report, sort_keys=True))
    except Reject as err:
        print("\n".join(lines + ["REJECT " + str(err)]))
        return 1
    text = "\n".join(lines)
    print(text)
    print("TOTAL checks=%d pins=%s" % (Tally.checks, "on" if pinned else "off"))
    print("DIGEST " + hashlib.sha256(text.encode("ascii")).hexdigest())
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
