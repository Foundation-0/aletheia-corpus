#!/usr/bin/env python3
"""Independent checker for certs/cert1.json .. cert4.json.

Shares no code with the generator.  The climate, door schedule, fridge data,
uncertainty box and safety limits are written out again here, so a certificate
made for an easier problem is rejected even if it is internally consistent.

Every tube step is re-proved in scaled integers: on each step the defect of the
quadratic tube is written in Bernstein form and all coefficients must have the
right sign for every vertex of the parameter box.  Every claim is recomputed
from the checked tubes and compared for equality, then tested against the
thresholds the theorem needs.  Only int and Fraction are used.

Why comparison works: at equality in one coordinate, the right hand side
for that coordinate is increasing (weakly) in the other coordinates. For
the wall this needs care. With Tw fixed above or at Tmp, g(Hp)*(Tp-Tw)
increases on the plateau because g decreases there. Outside it g is
constant and Tp increases. Both joins are continuous. We check the wall
condition on both bounding curves, hence at every possible contact.
On each forcing interval these maps are locally Lipschitz. The sum of
positive parts of the excess above an upper curve has derivative at most
a local Lipschitz constant times that sum (clamp the other coordinates
to the curve before comparing). It starts at zero and thus stays zero.
The reversed argument bounds the solution from below. The states are
continuous at changes of forcing, so the bounds concatenate.
"""
import hashlib
import json
import os
import re
import sys
from fractions import Fraction as Q
from functools import lru_cache
from math import lcm

GRID = 65536
GBITS = 30
COLD_LIMIT, HOT_LIMIT = Q(2), Q(8)

# sha256 of the canonical payload of each certificate
PINS = {
    "1": "eda745a0095f33d8595eb43f9c563e3b1546a74f56427e679c5864f4f31f7942",
    "2": "48e1d1bd004572b765fe5d10acdf635bc8ced5aef89d9dfe08aad99608be4703",
    "3": "a0183fb015ee474cc454b1537d44f0a7925f9864263ada0664cbe6591d929a65",
    "4": "443c311de8f51fe38b7ac957fc4665657b41c6959a296fdb96f6eb816e400690",
}


class Reject(Exception):
    """The certificate does not prove its claims."""


def need(cond, why):
    if not cond:
        raise Reject(why)


# ======================================================================
# Problem statement (hour of day -> forcing)
# ======================================================================
def ambient(c):
    """Ambient temperature at clock hour c in [0, 24]."""
    if c <= 5:
        return 10 - Q(c)
    if c <= 9:
        return 5 + 4 * (Q(c) - 5)
    if c <= 14:
        return 21 + Q(22, 5) * (Q(c) - 9)
    if c <= 18:
        return 43 - 3 * (Q(c) - 14)
    return 31 - Q(7, 2) * (Q(c) - 18)


def ambient_area(c):
    """Integral of ambient() from 0 to c."""
    c = Q(c)
    area, left = Q(0), Q(0)
    for right in (5, 9, 14, 18, 24):
        b = min(c, Q(right))
        if b > left:
            area += (b - left) * (ambient(left) + ambient(b)) / 2
            left = b
    return area


def sunshine(c):
    if c <= 8 or c >= 17:
        return Q(0)
    if c <= 10:
        return (Q(c) - 8) / 2
    if c <= 15:
        return Q(1)
    return (17 - Q(c)) / 2


OPENINGS = (8, 9, 10, 11, 13, 14, 15, 16)


def door_open(c):
    """True on [s, s + 1/4) for each scheduled opening s."""
    return any(0 <= Q(c) - s < Q(1, 4) for s in OPENINGS)


DOOR_POWER = Q(24)
MEAN_DOOR = DOOR_POWER * 2 / 24                 # 8 openings of 15 min
MEAN_AMBIENT = ambient_area(24) / 24

BOX = {"d": (Q(-3), Q(3)), "ua": (Q(1), Q(23, 20)), "dr": (Q(4, 5), Q(6, 5))}
POINT = {"d": (Q(0),) * 2, "ua": (Q(1),) * 2, "dr": (Q(1),) * 2}
HOTTEST = {k: (v[1],) * 2 for k, v in BOX.items()}
COLDEST = {k: (v[0],) * 2 for k, v in BOX.items()}


def fridge(ice, r0, pcm=0, water=0, contact=8, leak=("3/20", "1/10", "9/20"), kappa=4):
    """Thermal data from masses in kg.  r0 = (low, high); high None = infinite."""
    ice, pcm, water = Q(ice), Q(pcm), Q(water)
    return {
        "Tmp": Q(0), "Lp": ice * Q(334000, 3600), "csp": ice * Q(2100, 3600),
        "clp": ice * Q(4200, 3600),
        "Tmw": Q(11, 2) if pcm > 0 else Q(0), "Lw": pcm * Q(200000, 3600),
        "cw": 4 + pcm * Q(2100, 3600) + water * Q(4200, 3600),
        "R0lo": r0[0], "R0hi": r0[1], "Rp": Q(3, 100), "kappa": Q(kappa),
        "Gwv": Q(contact), "Gpa": Q(leak[0]), "Gwa": Q(leak[1]), "Gva": Q(leak[2]),
        "Cv": Q(16), "Qs": Q(130), "th0": Q(-20), "th1": Q(40)}


GUARD_LEAK = ("3/20", "2/5", "3/20")


def icebank(r0, ice=24, kappa=4):
    return fridge(ice, r0 if isinstance(r0, tuple) else (Q(r0),) * 2, kappa=kappa)


def waterjacket(r0):
    return fridge(18, r0, water=6, contact=10, leak=GUARD_LEAK)


def pcmguard():
    return fridge(19, (Q(33, 100),) * 2, pcm=4, contact=10, leak=GUARD_LEAK)


def idealised():
    d = pcmguard()
    for k, v in (("Lp", 1), ("csp", 1), ("clp", 1), ("Tmw", Q(15, 2)), ("Lw", 1900), ("cw", 4),
                 ("R0lo", 1000), ("R0hi", 1000), ("kappa", 1), ("Gwv", 60), ("Gpa", 0),
                 ("Gwa", Q(13, 20)), ("Gva", Q(1, 20))):
        d[k] = Q(v)
    return d


def check_same_footprint():
    """Mass, ice/PCM/water volume and total leak never favour the PCM fridge."""
    vol = {"ice": Q(1000, 917), "pcm": Q(100, 77), "water": Q(1)}
    need(19 + 4 <= 24 and 18 + 6 <= 24, "mass budget")
    need(19 * vol["ice"] + 4 * vol["pcm"] <= 24 * vol["ice"], "volume budget")
    need(18 * vol["ice"] + 6 * vol["water"] <= 24 * vol["ice"], "volume budget, jacket")
    for d in (icebank(Q(1, 5)), waterjacket((Q(1, 5),) * 2), pcmguard(), idealised()):
        need(d["Gpa"] + d["Gwa"] + d["Gva"] == Q(7, 10), "total envelope conductance")
        need(d["Cv"] == 16, "payload heat capacity")
    need(pcmguard()["Lp"] + pcmguard()["Lw"] < icebank(Q(1, 5))["Lp"], "latent heat")


# ======================================================================
# Strict input
# ======================================================================
def reject_number(text):
    raise Reject("non-integer number in JSON: " + text)


def no_dupes(pairs):
    out = {}
    for k, v in pairs:
        need(k not in out, "duplicate key")
        out[k] = v
    return out


def load(raw):
    try:
        return json.loads(raw.decode("ascii"), parse_float=reject_number, parse_constant=reject_number,
                          object_pairs_hook=no_dupes)
    except (ValueError, RecursionError):
        raise Reject("not valid JSON") from None


def canon(obj):
    try:
        return json.dumps(obj, separators=(",", ":"), sort_keys=True).encode("ascii")
    except (ValueError, RecursionError):
        raise Reject("not valid JSON") from None


def read_certificate(raw):
    obj = load(raw)
    need(canon(obj) + b"\n" == raw, "file is not in canonical form")
    return obj


def digest(obj):
    return hashlib.sha256(canon({k: v for k, v in obj.items() if k != "sha256"})).hexdigest()


def rat(s):
    need(isinstance(s, str), "rational must be a string")
    # Fraction also accepts decimal exponents. Reject them before conversion.
    need(re.fullmatch(r"-?[0-9]+(?:/[0-9]+)?", s) is not None, "bad rational")
    try:
        v = Q(s)
    except (ValueError, ZeroDivisionError):
        raise Reject("bad rational") from None
    need(str(v) == s, "rational not in lowest terms")
    return v


def is_int(x):
    return type(x) is int


@lru_cache(maxsize=5)
def weather(n):
    return (tuple(ambient(Q(j, 2 * n)) for j in range(48 * n + 1)),
            tuple(door_open(Q(j, n)) for j in range(24 * n)),
            tuple(sunshine(Q(j, n)) for j in range(24 * n + 1)))


# ======================================================================
# One tube
# ======================================================================
class Tube:
    """Parsed tube.  check() proves the differential inequality."""

    KEYS = {"design", "box", "side", "n", "clock0", "sunny", "x0", "data"}

    def __init__(self, raw):
        need(isinstance(raw, dict) and set(raw) == self.KEYS, "tube fields")
        dz, bx = raw["design"], raw["box"]
        need(isinstance(dz, dict) and set(dz) == set(pcmguard()), "design fields")
        self.D = {k: (None if k == "R0hi" and v is None else rat(v)) for k, v in dz.items()}
        need(isinstance(bx, dict) and set(bx) == set(BOX), "box fields")
        self.B = {}
        for k, v in bx.items():
            need(isinstance(v, list) and len(v) == 2, "box interval")
            self.B[k] = (rat(v[0]), rat(v[1]))
            need(self.B[k][0] <= self.B[k][1], "box interval order")
        self.side, self.n, self.clock0 = raw["side"], raw["n"], raw["clock0"]
        need(is_int(self.side) and self.side in (-1, 1), "side")
        need(is_int(self.n) and self.n in (4, 8, 16, 32, 64), "step count")
        need(is_int(self.clock0) and 0 <= self.clock0 < 24, "start clock")
        need(isinstance(raw["sunny"], list) and all(is_int(x) for x in raw["sunny"]), "sunny list")
        self.sunny = raw["sunny"]
        self.x0, self.data = raw["x0"], raw["data"]
        need(isinstance(self.x0, list) and len(self.x0) == 3 and all(map(is_int, self.x0)), "x0")
        need(isinstance(self.data, list) and self.data and len(self.data) % 6 == 0
             and all(map(is_int, self.data)), "tube data")
        self.N = len(self.data) // 6

    def proof_key(self):
        """Immutable, type-checked snapshot for reuse within the test suite."""
        return (tuple(sorted(self.D.items())), tuple(sorted(self.B.items())),
                self.side, self.n, self.clock0, tuple(self.sunny), tuple(self.x0), tuple(self.data))

    def at(self, k):
        src = self.x0 if k == 0 else self.data[6 * k - 3:6 * k]
        return tuple(Q(v, GRID) for v in src)

    @property
    def span(self):
        return Q(self.N, self.n)

    # ------------------------------------------------------------------
    def sanity(self):
        D, B = self.D, self.B
        for k in ("Lp", "csp", "clp", "cw", "Rp", "Gwv", "Cv"):
            need(D[k] > 0, "parameter sign " + k)
        for k in ("Lw", "R0lo", "Gpa", "Gwa", "Gva", "Qs"):
            need(D[k] >= 0, "parameter sign " + k)
        need(D["kappa"] >= 1, "liquid must not conduct better than solid")
        need(D["R0hi"] is None or D["R0hi"] >= D["R0lo"], "R0 interval")
        need(D["th1"] > D["th0"], "thermostat band")
        need(B["ua"][0] > 0 and B["dr"][0] >= 0, "box signs")

    def check(self):
        self.sanity()
        D, B, n, side, low = self.D, self.B, self.n, self.side, self.side == -1
        d = B["d"][0 if low else 1]
        dr = B["dr"][0 if low else 1]
        uas = sorted(set(B["ua"]))
        # --- common scales
        temps, doors, light = weather(n)
        half = [x + d for x in temps]
        parts = [1 / D["csp"], 1 / D["clp"], 1 / D["cw"], D["Tmp"], D["Tmw"],
                 D["Tmp"] - D["Lp"] / D["clp"], D["Tmw"] - D["Lw"] / D["cw"]] + half
        K = lcm(*(p.denominator for p in parts))
        unit = 2 * n * GRID                       # scale of enthalpy control values
        Z = unit * K                              # scale of temperatures
        cond = [D["Gwv"], D["Cv"], DOOR_POWER * dr] + [u * D[g] for u in uas
                                                      for g in ("Gpa", "Gwa", "Gva")]
        KG = lcm(*(c.denominator for c in cond))
        GD = 1 << GBITS

        def whole(q):
            need(q.denominator == 1, "internal scaling")
            return q.numerator

        amb = [whole(t * Z) for t in half]
        tables = []
        for tm, L, cs, cl in ((D["Tmp"], D["Lp"], D["csp"], D["clp"]),
                              (D["Tmw"], D["Lw"], D["cw"], D["cw"])):
            tables.append((whole(tm * Z), L * unit, whole(K / cs), whole(K / cl),
                           whole((tm - L / cl) * Z)))
        gwv = whole(D["Gwv"] * KG) * GD
        leaks = {g: [whole(u * D[g] * KG) * GD for u in uas] for g in ("Gpa", "Gwa", "Gva")}
        cap = whole(D["Cv"] * KG) * GD
        door_w = whole(DOOR_POWER * dr * KG) * GD * Z
        flow = K * KG * GD                        # enthalpy rate -> scaled watts
        # g = GD / (R0 + Rp + Rp (kappa-1) H/L): integers rA + rB*c over rC
        slope = D["Rp"] * (D["kappa"] - 1) / (D["Lp"] * unit)
        rC = lcm(slope.denominator, D["R0lo"].denominator, D["Rp"].denominator,
                 1 if D["R0hi"] is None else D["R0hi"].denominator)
        rB = whole(slope * rC)
        rLo = whole((D["R0lo"] + D["Rp"]) * rC)
        rHi = None if D["R0hi"] is None else whole((D["R0hi"] + D["Rp"]) * rC)
        Lp_scaled = D["Lp"] * unit
        floor_w = whole(D["Tmp"] * Z)
        sunny = set(self.sunny)
        suns = [x * D["Qs"] for x in light]
        r3 = (0, 1, 2)
        worst = min if low else max

        def melt_curve(c, tab):
            """(lower, upper) temperature control values for enthalpy controls c."""
            tm, L, ks, kl, tl = tab
            a, b = min(c), max(c)
            if b <= 0:
                t = [tm + x * ks for x in c]
                return t, t
            if a >= L:
                t = [tl + x * kl for x in c]
                return t, t
            if a >= 0 and b <= L:
                return [tm] * 3, [tm] * 3
            ends = [tm + x * ks if x < 0 else tm if x <= L else tl + x * kl for x in (a, b)]
            return [ends[0]] * 3, [ends[1]] * 3

        u = self.x0
        data = self.data
        base = self.clock0 * n
        for k in range(self.N):
            j = (base + k) % (24 * n)
            row = data[6 * k:6 * k + 6]
            a, v = row[:3], row[3:]
            C, dC = [], []
            for i in r3:
                diff = v[i] - u[i]
                C.append((2 * n * u[i], 2 * n * u[i] + a[i], 2 * n * v[i]))
                dC.append((2 * n * a[i], 2 * n * n * diff, 2 * n * (2 * n * diff - a[i])))
            pl, ph = melt_curve(C[0], tables[0])
            if D["Lw"] == 0:
                tm, _, ks, _, _ = tables[1]
                wl = wh = [tm + x * ks for x in C[1]]
            else:
                wl, wh = melt_curve(C[1], tables[1])
            need(min(wl) >= floor_w, "wall colder than the bank melting point")
            # conductance vertices, rounded outward
            h_lo = min(max(min(C[0]), 0), Lp_scaled)
            h_hi = min(max(max(C[0]), 0), Lp_scaled)
            num, den = _frac(GD * rC, rLo + rB * h_lo)
            g_max = -((-num) // den)
            if rHi is None:
                g_min = 0
            else:
                num, den = _frac(GD * rC, rHi + rB * h_hi)
                g_min = num // den
            gs = (g_min * KG, g_max * KG)
            # own temperature enters with a minus sign, the neighbour with a plus
            po, pn, wo, wn = (ph, pl, wh, wl) if low else (pl, ph, wl, wh)
            T = [x * K for x in C[2]]
            A = amb[2 * j:2 * j + 3]
            bank = [worst(g * (wn[q] - po[q]) for g in gs)
                    + worst(e * (A[q] - po[q]) for e in leaks["Gpa"]) - dC[0][q] * flow for q in r3]
            day = (base + k) // (24 * n)
            if day in sunny and (suns[j] or suns[j + 1]):
                bank = self.with_sun(bank, C[0], suns[j], suns[j + 1], unit, Z * KG * GD)
            wall = [worst(g * (pn[q] - wo[q]) for g in gs) + gwv * (T[q] - wo[q])
                    + worst(e * (A[q] - wo[q]) for e in leaks["Gwa"]) - dC[1][q] * flow for q in r3]
            push = door_w if doors[j] else 0
            room = [gwv * (wn[q] - T[q]) + worst(e * (A[q] - T[q]) for e in leaks["Gva"]) + push
                    - cap * K * dC[2][q] for q in r3]
            if low:
                ok = min(bank) >= 0 and min(wall) >= 0 and min(room) >= 0
            else:
                ok = max(bank) <= 0 and max(wall) <= 0 and max(room) <= 0
            need(ok, "differential inequality fails")
            u = v

    def with_sun(self, bank, c, q0, q1, unit, scale):
        """Subtract sun(s)*theta(H(s)) in cubic Bernstein form."""
        lo_b, hi_b = self.D["th0"] * unit, self.D["th1"] * unit
        a, b = min(c), max(c)
        if a >= hi_b:
            th = [Q(1)] * 3
        elif b <= lo_b:
            th = [Q(0)] * 3
        elif a >= lo_b and b <= hi_b:
            th = [Q(x - lo_b) / (hi_b - lo_b) for x in c]
        else:
            x = b if self.side == -1 else a
            th = [min(max(Q(x - lo_b) / (hi_b - lo_b), Q(0)), Q(1))] * 3
        b0, b1, b2 = bank
        return [b0 - scale * q0 * th[0],
                Q(b0 + 2 * b1, 3) - scale * (q1 * th[0] + 2 * q0 * th[1]) / 3,
                Q(2 * b1 + b2, 3) - scale * (2 * q1 * th[1] + q0 * th[2]) / 3,
                b2 - scale * q1 * th[2]]

    # ------------------------------------------------------------- queries
    def check_storage(self):
        """Upper enthalpy controls bound the two storage temperatures through span."""
        need(self.side == 1 and not self.sunny, "passive upper tube required")
        for i, (tm, latent, capacity) in enumerate((("Tmp", "Lp", "clp"), ("Tmw", "Lw", "cw"))):
            need(self.D[tm] <= HOT_LIMIT, "storage melting point")
            limit = self.D[latent] + self.D[capacity] * (HOT_LIMIT - self.D[tm])
            end = [self.x0[i]] + self.data[3 + i::6]
            middle = max(2 * self.n * x + a for x, a in zip(end, self.data[i::6]))
            need(max(2 * self.n * max(end), middle) <= limit * GRID * 2 * self.n,
                 "storage exceeds ceiling assumptions")

    def tv_hull(self, upto=None):
        """Bernstein hull of Tv on [0, upto]; upto must be a grid time."""
        N = self.N
        if upto is not None:
            m = upto * self.n
            need(m.denominator == 1 and m <= N, "tube shorter than the claim")
            N = m.numerator
        nodes = [2 * self.n * v for v in [self.x0[2]] + self.data[5:6 * N:6]]
        middles = [v + a for v, a in zip(nodes, self.data[2:6 * N:6])]
        full = 2 * self.n * GRID
        return Q(min(nodes + middles), full), Q(max(nodes + middles), full)

    def first(self, comp, test):
        """First grid time at which the integer node value passes the test."""
        for k, v in enumerate([self.x0[comp]] + self.data[3 + comp::6]):
            if test(v):
                return Q(k, self.n)
        return None

    def frozen_at(self):
        need(self.side == 1, "freezing needs an upper tube")
        return self.first(2, lambda v: v < COLD_LIMIT * GRID)

    def cooked_at(self):
        need(self.side == -1, "overheating needs a lower tube")
        return self.first(2, lambda v: v > HOT_LIMIT * GRID)

    def tv_mean(self, t0, t1):
        k0, k1 = t0 * self.n, t1 * self.n
        need(0 <= k0 < k1 <= self.N, "mean window")
        acc = 0
        for k in range(k0, k1):
            left = self.x0[2] if k == 0 else self.data[6 * k - 1]
            acc += 2 * self.n * (2 * left + self.data[6 * k + 5]) + self.data[6 * k + 2]
        # integral of a quadratic with controls (l, l + a/2n, r) is their mean
        return Q(acc, 6 * self.n * GRID * (k1 - k0))


def _frac(num, den):
    """num/den with a possibly rational den -> integer pair."""
    if isinstance(den, int):
        return num, den
    return num * den.denominator, den.numerator


# ======================================================================
# What a set of tubes means
# ======================================================================
class Book:
    """Tubes of one certificate, checked against the problem statement."""

    def __init__(self, raw, cache):
        need(isinstance(raw, dict), "tubes")
        self.raw, self.cache, self.used = raw, cache, set()

    def get(self, name, design, box, side, sunny=(), clock0=17):
        need(name in self.raw, "missing tube " + name)
        self.used.add(name)
        raw = self.raw[name]
        t = Tube(raw)
        need(t.D == design, "design differs from the specification: " + name)
        need(t.B == {k: tuple(v) for k, v in box.items()}, "box differs: " + name)
        need(t.side == side, "wrong side: " + name)
        need(t.clock0 == clock0, "start clock: " + name)
        need(t.sunny == list(sunny), "sunny days: " + name)
        key = t.proof_key() if self.cache is not None else None
        if self.cache is None or key not in self.cache:
            t.check()
            if self.cache is not None:
                self.cache[key] = True
        return t

    def finish(self):
        need(self.used == set(self.raw), "unexpected tubes")

    # start sets ---------------------------------------------------------
    @staticmethod
    def starts_below(t, x):
        need(t.side == -1 and all(a <= b for a, b in zip(t.at(0), x)), "lower start")

    @staticmethod
    def starts_above(t, x):
        need(t.side == 1 and all(a >= b for a, b in zip(t.at(0), x)), "upper start")

    @staticmethod
    def dark_floor(t, start):
        """Without sun the wall stays above the bank melting point.

        {Hp >= 0, Tw >= Tmp, Tv >= Tmp} is forward invariant when no cooling
        acts and the coldest ambient is at least Tmp.
        """
        D = t.D
        need(not t.sunny, "dark lemma used with sun")
        need(5 + t.B["d"][0] >= D["Tmp"], "ambient below the melting point")
        hw = start[1]
        tw = D["Tmw"] + (hw / D["cw"] if hw < 0 or D["Lw"] == 0
                         else max(Q(0), hw - D["Lw"]) / D["cw"])
        need(start[0] >= 0 and tw >= D["Tmp"] and start[2] >= D["Tmp"], "dark lemma start")

    @staticmethod
    def paired(hi, lo):
        """A checked lower tube on the same problem keeps the wall in range."""
        need(lo.side == -1 and hi.side == 1 and lo.D == hi.D and lo.B == hi.B
             and lo.sunny == hi.sunny and lo.clock0 == hi.clock0 and lo.span >= hi.span
             and all(a <= b for a, b in zip(lo.at(0), hi.at(0))), "tube pair")


def textbook(D, f, door):
    """Steady state with mean ambient and the bank at its melting point."""
    G = 1 / (D["R0lo"] + D["Rp"] * (1 + (D["kappa"] - 1) * f))
    Ta, Tm = MEAN_AMBIENT, D["Tmp"]
    # eliminate the wall: Tv = p + q Tw from the chamber balance
    s = D["Gwv"] + D["Gva"]
    p, q = (D["Gva"] * Ta + door) / s, D["Gwv"] / s
    Tw = (G * Tm + D["Gwa"] * Ta + D["Gwv"] * p) / (G + D["Gwa"] + D["Gwv"] * (1 - q))
    Tv = p + q * Tw
    load = G * (Tw - Tm) + D["Gpa"] * (Ta - Tm)
    # first law: everything that leaks in ends up in the bank
    total = D["Gpa"] * (Ta - Tm) + D["Gwa"] * (Ta - Tw) + D["Gva"] * (Ta - Tv) + door
    need(load == total, "textbook energy balance")
    return {"Tv": Tv, "load": load, "holdover": D["Lp"] / load}


DUSK = (Q(0), Q(20), Q(5))
MORNING = (Q(600), Q(20), Q(5))
NO_DOOR = dict(POINT, dr=(Q(0), Q(0)))
CHARGED_LO = (Q(0), Q(-5), Q(24, 5))
CHARGED_HI = (Q(10), Q(180), Q(67, 10))
SAFE_MEAN = (Q(7, 2), Q(13, 2))


def theorem_1(bk):
    ref, mel, lay = icebank(Q(9, 50)), icebank(Q(7, 25), Q(68, 5)), icebank(Q(9, 25))
    # 1A freezing on a sunny desert day
    lo = bk.get("freeze/lo", ref, POINT, -1, range(4), 8)
    hi = bk.get("freeze/hi", ref, POINT, 1, range(4), 8)
    bk.starts_below(lo, MORNING)
    bk.starts_above(hi, MORNING)
    bk.paired(hi, lo)
    need(lo.span == hi.span == 72, "freeze horizon")
    tb = {}
    for nm, D, door in (("freeze", ref, MEAN_DOOR), ("melt", mel, Q(0)),
                        ("melt-with-mean-door", mel, MEAN_DOOR), ("layer", lay, MEAN_DOOR)):
        for f in (0, 1):
            tb["%s/f%d" % (nm, f)] = textbook(D, Q(f), door)
    means = [lo.tv_mean(48, 72), hi.tv_mean(48, 72)]
    frozen = hi.frozen_at()
    need(frozen is not None, "no certified freeze")
    solid = hi.first(0, lambda h: h < 0)
    need(solid is not None and solid < frozen and (8 + frozen) % 24 < 8, "overnight witness")
    need(10 * hi.at(int(frozen * hi.n))[0] <= ref["Lp"], "bank not predominantly solid")
    samples = [hi.x0[2]] + hi.data[5::6]
    cold_node = min(samples)
    witness = Q(samples.index(cold_node), hi.n)
    for v in [tb["freeze/f0"]["Tv"], tb["freeze/f1"]["Tv"]] + means:
        need(SAFE_MEAN[0] <= v <= SAFE_MEAN[1], "average must look safe")
    # 1B melt exhaustion
    m = bk.get("melt/lo", mel, POINT, -1)
    bk.starts_below(m, DUSK)
    melted, cooked = m.first(0, lambda v: v >= mel["Lp"] * GRID), m.cooked_at()
    need(melted is not None and cooked is not None and melted < cooked <= 96, "melt runaway")
    need(m.at(int(cooked * m.n))[0] >= mel["Lp"], "bank not melted at overheating")
    for f in (0, 1):
        need(tb["melt/f%d" % f]["holdover"] >= 96 and tb["melt/f%d" % f]["Tv"] <= Q(15, 2),
             "textbook must predict four safe days")
        need(tb["layer/f%d" % f]["holdover"] >= 96 and tb["layer/f%d" % f]["Tv"] <= Q(15, 2),
             "textbook must predict four safe days, layer case")

    def ablation(name, D, box):
        a = bk.get(name + "/lo", D, box, -1)
        b = bk.get(name + "/hi", D, box, 1)
        bk.starts_below(a, DUSK)
        bk.starts_above(b, DUSK)
        bk.dark_floor(b, DUSK)
        r = (a.tv_hull(Q(96))[0], b.tv_hull(Q(96))[1])
        need(COLD_LIMIT <= r[0] and r[1] <= HOT_LIMIT, "ablation must be safe: " + name)
        return r
    nd = ablation("melt-nodoor", mel, NO_DOOR)
    ly = bk.get("layer/lo", lay, POINT, -1)
    bk.starts_below(ly, DUSK)
    lc = ly.cooked_at()
    need(lc is not None and lc <= 96, "layer runaway")
    un = ablation("layer-uniform", icebank(Q(9, 25), kappa=1), POINT)
    return {
        "textbook": tb,
        "freeze": {"below2_at": frozen, "min_at_most": Q(cold_node, GRID),
                   "witness_at": witness, "solid_at": solid,
                   "min_at_least": lo.tv_hull()[0], "last_day_mean": means},
        "melt": {"melted_at": melted, "above8_at": cooked, "no_door_max": nd[1],
                 "no_door_min": nd[0]},
        "layer": {"above8_at": lc, "uniform_max": un[1], "uniform_min": un[0]}}


def theorem_2(bk):
    out = {}

    def free(name, path):
        """Read the swept parameter from the certificate itself."""
        need(name in bk.raw and isinstance(bk.raw[name], dict), "missing tube " + name)
        node = bk.raw[name]
        for p in path:
            need(isinstance(node, (dict, list)), "tube fields")
            try:
                node = node[p]
            except (KeyError, IndexError, TypeError):
                raise Reject("tube fields") from None
        return rat(node)

    def safe(name, D, box, start, hours, sunny=(), clock0=17):
        lo = bk.get(name + "/lo", D, box, -1, sunny, clock0)
        hi = bk.get(name + "/hi", D, box, 1, sunny, clock0)
        bk.starts_below(lo, start)
        bk.starts_above(hi, start)
        bk.paired(hi, lo)
        r = [lo.tv_hull(Q(hours))[0], hi.tv_hull(Q(hours))[1]]
        need(r[0] >= COLD_LIMIT and r[1] <= HOT_LIMIT, "schedule not certified safe: " + name)
        return r

    def bracket(a, b, shift=0):
        need(min(a, b) + shift > 0, "nonpositive bracket scale")
        w = abs(a - b) / min(a + shift, b + shift)
        need(0 < w <= Q(1, 256), "cliff bracket too wide")
        return {"safe": a, "unsafe": b, "relative_width": w}

    # ice mass, four dark days
    ma = free("mass-safe/lo", ("design", "Lp")) / Q(835, 9)
    mb = free("mass-unsafe/lo", ("design", "Lp")) / Q(835, 9)
    r = safe("mass-safe", icebank(Q(7, 25), ma), POINT, DUSK, 96)
    t = bk.get("mass-unsafe/lo", icebank(Q(7, 25), mb), POINT, -1)
    bk.starts_below(t, DUSK)
    at = t.cooked_at()
    need(at is not None and at <= 96 and mb < ma, "mass cliff")
    out["mass"] = dict(bracket(ma, mb), safe_range=r, above8_at=at)
    # bank-to-wall resistance, three sunny days
    ra, rb = free("r0-safe/lo", ("design", "R0lo")), free("r0-unsafe/lo", ("design", "R0lo"))
    r = safe("r0-safe", icebank(ra), POINT, MORNING, 72, range(4), 8)
    lo = bk.get("r0-unsafe/lo", icebank(rb), POINT, -1, range(4), 8)
    hi = bk.get("r0-unsafe/hi", icebank(rb), POINT, 1, range(4), 8)
    bk.starts_below(lo, MORNING)
    bk.starts_above(hi, MORNING)
    bk.paired(hi, lo)
    at = hi.frozen_at()
    need(at is not None and at <= 72 and rb < ra, "coupling cliff")
    out["r0"] = dict(bracket(ra, rb), safe_range=r, below2_at=at)
    # ambient offset for the PCM fridge, five days in the dark
    da = free("offset-safe/lo", ("box", "d", 0))
    db = free("offset-unsafe/lo", ("box", "d", 0))
    r = safe("offset-safe", pcmguard(), dict(POINT, d=(da, da)), CHARGED_HI, 120)
    t = bk.get("offset-unsafe/lo", pcmguard(), dict(POINT, d=(db, db)), -1)
    bk.starts_below(t, CHARGED_HI)
    at = t.cooked_at()
    need(at is not None and at <= 120 and da < db, "ambient cliff")
    out["offset"] = dict(bracket(da, db, 43), safe_range=r, above8_at=at)
    # blackout duration at the hottest corner
    lo = bk.get("duration/lo", pcmguard(), HOTTEST, -1)
    hi = bk.get("duration/hi", pcmguard(), HOTTEST, 1)
    bk.starts_below(lo, CHARGED_HI)
    bk.starts_above(hi, CHARGED_HI)
    bk.paired(hi, lo)
    a, b = hi.span, lo.cooked_at()
    need(b is not None and a < b, "duration cliff")
    r = [lo.tv_hull(a)[0], hi.tv_hull()[1]]
    need(r[0] >= COLD_LIMIT and r[1] <= HOT_LIMIT, "duration cliff, safe side")
    out["duration"] = dict(bracket(a, b), safe_range=[lo.tv_hull()[0], r[1]])
    return out


def theorem_3(bk, listed):
    G = pcmguard()
    # invariance of the charged set and the all-weather freeze bound
    lo = bk.get("day/lo", G, BOX, -1, range(3))
    bk.starts_below(lo, CHARGED_LO)
    need(lo.span == 24 and all(a >= b for a, b in zip(lo.at(lo.N), CHARGED_LO)),
         "charged set not invariant from below")
    coldest = lo.tv_hull()[0]
    need(coldest >= COLD_LIMIT, "freeze in some weather")

    def upper(name, sunny, hours):
        t = bk.get(name, G, BOX, 1, sunny)
        bk.starts_above(t, CHARGED_HI)
        need(all(a >= b for a, b in zip(t.at(0), CHARGED_LO)), "charged set order")
        top = t.tv_hull()[1]
        need(top <= HOT_LIMIT, "overheats: " + name)
        if hours is not None:
            need(t.span == hours and all(a <= b for a, b in zip(t.at(t.N), CHARGED_HI)),
                 "does not return to the charged set: " + name)
        return t, top
    upper("day/hi", range(3), 24)
    _, rec = upper("recover/hi", range(4, 9), 192)
    whole, whole_top = upper("box/hi", (), None)
    whole.check_storage()
    # cells
    grid = []
    for ax in ("d", "ua", "dr"):
        a, b = BOX[ax]
        cut = [a + (b - a) * Q(i, 3) for i in range(4)]
        need(cut[0] == BOX[ax][0] and cut[-1] == BOX[ax][1], "partition")
        grid.append(list(zip(cut, cut[1:])))
    boxes = [{"d": x, "ua": y, "dr": z} for x in grid[0] for y in grid[1] for z in grid[2]]
    need(isinstance(listed, list) and len(listed) == len(boxes) == 27, "cell count")
    ref = icebank(Q(9, 50))
    tab = []
    for i, b in enumerate(boxes):
        p = "cell%02d/" % i
        a = bk.get(p + "lo", G, b, -1)
        c = bk.get(p + "hi", G, b, 1)
        bk.starts_below(a, CHARGED_LO)
        bk.starts_above(c, CHARGED_HI)
        bk.paired(c, a)
        rng = [a.tv_hull()[0], c.tv_hull()[1]]
        need(rng[0] >= COLD_LIMIT and rng[1] <= HOT_LIMIT, "cell not safe")
        f = bk.get(p + "ref-cold", ref, {k: (v[0],) * 2 for k, v in b.items()}, 1)
        bk.starts_above(f, DUSK)
        bk.dark_floor(f, DUSK)
        h = bk.get(p + "ref-hot", ref, {k: (v[1],) * 2 for k, v in b.items()}, -1)
        bk.starts_below(h, DUSK)
        cold, hot = f.frozen_at(), h.cooked_at()
        ends = [x for x in (cold, hot) if x is not None]
        need(ends, "missing reference excursion")
        tab.append({"d": b["d"], "ua": b["ua"], "dr": b["dr"], "safe_hours": c.span, "range": rng,
                    "ref_freeze_at": cold, "ref_heat_at": hot, "gain": c.span / min(ends) - 1})
    # every bank-to-wall resistance from 0 to infinity, for two ice designs
    sweep = {}
    for kind, make in (("standard", icebank), ("jacketed", waterjacket)):
        froze, cooked, freeze_iv, heat_iv = [], [], [], []
        for name in sorted(bk.raw):
            part = name.split("/")
            if part[:2] != ["sweep", kind] or len(part) != 4:
                continue
            mode, side = part[2].rstrip("0123456789"), part[3]
            need(kind == "jacketed" or mode in ("night", "heat"), "standard requires blackout")
            raw = bk.raw[name]
            need(isinstance(raw, dict) and isinstance(raw.get("design"), dict)
                 and {"R0lo", "R0hi"} <= set(raw["design"]), "tube fields")
            iv = (rat(raw["design"]["R0lo"]),
                  None if raw["design"]["R0hi"] is None else rat(raw["design"]["R0hi"]))
            D = make(iv)
            warm = (Q(40), 8 * D["cw"], Q(8))
            cool = (Q(0), 2 * D["cw"], Q(2))
            if mode == "heat" and side == "lo":
                t = bk.get(name, D, HOTTEST, -1)
                bk.starts_below(t, (Q(0), Q(0), Q(2)))
                cooked.append(t.cooked_at())
                heat_iv.append(iv)
            elif mode == "night" and side == "hi":
                t = bk.get(name, D, COLDEST, 1)
                bk.starts_above(t, warm)
                bk.dark_floor(t, cool)
                froze.append(t.frozen_at())
                freeze_iv.append(iv)
            elif mode == "season" and side == "hi":
                t = bk.get(name, D, COLDEST, 1, range(4))
                b = bk.get(name[:-2] + "lo", D, COLDEST, -1, range(4))
                bk.starts_above(t, warm)
                bk.starts_below(b, cool)
                bk.paired(t, b)
                froze.append(t.frozen_at())
                freeze_iv.append(iv)
            else:
                need(mode == "season" and side == "lo", "unknown sweep tube")
        need(froze and cooked and None not in froze and None not in cooked, "sweep case undecided")
        reach = Q(0)
        for a, b in sorted(freeze_iv + heat_iv, key=lambda iv: iv[0]):
            need(reach is None or a <= reach, "resistance range not covered")
            if reach is not None:
                reach = None if b is None else max(reach, b)
        need(reach is None, "resistance range not covered to infinity")
        sweep[kind] = {"freeze_by": max(froze), "heat_by": max(cooked),
                       "gain": whole.span / max(froze + cooked) - 1}
    need(sweep["standard"]["gain"] >= Q(2, 5), "gain over the standard design below 40%")
    need(sweep["jacketed"]["gain"] > 0, "no gain over the jacketed design")
    baseline = max(sweep["standard"]["heat_by"], sweep["standard"]["freeze_by"])
    need(min(c["safe_hours"] for c in tab) >= Q(7, 5) * baseline, "cell gain")
    return {"cells": tab, "box_hours": whole.span, "box_max": whole_top,
            "all_weather_min": coldest, "charged_set": [CHARGED_LO, CHARGED_HI],
            "recover": {"dark_days": 3, "sunny_days": 5, "max": rec},
            "worst_cell_hours": min(c["safe_hours"] for c in tab), "sweep": sweep}


def least_ingress(t):
    """Heat that must enter any fridge at or below 8 C during [17:00, 17:00 + t]
    at the hottest corner: integral of UA (Ta + 3 - 8) + door."""
    ua, dr, shift = Q(7, 10) * BOX["ua"][1], BOX["dr"][1], BOX["d"][1]

    def upto(x):
        days, c = divmod(Q(x), 24)
        area = days * ambient_area(24) + ambient_area(c)
        opened = days * 2 + sum(min(max(c - s, Q(0)), Q(1, 4)) for s in OPENINGS)
        return ua * (area + (shift - HOT_LIMIT) * x) + DOOR_POWER * dr * opened
    return upto(17 + t) - upto(17)


def theorem_4(bk, box_hours):
    """The Fourier bound applies while every leak meets a node at most 8 C
    and storage is capped by E. Separately prove payload failure by that
    deadline on each example, without any storage-temperature assumption.
    """
    need(min(ambient(c) for c in (0, 5, 9, 14, 18, 24)) + BOX["d"][1] >= HOT_LIMIT,
         "ingress must be monotone in time")
    out = {}
    I = idealised()
    start = (Q(0), Q(0), Q(15, 2))
    lo = bk.get("near-ideal/lo", I, HOTTEST, -1)
    hi = bk.get("near-ideal/hi", I, HOTTEST, 1)
    bk.starts_below(lo, start)
    bk.starts_above(hi, start)
    bk.paired(hi, lo)
    hi.check_storage()
    r = [lo.tv_hull()[0], hi.tv_hull()[1]]
    need(r[0] >= COLD_LIMIT and r[1] <= HOT_LIMIT, "witness not safe")
    for nm, D, x, held in (("guarded", pcmguard(), CHARGED_HI, box_hours),
                           ("guarded_full_charge", pcmguard(), CHARGED_LO, box_hours),
                           ("near_ideal", I, start, hi.span)):
        full = [D["Lp"] + D["clp"] * (HOT_LIMIT - D["Tmp"]),
                D["Lw"] + D["cw"] * (HOT_LIMIT - D["Tmw"]), D["Cv"] * HOT_LIMIT]
        E = sum(full) - x[0] - x[1] - D["Cv"] * x[2]
        # First excluded grid time. Check the adjacent inequalities independently.
        a, b = 0, 64 * 24 * 30
        while b - a > 1:
            m = (a + b) // 2
            if least_ingress(Q(m, 64)) > E:
                b = m
            else:
                a = m
        top = Q(b, 64)
        incoming = least_ingress(top)
        need(least_ingress(top - Q(1, 64)) <= E < incoming, "first-law grid bracket")
        need(held < top, "holdover beats the first law")
        lower = lo if nm == "near_ideal" else bk.get(nm + "/lo", D, HOTTEST, -1)
        bk.starts_below(lower, x)
        failure = lower.cooked_at()
        need(failure is not None and held < failure <= top, "payload deadline")
        out[nm] = {"budget_Wh": E, "ceiling_hours": top, "ingress_Wh": incoming,
                   "above8_at": failure, "certified_hours": held, "efficiency": held / top}
    out["near_ideal"]["range"] = r
    need(out["near_ideal"]["efficiency"] >= Q(19, 20), "ceiling not shown to be tight")
    need(out["guarded"]["efficiency"] >= Q(4, 5), "efficiency")
    return out


def claims_match(result, submitted):
    # Compare typed JSON. Python object equality conflates booleans and integers.
    def rational_text(value):
        need(isinstance(value, Q), "invalid claim type")
        return str(value)
    encoded = json.dumps(result, default=rational_text, separators=(",", ":"), sort_keys=True)
    return encoded.encode("ascii") == canon(submitted)


NAMES = {"1": "Lumped-average blindness to freezing and to overheating",
         "2": "Sharp survival cliffs",
         "3": "Guarded PCM architecture over the whole uncertainty box",
         "4": "First-law holdover ceiling"}


def verify_one(cid, obj, pins=True, cache=None, box_hours=None):
    """Check one parsed certificate; return the recomputed claims."""
    need(isinstance(obj, dict)
         and set(obj) == {"certificate", "title", "claims", "tubes", "sha256"}, "fields")
    need(obj["certificate"] == cid and obj["title"] == NAMES[cid], "certificate identity")
    sha = digest(obj)
    need(obj["sha256"] == sha, "payload digest")
    if pins:
        need(PINS[cid] == sha, "pinned digest")
    check_same_footprint()
    need(isinstance(obj["claims"], dict), "claims")
    bk = Book(obj["tubes"], cache)
    if cid == "1":
        res = theorem_1(bk)
    elif cid == "2":
        res = theorem_2(bk)
    elif cid == "3":
        res = theorem_3(bk, obj["claims"].get("cells"))
    else:
        need(box_hours is not None, "certificate 4 needs certificate 3")
        res = theorem_4(bk, box_hours)
    bk.finish()
    need(claims_match(res, obj["claims"]), "claims differ from the checked tubes")
    return res


def main(argv):
    here = os.path.dirname(os.path.abspath(__file__))
    folder = os.path.join(here, "certs")
    pins = "--no-pins" not in argv
    dirs = [a for a in argv if not a.startswith("--")]
    if dirs:
        folder = dirs[0]
    hours, total_tubes, total_steps = None, 0, 0
    combined = hashlib.sha256()
    try:
        need(len(dirs) <= 1 and len(argv) == len(dirs) + int(not pins),
             "usage: verify_coldchain_certs.py [--no-pins] [directory]")
        need(sorted(os.listdir(folder)) == ["cert%s.json" % c for c in "1234"], "certificate files")
        for c in "1234":
            with open(os.path.join(folder, "cert%s.json" % c), "rb") as fh:
                raw = fh.read()
            obj = read_certificate(raw)
            res = verify_one(c, obj, pins, None, hours)
            combined.update(raw)
            if c == "3":
                hours = res["box_hours"]
            count = sum(len(t["data"]) // 6 for t in obj["tubes"].values())
            total_steps += count
            total_tubes += len(obj["tubes"])
            print("ACCEPT cert%s  %d tubes  %d steps  %s" % (c, len(obj["tubes"]), count, NAMES[c]))
    except OSError:
        print("REJECT unreadable certificate files")
        return 1
    except Reject as e:
        print("REJECT", e)
        return 1
    print("%d tubes  %d steps  %d differential inequalities" %
          (total_tubes, total_steps, 3 * total_steps))
    print("SHA256", combined.hexdigest())
    print("ALL CERTIFICATES ACCEPTED" + ("" if pins else " (pins off)"))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
