#!/usr/bin/env python3
"""ColdChainCert-Q engine: exact rational sub/super-solution tubes.

Units: hours, Wh, W, kelvin differences, degrees Celsius.
State: bank enthalpy Hp [Wh], wall/guard enthalpy Hw [Wh], chamber Tv [C].

  Hp' = g(f)(Tw-Tp) + ua*Gpa*(Ta+d-Tp) - sun(t)*Qs*theta(Hp)
  Hw' = g(f)(Tp-Tw) + Gwv*(Tv-Tw) + ua*Gwa*(Ta+d-Tw)
  Cv*Tv' = Gwv*(Tw-Tv) + ua*Gva*(Ta+d-Tv) + dr*door(t)

  g(f) = 1/(R0 + Rp*(1+(kappa-1)*f)),  f = clip(Hp/Lp, 0, 1)

A tube is a piecewise quadratic u (one quadratic per component and step) with
u' <= min F (lower) or u' >= max F (upper) for every parameter in the box and
every instant.  README.md states the comparison argument that turns this into
a bound on the true continuous-time solution.  No step is a time-stepping
approximation: the quadratics are guesses, the inequality is the proof.

Only int and Fraction are used.
"""
import hashlib
import json
import os
import sys
from fractions import Fraction as Fr

UNIT = 1 << 16          # tube integers are multiples of 1/UNIT
LOWER, UPPER = -1, 1
MARGIN = Fr(1, 1 << 18)  # every defect clears zero by this much

# ----------------------------------------------------------------- climate
AMBIENT = [(0, 10), (5, 5), (9, 21), (14, 43), (18, 31), (24, 10)]
SUN = [(0, 0), (8, 0), (10, 1), (15, 1), (17, 0), (24, 0)]
DOOR_STARTS = [8, 9, 10, 11, 13, 14, 15, 16]
DOOR_LEN = Fr(1, 4)
DOOR_W = Fr(24)
START_CLOCK = 17

ICE_L, ICE_CS, WATER_C = Fr(835, 9), Fr(7, 12), Fr(7, 6)   # Wh/kg, Wh/(kg K)
PCM_L, PCM_C = Fr(500, 9), Fr(7, 12)
SHELL_C = Fr(4)


def interp(knots, clock):
    for (a, x), (b, y) in zip(knots, knots[1:]):
        if a <= clock <= b:
            return x + Fr(y - x) * (clock - a) / (b - a)
    raise ValueError("clock outside the day")


def mean(knots):
    return sum((Fr(b - a) * (x + y) / 2
                for (a, x), (b, y) in zip(knots, knots[1:])), Fr(0)) / 24


DOOR_MEAN = DOOR_W * DOOR_LEN * len(DOOR_STARTS) / 24


# ----------------------------------------------------------------- designs
OPEN = (Fr(3, 20), Fr(1, 10), Fr(9, 20))      # leak split bank/wall/chamber, W/K
GUARDED = (Fr(3, 20), Fr(2, 5), Fr(3, 20))    # same total, 7/10 W/K


def design(m_ice, r0, m_pcm=0, m_water=0, gwv=8, leaks=OPEN, kappa=4):
    """Return the thermal parameters of a fridge; r0 is a pair, None = infinity."""
    m_ice, m_pcm, m_water = Fr(m_ice), Fr(m_pcm), Fr(m_water)
    cw = SHELL_C + m_pcm * PCM_C + m_water * WATER_C
    lo, hi = r0 if isinstance(r0, tuple) else (r0, r0)
    return {
        "Tmp": Fr(0), "Lp": m_ice * ICE_L, "csp": m_ice * ICE_CS, "clp": m_ice * WATER_C,
        "Tmw": Fr(11, 2) if m_pcm else Fr(0), "Lw": m_pcm * PCM_L, "cw": cw,
        "R0lo": Fr(lo), "R0hi": None if hi is None else Fr(hi), "Rp": Fr(3, 100),
        "kappa": Fr(kappa), "Gwv": Fr(gwv), "Gpa": Fr(leaks[0]), "Gwa": Fr(leaks[1]),
        "Gva": Fr(leaks[2]), "Cv": Fr(16), "Qs": Fr(130), "th0": Fr(-20), "th1": Fr(40)}


def box(d=(0, 0), ua=(1, 1), dr=(1, 1)):
    return {"d": [Fr(d[0]), Fr(d[1])], "ua": [Fr(ua[0]), Fr(ua[1])],
            "dr": [Fr(dr[0]), Fr(dr[1])]}


# --------------------------------------------------------------- tube engine
class Stepper:
    """Builds one tube.  `sunny` is a list of day indices with sun (day 0 is
    the calendar day that contains the start instant)."""

    def __init__(self, dz, bx, side, n_per_h, sunny=(), clock0=START_CLOCK):
        self.D, self.side, self.n = dz, side, n_per_h
        self.h = Fr(1, n_per_h)
        k = 0 if side == LOWER else 1
        self.d, self.dr = bx["d"][k], bx["dr"][k]
        self.uas = sorted(set(bx["ua"]))
        self.sunny = frozenset(sunny)
        self.clock0 = Fr(clock0)

    # phase relations -----------------------------------------------------
    def temp_p(self, x):
        D = self.D
        if x < 0:
            return D["Tmp"] + x / D["csp"]
        if x <= D["Lp"]:
            return D["Tmp"]
        return D["Tmp"] + (x - D["Lp"]) / D["clp"]

    def temp_w(self, x):
        D = self.D
        if x < 0:
            return D["Tmw"] + x / D["cw"]
        if x <= D["Lw"]:
            return D["Tmw"]
        return D["Tmw"] + (x - D["Lw"]) / D["cw"]

    def cond(self, x, r0):
        if r0 is None:
            return Fr(0)
        D = self.D
        f = min(max(x / D["Lp"], Fr(0)), Fr(1))
        return 1 / (r0 + D["Rp"] * (1 + (D["kappa"] - 1) * f))

    def theta(self, x):
        D = self.D
        return min(max((x - D["th0"]) / (D["th1"] - D["th0"]), Fr(0)), Fr(1))

    # forcing on step k ---------------------------------------------------
    def forcing(self, k):
        t0 = self.clock0 + k * self.h
        day = t0 // 24
        c0 = t0 - 24 * day
        c1 = c0 + self.h
        ta = (interp(AMBIENT, c0) + self.d, interp(AMBIENT, c1) + self.d)
        door = Fr(0)
        for s in DOOR_STARTS:
            if s <= c0 < s + DOOR_LEN:
                door = DOOR_W * self.dr
        if int(day) in self.sunny:
            sun = (interp(SUN, c0) * self.D["Qs"], interp(SUN, c1) * self.D["Qs"])
        else:
            sun = (Fr(0), Fr(0))
        return ta, door, sun

    def rate(self, u, ta, door, sun):
        """Extreme derivative at one point (used only to propose slopes)."""
        D, s = self.D, self.side
        tp, tw, tv = self.temp_p(u[0]), self.temp_w(u[1]), u[2]
        pick = min if s == LOWER else max
        gs = [self.cond(u[0], D["R0lo"]), self.cond(u[0], D["R0hi"])]
        th = self.theta(u[0])
        r0 = pick(g * (tw - tp) for g in gs) + pick(a * D["Gpa"] * (ta - tp) for a in self.uas) \
            - sun * th
        r1 = pick(g * (tp - tw) for g in gs) + D["Gwv"] * (tv - tw) \
            + pick(a * D["Gwa"] * (ta - tw) for a in self.uas)
        r2 = (D["Gwv"] * (tw - tv) + pick(a * D["Gva"] * (ta - tv) for a in self.uas)
              + door) / D["Cv"]
        return [r0, r1, r2]

    def phase_poly(self, c, temp, L, cs, cl, tm):
        """Control values of T(H(s)); across a kink, a constant enclosure."""
        lo, hi = min(c), max(c)
        if hi <= 0:
            v = [tm + x / cs for x in c]
        elif lo >= L:
            v = [tm + (x - L) / cl for x in c]
        elif lo >= 0 and hi <= L:
            v = [tm] * 3
        elif L == 0:
            v = [tm + x / cs for x in c]
        else:
            return [temp(lo)] * 3, [temp(hi)] * 3
        return v, v

    def slack(self, u, a, u1, forc):
        """Worst signed defect per component; all must be >= 0."""
        D, s, h = self.D, self.side, self.h
        (ta0, ta1), door, (q0, q1) = forc
        ta = [ta0, (ta0 + ta1) / 2, ta1]
        C = [[u[i], u[i] + a[i] * h / 2, u1[i]] for i in range(3)]
        dv = [[a[i], (u1[i] - u[i]) / h, 2 * (u1[i] - u[i]) / h - a[i]] for i in range(3)]
        tpl, tph = self.phase_poly(C[0], self.temp_p, D["Lp"], D["csp"], D["clp"], D["Tmp"])
        twl, twh = self.phase_poly(C[1], self.temp_w, D["Lw"], D["cw"], D["cw"], D["Tmw"])
        tv = C[2]
        gs = sorted({self.cond(max(C[0]), D["R0hi"]), self.cond(min(C[0]), D["R0lo"])})
        # own temperature enters with minus sign, neighbour with plus sign
        if s == LOWER:
            tp_own, tp_nb, tw_own, tw_nb = tph, tpl, twh, twl
        else:
            tp_own, tp_nb, tw_own, tw_nb = tpl, tph, twl, twh
        ext = min if s == LOWER else max
        out = []
        # bank: cubic when the sun shines
        vals = []
        r3 = range(3)
        flux = [ext(g * (tw_nb[j] - tp_own[j]) for g in gs) for j in r3]
        # a common vertex per control point is conservative and valid
        leak = [ext(x * D["Gpa"] * (ta[j] - tp_own[j]) for x in self.uas) for j in r3]
        base = [flux[j] + leak[j] - dv[0][j] for j in r3]
        if q0 or q1:
            lo, hi = min(C[0]), max(C[0])
            w = D["th1"] - D["th0"]
            if lo >= D["th1"]:
                th = [Fr(1)] * 3
            elif hi <= D["th0"]:
                th = [Fr(0)] * 3
            elif lo >= D["th0"] and hi <= D["th1"]:
                th = [(x - D["th0"]) / w for x in C[0]]
            else:
                th = [self.theta(hi if s == LOWER else lo)] * 3
            prod = [q0 * th[0], (q1 * th[0] + 2 * q0 * th[1]) / 3,
                    (2 * q1 * th[1] + q0 * th[2]) / 3, q1 * th[2]]
            cub = [base[0], (base[0] + 2 * base[1]) / 3, (2 * base[1] + base[2]) / 3, base[2]]
            vals = [cub[j] - prod[j] for j in range(4)]
        else:
            vals = base
        out.append(ext(vals))
        vals = [ext(g * (tp_nb[j] - tw_own[j]) for g in gs) + D["Gwv"] * (tv[j] - tw_own[j])
                + ext(x * D["Gwa"] * (ta[j] - tw_own[j]) for x in self.uas) - dv[1][j] for j in r3]
        out.append(ext(vals))
        vals = [(D["Gwv"] * (tw_nb[j] - tv[j])
                 + ext(x * D["Gva"] * (ta[j] - tv[j]) for x in self.uas) + door) / D["Cv"]
                - dv[2][j] for j in r3]
        out.append(ext(vals))
        return [-x for x in out] if s == UPPER else out

    def rnd(self, x):
        """Round towards the safe side of the tube (down for lower)."""
        y = x * UNIT
        k = y.numerator // y.denominator
        if self.side == UPPER and k != y:
            k += 1
        return Fr(k, UNIT)

    def step(self, u, k):
        h, s = self.h, self.side
        forc = self.forcing(k)
        (ta0, ta1), door, (q0, q1) = forc
        k1 = self.rate(u, ta0, door, q0)
        v = [u[i] + h * k1[i] for i in range(3)]
        for _ in range(2):
            k2 = self.rate([self.rnd(x) for x in v], ta1, door, q1)
            v = [u[i] + h * (k1[i] + k2[i]) / 2 for i in range(3)]
        a = [self.rnd(x) for x in k1]
        u1 = [self.rnd(x) for x in v]
        for _ in range(60):
            m = self.slack(u, a, u1, forc)
            if min(m) >= MARGIN:
                return a, u1
            for i in range(3):
                if m[i] < MARGIN:
                    e = s * ((MARGIN - m[i]) * Fr(9, 8)) + Fr(s, UNIT)
                    a[i] = self.rnd(a[i] + e)
                    u1[i] = self.rnd(u1[i] + e * h)
        raise RuntimeError("no certified step found; use a smaller step")


def tube(dz, bx, side, x0, hours, n, sunny=(), stop=None, clock0=START_CLOCK):
    """Build a tube.  `stop` is None, "hot" (end once Tv > 8), "cold" (end once
    Tv < 2) or "safe" (end just before the first control value above 8)."""
    if n not in (4, 8, 16, 32, 64) or type(n) is not int or type(clock0) is not int:
        raise ValueError("steps must align with all forcing changes")
    if hours <= 0 or (hours * n) % 1:
        raise ValueError("horizon must contain whole steps")
    st = Stepper(dz, bx, side, n, sunny, clock0)
    u = [st.rnd(Fr(x)) for x in x0]
    first = [int(x * UNIT) for x in u]
    flat = []
    for k in range(int(hours * n)):
        prev = u[2]
        a, u = st.step(u, k)
        if stop == "safe" and max(u[2], prev + a[2] / (2 * n)) > 8:
            break
        flat += [int(x * UNIT) for x in a] + [int(x * UNIT) for x in u]
        if (stop == "hot" and u[2] > 8) or (stop == "cold" and u[2] < 2):
            break
    return {"design": dz, "box": bx, "side": side, "n": n, "clock0": int(clock0),
            "sunny": sorted(sunny), "x0": first, "data": flat}


# ------------------------------------------------------------- tube queries
def steps(tb):
    return len(tb["data"]) // 6


def hours(tb):
    return Fr(steps(tb), tb["n"])


def tv_controls(tb):
    """(step index, control value) pairs of Tv; their hull contains the tube."""
    d, prev = tb["data"], Fr(tb["x0"][2], UNIT)
    yield 0, prev
    for k in range(steps(tb)):
        yield k, prev + Fr(d[6 * k + 2], UNIT * 2 * tb["n"])
        prev = Fr(d[6 * k + 5], UNIT)
        yield k + 1, prev


def tv_min(tb):
    return min(v for _, v in tv_controls(tb))


def tv_max(tb):
    return max(v for _, v in tv_controls(tb))


def node(tb, k):
    return [Fr(x, UNIT) for x in (tb["data"][6 * k - 3:6 * k] if k else tb["x0"])]


def crossing(tb, test):
    """First grid time at which the tube value of Tv satisfies `test`."""
    for k in range(steps(tb) + 1):
        if test(node(tb, k)[2]):
            return Fr(k, tb["n"])
    return None


def above8(v):
    return v > 8


def below2(v):
    return v < 2


def melted_at(tb):
    for k in range(steps(tb) + 1):
        if node(tb, k)[0] >= tb["design"]["Lp"]:
            return Fr(k, tb["n"])
    return None


def tv_mean(tb, k0, k1):
    """Exact time average of the tube value of Tv between two nodes."""
    acc = Fr(0)
    for k in range(k0, k1):
        u0, u1 = node(tb, k)[2], node(tb, k + 1)[2]
        a = Fr(tb["data"][6 * k + 2], UNIT)
        acc += (u0 + (u0 + a / (2 * tb["n"])) + u1) / 3
    return acc / (k1 - k0)


def lumped(dz, f, door):
    """Textbook steady state: mean ambient, bank held at its melting point."""
    ta = mean(AMBIENT)
    g = 1 / (dz["R0lo"] + dz["Rp"] * (1 + (dz["kappa"] - 1) * Fr(f)))
    a, b, d = g + dz["Gwv"] + dz["Gwa"], -dz["Gwv"], dz["Gwv"] + dz["Gva"]
    r1, r2 = g * dz["Tmp"] + dz["Gwa"] * ta, dz["Gva"] * ta + door
    det = a * d - b * b
    tw, tv = (r1 * d - b * r2) / det, (a * r2 - b * r1) / det
    load = g * (tw - dz["Tmp"]) + dz["Gpa"] * (ta - dz["Tmp"])
    return {"Tv": tv, "load": load, "holdover": dz["Lp"] / load}


# -------------------------------------------------------------- the fridges
def standard(r0, m=24, kappa=4):
    return design(m, r0, kappa=kappa)


def jacketed(r0):
    return design(18, r0, m_water=6, gwv=10, leaks=GUARDED)


def guarded():
    return design(19, Fr(33, 100), m_pcm=4, gwv=10, leaks=GUARDED)


def near_ideal():
    """Idealised sharpness witness: PCM jacket melting at 7.5 C, strong contact."""
    d = guarded()
    d.update({"Lp": Fr(1), "csp": Fr(1), "clp": Fr(1), "Tmw": Fr(15, 2), "Lw": Fr(1900),
              "cw": Fr(4), "R0lo": Fr(1000), "R0hi": Fr(1000), "kappa": Fr(1), "Gwv": Fr(60),
              "Gpa": Fr(0), "Gwa": Fr(13, 20), "Gva": Fr(1, 20)})
    return d


NOMINAL = box()
UA, DR = (Fr(1), Fr(23, 20)), (Fr(4, 5), Fr(6, 5))
FULL = box((-3, 3), UA, DR)
HOT = box((3, 3), (UA[1],) * 2, (DR[1],) * 2)
COLD = box((-3, -3), (UA[0],) * 2, (DR[0],) * 2)
S_LO = [Fr(0), Fr(-5), Fr(24, 5)]        # charged set of the guarded fridge
S_HI = [Fr(10), Fr(180), Fr(67, 10)]
REF_R0 = Fr(9, 50)
MORNING = [Fr(600), Fr(20), Fr(5)]
DUSK = [Fr(0), Fr(20), Fr(5)]
MELT_M, MELT_R0, LAYER_R0 = Fr(68, 5), Fr(7, 25), Fr(9, 25)
# (certified safe value, certified unsafe value)
CLIFF = {"mass": (Fr(279, 20), Fr(348, 25)), "r0": (Fr(2031, 10000), Fr(253, 1250)),
         "offset": (Fr(179, 50), Fr(181, 50))}
# Coupling sweep: every bank-to-wall resistance R0 in [0, infinity).
NIGHT = [(Fr(0), Fr(1, 20)), (Fr(1, 20), Fr(1, 10)), (Fr(1, 10), Fr(3, 20)), (Fr(3, 20), Fr(1, 5))]
SEASON = [(Fr(1, 5), Fr(11, 50)), (Fr(11, 50), Fr(6, 25)), (Fr(6, 25), Fr(13, 50)),
          (Fr(13, 50), Fr(34, 125))]
SWEEP = {"standard": {"night": NIGHT + SEASON[:1], "heat": SEASON[1:] + [(Fr(34, 125), None)]},
         "jacketed": {"night": NIGHT,
                      "season": SEASON + [(Fr(34, 125), Fr(7, 25)), (Fr(7, 25), Fr(71, 250))],
                      "heat": [(Fr(71, 250), Fr(3, 10)), (Fr(3, 10), Fr(8, 25)),
                               (Fr(8, 25), Fr(2, 5)), (Fr(2, 5), None)]}}


def cells():
    def cut(lo, hi):
        return [(lo + (hi - lo) * i / 3, lo + (hi - lo) * (i + 1) / 3) for i in range(3)]
    return [(d, u, r) for d in cut(Fr(-3), Fr(3)) for u in cut(*UA) for r in cut(*DR)]


# ------------------------------------------------------------ certificates
def jobs():
    """name -> arguments of tube(); the name prefix selects the certificate."""
    J = {}
    ref = standard(REF_R0)
    nodoor = box(dr=(0, 0))
    for side, tag in ((LOWER, "lo"), (UPPER, "hi")):
        J["1/freeze/" + tag] = (ref, NOMINAL, side, MORNING, 72, 16, range(4), None, 8)
        J["1/melt-nodoor/" + tag] = (standard(MELT_R0, MELT_M), nodoor, side, DUSK, 96, 8)
        J["1/layer-uniform/" + tag] = (standard(LAYER_R0, kappa=1), NOMINAL, side, DUSK, 96, 8)
        m, r, d = (CLIFF[k][0] for k in ("mass", "r0", "offset"))
        J["2/mass-safe/" + tag] = (standard(MELT_R0, m), NOMINAL, side, DUSK, 96, 32)
        J["2/r0-safe/" + tag] = (standard(r), NOMINAL, side, MORNING, 72, 32, range(4), None, 8)
        J["2/offset-safe/" + tag] = (guarded(), box((d, d)), side, S_HI, 120, 32)
        J["2/r0-unsafe/" + tag] = (standard(CLIFF["r0"][1]), NOMINAL, side, MORNING, 72, 32,
                                   range(4), "cold" if side == UPPER else None, 8)
        J["2/duration/" + tag] = (guarded(), HOT, side, S_HI, 120, 32, (),
                                  "safe" if side == UPPER else "hot")
    # Independent hot-corner payload failures, even if a storage node can exceed 8 C.
    J["4/near-ideal/hi"] = (near_ideal(), HOT, UPPER, [0, 0, Fr(15, 2)], 118, 16)
    J["4/near-ideal/lo"] = (near_ideal(), HOT, LOWER, [0, 0, Fr(15, 2)], 121, 32, (), "hot")
    J["4/guarded/lo"] = (guarded(), HOT, LOWER, S_HI, 134, 8, (), "hot")
    J["4/guarded_full_charge/lo"] = (guarded(), HOT, LOWER, S_LO, 143, 8, (), "hot")
    J["1/melt/lo"] = (standard(MELT_R0, MELT_M), NOMINAL, LOWER, DUSK, 96, 16, (), "hot")
    J["1/layer/lo"] = (standard(LAYER_R0), NOMINAL, LOWER, DUSK, 96, 16, (), "hot")
    J["2/mass-unsafe/lo"] = (standard(MELT_R0, CLIFF["mass"][1]), NOMINAL, LOWER, DUSK, 96, 32,
                             (), "hot")
    d = CLIFF["offset"][1]
    J["2/offset-unsafe/lo"] = (guarded(), box((d, d)), LOWER, S_HI, 120, 32, (), "hot")
    # certificate 3: cells, whole box, invariance, sweeps
    for i, (d, u, r) in enumerate(cells()):
        b = box(d, u, r)
        J["3/cell%02d/hi" % i] = (guarded(), b, UPPER, S_HI, 150, 8, (), "safe")
        J["3/cell%02d/lo" % i] = (guarded(), b, LOWER, S_LO, 144, 4)
        J["3/cell%02d/ref-cold" % i] = (ref, box((d[0],) * 2, (u[0],) * 2, (r[0],) * 2), UPPER,
                                        DUSK, 24, 8, (), "cold")
        J["3/cell%02d/ref-hot" % i] = (ref, box((d[1],) * 2, (u[1],) * 2, (r[1],) * 2), LOWER,
                                       DUSK, 150, 8, (), "hot")
    J["3/box/hi"] = (guarded(), FULL, UPPER, S_HI, 120, 16, (), "safe")
    J["3/day/lo"] = (guarded(), FULL, LOWER, S_LO, 24, 8, range(3))
    J["3/day/hi"] = (guarded(), FULL, UPPER, S_HI, 24, 8, range(3))
    J["3/recover/hi"] = (guarded(), FULL, UPPER, S_HI, 192, 8, range(4, 9))
    for kind, mk in (("standard", standard), ("jacketed", jacketed)):
        for mode, parts in SWEEP[kind].items():
            for i, r0 in enumerate(parts):
                dz, nm = mk(r0), "3/sweep/%s/%s%d" % (kind, mode, i)
                warm = [Fr(40), 8 * dz["cw"], Fr(8)]
                if mode == "night":
                    J[nm + "/hi"] = (dz, COLD, UPPER, warm, 24, 64 if i == 0 else 16, (), "cold")
                elif mode == "season":
                    J[nm + "/hi"] = (dz, COLD, UPPER, warm, 72, 8, range(4), "cold")
                    J[nm + "/lo"] = (dz, COLD, LOWER, [Fr(0), 2 * dz["cw"], Fr(2)], 72, 8, range(4))
                else:
                    J[nm + "/lo"] = (dz, HOT, LOWER, [Fr(0), Fr(0), Fr(2)], 120, 8, (), "hot")
    return J


def run_job(item):
    name, args = item
    try:
        return name, tube(*args)
    except RuntimeError as e:
        raise RuntimeError(name + ": " + str(e))


def claims_1(T):
    ref, mel, lay = standard(REF_R0), standard(MELT_R0, MELT_M), standard(LAYER_R0)
    lo, hi = T["freeze/lo"], T["freeze/hi"]
    n = lo["n"]
    # Only points on the upper curve can witness an upper bound on the minimum.
    value, instant = min((node(hi, k)[2], Fr(k, n)) for k in range(steps(hi) + 1))
    solid = next((Fr(k, n) for k in range(steps(hi) + 1) if node(hi, k)[0] < 0), None)
    bank = {}
    for nm, dz, door in (("freeze", ref, DOOR_MEAN), ("melt", mel, Fr(0)),
                         ("melt-with-mean-door", mel, DOOR_MEAN), ("layer", lay, DOOR_MEAN)):
        for f in (0, 1):
            bank["%s/f%d" % (nm, f)] = lumped(dz, f, door)
    return {
        "textbook": bank,
        "freeze": {"below2_at": crossing(hi, below2), "min_at_most": value,
                   "witness_at": instant, "solid_at": solid,
                   "min_at_least": tv_min(lo),
                   "last_day_mean": [tv_mean(lo, 48 * n, 72 * n), tv_mean(hi, 48 * n, 72 * n)]},
        "melt": {"melted_at": melted_at(T["melt/lo"]), "above8_at": crossing(T["melt/lo"], above8),
                 "no_door_max": tv_max(T["melt-nodoor/hi"]),
                 "no_door_min": tv_min(T["melt-nodoor/lo"])},
        "layer": {"above8_at": crossing(T["layer/lo"], above8),
                  "uniform_max": tv_max(T["layer-uniform/hi"]),
                  "uniform_min": tv_min(T["layer-uniform/lo"])}}


def claims_2(T):
    out = {}
    for k, unit in (("mass", Fr(0)), ("r0", Fr(0)), ("offset", Fr(43))):
        a, b = CLIFF[k]
        out[k] = {"safe": a, "unsafe": b,
                  "relative_width": abs(a - b) / min(a + unit, b + unit),
                  "safe_range": [tv_min(T[k + "-safe/lo"]), tv_max(T[k + "-safe/hi"])]}
    out["mass"]["above8_at"] = crossing(T["mass-unsafe/lo"], above8)
    out["r0"]["below2_at"] = crossing(T["r0-unsafe/hi"], below2)
    out["offset"]["above8_at"] = crossing(T["offset-unsafe/lo"], above8)
    a, b = hours(T["duration/hi"]), crossing(T["duration/lo"], above8)
    out["duration"] = {"safe": a, "unsafe": b, "relative_width": (b - a) / a,
                       "safe_range": [tv_min(T["duration/lo"]), tv_max(T["duration/hi"])]}
    return out


def claims_3(T):
    tab = []
    for i, (d, u, r) in enumerate(cells()):
        p = "cell%02d/" % i
        cold, hot = crossing(T[p + "ref-cold"], below2), crossing(T[p + "ref-hot"], above8)
        safe = hours(T[p + "hi"])
        ref = min(x for x in (cold, hot) if x is not None) if (cold, hot) != (None, None) else None
        tab.append({"d": list(d), "ua": list(u), "dr": list(r), "safe_hours": safe,
                    "range": [tv_min(T[p + "lo"]), tv_max(T[p + "hi"])],
                    "ref_freeze_at": cold, "ref_heat_at": hot,
                    "gain": None if ref is None else safe / ref - 1})
    base = hours(T["box/hi"])
    out = {"cells": tab, "box_hours": base, "box_max": tv_max(T["box/hi"]),
           "all_weather_min": tv_min(T["day/lo"]),
           "charged_set": [S_LO, S_HI],
           "recover": {"dark_days": 3, "sunny_days": 5, "max": tv_max(T["recover/hi"])},
           "worst_cell_hours": min(c["safe_hours"] for c in tab), "sweep": {}}
    for kind in ("standard", "jacketed"):
        fr, he = [], []
        for mode, parts in SWEEP[kind].items():
            for i in range(len(parts)):
                p = "sweep/%s/%s%d" % (kind, mode, i)
                if mode == "heat":
                    he.append(crossing(T[p + "/lo"], above8))
                else:
                    fr.append(crossing(T[p + "/hi"], below2))
        out["sweep"][kind] = {"freeze_by": max(fr), "heat_by": max(he),
                              "gain": base / max(fr + he) - 1}
    return out


def budget(dz, x):
    """Enthalpy needed to bring every node from state x to 8 C, fully melted."""
    top_p = dz["Lp"] + dz["clp"] * (8 - dz["Tmp"])
    top_w = dz["Lw"] + dz["cw"] * (8 - dz["Tmw"])
    return top_p - x[0] + top_w - x[1] + dz["Cv"] * (8 - x[2])


def ceiling(energy, bx, ua_total):
    """First 1/64 h instant at which the minimum heat ingress exceeds `energy`."""
    acc, k, n = Fr(0), 0, 64
    while acc <= energy:
        c = (START_CLOCK + Fr(k, n)) % 24
        ta = (interp(AMBIENT, c) + interp(AMBIENT, c + Fr(1, n))) / 2 + bx["d"][0]
        door = DOOR_W * bx["dr"][0] if any(s <= c < s + DOOR_LEN for s in DOOR_STARTS) else 0
        acc += (ua_total * bx["ua"][0] * (ta - 8) + door) / n
        k += 1
    return Fr(k, n), acc


def claims_4(T, box_hours):
    tot = Fr(7, 10)
    g, w = guarded(), near_ideal()
    out = {}
    for nm, dz, x0, held in (("guarded", g, S_HI, box_hours),
                             ("guarded_full_charge", g, S_LO, box_hours),
                             ("near_ideal", w, [Fr(0), Fr(0), Fr(15, 2)],
                              hours(T["near-ideal/hi"]))):
        e = budget(dz, x0)
        t, acc = ceiling(e, HOT, tot)
        lower = T["near-ideal/lo" if nm == "near_ideal" else nm + "/lo"]
        out[nm] = {"budget_Wh": e, "ceiling_hours": t, "ingress_Wh": acc,
                   "above8_at": crossing(lower, above8), "certified_hours": held,
                   "efficiency": held / t}
    out["near_ideal"]["range"] = [tv_min(T["near-ideal/lo"]), tv_max(T["near-ideal/hi"])]
    return out


def plain(x):
    if isinstance(x, Fr):
        return str(x)
    if isinstance(x, dict):
        return {k: plain(v) for k, v in x.items()}
    if isinstance(x, (list, tuple)):
        return [plain(v) for v in x]
    return x


def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":")).encode()


TITLES = {"1": "Lumped-average blindness to freezing and to overheating",
          "2": "Sharp survival cliffs",
          "3": "Guarded PCM architecture over the whole uncertainty box",
          "4": "First-law holdover ceiling"}


def generate(outdir, workers):
    from multiprocessing import Pool
    J = sorted(jobs().items(), key=lambda kv: -kv[1][4] * kv[1][5])
    with Pool(workers) as pool:
        T = dict(pool.imap_unordered(run_job, J, chunksize=1))
    part = {c: {k[2:]: T[k] for k in sorted(T) if k[0] == c} for c in "1234"}
    c3 = claims_3(part["3"])
    claims = {"1": claims_1(part["1"]), "2": claims_2(part["2"]), "3": c3,
              "4": claims_4(part["4"], c3["box_hours"])}
    for c in "1234":
        body = plain({"certificate": c, "title": TITLES[c], "claims": claims[c], "tubes": part[c]})
        body["sha256"] = hashlib.sha256(canonical(body)).hexdigest()
        path = os.path.join(outdir, "cert%s.json" % c)
        with open(path, "wb") as fh:
            fh.write(canonical(body) + b"\n")
        print("cert%s.json" % c, len(part[c]), "tubes",
              sum(steps(t) for t in part[c].values()), "steps", body["sha256"])


if __name__ == "__main__":
    here = os.path.dirname(os.path.abspath(__file__))
    out = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, "certs")
    os.makedirs(out, exist_ok=True)
    generate(out, max(1, min(12, (os.cpu_count() or 2) - 2)))
