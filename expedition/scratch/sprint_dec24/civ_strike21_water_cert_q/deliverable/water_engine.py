"""Exact-rational engine for chlorine residual and trihalomethane (TTHM) formation in
a branched drinking-water network, and generator of the four certificates.

Per water parcel, as a function of age (hours), with n = N/N0 the precursor fraction:
    C' = -(k + a n) C      k = bulk + wall decay, a = k2 * N0
    n' = -b C n            b = gamma * k2
    H  = (Y / gamma) * N0 * (1 - n)   (exact linear invariant; flow mixing keeps it)

Enclosure lemma 1 (truncation). C and n are completely monotone: if the first j
derivatives alternate in sign then so do those of the products C and C n (Leibniz),
hence derivative j+1 alternates. By the Lagrange remainder an odd-order Taylor sum is
a lower bound and an even-order sum an upper bound, for every step length.
Enclosure lemma 2 (comparison). The system is cooperative in (C, -n), so (low C, high n)
with (k, a) high and b low bounds C below and n above for the whole parameter cell;
the opposite corner bounds C above and n below.
Arithmetic inside a step is exact on integers; results are rounded outward to 2^-48.
"""
import functools
import hashlib
import json
import multiprocessing
import os
import sys
from fractions import Fraction as F

P = 48
ONE = 1 << P
DAY = 24
SLACK = F(1, 100000)
WORKERS = min(8, os.cpu_count() or 1)

SPEC = {
    "limits": {"C_min": "1/5", "C_max": "4", "C_palate": "2", "H_max": "80"},
    "kinetics": {"kb20": "1/250", "toc_ref": "3", "k2_20": "3/500", "gamma": "1/2",
                 "Y20": "60", "vw20": "1/600",
                 "f_bulk": ["1", "7/10", "3/10"], "f_wall": ["1", "1/2", "1/8"],
                 "f_yield": ["1", "1/5", "0"]},
    "pipes": {"A": {"diam": "1/2", "volume": "1700", "rough": "3/2"},
              "B": {"diam": "2/5", "volume": "1050", "rough": "3/2"},
              "U": {"diam": "2/5", "volume": "60", "rough": "1"},
              "E": {"diam": "1/5", "volume": "90", "rough": "1"}},
    "split_A": "3/5",
    "demand": {"J": "40", "U": "100", "E": "6"},
    "breaks": ["0", "6", "10", "17", "22", "24"],
    "pattern": {"J": ["3/5", "5/4", "1", "5/4", "43/40"],
                "U": ["3/5", "5/4", "1", "5/4", "43/40"],
                "E": ["1/2", "7/5", "9/10", "8/5", "11/20"]},
}
CMIN = F(SPEC["limits"]["C_min"])
CMAX = F(SPEC["limits"]["C_max"])
PALATE = F(SPEC["limits"]["C_palate"])
HMAX = F(SPEC["limits"]["H_max"])
GAMMA = F(SPEC["kinetics"]["gamma"])
WA = F(SPEC["split_A"])
BRK = [F(x) for x in SPEC["breaks"]]
BOX = {"T": ("22", "28"), "TOC": ("5/2", "7/2"), "lam": ("1", "5/4")}
GRID = {"T": 24, "TOC": 4, "lam": 16}


class CertError(Exception):
    pass


def dn(x):
    return (x.numerator << P) // x.denominator


def up(x):
    return -((-x.numerator << P) // x.denominator)


def fr(i):
    return F(i, ONE)


def floor_to(x, d):
    return F((x * d).__floor__(), d)


def ceil_to(x, d):
    return F((x * d).__ceil__(), d)


# ---------------------------------------------------------------- kinetics
def poly(name, T):
    x = (T - 20) / 10
    c = [F(v) for v in SPEC["kinetics"][name]]
    return c[0] + c[1] * x + c[2] * x * x


@functools.lru_cache(maxsize=20000)
def rates(pipe, T, toc, lam):
    q = SPEC["kinetics"]
    kb = F(q["kb20"]) * poly("f_bulk", T) * toc / F(q["toc_ref"])
    pp = SPEC["pipes"][pipe]
    kw = 4 * F(q["vw20"]) * F(pp["rough"]) * lam * poly("f_wall", T) / F(pp["diam"])
    k2 = F(q["k2_20"]) * poly("f_bulk", T)
    return kb + kw, k2 * toc, GAMMA * k2


@functools.lru_cache(maxsize=20000)
def thm_scale(T, toc):
    return F(SPEC["kinetics"]["Y20"]) * poly("f_yield", T) / GAMMA * toc


def step(c, n, K, A, B, low):
    """One exact Taylor step; K, A, B are rate*h on the 2^-P grid. X[j] and Y[j] are the
    magnitudes of h^j times derivative j of C and n, scaled by 2^(P (2j + 1)); the
    convolutions carry binomial weights (Leibniz)."""
    q = K << P
    s = c * n
    c1, n1 = q * c + A * s, B * s
    s = c * n1 + c1 * n
    c2, n2 = q * c1 + A * s, B * s
    s = c * n2 + 2 * c1 * n1 + c2 * n
    c3, n3 = q * c2 + A * s, B * s
    s = c * n3 + 3 * (c1 * n2 + c2 * n1) + c3 * n
    c4, n4 = q * c3 + A * s, B * s
    s = c * n4 + 4 * (c1 * n3 + c3 * n1) + 6 * c2 * n2 + c4 * n
    c5, n5 = q * c4 + A * s, B * s
    s = c * n5 + 5 * (c1 * n4 + c4 * n1) + 10 * (c2 * n3 + c3 * n2) + c5 * n
    w = 2 * P

    def odd(z0, z1, z2, z3, z4, z5):
        """Order-5 sum times 5!: a lower bound."""
        return ((((((120 * z0 << w) - 120 * z1 << w) + 60 * z2 << w) - 20 * z3 << w)
                 + 5 * z4 << w) - z5)
    lc, ln = odd(c, c1, c2, c3, c4, c5), odd(n, n1, n2, n3, n4, n5)
    if low:
        return (max(0, lc // (120 << 5 * w)),
                min(ONE, -(-((6 * ln << w) + B * s) // (720 << 6 * w))))
    return -(-((6 * lc << w) + q * c5 + A * s) // (720 << 6 * w)), max(0, ln // (120 << 5 * w))


def march(c, n, k, a, b, age, low):
    if age == 0:
        return c, n
    m = max(1, (age / 2).__ceil__())
    h = age / m
    K, A, B = (up(k * h), up(a * h), dn(b * h)) if low else (dn(k * h), dn(a * h), up(b * h))
    for _ in range(m):
        c, n = step(c, n, K, A, B, low)
    return c, n


def half(pipe, c, n, cell, al, ah, low):
    """One side of the outlet enclosure for ages in [al, ah] and parameters in cell:
    low gives (C lower, n upper), otherwise (C upper, n lower)."""
    k, a, b = rates(pipe, *[v[1 if low else 0] for v in cell])
    b = rates(pipe, *[v[0 if low else 1] for v in cell])[2]
    c1, n1 = march(c, n, k, a, b, al, low)
    c2, n2 = march(c1, n1, k, a, b, ah - al, low)
    return (c2, n1) if low else (c1, n2)


def through(pipe, box, cell, al, ah):
    """Outlet enclosure (cl, ch, nl, nh)."""
    cl, nh = half(pipe, box[0], box[3], cell, al, ah, True)
    ch, nl = half(pipe, box[1], box[2], cell, al, ah, False)
    return cl, ch, nl, nh


# ---------------------------------------------------------------- hydraulics
@functools.lru_cache(maxsize=4000)
def flow(pipe, lam):
    dem = {j: [F(SPEC["demand"][j]) * F(x) / lam for x in SPEC["pattern"][j]]
           for j in ("J", "U", "E")}
    if pipe in ("U", "E"):
        return dem[pipe]
    w = WA if pipe == "A" else 1 - WA
    return [w * (x + y + z) for x, y, z in zip(dem["J"], dem["U"], dem["E"])]


VOLUME = {p: F(v["volume"]) for p, v in SPEC["pipes"].items()}


@functools.lru_cache(maxsize=4000)
def cum_table(pipe, lam):
    q = flow(pipe, lam)
    t = [F(0)]
    for i, x in enumerate(q):
        t.append(t[-1] + x * (BRK[i + 1] - BRK[i]))
    return q, t


def cum(tab, t):
    d = (t / DAY).__floor__()
    r = t - d * DAY
    i = max(j for j in range(len(tab[0])) if BRK[j] <= r)
    return d * tab[1][-1] + tab[1][i] + tab[0][i] * (r - BRK[i])


def inv(tab, v):
    d = (v / tab[1][-1]).__floor__()
    r = v - d * tab[1][-1]
    i = max(j for j in range(len(tab[0])) if tab[1][j] <= r)
    return d * DAY + BRK[i] + (r - tab[1][i]) / tab[0][i]


@functools.lru_cache(maxsize=20000)
def entry(pipe, lam, t):
    tab = cum_table(pipe, lam)
    return inv(tab, cum(tab, t) - VOLUME[pipe])


@functools.lru_cache(maxsize=20000)
def age_extreme(pipe, lam, t0, t1, pick):
    """Exact extreme age over arrivals in [t0, t1]: age is piecewise linear in t, with
    kinks only where arrival or entry time crosses a demand-block boundary."""
    tab = cum_table(pipe, lam)
    vol = VOLUME[pipe]
    pts = {t0, t1}
    s0, s1 = entry(pipe, lam, t0), entry(pipe, lam, t1)
    for d in range((s0 / DAY).__floor__(), (t1 / DAY).__floor__() + 1):
        for b in BRK[:-1]:
            z = d * DAY + b
            if t0 < z < t1:
                pts.add(z)
            if s0 < z < s1:
                pts.add(inv(tab, cum(tab, z) + vol))
    return pick(t - entry(pipe, lam, t) for t in pts)


def ages(pipe, lam, t0, t1):
    """Age grows with the low-demand multiplier, so cell corners bound it."""
    return age_extreme(pipe, lam[0], t0, t1, min), age_extreme(pipe, lam[1], t0, t1, max)


def mix(a, b):
    w, d = WA.numerator, WA.denominator
    lo = [(w * a[i] + (d - w) * b[i]) // d for i in range(4)]
    hi = [-(-(w * a[i] + (d - w) * b[i]) // d) for i in range(4)]
    return lo[0], hi[1], lo[2], hi[3]


def junction(cell, C0, t0, t1):
    src = (dn(C0), up(C0), ONE, ONE)
    lam = cell[2]
    a = through("A", src, cell, *ages("A", lam, t0, t1))
    b = through("B", src, cell, *ages("B", lam, t0, t1))
    return a, b, mix(a, b)


def boosted(j, S):
    """Set-point booster on the dead-end take-off: C is lifted to S when below it."""
    if S is None:
        return j
    return max(j[0], dn(S)), max(j[1], up(S)), j[2], j[3]


def tap(cell, C0, S, t0, t1, pipe="E"):
    """Enclosure at the end of a branch for all arrivals in [t0, t1]."""
    lam = cell[2]
    al, ah = ages(pipe, lam, t0, t1)
    s0, s1 = entry(pipe, lam[1], t0), entry(pipe, lam[0], t1)
    _, _, j = junction(cell, C0, s0, s1)
    return through(pipe, boosted(j, S if pipe == "E" else None), cell, al, ah)


def H_hi(cell, n):
    return thm_scale(cell[0][1], cell[1][1]) * (1 - fr(n))


def H_lo(cell, n):
    return thm_scale(cell[0][0], cell[1][0]) * (1 - fr(n))


def day_envelope(cell, C0, S):
    """All-day bounds from daily age extremes: (C_lo, C_hi, n_lo, C at J before boost)."""
    a, b, j = junction(cell, C0, F(0), F(DAY))
    lam = cell[2]
    u = through("U", j, cell, *ages("U", lam, F(0), F(DAY)))
    e = through("E", boosted(j, S), cell, *ages("E", lam, F(0), F(DAY)))
    return a, b, j, u, e


def point(T, toc, lam):
    return ((T, T), (toc, toc), (lam, lam))


def comply(cell, C0, S, depth=7):
    """Certified all-day compliance; returns (C_lo, H_hi, C_hi) or None. The dead end is
    covered by adaptively split arrival windows, every other node by daily extremes."""
    top = max(C0, S or C0)
    if top > CMAX:
        return None
    a, b, j, u, _ = day_envelope(cell, C0, None)
    clo = fr(min(a[0], b[0], j[0], u[0]))
    hhi = H_hi(cell, min(a[2], b[2], j[2], u[2]))
    if clo < CMIN or hhi > HMAX:
        return None
    peak = worst_time(cell[2][1]).__floor__()
    work = [(F(i), F(i + 1), depth) for i in range(DAY) if i != peak]
    work.append((F(peak), F(peak + 1), depth))
    while work:
        t0, t1, d = work.pop()
        e = tap(cell, C0, S, t0, t1)
        c, h = fr(e[0]), H_hi(cell, e[2])
        if c < CMIN or h > HMAX:
            if d == 0:
                return None
            m = (t0 + t1) / 2
            work += [(t0, m, d - 1), (m, t1, d - 1)]
            continue
        clo, hhi = min(clo, c), max(hhi, h)
    return clo, hhi, top


@functools.lru_cache(maxsize=4000)
def worst_time(lam):
    """Hour (quarter-hour grid) with the largest plant-to-dead-end age."""
    best = None
    for q in range(4 * DAY):
        t = F(q, 4)
        s = entry("E", lam, t)
        a = t - s + WA * (s - entry("A", lam, s)) + (1 - WA) * (s - entry("B", lam, s))
        if best is None or a > best[0]:
            best = (a, t)
    return best[1]


def at_time(cell, C0, S, t):
    e = tap(cell, C0, S, t, t)
    return fr(e[0]), fr(e[1]), H_lo(cell, e[3]), H_hi(cell, e[2]), 1 - fr(e[3])


def last_true(pred, lo, hi, d):
    """Largest grid point i/d in [lo, hi] with pred true (pred true at lo, monotone)."""
    i, k = (lo * d).__ceil__(), (hi * d).__floor__()
    if not pred(F(i, d)):
        raise CertError("search start is not valid")
    if pred(F(k, d)):
        return F(k, d)
    while k - i > 1:
        m = (i + k) // 2
        if pred(F(m, d)):
            i = m
        else:
            k = m
    return F(i, d)


def last_below(g, target, lo, hi, d):
    """Largest grid point i/d with g(i/d) < target for increasing g with g(lo) < target:
    safeguarded secant search, same answer as bisection."""
    i, k = (lo * d).__ceil__(), (hi * d).__floor__()
    gi, gk = g(F(i, d)), g(F(k, d))
    if not gi < target:
        raise CertError("search start is not valid")
    if gk < target:
        return F(k, d)
    turn = 0
    while k - i > 1:
        turn += 1
        m = (i + k) // 2
        if turn % 3:
            m = i + ((k - i) * (target - gi) / (gk - gi)).__floor__() + (turn % 3 == 2)
            m = min(k - 1, max(i + 1, m))
        gm = g(F(m, d))
        if gm < target:
            i, gi = m, gm
        else:
            k, gk = m, gm
    return F(i, d)


def tap_upper(cell, C0, t):
    """Upper bound of the plant-only dead-end residual for an arrival at time t."""
    lam = cell[2]
    s0, s1 = entry("E", lam[1], t), entry("E", lam[0], t)
    q = [half(p, up(C0), ONE, cell, *ages(p, lam, s0, s1), False) for p in ("A", "B")]
    w, d = WA.numerator, WA.denominator
    c = -(-(w * q[0][0] + (d - w) * q[1][0]) // d)
    n = (w * q[0][1] + (d - w) * q[1][1]) // d
    return fr(half("E", c, n, cell, *ages("E", lam, t, t), False)[0])


def plant_dose_floor(cell, t, d=2000):
    """Largest grid dose still certified to leave the dead end unprotected at time t:
    every compliant constant plant dose must exceed it."""
    hi = F(2)
    while tap_upper(cell, hi, t) < CMIN:
        hi *= 2
        if hi > 64:
            raise CertError("dose search range exceeded")
    return last_below(lambda c: tap_upper(cell, c, t), CMIN, F(0), hi, d)


# ---------------------------------------------------------------- certificates
def S_(x):
    return str(x)


def lumped(T, toc, lam):
    """Textbook screen: one pipe at the demand-weighted mean age and volume-mean rates."""
    dem = {k: F(v) / lam for k, v in SPEC["demand"].items()}
    tot = sum(dem.values())
    V = {k: F(v["volume"]) for k, v in SPEC["pipes"].items()}
    trunk = WA * V["A"] / (WA * tot) + (1 - WA) * V["B"] / ((1 - WA) * tot)
    age = trunk + (dem["U"] * V["U"] / dem["U"] + dem["E"] * V["E"] / dem["E"]) / tot
    r = {k: rates(k, T, toc, lam) for k in V}
    k = sum(V[p] * r[p][0] for p in V) / sum(V.values())
    return age, (k, r["A"][1], r["A"][2])


def cert1():
    T, toc, lam, C0 = F(55, 2), F(7, 2), F(1), F(29, 10)
    cell = point(T, toc, lam)
    age, (k, a, b) = lumped(T, toc, lam)
    c_lo, n_hi = march(dn(C0), ONE, k, a, b, age, True)
    c_hi, n_lo = march(up(C0), ONE, k, a, b, age, False)
    t = worst_time(lam)
    r = at_time(cell, C0, None, t)
    raise_to = ceil_to(last_true(lambda c: at_time(cell, c, None, t)[0] < CMIN, F(1), F(20), 500)
                       + F(1, 500), 500)
    q = at_time(cell, raise_to, None, t)
    return {"scenario": {"T": S_(T), "TOC": S_(toc), "lam": S_(lam), "C0": S_(C0), "t": S_(t),
                         "C0_raised": S_(raise_to)},
            "claims": {"mean_age": S_(age),
                       "screen_C_min": S_(floor_to(fr(c_lo), 2000)),
                       "screen_H_max": S_(ceil_to(H_hi(cell, n_lo), 20)),
                       "dead_end_age": S_(t - entry("E", lam, t)),
                       "dead_end_C_max": S_(ceil_to(r[1], 2000)),
                       "dead_end_H_min": S_(floor_to(r[2], 20)),
                       "raised_C_min": S_(floor_to(q[0], 2000)),
                       "raised_H_min": S_(floor_to(q[2], 20))}}


def fails(cell, C0, S, t, mode):
    r = at_time(cell, C0, S, t)
    return r[1] < CMIN if mode == "pathogen_floor" else r[2] > HMAX


def cliff(name, axis, mode, base, lo, hi, d, down=False):
    """Bracket the compliance boundary along one axis; with down, safe values are high."""
    def setup(v):
        p = dict(base)
        p[axis] = v
        return point(p["T"], p["TOC"], p["lam"]), p["C0"], p.get("S"), worst_time(p["lam"])

    def safe(v):
        cell, C0, S, _ = setup(-v if down else v)
        return comply(cell, C0, S) is not None

    def not_fail(v):
        cell, C0, S, t = setup(-v if down else v)
        return not fails(cell, C0, S, t, mode)
    a, b = (-hi, -lo) if down else (lo, hi)
    v0 = last_true(safe, a, b, d)
    v1 = last_true(not_fail, v0, b, d) + F(1, d)
    v0, v1 = (-v0, -v1) if down else (v0, v1)
    cell, C0, S, _ = setup(v0)
    good = comply(cell, C0, S)
    cell, C0, S, t = setup(v1)
    bad = at_time(cell, C0, S, t)
    wit = S_(ceil_to(bad[1], 100000)) if mode == "pathogen_floor" else S_(floor_to(bad[2], 1000))
    return {"name": name, "axis": axis, "violation": mode,
            "fixed": {k: S_(v) for k, v in base.items()},
            "safe": S_(v0), "fail": S_(v1), "t_fail": S_(t),
            "rel_width": S_(abs(v1 - v0) / max(v0, v1)),
            "safe_C_min": S_(floor_to(good[0], 100000)), "safe_H_max": S_(ceil_to(good[1], 1000)),
            "fail_value": wit}


def existence_cliff(toc, lam, lo, hi, d):
    """Warmest temperature with a certified single plant dose against the coolest
    temperature at which no single plant dose exists."""
    t = worst_time(lam)

    def dose(T):
        """Smallest grid dose whose all-day dead-end residual is certified."""
        cell = point(T, toc, lam)
        c = plant_dose_floor(cell, t, 1000)
        for i in range(1, 12):
            if (at_time(cell, c + F(i, 1000), None, t)[0] >= CMIN
                    and comply(cell, c + F(i, 1000), None)):
                return c + F(i, 1000)
        return None

    def possible(T):
        cell = point(T, toc, lam)
        return not at_time(cell, plant_dose_floor(cell, t), None, t)[2] > HMAX
    v0 = last_true(lambda T: dose(T) is not None, lo, hi, d)
    v1 = last_true(possible, v0, hi, d) + F(1, d)
    c0 = dose(v0)
    good = comply(point(v0, toc, lam), c0, None)
    cell = point(v1, toc, lam)
    need = plant_dose_floor(cell, t)
    bad = at_time(cell, need, None, t)
    return {"name": "plant_only_existence_vs_temperature", "axis": "T",
            "violation": "no_single_dose_exists",
            "fixed": {"TOC": S_(toc), "lam": S_(lam)}, "safe": S_(v0), "fail": S_(v1),
            "t_fail": S_(t), "rel_width": S_((v1 - v0) / v1), "safe_dose": S_(c0),
            "safe_C_min": S_(floor_to(good[0], 100000)), "safe_H_max": S_(ceil_to(good[1], 1000)),
            "dose_needed_above": S_(need), "fail_value": S_(floor_to(bad[2], 1000))}


def cliff_pair(i):
    out = [
        lambda: existence_cliff(F(3), F(11, 10), F(18), F(28), 64),
        lambda: cliff("plant_only_residual_vs_temperature", "T", "pathogen_floor",
                      {"T": None, "TOC": F(3), "lam": F(11, 10), "C0": F(6, 5)},
                      F(14), F(30), 64),
        lambda: cliff("boosted_tthm_vs_organic_carbon", "TOC", "carcinogen_ceiling",
                      {"T": F(28), "TOC": None, "lam": F(5, 4), "C0": F(2), "S": F(2)},
                      F(2), F(6), 512),
        lambda: cliff("boosted_residual_vs_low_demand", "lam", "pathogen_floor",
                      {"T": F(26), "TOC": F(3), "lam": None, "C0": F(6, 5), "S": F(6, 5)},
                      F(1, 2), F(2), 2048),
        lambda: cliff("boosted_residual_vs_setpoint", "S", "pathogen_floor",
                      {"T": F(28), "TOC": F(7, 2), "lam": F(5, 4), "C0": F(8, 5), "S": None},
                      F(1, 2), F(2), 1024, down=True)]
    p = out[i]()
    p["fixed"] = {k: v for k, v in p["fixed"].items() if v != "None"}
    return p


def cert2(pairs):
    return {"claims": {"pairs": pairs}}


def axis_cells(ax):
    lo, hi = F(BOX[ax][0]), F(BOX[ax][1])
    m = GRID[ax]
    return [(lo + (hi - lo) * i / m, lo + (hi - lo) * (i + 1) / m) for i in range(m)]


def booster_policy(cell):
    """Smallest plant dose and set-point (1/200 grid) certified over the whole cell."""
    a_days = {p: ages(p, cell[2], F(0), F(DAY)) for p in ("A", "B", "U", "E")}

    w, d = WA.numerator, WA.denominator

    def near(c0):
        q = [half(p, dn(c0), ONE, cell, *a_days[p], True) for p in ("A", "B")]
        c = (w * q[0][0] + (d - w) * q[1][0]) // d
        n = -(-(w * q[0][1] + (d - w) * q[1][1]) // d)
        u = half("U", c, n, cell, *a_days["U"], True)[0]
        return n, fr(min(q[0][0], q[1][0], u))
    C0 = last_below(lambda c: near(c)[1], CMIN, F(0), F(4), 200) + F(1, 200)
    n = near(C0)[0]
    S = last_below(lambda x: fr(half("E", dn(x), n, cell, *a_days["E"], True)[0]),
                   CMIN, F(0), F(4), 200) + F(1, 200)
    return C0, S


def boosted_cell(cell, C0, S):
    a, b, j, u, e = day_envelope(cell, C0, S)
    nl = min(a[2], b[2], j[2], u[2], e[2])
    clo = fr(min(a[0], b[0], j[0], u[0], e[0]))
    dem = {k: F(v) for k, v in SPEC["demand"].items()}
    add = max(F(0), S - fr(j[0])) * dem["E"] / sum(dem.values())
    return clo, H_hi(cell, nl), 1 - fr(nl), max(C0, S, fr(j[1])), C0 + add


def cell_record(idx):
    cell = tuple(axis_cells(ax)[i] for ax, i in zip(("T", "TOC", "lam"), idx))
    C0, S = booster_policy(cell)
    clo, hhi, phi, chi, dose = boosted_cell(cell, C0, S)
    if clo < CMIN or hhi > HMAX or chi > PALATE:
        raise CertError("booster infeasible in cell %s: %s" % (idx, [int(x * 1000) for x in
                                                                    (C0, S, clo, hhi, chi)]))
    t = worst_time(cell[2][0])
    need = plant_dose_floor(cell, t, 500)
    sp = at_time(cell, need, None, t)
    h_plant = floor_to(sp[2] - SLACK, 50)
    return {"i": list(idx), "C0": S_(C0), "S": S_(S), "t": S_(t),
            "C_min": S_(floor_to(clo, 10000)), "H_max": S_(ceil_to(hhi + SLACK, 50)),
            "plant_only_dose_above": S_(need), "plant_only_H_min": S_(h_plant),
            "tthm_cut": S_(floor_to(1 - phi / sp[4] - SLACK, 1000)),
            "chlorine_cut": S_(floor_to(1 - dose / need - SLACK, 1000)),
            "plant_only_impossible": h_plant > HMAX}


def cert3(cells):
    return {"box": {k: list(v) for k, v in BOX.items()}, "grid": dict(GRID),
            "claims": {"cells": cells, "summary": summarize(cells)}}


def summarize(cells):
    def col(k, f, pick=lambda c: True):
        return S_(f(F(c[k]) for c in cells if pick(c)))
    bad = [c for c in cells if c["plant_only_impossible"]]
    return {"cells": len(cells), "volume_fraction": "1",
            "C_min": col("C_min", min), "H_max": col("H_max", max),
            "S_max": col("S", max), "tthm_cut_min": col("tthm_cut", min),
            "tthm_cut_max": col("tthm_cut", max), "chlorine_cut_min": col("chlorine_cut", min),
            "chlorine_cut_max": col("chlorine_cut", max), "impossible_cells": len(bad)}


def exp_neg(x):
    """Bracket of e^-x for x >= 0: alternating Taylor on x / 2^r, then squaring."""
    r = 0
    while x > F(1, 4) * (1 << r):
        r += 1
    y, term, s, lo = x / (1 << r), F(1), F(1), F(0)
    for j in range(1, 11):
        lo = s
        term = term * y / j
        s += -term if j & 1 else term
    lo, hi = fr(dn(lo)), fr(up(s))
    for _ in range(r):
        lo, hi = fr(dn(lo * lo)), fr(up(hi * hi))
    return lo, hi


def growth(kappa, age):
    """Lower bounds of e^(kappa age) and of (e^(kappa age) - 1) / kappa."""
    g = 1 / exp_neg(kappa * age)[1]
    return g, (g - 1) / kappa


def floors(T, toc, lam, t, phi2, phi1):
    """Fractions of precursor turned over at the dead end at arrival time t that no
    schedule in each class can undercut; phi2, phi1 are the self-consistent guesses."""
    aE = t - entry("E", lam, t)
    s = t - aE
    w = {"A": WA, "B": 1 - WA}
    age = {p: s - entry(p, lam, s) for p in w}
    r = {p: rates(p, T, toc, lam) for p in ("A", "B", "E")}
    b = r["A"][2]
    anywhere = 1 - sum(w[p] * exp_neg(b * CMIN * (age[p] + aE))[1] for p in w)

    def kappa(p, phi):
        return r[p][0] + r[p][1] * max(F(0), 1 - phi / w.get(p, F(1)))
    _, GE = growth(kappa("E", phi2), aE)
    two = 1 - sum(w[p] * exp_neg(b * CMIN * (growth(kappa(p, phi2), age[p])[1] + GE))[1]
                  for p in w)
    gE, GE = growth(kappa("E", phi1), aE)
    need = CMIN * gE
    G = {p: growth(kappa(p, phi1), age[p])[1] for p in w}
    worst = None
    for p, q in (("A", "B"), ("B", "A")):
        c = {p: (need - w[q] * CMIN) / w[p], q: CMIN}
        v = sum(w[z] * exp_neg(b * G[z] * c[z])[1] for z in w) * exp_neg(b * CMIN * GE)[1]
        worst = v if worst is None else max(worst, v)
    return anywhere, two, 1 - worst


def fixed_point(f, d=2000):
    """Largest grid phi with f(phi) >= phi."""
    return last_true(lambda p: f(p) >= p, F(0), F(1), d)


WARM = {"T": ("53/2", "28"), "TOC": ("3", "7/2"), "lam": ("9/8", "5/4")}
WARM_GRID = (4, 4, 2)


def warm_cell(idx):
    cell = []
    for ax, i, m in zip(("T", "TOC", "lam"), idx, WARM_GRID):
        lo, hi = F(WARM[ax][0]), F(WARM[ax][1])
        cell.append((lo + (hi - lo) * i / m, lo + (hi - lo) * (i + 1) / m))
    t = worst_time(cell[2][0])
    need = plant_dose_floor(cell, t, 500)
    allow = last_true(lambda c: at_time(cell, c, None, t)[2] <= HMAX, F(0), F(60), 500) + F(1, 500)
    if not allow < need:
        raise CertError("warm regime is not impossible at %s" % (idx,))
    return {"i": list(idx), "t": S_(t), "dose_needed_above": S_(need),
            "dose_allowed_below": S_(allow),
            "H_at_needed": S_(floor_to(at_time(cell, need, None, t)[2] - SLACK, 50))}


def cert4(cells):
    T, toc, lam = F(28), F(7, 2), F(5, 4)
    t = worst_time(lam)
    p2 = fixed_point(lambda p: floors(T, toc, lam, t, p, F(0))[1])
    p1 = fixed_point(lambda p: floors(T, toc, lam, t, F(0), p)[2])
    anyw, _, _ = floors(T, toc, lam, t, p2, p1)
    K = thm_scale(T, toc)
    cell = point(T, toc, lam)
    C0, S = booster_policy(cell)
    good = comply(cell, C0, S)
    if good is None:
        raise CertError("corner policy fails")
    fl = {"any_booster_H": floor_to(K * anyw, 100), "two_point_H": floor_to(K * p2, 100),
          "plant_only_H": floor_to(K * p1, 100)}
    h = ceil_to(good[1], 100)
    return {"regime": {k: list(v) for k, v in WARM.items()}, "grid": list(WARM_GRID),
            "corner": {"T": S_(T), "TOC": S_(toc), "lam": S_(lam), "t": S_(t),
                       "phi_two_point": S_(p2), "phi_plant_only": S_(p1),
                       "C0": S_(C0), "S": S_(S)},
            "claims": {"cells": cells,
                       "dose_gap_ratio_min": S_(min(F(c["dose_needed_above"])
                                                    / F(c["dose_allowed_below"]) for c in cells)),
                       "floors": {k: S_(v) for k, v in fl.items()},
                       "booster_H_max": S_(h),
                       "booster_over_two_point": S_(h / fl["two_point_H"]),
                       "booster_over_any": S_(h / fl["any_booster_H"])}}


NAMES = ("cert1_mean_age_blindness", "cert2_compliance_cliffs", "cert3_booster_box",
         "cert4_impossibility_and_floor")


def finish(name, body):
    c = {"name": name, "spec": json.loads(json.dumps(SPEC))}
    c.update(body)
    c["sha256"] = hashlib.sha256(json.dumps(c, sort_keys=True, separators=(",", ":"))
                                 .encode()).hexdigest()
    return c


def grid_index(m):
    return [(i, j, k) for i in range(m[0]) for j in range(m[1]) for k in range(m[2])]


def reset():
    """Forget memoised hydraulics and rates (needed after a model function is replaced)."""
    for f in list(globals().values()):
        if hasattr(f, "cache_clear"):
            f.cache_clear()


def job(a):
    return globals()[a[0]](*a[1:])


def build(jobs=None, names=NAMES):
    """All certificates from one flat parallel job list (jobs=1 runs in-process)."""
    parts = {NAMES[0]: [("cert1",)], NAMES[1]: [("cliff_pair", i) for i in range(5)],
             NAMES[2]: [("cell_record", i) for i in grid_index([GRID[x] for x in
                                                               ("T", "TOC", "lam")])],
             NAMES[3]: [("warm_cell", i) for i in grid_index(WARM_GRID)]}
    todo = [a for n in (NAMES[1], NAMES[0], NAMES[3], NAMES[2]) if n in names for a in parts[n]]
    if jobs == 1:
        done = [job(a) for a in todo]
    else:
        with multiprocessing.get_context("fork").Pool(jobs or WORKERS) as pool:
            done = pool.map(job, todo, 4 if len(todo) > 200 else 1)
    res = dict(zip(todo, done))
    got = {n: [res[a] for a in parts[n]] for n in names}
    make = {NAMES[0]: lambda x: x[0], NAMES[1]: cert2, NAMES[2]: cert3, NAMES[3]: cert4}
    return {n: finish(n, make[n](got[n])) for n in names}


def main(argv):
    here = os.path.dirname(os.path.abspath(__file__))
    out = argv[1] if len(argv) > 1 else os.path.join(here, "certs")
    os.makedirs(out, exist_ok=True)
    for n, c in build().items():
        with open(os.path.join(out, n + ".json"), "w", encoding="utf-8") as f:
            f.write(json.dumps(c, indent=1, sort_keys=True) + "\n")
        print(n, c["sha256"])
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
