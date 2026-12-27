"""Independent verifier for the drinking-water certificates. Shares no code with the
engine and trusts nothing in a certificate except witnesses, which it re-proves.

Numerics differ from the engine on purpose. With I_c, I_n the integrals of C and n
over one step (time unit = step length),
    C1 = C0 exp(-K - A I_n),    n1 = n0 exp(-B I_c).
C and n are completely monotone, so the corrected trapezoid
    T(f) = (f0 + f1)/2 + (f0' - f1')/12,    integral - T = f''''(xi)/720
is a lower bound, and T + f''''(0)/720 an upper bound because f'''' decreases. Each
derivative of a monomial C^p n^q with p + q <= j+1 multiplies it by at most (j+1) L,
L = K + A n0 + B C0, so f''''(0) <= 24 L^4 f0. A short monotone iteration closes the
loop. Transport is found by walking each parcel's pipe volume backwards block by block.
"""
import hashlib
import json
import multiprocessing
import os
import sys
from fractions import Fraction as Q

BITS = 60
WORKERS = min(8, os.cpu_count() or 1)
U1 = 1 << BITS
FLOOR, MRDL, PALATE, MCL = Q(1, 5), Q(4), Q(2), Q(80)
HOURS = (0, 6, 10, 17, 22, 24)
MAINS = (Q(3, 5), Q(5, 4), Q(1), Q(5, 4), Q(43, 40))
OUTER = (Q(1, 2), Q(7, 5), Q(9, 10), Q(8, 5), Q(11, 20))
TAKE = {"J": Q(40), "U": Q(100), "E": Q(6)}
SHARE = {"A": Q(3, 5), "B": Q(2, 5)}
VOL = {"A": Q(1700), "B": Q(1050), "U": Q(60), "E": Q(90)}
WALL = {"A": Q(1, 50), "B": Q(1, 40), "U": Q(1, 60), "E": Q(1, 30)}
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
BOX = {"T": ("22", "28"), "TOC": ("5/2", "7/2"), "lam": ("1", "5/4")}
WARM = {"T": ("53/2", "28"), "TOC": ("3", "7/2"), "lam": ("9/8", "5/4")}
MAX_WIDTH = Q(1, 256)
NAMES = ("cert1_mean_age_blindness", "cert2_compliance_cliffs", "cert3_booster_box",
         "cert4_impossibility_and_floor")
PINS = {
    "cert1_mean_age_blindness": "55374dfaa96d442217ee45c814067eb272f1074e08c7b66b79b0002cad649a37",
    "cert2_compliance_cliffs": "e99258f4cc5289b9865bd34f08152179510517d9a76f8f42bb6868e7d3162a0d",
    "cert3_booster_box": "2c04b48c560e5dbffa7296eb2ec259d3547af7a5f9f4073d14673f7a7347e3f2",
    "cert4_impossibility_and_floor": "4ae0a35715c4c45c63f45922340e32c18cbd4632fe7995f079518e8c23a8ad60",
}
CLIFFS = {
    "plant_only_existence_vs_temperature": ("T", "no_single_dose_exists", {"TOC", "lam"}, 1),
    "plant_only_residual_vs_temperature": ("T", "pathogen_floor", {"TOC", "lam", "C0"}, 1),
    "boosted_tthm_vs_organic_carbon": ("TOC", "carcinogen_ceiling", {"T", "lam", "C0", "S"}, 1),
    "boosted_residual_vs_low_demand": ("lam", "pathogen_floor", {"T", "TOC", "C0", "S"}, 1),
    "boosted_residual_vs_setpoint": ("S", "pathogen_floor", {"T", "TOC", "lam", "C0"}, -1),
}


class Reject(Exception):
    pass


def need(ok, why):
    if not ok:
        raise Reject(why)


def q(s):
    need(isinstance(s, str) and len(s) < 60, "rational field is not a short string")
    try:
        v = Q(s)
    except (ValueError, ZeroDivisionError):
        raise Reject("malformed rational") from None
    need(str(v) == s, "rational not in lowest terms")
    return v


def keys(d, names, where):
    need(isinstance(d, dict) and set(d) == set(names), "keys of " + where)


def lower(claim, bound, tol, why):
    """A claimed lower bound must be proved by ours and must not be needlessly weak."""
    need(claim <= bound, why + ": not proved")
    need(bound - claim <= tol, why + ": understated")


def upper(claim, bound, tol, why):
    need(claim >= bound, why + ": not proved")
    need(claim - bound <= tol, why + ": overstated")


# ------------------------------------------------------------ numerics
def fl(x):
    return (x * U1).__floor__()


def ce(x):
    return (x * U1).__ceil__()


def decay(x):
    """Integer bracket of 2^BITS e^(-x / 2^BITS) for 0 <= x."""
    if x > U1 >> 1:
        lo, hi = decay(x // 2)
        lo2 = decay(x - x // 2)
        return lo * lo2[0] >> BITS, -(-hi * lo2[1] >> BITS)
    s, t = U1, U1
    for j in range(1, 11):
        t = (t * x >> BITS) // j
        s += -t if j & 1 else t
    slack = (t * x >> BITS) // 11 + 24
    return max(0, s - slack), min(U1, s + slack)


def advance(c, n, K, A, B):
    """Two-sided bracket (c_lo, c_hi, n_lo, n_hi) of the exact flow after one step."""
    r0 = K + (A * n >> BITS)
    L = r0 + (B * c >> BITS) + 2
    L4 = ((L * L >> BITS) + 1) ** 2 >> BITS
    ec, en = (c * (L4 + 1) >> BITS) // 30 + 2, (n * (L4 + 1) >> BITS) // 30 + 2
    nlo, nhi = n * decay((B * c >> BITS) + 1)[0] >> BITS, n
    clo = c * decay(r0 + 1)[0] >> BITS
    chi = (c * decay(K + (A * nlo >> BITS))[1] >> BITS) + 1
    s0, z0 = c * r0 >> BITS, (B * c >> BITS) * n >> BITS
    for _ in range(2):
        a_lo = (c + clo) // 2 + ((clo * (K + (A * nlo >> BITS)) >> BITS) - s0 - 3) // 12 - 1
        a_hi = (c + chi) // 2 + ((chi * (K + (A * nhi >> BITS) + 1) >> BITS) - s0 + 3) // 12 + 2
        nlo2 = n * decay((B * (a_hi + ec) >> BITS) + 1)[0] >> BITS
        nhi2 = (n * decay(B * max(0, a_lo) >> BITS)[1] >> BITS) + 1
        b_lo = (n + nlo2) // 2 + (((B * clo >> BITS) * nlo2 >> BITS) - z0 - 3) // 12 - 1
        b_hi = (n + nhi2) // 2 + (((B * chi >> BITS) * nhi2 >> BITS) - z0 + 3) // 12 + 2
        nlo, nhi = nlo2, nhi2
        clo = c * decay(K + (A * (b_hi + en) >> BITS) + 1)[0] >> BITS
        chi = (c * decay(K + (A * max(0, b_lo) >> BITS))[1] >> BITS) + 1
    return clo, chi, max(0, nlo), min(U1, nhi)


def travel(c, n, r, age, floor_side):
    """floor_side: C bounded below, n above. Otherwise C above, n below."""
    if age == 0:
        return c, n
    m = age.__ceil__()
    f = ce if floor_side else fl
    g = fl if floor_side else ce
    K, A, B = f(r[0] * age / m), f(r[1] * age / m), g(r[2] * age / m)
    for _ in range(m):
        w = advance(c, n, K, A, B)
        c, n = (w[0], w[3]) if floor_side else (w[1], w[2])
    return c, n


def law(p, T, toc, lam, T_b=None):
    """Rates (first-order decay, a, b). T_b lets b use the opposite cell corner."""
    x = T / 10 - 2
    warm = 1 + x * (7 + 3 * x) / 10
    wall = 1 + x * (4 + x) / 8
    y = x if T_b is None else T_b / 10 - 2
    return (toc * warm / 750 + WALL[p] * lam * wall, toc * warm * 3 / 500,
            (1 + y * (7 + 3 * y) / 10) * 3 / 1000)


def tthm_per_fraction(T, toc):
    return 120 * toc * (1 + (T - 20) / 50)


# ------------------------------------------------------------ transport
def discharge(p, block):
    if p == "U":
        return TAKE["U"] * MAINS[block]
    if p == "E":
        return TAKE["E"] * OUTER[block]
    return SHARE[p] * ((TAKE["J"] + TAKE["U"]) * MAINS[block] + TAKE["E"] * OUTER[block])


FLOWS = {p: tuple(discharge(p, i) for i in range(5)) for p in VOL}
MEMO = {}


def departed(p, lam, t):
    """Walk the pipe volume backwards from arrival time t to the entry time."""
    k = (p, lam, t)
    if k in MEMO:
        return MEMO[k]
    day = t.__floor__() // 24
    r = t - 24 * day
    i = 4
    while HOURS[i] >= r and i > 0:
        i -= 1
    left = VOL[p] * lam
    while True:
        room = (r - HOURS[i]) * FLOWS[p][i]
        if room >= left:
            s = 24 * day + r - left / FLOWS[p][i]
            break
        left -= room
        i -= 1
        if i < 0:
            i, day, r = 4, day - 1, Q(24)
        else:
            r = Q(HOURS[i + 1])
    if len(MEMO) > 200000:
        MEMO.clear()
    MEMO[k] = s
    return s


def arrival(p, lam, s):
    """Walk forwards from entry time s to the arrival time."""
    day = s.__floor__() // 24
    r = s - 24 * day
    i = 0
    while HOURS[i + 1] <= r:
        i += 1
    left = VOL[p] * lam
    while True:
        room = (HOURS[i + 1] - r) * FLOWS[p][i]
        if room >= left:
            return 24 * day + r + left / FLOWS[p][i]
        left -= room
        i += 1
        if i == 5:
            i, day = 0, day + 1
        r = Q(HOURS[i])


SPAN = {}


def age_span(p, lam, t0, t1):
    """[min, max] age over arrivals in [t0, t1] and over the low-demand interval lam."""
    k = (p, lam, t0, t1)
    if k in SPAN:
        return SPAN[k]
    out = []
    for z, pick in zip(lam, (min, max)):
        cand = [t0, t1]
        if t1 > t0:
            for day in range(t0.__floor__() // 24 - 3, t1.__floor__() // 24 + 1):
                for h in HOURS[:5]:
                    e = Q(24 * day + h)
                    cand.append(e)
                    cand.append(arrival(p, z, e))
        out.append(pick(t - departed(p, z, t) for t in cand if t0 <= t <= t1))
    need(out[1] < 72, "age beyond search horizon")
    if len(SPAN) > 200000:
        SPAN.clear()
    SPAN[k] = tuple(out)
    return SPAN[k]


def pipe_end(p, st, cell, span):
    (T0, T1), (o0, o1), (l0, l1) = cell
    (cl, nh), (ch, nl) = st
    r = law(p, T1, o1, l1, T0)
    c, n = travel(cl, nh, r, span[0], True)
    c2, _ = travel(c, n, r, span[1] - span[0], True)
    r = law(p, T0, o0, l0, T1)
    d, m = travel(ch, nl, r, span[0], False)
    _, m2 = travel(d, m, r, span[1] - span[0], False)
    return (c2, n), (d, m2)


def blend(a, b):
    """Flow-weighted mixing 3:2 with outward rounding (conserves C, n, H)."""
    def lo(x, y):
        return (3 * x + 2 * y) // 5

    def hi(x, y):
        return -((-3 * x - 2 * y) // 5)
    return ((lo(a[0][0], b[0][0]), hi(a[0][1], b[0][1])),
            (hi(a[1][0], b[1][0]), lo(a[1][1], b[1][1])))


def trunk(cell, C0, t0, t1):
    st = ((fl(C0), U1), (ce(C0), U1))
    a, b = (pipe_end(p, st, cell, age_span(p, cell[2], t0, t1)) for p in "AB")
    return a, b, blend(a, b)


def lift(st, S):
    if S is None:
        return st
    return (max(st[0][0], fl(S)), st[0][1]), (max(st[1][0], ce(S)), st[1][1])


def dead_end(cell, C0, S, t0, t1):
    """(C_lo, C_hi, phi_lo, phi_hi) at the dead-end tap for arrivals in [t0, t1]."""
    lam = cell[2]
    j = trunk(cell, C0, departed("E", lam[1], t0), departed("E", lam[0], t1))[2]
    e = pipe_end("E", lift(j, S), cell, age_span("E", lam, t0, t1))
    return Q(e[0][0], U1), Q(e[1][0], U1), 1 - Q(e[0][1], U1), 1 - Q(e[1][1], U1)


def near_nodes(cell, C0):
    a, b, j = trunk(cell, C0, Q(0), Q(24))
    u = pipe_end("U", j, cell, age_span("U", cell[2], Q(0), Q(24)))
    pts = (a, b, j, u)
    return (Q(min(z[0][0] for z in pts), U1), 1 - Q(min(z[1][1] for z in pts), U1), j)


def day_safe(T, toc, lam, C0, S):
    """All-day all-node bounds (C_min, H_max) at one parameter point, or None."""
    cell = ((T, T), (toc, toc), (lam, lam))
    g = tthm_per_fraction(T, toc)
    c, phi, _ = near_nodes(cell, C0)
    if c < FLOOR or phi * g > MCL or max(C0, S or C0) > MRDL:
        return None
    h = phi * g
    todo = [(Q(i), Q(i + 1), 7) for i in range(24)]
    while todo:
        t0, t1, k = todo.pop()
        e = dead_end(cell, C0, S, t0, t1)
        if e[0] < FLOOR or e[3] * g > MCL:
            if k == 0:
                return None
            mid = (t0 + t1) / 2
            todo += [(t0, mid, k - 1), (mid, t1, k - 1)]
        else:
            c, h = min(c, e[0]), max(h, e[3] * g)
    return c, h


def pt(T, toc, lam):
    return ((T, T), (toc, toc), (lam, lam))


def plausible(T, toc, lam, t):
    need(10 <= T <= 30 and 1 <= toc <= 6 and Q(1, 2) <= lam <= 2, "outside physical range")
    need(0 <= t < 24, "time of day")


# ------------------------------------------------------------ certificates
def check1(c):
    keys(c, ("name", "spec", "scenario", "claims", "sha256"), "certificate 1")
    keys(c["scenario"], ("T", "TOC", "lam", "C0", "t", "C0_raised"), "scenario")
    s = {k: q(v) for k, v in c["scenario"].items()}
    keys(c["claims"], ("mean_age", "screen_C_min", "screen_H_max", "dead_end_age",
                       "dead_end_C_max", "dead_end_H_min", "raised_C_min", "raised_H_min"),
         "claims")
    m = {k: q(v) for k, v in c["claims"].items()}
    T, toc, lam, t = s["T"], s["TOC"], s["lam"], s["t"]
    plausible(T, toc, lam, t)
    need(0 < s["C0"] < s["C0_raised"] <= MRDL, "plant doses")
    tot = sum(TAKE.values())
    age = lam * ((VOL["A"] + VOL["B"]) / tot + VOL["U"] / tot + VOL["E"] / tot)
    need(m["mean_age"] == age, "mean age")
    k = sum(VOL[p] * law(p, T, toc, lam)[0] for p in VOL) / sum(VOL.values())
    r = (k,) + law("A", T, toc, lam)[1:]
    g = tthm_per_fraction(T, toc)
    cl = Q(travel(fl(s["C0"]), U1, r, age, True)[0], U1)
    hh = g * (1 - Q(travel(ce(s["C0"]), U1, r, age, False)[1], U1))
    lower(m["screen_C_min"], cl, Q(1, 1000), "screened residual")
    upper(m["screen_H_max"], hh, Q(1, 10), "screened TTHM")
    need(m["screen_C_min"] >= 3 * FLOOR and m["screen_H_max"] <= Q(9, 10) * MCL,
         "screen does not pass with margin")
    need(m["dead_end_age"] == t - departed("E", lam, t), "dead-end age")
    e = dead_end(pt(T, toc, lam), s["C0"], None, t, t)
    upper(m["dead_end_C_max"], e[1], Q(1, 1000), "dead-end residual")
    lower(m["dead_end_H_min"], e[2] * g, Q(1, 10), "dead-end TTHM")
    need(m["dead_end_C_max"] < FLOOR and m["dead_end_H_min"] > MCL, "double violation")
    e = dead_end(pt(T, toc, lam), s["C0_raised"], None, t, t)
    lower(m["raised_C_min"], e[0], Q(1, 1000), "raised residual")
    lower(m["raised_H_min"], e[2] * g, Q(1, 10), "raised TTHM")
    need(m["raised_C_min"] >= FLOOR and m["raised_H_min"] > m["dead_end_H_min"],
         "raised dose does not rescue residual at higher TTHM")


def check_cliff(p):
    need(isinstance(p, dict) and p.get("name") in CLIFFS, "unknown cliff")
    axis, mode, fixed, sign = CLIFFS[p["name"]]
    exist = mode == "no_single_dose_exists"
    keys(p, ["name", "axis", "violation", "fixed", "safe", "fail", "t_fail", "rel_width",
             "safe_C_min", "safe_H_max", "fail_value"]
         + (["safe_dose", "dose_needed_above"] if exist else []), "cliff")
    need(p["axis"] == axis and p["violation"] == mode, "cliff labels")
    keys(p["fixed"], fixed, "cliff parameters")
    base = {k: q(v) for k, v in p["fixed"].items()}
    v0, v1, t = q(p["safe"]), q(p["fail"]), q(p["t_fail"])
    need(v0 > 0 and v1 > 0 and (v1 - v0) * sign > 0, "cliff order")
    need(q(p["rel_width"]) == abs(v1 - v0) / max(v0, v1), "cliff width value")
    need(q(p["rel_width"]) <= MAX_WIDTH, "cliff too wide")
    a, b = dict(base, **{axis: v0}), dict(base, **{axis: v1})
    if exist:
        a["C0"], b["C0"] = q(p["safe_dose"]), q(p["dose_needed_above"])
    for z in (a, b):
        plausible(z["T"], z["TOC"], z["lam"], t)
        need(z["C0"] > 0 and z.get("S", Q(1)) > 0, "doses")
    good = day_safe(a["T"], a["TOC"], a["lam"], a["C0"], a.get("S"))
    need(good is not None, "safe side not certified")
    lower(q(p["safe_C_min"]), good[0], Q(1, 500), "safe-side residual")
    upper(q(p["safe_H_max"]), good[1], Q(1, 10), "safe-side TTHM")
    need(q(p["safe_C_min"]) >= FLOOR and q(p["safe_H_max"]) <= MCL, "safe-side claim")
    e = dead_end(pt(b["T"], b["TOC"], b["lam"]), b["C0"], b.get("S"), t, t)
    h = e[2] * tthm_per_fraction(b["T"], b["TOC"])
    v = q(p["fail_value"])
    if mode == "pathogen_floor":
        upper(v, e[1], Q(1, 5000), "violating residual")
        need(v < FLOOR, "no pathogen-floor violation")
    else:
        lower(v, h, Q(1, 50), "violating TTHM")
        need(v > MCL, "no carcinogen violation")
    if exist:
        need(e[1] < FLOOR, "needed dose is not a lower bound")


def check2(c):
    keys(c, ("name", "spec", "claims", "sha256"), "certificate 2")
    keys(c["claims"], ("pairs",), "claims")
    ps = c["claims"]["pairs"]
    need(isinstance(ps, list) and [p.get("name") for p in ps if isinstance(p, dict)]
         == list(CLIFFS), "cliff list")
    for p in ps:
        check_cliff(p)


def cell_of(box, grid, i):
    out = []
    for ax, k in zip(("T", "TOC", "lam"), i):
        lo, hi = Q(box[ax][0]), Q(box[ax][1])
        w = (hi - lo) / grid[ax]
        out.append((lo + k * w, lo + (k + 1) * w))
    return tuple(out)


CELL_KEYS = ("i", "C0", "S", "t", "C_min", "H_max", "plant_only_dose_above",
             "plant_only_H_min", "tthm_cut", "chlorine_cut", "plant_only_impossible")


def check_cell(a):
    """Re-prove one booster cell. Returns None, or the reason for rejection."""
    cell, r = a
    try:
        keys(r, CELL_KEYS, "cell")
        v = {k: q(r[k]) for k in CELL_KEYS[1:-1]}
        C0, S, t = v["C0"], v["S"], v["t"]
        need(0 < C0 <= PALATE and 0 < S <= PALATE and 0 <= t < 24, "cell schedule")
        c, phi, j = near_nodes(cell, C0)
        need(Q(j[1][0], U1) <= S, "set-point below arriving residual")
        e = pipe_end("E", lift(j, S), cell, age_span("E", cell[2], Q(0), Q(24)))
        c = min(c, Q(e[0][0], U1))
        phi = max(phi, 1 - Q(e[1][1], U1))
        lower(v["C_min"], c, Q(1, 5000), "cell residual")
        need(v["C_min"] >= FLOOR, "cell residual below floor")
        upper(v["H_max"], phi * tthm_per_fraction(cell[0][1], cell[1][1]), Q(1, 25), "cell TTHM")
        need(v["H_max"] <= MCL, "cell TTHM above ceiling")
        d = v["plant_only_dose_above"]
        need(d > 0, "plant-only dose")
        s = dead_end(cell, d, None, t, t)
        need(s[1] < FLOOR, "plant-only dose is not a lower bound")
        lower(v["plant_only_H_min"], s[2] * tthm_per_fraction(cell[0][0], cell[1][0]),
              Q(1, 25), "plant-only TTHM")
        need(r["plant_only_impossible"] is (v["plant_only_H_min"] > MCL), "impossibility flag")
        lower(v["tthm_cut"], 1 - phi / s[2], Q(1, 500), "TTHM cut")
        need(v["tthm_cut"] >= Q(1, 4), "TTHM cut below 25 percent")
        mass = C0 + (S - Q(j[0][0], U1)) * TAKE["E"] / sum(TAKE.values())
        lower(v["chlorine_cut"], 1 - mass / d, Q(1, 500), "chlorine cut")
        need(v["chlorine_cut"] > 0, "no chlorine saving")
    except Reject as x:
        return str(x)
    return None


def run_cells(work, jobs, func):
    if jobs == 1:
        for a in work:
            bad = func(a)
            need(bad is None, bad)
        return
    with multiprocessing.get_context("fork").Pool(jobs or WORKERS) as pool:
        for bad in pool.imap(func, work, 4):
            need(bad is None, bad)


def check_partition(cells, box, grid):
    """The listed cells are exactly the grid: right count, no repeats, no gaps, and
    their exact volumes add up to the volume of the box."""
    need(isinstance(cells, list), "cell list")
    want = [[i, j, k] for i in range(grid["T"]) for j in range(grid["TOC"])
            for k in range(grid["lam"])]
    got = [r.get("i") if isinstance(r, dict) else None for r in cells]
    need(got == want, "partition does not tile the box")
    vol = Q(0)
    out = []
    for r in cells:
        cell = cell_of(box, grid, r["i"])
        vol += (cell[0][1] - cell[0][0]) * (cell[1][1] - cell[1][0]) * (cell[2][1] - cell[2][0])
        out.append((cell, r))
    full = Q(1)
    for ax in box:
        full *= Q(box[ax][1]) - Q(box[ax][0])
    need(vol == full, "partition volume")
    return out


def check3(c, jobs=None, cell_check=check_cell):
    keys(c, ("name", "spec", "box", "grid", "claims", "sha256"), "certificate 3")
    need(c["box"] == {k: list(v) for k, v in BOX.items()}, "uncertainty box")
    g = c["grid"]
    keys(g, BOX, "grid")
    need(all(type(v) is int and 0 < v <= 64 for v in g.values()), "grid sizes")
    keys(c["claims"], ("cells", "summary"), "claims")
    cells = c["claims"]["cells"]
    work = check_partition(cells, BOX, g)
    run_cells(work, jobs, cell_check)

    def ext(k, f):
        return str(f(Q(r[k]) for r in cells))
    need(c["claims"]["summary"] == {
        "cells": len(cells), "volume_fraction": "1", "C_min": ext("C_min", min),
        "H_max": ext("H_max", max), "S_max": ext("S", max),
        "tthm_cut_min": ext("tthm_cut", min), "tthm_cut_max": ext("tthm_cut", max),
        "chlorine_cut_min": ext("chlorine_cut", min),
        "chlorine_cut_max": ext("chlorine_cut", max),
        "impossible_cells": sum(r["plant_only_impossible"] for r in cells)}, "summary")


def check_warm(a):
    cell, r = a
    try:
        keys(r, ("i", "t", "dose_needed_above", "dose_allowed_below", "H_at_needed"), "warm cell")
        t, lo, hi = q(r["t"]), q(r["dose_needed_above"]), q(r["dose_allowed_below"])
        need(0 <= t < 24 and 0 < hi < lo, "dose interval is not empty")
        g = tthm_per_fraction(cell[0][0], cell[1][0])
        s = dead_end(cell, lo, None, t, t)
        need(s[1] < FLOOR, "needed dose is not a lower bound")
        lower(q(r["H_at_needed"]), s[2] * g, Q(1, 25), "TTHM at needed dose")
        need(dead_end(cell, hi, None, t, t)[2] * g > MCL, "allowed dose is not an upper bound")
    except Reject as x:
        return str(x)
    return None


def grow(x):
    """Certified lower bound of e^x."""
    return Q(U1, decay(ce(x))[1])


def shrink(x):
    """Certified upper bound of e^-x."""
    return Q(decay(fl(x))[1], U1)


def floor_maps(T, toc, lam, t):
    """Lower bounds on the precursor fraction turned over at the dead end at time t.

    any:   C >= C_min along the whole path, whatever and wherever is injected.
    two:   injections only at the plant and the branch take-off, any time profile. If the
           dead-end fraction stayed below phi then n > 1 - phi in the branch and
           n > 1 - phi/w in a main of flow share w, so decay backwards from C_min at each
           pipe end is at least that fast. A value two(phi) >= phi is a contradiction.
    plant: no booster. The junction must also carry C_min e^(kappa age); by convexity the
           least-TTHM split between the mains is one of the two extreme splits.
    """
    s = departed("E", lam, t)
    age = {"E": t - s, "A": s - departed("A", lam, s), "B": s - departed("B", lam, s)}
    r = {p: law(p, T, toc, lam) for p in age}
    b = r["E"][2]

    def reach(p, phi):
        left = 1 - phi / SHARE.get(p, Q(1))
        k = r[p][0] + (r[p][1] * left if left > 0 else 0)
        e = grow(k * age[p])
        return e, (e - 1) / k

    def anywhere():
        return 1 - sum(SHARE[p] * shrink(b * FLOOR * (age[p] + age["E"])) for p in "AB")

    def two(phi):
        last = reach("E", phi)[1]
        return 1 - sum(SHARE[p] * shrink(b * FLOOR * (reach(p, phi)[1] + last)) for p in "AB")

    def plant(phi):
        e, last = reach("E", phi)
        top = FLOOR * e
        ga, gb = reach("A", phi)[1], reach("B", phi)[1]
        ends = (((top - SHARE["B"] * FLOOR) / SHARE["A"], FLOOR),
                (FLOOR, (top - SHARE["A"] * FLOOR) / SHARE["B"]))
        n = max(SHARE["A"] * shrink(b * ga * x) + SHARE["B"] * shrink(b * gb * y)
                for x, y in ends)
        return 1 - n * shrink(b * FLOOR * last)
    return anywhere, two, plant


def check4(c, jobs=None):
    keys(c, ("name", "spec", "regime", "grid", "corner", "claims", "sha256"), "certificate 4")
    need(c["regime"] == {k: list(v) for k, v in WARM.items()}, "warm regime")
    g = c["grid"]
    need(isinstance(g, list) and len(g) == 3
         and all(type(v) is int and 0 < v <= 64 for v in g), "warm grid")
    keys(c["claims"], ("cells", "dose_gap_ratio_min", "floors", "booster_H_max",
                       "booster_over_two_point", "booster_over_any"), "claims")
    m = c["claims"]
    keys(c["corner"], ("T", "TOC", "lam", "t", "phi_two_point", "phi_plant_only", "C0", "S"),
         "corner")
    z = {k: q(v) for k, v in c["corner"].items()}
    need((z["T"], z["TOC"], z["lam"]) == tuple(Q(WARM[k][1]) for k in ("T", "TOC", "lam")),
         "corner is not the warm corner")
    plausible(z["T"], z["TOC"], z["lam"], z["t"])
    need(0 < z["C0"] <= PALATE and 0 < z["S"] <= PALATE, "corner schedule")
    anywhere, two, plant = floor_maps(z["T"], z["TOC"], z["lam"], z["t"])
    K = tthm_per_fraction(z["T"], z["TOC"])
    p2, p1 = z["phi_two_point"], z["phi_plant_only"]
    need(0 < p2 < 1 and two(p2) >= p2, "two-point floor not self-consistent")
    need(0 < p1 < 1 and plant(p1) >= p1, "plant-only floor not self-consistent")
    keys(m["floors"], ("any_booster_H", "two_point_H", "plant_only_H"), "floors")
    f = {k: q(v) for k, v in m["floors"].items()}
    lower(f["any_booster_H"], K * anywhere(), Q(1, 20), "universal floor")
    lower(f["two_point_H"], K * p2, Q(1, 20), "two-point floor")
    lower(f["plant_only_H"], K * p1, Q(1, 20), "plant-only floor")
    need(f["plant_only_H"] > MCL, "plant-only floor is not an obstruction")
    good = day_safe(z["T"], z["TOC"], z["lam"], z["C0"], z["S"])
    need(good is not None, "corner booster not certified")
    h = q(m["booster_H_max"])
    upper(h, good[1], Q(1, 20), "corner booster TTHM")
    need(f["any_booster_H"] < f["two_point_H"] <= h <= MCL < f["plant_only_H"], "floor order")
    need(q(m["booster_over_two_point"]) == h / f["two_point_H"], "ratio to two-point floor")
    need(q(m["booster_over_any"]) == h / f["any_booster_H"], "ratio to universal floor")
    need(h / f["two_point_H"] <= Q(6, 5), "booster far from its floor")
    work = check_partition(m["cells"], WARM, dict(zip(("T", "TOC", "lam"), g)))
    run_cells(work, jobs, check_warm)
    need(q(m["dose_gap_ratio_min"]) == min(q(r["dose_needed_above"]) / q(r["dose_allowed_below"])
                                           for r in m["cells"]), "dose gap")
    need(q(m["dose_gap_ratio_min"]) > 1, "dose interval not empty")


def digest(c):
    body = {k: v for k, v in c.items() if k != "sha256"}
    return hashlib.sha256(json.dumps(body, sort_keys=True, separators=(",", ":"))
                          .encode()).hexdigest()


def verify(c, name, pinned=True, jobs=None, cell_check=check_cell):
    """Raise Reject unless every claim of the certificate is re-proved."""
    need(isinstance(c, dict) and c.get("name") == name, "certificate name")
    need(c.get("sha256") == digest(c), "digest")
    if pinned:
        need(c["sha256"] == PINS[name], "pinned digest")
    need(c.get("spec") == SPEC, "problem specification")
    if name == NAMES[0]:
        check1(c)
    elif name == NAMES[1]:
        check2(c)
    elif name == NAMES[2]:
        check3(c, jobs, cell_check)
    else:
        check4(c, jobs)


def no_dup(pairs):
    d = dict(pairs)
    need(len(d) == len(pairs), "duplicate key")
    return d


def no_number(s):
    raise Reject("inexact number in certificate")


def load(path):
    with open(path, encoding="utf-8") as f:
        return json.load(f, object_pairs_hook=no_dup, parse_float=no_number,
                         parse_constant=no_number)


def main(argv):
    here = os.path.dirname(os.path.abspath(__file__))
    d = argv[1] if len(argv) > 1 else os.path.join(here, "certs")
    bad = 0
    for n in NAMES:
        try:
            verify(load(os.path.join(d, n + ".json")), n)
            print("PASS", n)
        except Reject as x:
            bad = 1
            print("FAIL", n, "-", x)
    return bad


if __name__ == "__main__":
    sys.exit(main(sys.argv))
