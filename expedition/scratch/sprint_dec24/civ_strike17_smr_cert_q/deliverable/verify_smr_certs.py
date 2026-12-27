#!/usr/bin/env python3
"""Independent verifier for the SMRCert-Q certificates (no code shared with the generator).

Trusted base: Python int / Fraction arithmetic, this file, and the comparison lemma below.
The problem statement (plants, limits, box, thresholds) is hard-coded here; a certificate
that describes any other problem is rejected.

LEMMA USED.  With W(t) = C T(0) + int Q, the coupled model is C T' = Q(t) - D(t,T), where the
exchanger duty D is evaluated at pool heat E = W(t) - C T.  For T >= Tpool, D is non-decreasing
in T, and non-increasing in W, gas fraction, fouling and initial pool temperature, and
non-decreasing in loop flow.  A piecewise-linear U with U(0) >= T(0) and
   C (U1 - U0) >= dt [ Q_sup - D_inf(min(U0,U1)) ]   on every step
satisfies U >= T everywhere. The mirrored inequality at max(L0,L1) gives L <= T everywhere.
All lower nodes are at least the pool boiling point. Thus the duty comparisons stay on
the nonnegative temperature-difference branch, even with the opposing energy corners.
At fixed T, a higher initial pool temperature advances boil-off and cannot improve duty.
Adding a wet strip raises the wetted centroid since the strip lies above all wet area.
These continuous, piecewise smooth laws are locally Lipschitz across the phase and bank
edges (at zero area the centroid tends to the lowest bank edge). Integrate each slope
inequality up to a hypothetical first crossing. No time quadrature is assumed.
Formulas are deliberately arranged differently from the generator (inverse and fourth-power
fifth roots for decay heat, explicit cube-root flow, kilogram bookkeeping for the pool).
"""
import hashlib
import json
import os
import re
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
PINNED = {
    "cert1": "ac0002a230cf4f0cab295b361829a6c738ee4023e0d46225fd398dddb8682c55",
    "cert2": "a4bc8647a0207c9efb90ffa6210c4e5ce482e8ce82249127ef53f602b28baa39",
    "cert3": "19f1652caf854d0c3a62c01597c49eaf336e9b77633afffdabd5b0c116a12f83",
    "cert4": "c7cdfa85b5106e37ea29a90eb0b7fb80c90efefa96ad47b30fbb26fb513414f6",
}
UNIT = 1 << 20
H72 = 259200
JOBS = 8


class Reject(Exception):
    """Raised whenever a certificate is not proved."""


def need(cond, why):
    if cond is not True:
        raise Reject(why)


# ------------------------------------------------------------------ problem statement
COMMON = dict(P0=Fr(160000), eta=Fr(1), Tinit=Fr(285), C=Fr(150000), cpp=Fr(26, 5),
              beta=Fr(1, 400), rho0=Fr(745), g=Fr(981, 100), K=Fr(2, 5), zcore=Fr(-2),
              Ahx=Fr(10), href=Fr(6), mref=Fr(75), Rfix=Fr(1, 4), Rf=Fr(1, 10), rg=Fr(2),
              c0=Fr(1, 25), cdot=Fr(1, 3600000), eps=Fr(1, 50), Tp0=Fr(30), Tsat=Fr(100),
              hfg=Fr(2257), cpw=Fr(21, 5))
SINGLE = dict(COMMON, banks=((Fr(5), Fr(8), Fr(1)),), M1=Fr(120000), Mmk=Fr(0), mu=Fr(12000),
              cvent=Fr(1))
DUAL = dict(COMMON, banks=((Fr(5), Fr(8), Fr(1, 2)), (Fr(1), Fr(4), Fr(1, 2))), M1=Fr(60000),
            Mmk=Fr(60000), mu=Fr(6000), cvent=Fr(2, 25))
LIMITS = dict(Tclad_max=Fr(345), HF_max=Fr(4, 5), Tsat_prim=Fr(330), dTsub_min=Fr(15),
              wet_min=Fr(1, 50), Fpk=Fr(2), Aheat=Fr(580), Rwf=Fr(87, 100), hcore=Fr(4))
DECAY = dict(A=Fr(311, 5000), shift=Fr(10), Top=Fr(63072000))
HOT_LIMIT = LIMITS["Tsat_prim"] - LIMITS["dTsub_min"]
ZERO3 = (Fr(0), Fr(0), Fr(0))
RESERVE = (Fr(2), Fr(5), Fr(1, 100))
CLIFFS = (("gas_fraction", "c0", {"M1": Fr(160000)}, 1),
          ("pool_mass", "M1", {}, -1),
          ("loop_resistance", "K", {"M1": Fr(160000)}, 1))
BOX = {"eta": (Fr(9, 10), Fr(11, 10)), "s": (Fr(0), Fr(1)), "Tp0": (Fr(20), Fr(45))}
SMAP = {"Rf": (Fr(1, 20), Fr(1, 5)), "c0": (Fr(1, 50), Fr(3, 50))}
SPLIT = 4
HEAD_MAX = Fr(12)
MAX_WIDTH = Fr(1, 256)
MIN_CELL_GAIN = Fr(3, 4)
MIN_UNIFORM_GAIN = Fr(2, 5)
MIN_EFFICIENCY = Fr(9, 10)
MIN_CELL_EFFICIENCY = Fr(3, 4)


# ------------------------------------------------------------------ strict parsing
RAT = re.compile(r"(0|-?[1-9][0-9]*)(/[1-9][0-9]*)?")


def rat(s):
    need(type(s) is str and RAT.fullmatch(s) is not None, "malformed rational")
    v = Fr(s)
    need(str(v) == s, "rational not in lowest terms")
    return v


def integer(v):
    need(type(v) is int, "integer expected")
    return v


def keys(d, names):
    need(type(d) is dict and set(d) == set(names.split()), "unexpected or missing field")
    return d


def seq(v, n=None):
    need(type(v) is list and (n is None or len(v) == n), "bad list")
    return v


def no_float(_):
    raise Reject("non-integer JSON number")


def pairs(items):
    d = dict(items)
    need(len(d) == len(items), "duplicate JSON key")
    return d


def load(raw, name, pinned):
    try:
        doc = json.loads(raw.decode("ascii"), parse_float=no_float, parse_constant=no_float,
                         object_pairs_hook=pairs)
        keys(doc, "body sha256")
        text = json.dumps(doc["body"], sort_keys=True, separators=(",", ":"))
    except (ValueError, RecursionError) as exc:
        raise Reject("invalid JSON") from exc
    dig = hashlib.sha256(text.encode("ascii")).hexdigest()
    need(doc["sha256"] == dig, "embedded digest mismatch")
    need(raw == ('{"body":%s,"sha256":"%s"}\n' % (text, dig)).encode("ascii"), "not canonical")
    if pinned:
        need(PINNED[name] == dig, "pinned digest mismatch")
    return doc["body"]


def match(got, want, what):
    need(type(got) is dict and set(got) == set(want), what + ": field set")
    for k, w in want.items():
        if k == "banks":
            need(tuple(tuple(rat(x) for x in seq(b, 3)) for b in seq(got[k])) == w, what + ": banks")
        elif type(w) is tuple:
            need(tuple(rat(x) for x in seq(got[k], len(w))) == w, what + ": " + k)
        else:
            need(rat(got[k]) == w, what + ": " + k)


# ------------------------------------------------------------------ certified roots
def floor_root(n, k):
    """r with r^k <= n < (r+1)^k; guessed by precision doubling, then checked outright."""
    if n < 1 << 48:
        r = 0
        for b in range(48 // k + 1, -1, -1):
            if (r + (1 << b)) ** k <= n:
                r += 1 << b
    else:
        s = n.bit_length() // (2 * k)
        r = (floor_root(n >> (k * s), k) + 1) << s
        for _ in range(3):
            r = ((k - 1) * r + n // r ** (k - 1)) // k
        while r ** k > n:
            r -= 1
        while (r + 1) ** k <= n:
            r += 1
    if not r ** k <= n < (r + 1) ** k:
        raise Reject("root certification failed")
    return r


def root(x, k, up, bits=48):
    need(x >= 0 and type(k) is int and k > 0, "invalid root")
    r = floor_root((x.numerator << (bits * k)) // x.denominator, k)
    # Also fence the original rational, independently of the scaled integer guess.
    need(r ** k * x.denominator <= x.numerator << (bits * k) <
         (r + 1) ** k * x.denominator, "root enclosure")
    return Fr(r + 1 if up else r, 1 << bits)


def dyad(x, up, bits=40):
    n = x.numerator << bits
    return Fr(-(-n // x.denominator) if up else n // x.denominator, 1 << bits)


_heat = {}


def _raw_heat(t):
    x = DECAY["shift"] + t
    y = x + DECAY["Top"]
    ix, iy = Fr(1, x), Fr(1, y)
    amp, lead = DECAY["A"], DECAY["A"] * Fr(5, 4)
    return (amp * (root(ix, 5, False, 60) - root(iy, 5, True, 60)),
            amp * (root(ix, 5, True, 60) - root(iy, 5, False, 60)),
            lead * (root(x ** 4, 5, False) - root(y ** 4, 5, True)),
            lead * (root(x ** 4, 5, True) - root(y ** 4, 5, False)))


def heat(t):
    """Enclosures (rate_lo, rate_hi, integral_lo, integral_hi) per unit eta*P0."""
    h = _heat.get(t)
    if h is None:
        a, z = _raw_heat(t), _raw_heat(0)
        h = (dyad(a[0], False, 50), dyad(a[1], True, 50),
             dyad(a[2] - z[3], False) if t else Fr(0), dyad(a[3] - z[2], True) if t else Fr(0))
        need(0 < h[0] <= h[1] and 0 <= h[2] <= h[3], "invalid decay bounds")
        _heat[t] = h
    return h


# ------------------------------------------------------------------ physics
class Plant:
    def __init__(self, d, fixed_flow=None, fixed_ua=None, covered=False):
        self.d = d
        self.flow_const, self.ua_const, self.covered = fixed_flow, fixed_ua, covered
        self.rise = d["Tsat"] - d["Tp0"]
        self.sensible = d["M1"] * d["cpw"] * self.rise
        self.per_makeup = d["cpw"] * self.rise + d["hfg"]
        self.buoy = Fr(d["beta"] * d["rho0"] * d["g"], d["K"] * d["cpp"])
        self.w0 = d["C"] * d["Tinit"]
        self.full = self.submerged(d["M1"])

    def pool(self, E):
        """(temperature, kg in the exchanger compartment) after absorbing E kJ."""
        d = self.d
        if E <= self.sensible:
            return d["Tp0"] + self.rise * Fr(E, self.sensible), d["M1"]
        spare = E - self.sensible
        fed = min(d["Mmk"], Fr(spare, self.per_makeup))
        kg = d["M1"] - Fr(spare - fed * self.per_makeup, d["hfg"])
        return d["Tsat"], max(kg, Fr(0))

    def submerged(self, kg):
        """(wetted fraction of total area, buoyancy head) for a compartment inventory."""
        level = Fr(kg, self.d["mu"])
        area = moment = Fr(0)
        for lo, hi, share in self.d["banks"]:
            top = min(level, hi)
            if top > lo:
                da = share * Fr(top - lo, hi - lo)
                area += da
                moment += da * (lo + top)
        centre = Fr(moment, 2 * area) if area else min(b[0] for b in self.d["banks"])
        return area, centre - self.d["zcore"]

    def state(self, E):
        Tp, kg = self.pool(E)
        if self.covered or kg == self.d["M1"]:
            return Tp, self.full
        return Tp, self.submerged(kg)

    def flow(self, head, Q, up):
        if self.flow_const is not None:
            return self.flow_const
        return root(dyad(self.buoy * head * Q, up), 3, up)

    def film(self, m, up):
        """(m/mref)^(4/5)."""
        return root(dyad(Fr(m, self.d["mref"]) ** 4, up, 48), 5, up)

    def gas(self, t):
        c = min(self.d["cvent"], self.d["c0"] + self.d["cdot"] * t)
        need(0 <= c < 1, "gas domain")
        return c

    def conductance(self, area, m, c, up):
        d = self.d
        series = (Fr(1, d["href"] * self.film(m, up)) + d["Rfix"] + d["Rf"]
                  + d["rg"] * Fr(c, 1 - c))
        return dyad(Fr(d["Ahx"] * (1 - c) * (d["eps"] + (1 - d["eps"]) * area), series), up)

    def duty(self, T, W, c, Q, up):
        """Exchanger duty bound at primary temperature T with energy budget W."""
        Tp, (area, head) = self.state(W - self.d["C"] * T)
        need(T >= Tp, "primary node below pool temperature")
        ua = self.ua_const
        if ua is None:
            ua = self.conductance(area, self.flow(head, Q, up), c, up)
        return ua * (T - Tp)


def check_upper(pw, eta_flow, grid, nodes):
    """Prove that nodes dominate the primary temperature for every plant in the cell."""
    d = pw.d
    a, b = d["eta"] * d["P0"], eta_flow * d["P0"]
    need(nodes[0] == d["Tinit"] * UNIT, "upper tube start")
    for k in range(len(nodes) - 1):
        t0, t1 = grid[k], grid[k + 1]
        h1 = heat(t1)
        T = Fr(min(nodes[k], nodes[k + 1]), UNIT)
        D = pw.duty(T, pw.w0 + dyad(a * h1[3], True, 16), pw.gas(t1), b * h1[0], False)
        gain = d["C"] * Fr(nodes[k + 1] - nodes[k], UNIT)
        need(gain >= (t1 - t0) * (a * heat(t0)[1] - D), "upper tube step not certified")


def check_lower(pb, eta_flow, grid, nodes):
    d = pb.d
    a, b = d["eta"] * d["P0"], eta_flow * d["P0"]
    need(nodes[0] == d["Tinit"] * UNIT, "lower tube start")
    for k in range(len(nodes) - 1):
        t0, t1 = grid[k], grid[k + 1]
        h0 = heat(t0)
        W = pb.w0 + dyad(a * h0[2], False, 16)
        lo, hi = sorted((nodes[k], nodes[k + 1]))
        D = pb.duty(Fr(hi, UNIT), W, pb.gas(t0), b * h0[1], True)
        need(lo >= d["Tsat"] * UNIT, "lower node below boiling point")
        gain = d["C"] * Fr(nodes[k + 1] - nodes[k], UNIT)
        need(gain <= (t1 - t0) * (a * heat(t1)[0] - D), "lower tube step not certified")


def worst_margins(pw, eta_flow, grid, up, lo):
    """Outward bounds throughout each step, including any phase or bank transitions."""
    d, L = pw.d, LIMITS
    a = d["eta"] * d["P0"]
    hot = clad = ratio = Fr(0)
    wet = Fr(1)
    for k in range(len(up) - 1):
        Q = a * heat(grid[k])[1]
        h1 = heat(grid[k + 1])
        Tmax = Fr(max(up[k], up[k + 1]), UNIT)
        E = pw.w0 + a * h1[3] - d["C"] * Fr(min(lo[k], lo[k + 1]), UNIT)
        need(E < (d["M1"] + d["Mmk"]) * pw.per_makeup, "pool exhausted")
        area, head = pw.full if pw.ua_const is not None else pw.state(E)[1]
        # Q/m increases as Q^(2/3) at fixed head. The film needs a separate
        # minimum rate and head. The flux ratio increases in both T and half
        # for T < Tsat, despite the same half appearing in its denominator.
        half = Fr(Q, 2 * d["cpp"] * pw.flow(head, Q, False))
        film = pw.film(pw.flow(head, eta_flow * d["P0"] * h1[0], False), False)
        x = Tmax + half
        inlet = L["Tsat_prim"] - Tmax + half
        need(Tmax < L["Tsat_prim"], "primary above saturation")
        hot = max(hot, x)
        clad = max(clad, x + Fr(L["Fpk"] * Q, L["Aheat"] * L["hcore"] * film))
        ratio = max(ratio, Fr(2 * half * L["Fpk"], L["Rwf"] * inlet))
        wet = min(wet, area)
    return hot, clad, ratio, wet


def node_list(v, n):
    seq(v, n + 1)
    for x in v:
        integer(x)
    return v


def check_safe(block, pw, pb, grid, reserve=ZERO3):
    """Verify a two-sided tube and every safety invariant on [0, t_safe]; return t_safe."""
    keys(block, "kind steps t_safe upper lower claims")
    need(block["kind"] == "safe", "block kind")
    n = integer(block["steps"])
    need(1 <= n < len(grid) and integer(block["t_safe"]) == grid[n], "safe time off grid")
    up, lo = node_list(block["upper"], n), node_list(block["lower"], n)
    check_upper(pw, pb.d["eta"], grid, up)
    check_lower(pb, pw.d["eta"], grid, lo)
    need(all(x <= y for x, y in zip(lo, up)), "tube crossed")
    m = worst_margins(pw, pb.d["eta"], grid, up, lo)
    c = keys(block["claims"], "Thot_max Tclad_max HF_max wet_min")
    said = [rat(c[k]) for k in ("Thot_max", "Tclad_max", "HF_max", "wet_min")]
    L = LIMITS
    bounds = [dyad(v, True, 12) for v in m[:3]]
    if bounds[2] > L["HF_max"]:
        bounds[2] = dyad(m[2], True, 20)
    need(said[:3] == bounds, "claimed maximum not reproduced")
    need(said[3] == dyad(m[3], False, 12), "claimed wetted fraction not reproduced")
    need(said[0] <= HOT_LIMIT - reserve[0], "subcooling limit")
    need(said[1] <= L["Tclad_max"] - reserve[1], "cladding limit")
    need(said[2] <= L["HF_max"] - reserve[2], "heat-flux limit")
    need(said[3] >= L["wet_min"], "inventory limit")
    return grid[n]


def check_violation(block, pb, eta_flow, grid):
    """Verify a lower tube ending in a certified trip; return the violation time."""
    keys(block, "kind steps t_violation lower trips")
    need(block["kind"] == "violation", "block kind")
    n = integer(block["steps"])
    need(0 <= n < len(grid) and integer(block["t_violation"]) == grid[n], "trip time off grid")
    lo = node_list(block["lower"], n)
    check_lower(pb, eta_flow, grid, lo)
    d, L = pb.d, LIMITS
    Q = d["eta"] * d["P0"] * heat(grid[n])[0]
    half = Fr(Q, 2 * d["cpp"] * pb.flow(pb.full[1], Q, True))
    T = Fr(lo[n], UNIT)
    inlet = L["Tsat_prim"] - T + half
    trips = []
    if T + half > HOT_LIMIT:
        trips.append("subcooling")
    # The cross-multiplied residual increases with T and half, including
    # when the inlet subcooling vanishes. This is a lower bound on it.
    need(2 * L["Fpk"] > L["HF_max"] * L["Rwf"], "flux orientation")
    if 2 * half * L["Fpk"] > L["HF_max"] * L["Rwf"] * inlet:
        trips.append("heat_flux")
    need(len(trips) > 0 and seq(block["trips"]) == trips, "no certified trip")
    return grid[n]


def check_grid(g, end):
    seq(g)
    need(len(g) >= 2 and all(type(t) is int for t in g) and g[0] == 0 and g[-1] == end, "grid ends")
    need(all(x < y for x, y in zip(g, g[1:])), "grid not increasing")
    return g


def header(b, name, fields):
    keys(b, "certificate limits decay " + fields)
    need(b["certificate"] == name, "certificate name")
    match(b["limits"], LIMITS, "limits")
    match(b["decay"], DECAY, "decay")


# ------------------------------------------------------------------ certificates
def verify1(b, _others, _jobs):
    header(b, "linearized-blindness", "plant horizon grid linear exact_safe exact_violation "
           "ablation_no_uncover ablation_const_flow_safe ablation_const_flow flow_at_t_safe wet_at_t_safe")
    match(b["plant"], SINGLE, "plant")
    need(integer(b["horizon"]) == H72, "horizon")
    grid = check_grid(b["grid"], H72)
    P = Plant(SINGLE)
    lin = keys(b["linear"], "m_const UA_const tube pool_left_kg")
    m, ua = rat(lin["m_const"]), rat(lin["UA_const"])
    need(all(m == dyad(P.flow(P.full[1], P.d["P0"] * heat(0)[j], j), False, 8)
             for j in (0, 1)), "nominal flow")
    need(all(ua == dyad(P.conductance(Fr(1), m, P.gas(H72 // 2), j), False, 8)
             for j in (0, 1)), "nominal conductance")
    need(check_safe(lin["tube"], Plant(SINGLE, m, ua), Plant(SINGLE, m, ua), grid) == H72,
         "linear model must declare 72 h safe")
    E = P.w0 + P.d["P0"] * heat(H72)[3] - P.d["C"] * Fr(lin["tube"]["lower"][-1], UNIT)
    left = P.pool(E)[1]
    need(rat(lin["pool_left_kg"]) == left // 1 and left * 4 > P.d["M1"], "linear inventory")
    ts = check_safe(b["exact_safe"], P, P, grid)
    tv = check_violation(b["exact_violation"], P, Fr(1), grid)
    need(ts < tv <= ts + 1800 and 6 * tv <= 5 * H72, "violation not well before 72 h")
    Pc = Plant(SINGLE, covered=True)
    need(check_safe(b["ablation_no_uncover"], Pc, Pc, grid) == H72, "covered ablation")
    # These two counterfactuals assume full coverage. Check separately
    # that neither has enough water to wet even the bottom of the real bank.
    for block in (lin["tube"], b["ablation_no_uncover"]):
        E_min = P.w0 + P.d["P0"] * heat(H72)[2] - P.d["C"] * Fr(block["upper"][-1], UNIT)
        need(P.state(E_min)[1][0] == 0, "actual coverage in blind model")
    fixed = Plant(SINGLE, m)
    tf = check_safe(b["ablation_const_flow_safe"], fixed, fixed, grid)
    tc = check_violation(b["ablation_const_flow"], fixed, Fr(1), grid)
    need(tv < tf < tc <= min(H72, tf + 1800), "constant-flow ablation")
    n, h = b["exact_safe"]["steps"], heat(ts)
    Tl, Tu = (Fr(b["exact_safe"][k][n], UNIT) for k in ("lower", "upper"))
    al, hl = P.state(P.w0 + P.d["P0"] * h[3] - P.d["C"] * Tl)[1]
    au, hu = P.state(P.w0 + P.d["P0"] * h[2] - P.d["C"] * Tu)[1]
    own = (P.flow(hl, P.d["P0"] * h[0], False), P.flow(hu, P.d["P0"] * h[1], True), al, au)
    said = [rat(x) for x in seq(b["flow_at_t_safe"], 2) + seq(b["wet_at_t_safe"], 2)]
    need(said == [dyad(v, i % 2, 12) for i, v in enumerate(own)],
         "flow or wetted-area enclosure")
    need(2 * said[1] < m, "flow collapse below half of nominal")
    return ["linear model: safe to %d s, at least %s kg left" % (H72, lin["pool_left_kg"]),
            "fixed flow with uncovering: safe to %d s, trip by %d s" % (tf, tc),
            "exact model: safe to %d s, violation %s by %d s" % (
                ts, b["exact_violation"]["trips"], tv)]


def verify2(b, _others, _jobs):
    header(b, "survival-cliffs", "plant horizon cliffs")
    match(b["plant"], SINGLE, "plant")
    need(integer(b["horizon"]) == H72, "horizon")
    out = []
    for c, (name, key, over, sign) in zip(seq(b["cliffs"], len(CLIFFS)), CLIFFS):
        keys(c, "name key overrides grid safe_value bad_value relative_width safe bad")
        need(c["name"] == name and c["key"] == key, "cliff identity")
        match(c["overrides"], over, "overrides")
        s, v = rat(c["safe_value"]), rat(c["bad_value"])
        need(s > 0 and v > 0 and sign * (v - s) > 0, "cliff orientation")
        if key == "c0":
            need(v + SINGLE["cdot"] * H72 < 1, "gas domain")
        w = Fr(abs(v - s), max(s, v))
        need(rat(c["relative_width"]) == w and w <= MAX_WIDTH, "cliff width")
        grid = check_grid(c["grid"], H72)
        ps = Plant(dict(SINGLE, **dict(over, **{key: s})))
        pv = Plant(dict(SINGLE, **dict(over, **{key: v})))
        tv = check_violation(c["bad"], pv, Fr(1), grid)
        need(check_safe(c["safe"], ps, ps, grid) == H72, "safe side must reach 72 h")
        out.append("cliff %s: safe at %s, violates at %s by %d s, width %s" % (name, s, v, tv, w))
    return out


def corner(base, idx, j):
    """Worst (j=1) or best (j=0) parameter corner of an uncertainty cell."""
    f = {ax: BOX[ax][0] + (BOX[ax][1] - BOX[ax][0]) * Fr(i + j, SPLIT)
         for ax, i in zip(("eta", "s", "Tp0"), idx)}
    d = dict(base, eta=f["eta"], Tp0=f["Tp0"])
    for k, (x, y) in SMAP.items():
        d[k] = (1 - f["s"]) * x + f["s"] * y
    return Plant(d)


def verify_cell(job):
    cell, grid = job
    idx = cell["index"]
    try:
        w, g = corner(SINGLE, idx, 1), corner(SINGLE, idx, 0)
        # Strict initial margins and continuity give a positive baseline
        # duration, so a relative gain is well-defined for every plant.
        start = [w.d["Tinit"] * UNIT] * 2
        hot, clad, flux, wet = worst_margins(w, g.d["eta"], [0, 0], start, start)
        need(hot < HOT_LIMIT and clad < LIMITS["Tclad_max"] and flux < LIMITS["HF_max"]
             and wet > LIMITS["wet_min"], "baseline start")
        tb = check_violation(cell["baseline"], g, w.d["eta"], grid)
        tu = check_safe(cell["upgrade"], corner(DUAL, idx, 1), corner(DUAL, idx, 0), grid, RESERVE)
        need(rat(cell["gain"]) == Fr(tu, tb) - 1, "cell gain arithmetic")
    except Reject as exc:
        return str(exc), 0, 0
    return None, tu, tb


def all_cells():
    r = range(SPLIT)
    return [[i, j, k] for i in r for j in r for k in r]


def verify3(b, _others, jobs):
    header(b, "dual-elevation-upgrade", "baseline_plant upgrade_plant box smap split reserve grid "
           "cells min_gain uniform_gain min_upgrade_t max_baseline_t")
    match(b["baseline_plant"], SINGLE, "baseline")
    match(b["upgrade_plant"], DUAL, "upgrade")
    need(SINGLE["M1"] + SINGLE["Mmk"] == DUAL["M1"] + DUAL["Mmk"], "equal total water")
    need(SINGLE["Ahx"] == DUAL["Ahx"] and
         sum(x[2] for x in SINGLE["banks"]) == sum(x[2] for x in DUAL["banks"]) == 1, "equal area")
    match(b["box"], BOX, "box")
    match(b["smap"], SMAP, "smap")
    need(integer(b["split"]) == SPLIT, "split")
    need(tuple(rat(x) for x in seq(b["reserve"], 3)) == RESERVE, "reserve")
    grid = check_grid(b["grid"], 170 * 3600)
    cells = seq(b["cells"], SPLIT ** 3)
    need([keys(c, "index upgrade baseline gain")["index"] for c in cells] == all_cells(),
         "cells must tile the box")
    need(all(type(i) is int for c in cells for i in c["index"]), "cell index type")
    # cheap arithmetic first, using claimed times that verify_cell then proves
    tu = [integer(keys(c["upgrade"], "kind steps t_safe upper lower claims")["t_safe"])
          for c in cells]
    tb = [integer(keys(c["baseline"], "kind steps t_violation lower trips")["t_violation"])
          for c in cells]
    need(min(tb) > 0, "baseline time")
    g, u = rat(b["min_gain"]), rat(b["uniform_gain"])
    need(g == min(Fr(x, y) for x, y in zip(tu, tb)) - 1 and g >= MIN_CELL_GAIN, "minimum gain")
    need(integer(b["min_upgrade_t"]) == min(tu) and integer(b["max_baseline_t"]) == max(tb),
         "extreme times")
    need(u == Fr(min(tu), max(tb)) - 1 and u >= MIN_UNIFORM_GAIN, "uniform gain")
    work = [(c, grid) for c in cells]
    if jobs > 1:
        for t in grid:
            heat(t)
        import multiprocessing
        with multiprocessing.get_context("fork").Pool(jobs) as pool:
            res = pool.map(verify_cell, work, 1)
    else:
        res = map(verify_cell, work)
    for i, (err, x, y) in enumerate(res):
        need(err is None, "cell %s: %s" % (cells[i]["index"], err))
        need(x == tu[i] and y == tb[i], "cell times")
    return ["64 cells: gain >= %s per cell, >= %s uniformly over the box" % (g, u)]


def energy_terms(d, t, up):
    """Released energy, pool budget, primary allowance with opposing rounding."""
    P, h, a = Plant(d), heat(t), d["eta"] * d["P0"]
    water = (d["M1"] + d["Mmk"]) * (d["hfg"] + d["cpw"] * P.rise)
    Q = a * h[1 if up else 0]
    half = Fr(Q, 2 * d["cpp"] * P.flow(HEAD_MAX, Q, not up))
    return a * h[3 if up else 2], water, d["C"] * (HOT_LIMIT - half - d["Tinit"])


def shortfall(d, t, up):
    released, water, storage = energy_terms(d, t, up)
    return released - water - storage


def verify4(b, others, _jobs):
    header(b, "first-law-ceiling", "plant head_max grid upgrade pool_capacity_kJ ceiling "
           "ceiling_feasible efficiency energy_efficiency ua_floor_time ua_floor cells "
           "min_cell_efficiency released_lower_kJ storage_upper_kJ")
    match(b["plant"], DUAL, "plant")
    need(rat(b["head_max"]) == HEAD_MAX, "head bound")
    d = DUAL
    cap = (d["M1"] + d["Mmk"]) * (d["hfg"] + d["cpw"] * (d["Tsat"] - d["Tp0"]))
    need(rat(b["pool_capacity_kJ"]) == cap, "pool capacity")
    top, ok = integer(b["ceiling"]), integer(b["ceiling_feasible"])
    # The lower time passes only a necessary energy test. It is not a design witness.
    need(0 < ok == top - 1 < 1000 * 3600, "ceiling bracket")
    need(shortfall(d, top, False) > 0 and shortfall(d, ok, True) < 0, "first-law ceiling")
    rel, _, storage = energy_terms(d, top, False)
    lower, upper = rat(b["released_lower_kJ"]), rat(b["storage_upper_kJ"])
    need(lower == rel // 1 and upper == -(-storage // 1) and lower > cap + upper,
         "energy ledger")
    tf = integer(b["ua_floor_time"])
    need(60 < tf < H72 and tf % 60 == 0, "floor time")
    a = d["eta"] * d["P0"]
    floor = Fr(a * heat(tf)[2] - d["C"] * (HOT_LIMIT - d["Tinit"]), tf * (HOT_LIMIT - d["Tp0"]))
    need(rat(b["ua_floor"]) == dyad(floor, False, 12), "convective floor")
    # The derivative of (integral Q - const)/t has numerator t Q - integral Q
    # + const, strictly decreasing since Q' < 0. Check the adjacent minute samples.
    need(all(Fr(a * heat(tf + s)[3] - d["C"] * (HOT_LIMIT - d["Tinit"]),
                (tf + s) * (HOT_LIMIT - d["Tp0"])) < floor for s in (-60, 60)),
         "floor time not maximal")
    c3 = seq(others["cert3"]["cells"], SPLIT ** 3)
    eff = []
    for c, src, idx in zip(seq(b["cells"], SPLIT ** 3), c3, all_cells()):
        keys(c, "index ceiling efficiency")
        need(all(type(i) is int for i in seq(c["index"], 3)), "ceiling cell index type")
        need(c["index"] == idx == src["index"], "ceiling cell index")
        x = integer(c["ceiling"])
        need(1 < x <= 1000 * 3600, "cell ceiling")
        best = corner(DUAL, idx, 0).d
        # Lower eta decreases both released energy and required core rise.
        # Colder initial water increases the budget. This is the easiest corner.
        need(shortfall(best, x, False) > 0 and shortfall(best, x - 1, True) < 0, "cell ceiling")
        e = rat(c["efficiency"])
        need(e == Fr(src["upgrade"]["t_safe"], x), "cell efficiency")
        eff.append(e)
    need(rat(b["min_cell_efficiency"]) == min(eff) and MIN_CELL_EFFICIENCY <= min(eff)
         and max(eff) < 1, "minimum cell efficiency")
    P = Plant(d)
    ts = check_safe(b["upgrade"], P, P, check_grid(b["grid"], 150 * 3600))
    need(rat(b["efficiency"]) == Fr(ts, top) and MIN_EFFICIENCY <= Fr(ts, top) < 1, "efficiency")
    en = Fr(heat(ts)[2], heat(top)[3])
    need(rat(b["energy_efficiency"]) == dyad(en, False, 20), "energy efficiency")
    return ["ceiling %d s, certified design %d s, efficiency %s" % (top, ts, Fr(ts, top)),
            "at ceiling: %s kJ released at minimum, pool %s kJ, primary at most %s kJ" %
            (lower, cap, upper)]


CHECKS = (("cert1", verify1), ("cert2", verify2), ("cert3", verify3), ("cert4", verify4))


def verify_all(blobs, pinned=True, jobs=1, first=None):
    """Verify raw certificate bytes; raises Reject.  'first' only changes the order of work."""
    need(set(blobs) == {n for n, _ in CHECKS}, "certificate set")
    order = sorted(CHECKS, key=lambda c: (c[0] != first, c[0]))
    bodies = {n: load(blobs[n], n, pinned) for n, _ in order}
    lines = []
    for n, fn in order:
        try:
            lines += [n + ": " + s for s in fn(bodies[n], bodies, jobs)]
        except (KeyError, TypeError, ValueError, IndexError, ArithmeticError,
                AttributeError) as exc:
            raise Reject("%s: malformed (%s)" % (n, type(exc).__name__)) from exc
    safe = [bodies["cert1"][k] for k in ("exact_safe", "ablation_no_uncover",
                                          "ablation_const_flow_safe")]
    safe += [bodies["cert1"]["linear"]["tube"], bodies["cert4"]["upgrade"]]
    trips = [bodies["cert1"][k] for k in ("exact_violation", "ablation_const_flow")]
    for c in bodies["cert2"]["cliffs"]:
        safe.append(c["safe"])
        trips.append(c["bad"])
    for c in bodies["cert3"]["cells"]:
        safe.append(c["upgrade"])
        trips.append(c["baseline"])
    steps = sum(t["steps"] for t in safe)
    lines.append("%d safe tubes, %d trip tubes, %d slope checks, %d safety inequalities" %
                 (len(safe), len(trips), 2 * steps + sum(t["steps"] for t in trips), 4 * steps))
    return lines


def read_blobs(folder):
    out = {}
    for n in sorted(os.listdir(folder)):
        path = os.path.join(folder, n)
        need(n.endswith(".json") and os.path.isfile(path) and not os.path.islink(path),
             "stray file in certs")
        with open(path, "rb") as fh:
            out[n[:-5]] = fh.read()
    return out


def main(argv):
    if argv not in ([], ["--unpinned"]):
        print("usage: verify_smr_certs.py [--unpinned]")
        return 2
    unpinned = bool(argv)
    try:
        lines = verify_all(read_blobs(os.path.join(HERE, "certs")), not unpinned, JOBS)
    except Reject as exc:
        print("REJECT:", exc)
        return 1
    for s in lines:
        print(s)
    print("VERIFIED 4/4 certificates (%s)" % ("unpinned" if unpinned else "pinned"))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
