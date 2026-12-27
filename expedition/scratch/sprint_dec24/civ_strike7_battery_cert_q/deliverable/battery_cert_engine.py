"""BatteryCert-Q certificate generator.

Searches for thermal proofs and writes them as JSON. Nothing here is trusted:
the independent checker re-proves every inequality. All arithmetic is exact
integer arithmetic on dyadic intervals (value = integer / 2**SH, rounded
outward) plus Fraction for input data. No floating point is used.
"""
import hashlib
import json
import sys
from fractions import Fraction as Q
from pathlib import Path

OUT = Path(__file__).resolve().parent / "certificates"
SH = 88
ONE = 1 << SH
T_BITS, Z_BITS = 26, 36          # output grids for tube faces
BT_BITS, BZ_BITS = 18, 30        # output grids for a priori boxes

GAS = Q(8314462618, 10**9)
SIGMA = Q(5670374419, 10**17)
ONSET, RUNAWAY, FIREWALL = Q(36315, 100), Q(52315, 100), Q(35815, 100)

CELL = {
    "heat_capacity_J_per_K": Q(5400),
    "emissive_area_m2": Q(2, 1000),
    "reactions": [
        ("sei", Q(1667 * 10**12), Q(135080), Q(61000)),
        ("anode", Q(25 * 10**12), Q(135080), Q(2030000)),
        ("cathode", Q(2667 * 10**9), Q(139600), Q(950000)),
        ("electrolyte", Q(514 * 10**23), Q(274000), Q(163000)),
    ],
}


class SearchFailure(RuntimeError):
    pass


# ---------------------------------------------------------------- integers
def down(q):
    return (q.numerator << SH) // q.denominator


def up(q):
    return -((-q.numerator << SH) // q.denominator)


def enc(q):
    return down(q), up(q)


def frac(n):
    return Q(n, ONE)


def mdn(a, b):
    return (a * b) >> SH


def mup(a, b):
    return -((-a * b) >> SH)


def imul(x, y):
    c = (x[0] * y[0], x[0] * y[1], x[1] * y[0], x[1] * y[1])
    return min(c) >> SH, -((-max(c)) >> SH)


def iadd(*v):
    return sum(a for a, _ in v), sum(b for _, b in v)


def isub(x, y):
    return x[0] - y[1], x[1] - y[0]


def grid_dn(n, bits):
    s = SH - bits
    return (n >> s) << s


def grid_up(n, bits):
    s = SH - bits
    return -((-n >> s) << s)


def _log2_series():
    # ln 2 = sum 1/(k 2^k); tail after K terms is below 2^-K / K.
    lo = 0
    k = 1
    while k <= SH + 8:
        lo += ONE // (k << k)
        k += 1
    return lo, lo + SH + 16


LN2 = _log2_series()


def _exp_neg_reduced(r, upper):
    """Alternating series for exp(-r), 0 <= r < 1, integer enclosure."""
    lo = hi = ONE
    tlo = thi = ONE
    k = 1
    while thi > 1 and k < 60:
        tlo = (tlo * r) // (k << SH)
        thi = -((-thi * r) // (k << SH))
        if k & 1:
            lo, hi = lo - thi, hi - tlo
        else:
            lo, hi = lo + tlo, hi + thi
        k += 1
    return hi + thi + 1 if upper else lo - thi - 1


_EXP = {}


def scaled_exp(prefactor, theta, temp, upper):
    """Bound prefactor * exp(-theta / temp) at scale 2**SH."""
    if temp <= 0 or not 0 <= theta * ONE <= 400 * temp or prefactor <= 0:
        raise SearchFailure("unsupported Arrhenius data")
    key = (theta, temp, upper)
    if key not in _EXP:
        num = theta.numerator << (2 * SH)
        den = theta.denominator * temp
        u = num // den if upper else -((-num) // den)
        n = u // LN2[1]
        r = u - n * LN2[1] if upper else u - n * LN2[0]
        if not 0 <= r < ONE:
            raise SearchFailure("argument reduction failed")
        _EXP[key] = (_exp_neg_reduced(r, upper), n)
    mant, n = _EXP[key]
    p = prefactor.numerator * mant
    d = prefactor.denominator << n
    return -((-p) // d) if upper else max(p // d, 0)


# ------------------------------------------------------------------- model
class Pack:
    """Chain of n lumped cells. inert cells have consumed all reactants."""

    def __init__(self, n, hA, Ta, P, G=Q(0), inert=()):
        C = CELL["heat_capacity_J_per_K"]
        self.n, self.inert = n, set(inert)
        self.rx = [(A, E / GAS, enc(H / C)) for _, A, E, H in CELL["reactions"]]
        self.a, self.g, self.p = enc(hA / C), enc(G / C), enc(P / C)
        self.rad = enc(CELL["emissive_area_m2"] * SIGMA / C)
        self.Ta = enc(Ta)
        t2 = imul(self.Ta, self.Ta)
        self.Ta4 = imul(t2, t2)
        self.active = [j for j in range(n) if j not in self.inert]
        self.m = len(self.rx)
        self.pos = {j: n + s * self.m for s, j in enumerate(self.active)}
        self.dim = n + self.m * len(self.active)

    def kin(self, t):
        return [(scaled_exp(A, th, t[0], False), scaled_exp(A, th, t[1], True))
                for A, th, _ in self.rx]

    def field(self, X, ks):
        n = self.n
        F = [None] * self.dim
        for j in range(n):
            t = X[j]
            t2 = imul(t, t)
            loss = iadd(imul(self.a, isub(t, self.Ta)),
                        imul(self.rad, isub(imul(t2, t2), self.Ta4)))
            for i in (j - 1, j + 1):
                if 0 <= i < n:
                    loss = iadd(loss, imul(self.g, isub(t, X[i])))
            total = isub(self.p, loss)
            if j in self.pos:
                for i in range(self.m):
                    z = X[self.pos[j] + i]
                    w = imul(ks[j][i], (ONE - z[1], ONE - z[0]))
                    F[self.pos[j] + i] = w
                    total = iadd(total, imul(self.rx[i][2], w))
            F[j] = total
        return F

    def second(self, B, F, ks):
        n = self.n
        D = [None] * self.dim
        for j in range(n):
            t = B[j]
            t3 = imul(t, imul(t, t))
            four = tuple(4 * v for v in imul(self.rad, t3))
            total = (0, 0)
            damp = iadd(self.a, four)
            lossd = imul(damp, F[j])
            for i in (j - 1, j + 1):
                if 0 <= i < n:
                    lossd = iadd(lossd, imul(self.g, isub(F[j], F[i])))
            if j in self.pos:
                for i in range(self.m):
                    th = self.rx[i][1]
                    lo2, hi2 = imul(t, t)
                    s = (th.numerator << (2 * SH)) // (th.denominator * hi2), \
                        -((-th.numerator << (2 * SH)) // (th.denominator * lo2))
                    kp = imul(ks[j][i], s)
                    z = B[self.pos[j] + i]
                    d = isub(imul(imul(kp, F[j]), (ONE - z[1], ONE - z[0])),
                             imul(ks[j][i], F[self.pos[j] + i]))
                    D[self.pos[j] + i] = d
                    total = iadd(total, imul(self.rx[i][2], d))
            D[j] = isub(total, lossd)
        return D

    def corners(self, X):
        """Componentwise extreme points for the mixed-monotone Euler map."""
        n = self.n
        low, high = list(X), list(X)
        for c in range(self.dim):
            lo, hi = X[c]
            if c < n:
                low[c], high[c] = (lo, lo), (hi, hi)
            else:
                low[c], high[c] = (hi, hi), (lo, lo)
        return low, high

    def euler(self, X, h):
        low, high = self.corners(X)
        out = []
        n = self.n
        kl = [self.kin(low[j]) if j in self.pos else None for j in range(n)]
        kh = [self.kin(high[j]) if j in self.pos else None for j in range(n)]
        Fl, Fh = self.field(low, kl), self.field(high, kh)
        for j in range(n):
            out.append((X[j][0] + mdn(h, Fl[j][0]), X[j][1] + mup(h, Fh[j][1])))
        for j in self.active:
            for i in range(self.m):
                lo, hi = X[self.pos[j] + i]
                out.append((lo + mdn(h, mdn(kl[j][i][0], ONE - lo)),
                            hi + mup(h, mup(kh[j][i][1], ONE - hi))))
        return out


def attempt(model, X, h):
    """One validated step. Returns (box, next, remainder width) or None."""
    n = model.n
    padT, padZ = 1 << (SH - BT_BITS), 1 << (SH - BZ_BITS)

    def finish(lo, hi, c):
        if c < n:
            return grid_dn(lo, BT_BITS) - padT, grid_up(hi, BT_BITS) + padT
        return grid_dn(max(lo, 0), BZ_BITS), min(grid_up(hi, BZ_BITS) + padZ, ONE)

    F = model.field(X, [model.kin(X[j]) if j in model.pos else None for j in range(n)])
    scale = 5
    B = [finish(x[0] + min(0, scale * mdn(h, f[0]) // 4),
                x[1] + max(0, scale * mup(h, f[1]) // 4), c)
         for c, (x, f) in enumerate(zip(X, F))]
    for _ in range(8):
        ks = [model.kin(B[j]) if j in model.pos else None for j in range(n)]
        F = model.field(B, ks)
        need = [(x[0] + min(0, mdn(h, f[0])), x[1] + max(0, mup(h, f[1])))
                for x, f in zip(X, F)]
        good = all(b[0] <= w[0] and (w[1] < b[1] or (c >= n and b[1] == ONE))
                   and (c >= n or b[0] < w[0])
                   for c, (b, w) in enumerate(zip(B, need)))
        new = [finish(w[0], w[1], c) for c, w in enumerate(need)]
        if good:
            break
        B = [(min(a[0], b[0]), max(a[1], b[1])) for a, b in zip(B, new)]
    else:
        return None
    for j in range(n):
        neighbours = (j > 0) + (j < n - 1)
        t = B[j][1]
        damp = model.a[1] + neighbours * model.g[1] + 4 * mup(model.rad[1], mup(t, mup(t, t)))
        if mup(h, damp) > ONE * 9 // 10:
            return None
        if j in model.pos and any(mup(h, k[1]) > ONE * 9 // 10 for k in ks[j]):
            return None
    D = model.second(B, F, ks)
    base = model.euler(X, h)
    half = (mdn(h, h) >> 1, (mup(h, h) + 1) >> 1)
    out, width = [], 0
    for c, (e, d) in enumerate(zip(base, D)):
        r = imul(half, d)
        lo, hi = e[0] + r[0], e[1] + r[1]
        bits = T_BITS if c < n else Z_BITS
        unit = 1 << (SH - bits)
        lo, hi = grid_dn(lo, bits) - unit, grid_up(hi, bits) + unit
        if c >= n:
            lo, hi = max(lo, X[c][0], 0), min(hi, ONE)
        else:
            width = max(width, r[1] - r[0])
        out.append((lo, hi))
    return B, out, width


def pair(x):
    return [str(frac(x[0])), str(frac(x[1]))]


def tube(model, x0, stops, tol, hmax, done=None, hmin=Q(1, 256), fine=(), resume=None):
    """Integrate through the sorted stop times, or until done(state).

    fine lists (start, end, h) windows in which steps are capped at h.
    resume is a (steps, times, states) prefix to extend.
    """
    X = [enc(v) for v in x0]
    t, h = Q(0), Q(1)
    last = max(stops) if stops else None
    steps, times, states = [], [Q(0)], [X]
    if resume:
        steps, times, states = (list(v) for v in resume)
        t, X = times[-1], states[-1]
    stops = sorted(set(stops) | {v for a, b, _ in fine for v in (a, b)})
    if not done:
        stops = [v for v in stops if v <= last]
    tol = up(tol)
    while True:
        while stops and stops[0] <= t:
            stops.pop(0)
        if (done and done(X)) or (not done and not stops):
            return steps, times, states
        if len(steps) > 4000:
            raise SearchFailure("too many steps at t=%s T=%s" % (t, X[0][0] >> SH))
        cur = min(h, stops[0] - t) if stops else h
        for a, b, cap in fine:
            if a <= t < b:
                cur = min(cur, cap)
        allowed = tol + max(x[1] - x[0] for x in X[:model.n]) // 1000
        got = attempt(model, X, up(cur)) if ONE % cur.denominator == 0 else None
        if got is None or got[2] > allowed:
            if cur <= hmin:
                raise SearchFailure("step underflow at t=%s T=%s" % (t, X[0][0] >> SH))
            h = Q(2) ** (_floor_log2(cur) - (1 if Q(2) ** _floor_log2(cur) == cur else 0))
            continue
        steps.append({"h": str(cur), "enclosure": [pair(b) for b in got[0]],
                      "next": [pair(b) for b in got[1]]})
        X, t = got[1], t + cur
        times.append(t)
        states.append(X)
        if got[2] * 7 < allowed and h < hmax and cur == h:
            h = h * 2


def _floor_log2(q):
    e = 0
    while Q(2) ** e > q:
        e -= 1
    while Q(2) ** (e + 1) <= q:
        e += 1
    return e


# ------------------------------------------------------------------ funnel
def funnel(start, zeta, stages, Ta, first, ratio=Q(3, 8), biggest=Q(1)):
    """Escape corridor from temperature start to RUNAWAY.

    stages lists (from temperature, loss conductance, heat) in rising order.
    """
    C = CELL["heat_capacity_J_per_K"]
    rad = CELL["emissive_area_m2"] * SIGMA
    rx = CELL["reactions"]
    zbits = 34

    def heat(T, z):
        return sum((H * frac(scaled_exp(A, E / GAS, down(T), False)) * (1 - w)
                    for (_, A, E, H), w in zip(rx, z)), Q(0))

    def cool(T, stage):
        return stage[1] * (T - Ta) + rad * (T**4 - Ta**4) - stage[2]

    nodes = [(start, zeta)]
    T, z, dT = start, list(zeta), first
    elapsed = Q(0)
    slowest = None
    while T < RUNAWAY:
        stage = [s for s in stages if s[0] <= T][-1]
        end = min([s[0] for s in stages if s[0] > T] + [RUNAWAY])
        dT = min(dT, end - T)
        for _ in range(40):
            Tb = T + dT
            zb = list(z)
            ok = False
            for _ in range(40):
                net = heat(T, zb) - cool(Tb, stage)
                if net <= 0:
                    break
                new = []
                for (_, A, E, H), w in zip(rx, z):
                    if w == 1:
                        new.append(w)
                        continue
                    k = frac(scaled_exp(A, E / GAS, up(Tb), True))
                    v = w + dT * C * k * (1 - w) / net
                    grid = Q(-((-v.numerator << zbits) // v.denominator) + 1, 1 << zbits)
                    new.append(min(grid, Q(1)) if v <= 1 else grid)
                if max(new) > 1:
                    break
                if all(a <= b for a, b in zip(new, zb)):
                    ok = True
                    break
                zb = [max(a, b) for a, b in zip(new, zb)]
            here = heat(T, z) - cool(T, stage)
            share = ratio if here < C / 25 else max(ratio, Q(1, 5))
            if ok and net > here * (1 - share):
                break
            dT /= 2
            if dT < Q(1, 1 << 22):
                raise SearchFailure("no escape corridor from %s" % start)
        else:
            raise SearchFailure("corridor refinement exhausted")
        elapsed += dT * C / net
        rate = net / C
        if stage is stages[-1]:
            slowest = rate if slowest is None else min(slowest, rate)
        T, z = Tb, zb
        nodes.append((T, z))
        dT = min(dT * 2, biggest)
        if len(nodes) > 1500:
            raise SearchFailure("corridor too long")
    return nodes, elapsed, slowest, rate


def dump_funnel(nodes):
    return [{"T": str(T), "z": [str(v) for v in z]} for T, z in nodes]


# ----------------------------------------------------------------- helpers
def round_to(q, unit, upward):
    n = q / unit
    k = -((-n.numerator) // n.denominator) if upward else n.numerator // n.denominator
    return k * unit


def cell_statement():
    return {
        "heat_capacity_J_per_K": str(CELL["heat_capacity_J_per_K"]),
        "emissive_area_m2": str(CELL["emissive_area_m2"]),
        "gas_constant_J_per_mol_K": str(GAS),
        "stefan_boltzmann_W_per_m2_K4": str(SIGMA),
        "reactions": [{"name": n, "prefactor_per_s": str(A), "activation_J_per_mol": str(E),
                       "heat_J": str(H)} for n, A, E, H in CELL["reactions"]],
    }


def thresholds():
    return {"sei_onset_K": str(ONSET), "runaway_K": str(RUNAWAY), "firewall_K": str(FIREWALL)}


def rate_brackets(temps):
    """Published 9-digit decimal brackets of each Arrhenius rate."""
    rows = []
    for T in temps:
        for name, A, E, _ in CELL["reactions"]:
            lo = frac(scaled_exp(A, E / GAS, down(T), False))
            hi = frac(scaled_exp(A, E / GAS, up(T), True))
            if lo <= 0 or hi < lo:
                raise SearchFailure("rate cannot be resolved on this grid")
            unit = Q(1)
            while unit * 10**9 > lo:
                unit /= 10
            rows.append({"reaction": name, "T": str(T), "lower": str(round_to(lo, unit, False)),
                         "upper": str(round_to(hi, unit, True))})
    return rows


def write(name, statement, proof):
    text = json.dumps(statement, sort_keys=True, separators=(",", ":"))
    digest = hashlib.sha256(text.encode("ascii")).hexdigest()
    doc = {"statement": statement, "statement_sha256": digest, "proof": proof}
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / (name + ".json")).write_text(
        json.dumps(doc, sort_keys=True, separators=(",", ":")) + "\n", encoding="ascii")
    print("%-24s %s" % (name, digest))


def net_upper(T, z, hA, Ta, P):
    """Upper bound on net heating (W) at temperature T with consumed z."""
    chem = sum((H * frac(scaled_exp(A, E / GAS, up(T), True)) * (1 - w)
                for (_, A, E, H), w in zip(CELL["reactions"], z)), Q(0))
    rad = CELL["emissive_area_m2"] * SIGMA
    return chem + P - hA * (T - Ta) - rad * (T**4 - Ta**4)


def first_time(times, states, test):
    for t, s in zip(times, states):
        if test(s):
            return t
    raise SearchFailure("event not reached")


# ------------------------------------------------------------ certificates
def linear_blindness():
    T0 = Ta = Q(30815, 100)
    hA, P, hA_max = Q(1, 5), Q(11), Q(8)
    C = CELL["heat_capacity_J_per_K"]
    rad = CELL["emissive_area_m2"] * SIGMA
    slope = -hA - 4 * rad * T0**3
    for _, A, E, H in CELL["reactions"]:
        slope += H * frac(scaled_exp(A, E / GAS, up(T0), True)) * E / GAS / T0**2
    peak = T0 + net_upper(T0, [0] * 4, hA, Ta, P) / -slope
    m = Pack(1, hA, Ta, P)
    esc, point = Q(380), Q(430)
    steps, times, states = tube(m, [T0, 0, 0, 0, 0], [], Q(1, 20000), Q(512),
                                done=lambda X: X[0][0] >= down(esc))
    entry = round_to(frac(states[-1][0][0]), Q(1, 64), False)
    zeta = [Q(1)] + [round_to(frac(states[-1][i][1]), Q(1, 1 << 20), True) for i in (2, 3, 4)]
    nodes, dt, slow, last = funnel(
        entry, zeta, [(entry, hA, P), (point, hA_max, Q(0))], Ta, Q(1, 8), ratio=Q(1, 5))
    onset = first_time(times, states, lambda s: s[0][0] > up(ONSET))
    statement = {
        "kind": "linear_blindness", "version": "1", "cell": cell_statement(),
        "thresholds": thresholds(),
        "scenario": {"ambient_K": str(Ta), "initial_K": str(T0),
                     "degraded_cooling_W_per_K": str(hA), "abuse_heat_W": str(P),
                     "restored_cooling_max_W_per_K": str(hA_max)},
        "claims": {"linear_peak_below_K": str(round_to(peak, Q(1, 1000), True)),
                   "onset_crossed_by_s": str(onset),
                   "runaway_crossed_by_s": str(round_to(times[-1] + dt, Q(1), True)),
                   "no_return_from_K": str(point),
                   "escape_rate_at_least_K_per_s": str(round_to(slow, Q(1, 1000), False)),
                   "rate_at_runaway_at_least_K_per_s": str(round_to(last, Q(1), False))},
        "rate_brackets_per_s": rate_brackets([T0, ONSET, RUNAWAY]),
    }
    write("linear_blindness", statement, {"tube": steps, "corridor": dump_funnel(nodes)})
    return statement["claims"], len(steps), len(nodes)


def safe_basin():
    box = {"ambient_K": (Q(28815, 100), Q(31315, 100)), "cooling_W_per_K": (Q(6), Q(10)),
           "heat_W": (Q(0), Q(200)), "initial_K": (Q(28815, 100), Q(35315, 100))}
    Ta, hA, P = box["ambient_K"][1], box["cooling_W_per_K"][0], box["heat_W"][1]
    bar, ceil_ = Q(35315, 100), Q(39315, 100)
    C = CELL["heat_capacity_J_per_K"]
    rad = CELL["emissive_area_m2"] * SIGMA

    def chord(T):
        true = net_upper(T, [0] * 4, hA, Ta, P)
        return true + rad * (T**4 - (ceil_**4 + 4 * ceil_**3 * (T - ceil_)))
    worst = max(chord(bar), chord(ceil_)) / C
    if worst >= 0:
        raise SearchFailure("basin box too large")
    rate = round_to(-worst, Q(1, 10**4), False)
    statement = {
        "kind": "safe_basin", "version": "1", "cell": cell_statement(),
        "thresholds": thresholds(),
        "scenario": {k: [str(a), str(b)] for k, (a, b) in box.items()},
        "claims": {"invariant_ceiling_K": str(bar),
                   "onset_margin_K": str(ONSET - bar),
                   "recovery_from_K": str(ceil_),
                   "cooling_rate_at_least_K_per_s": str(rate),
                   "recovered_by_s": str(round_to((ceil_ - bar) / rate, Q(1), True))},
        "rate_brackets_per_s": rate_brackets([bar, ONSET, ceil_]),
    }
    write("safe_basin", statement, {"tangent_K": str(ceil_)})
    return statement["claims"], 0, 0


def outage_bracket():
    Ta, on, off, P = Q(30815, 100), Q(8), Q(1, 5), Q(60)
    T0, rest = Ta + P / on, Q(32315, 100)
    rad = CELL["emissive_area_m2"] * SIGMA
    m = Pack(1, off, Ta, P)
    x0 = [T0, 0, 0, 0, 0]

    def trapped(box):
        """Cooling restored anywhere in this box drives T down to rest."""
        hi, z = frac(box[0][1]), [frac(b[0]) for b in box[1:]]
        if hi <= rest:
            return True
        low = net_upper(rest, [0] * 4, on, Ta, P)
        low += rad * (rest**4 - (hi**4 + 4 * hi**3 * (rest - hi)))
        return low < 0 and net_upper(hi, z, on, Ta, P) < 0

    # Coarse pass to locate the threshold, then one tube through both stops.
    tol, hmax = Q(1, 100000), Q(64)
    steps, times, states = tube(m, x0, [], Q(1, 4000), hmax, done=lambda X: X[0][0] > down(Q(430)))
    boxes = [[tuple(down(Q(v)) for v in p) for p in s["enclosure"]] for s in steps]
    cross = [i for i, s in enumerate(steps) if Q(s["enclosure"][0][1]) >= ONSET][0]
    k = [trapped(b) for b in boxes].index(False)
    onset_window = (times[cross - 1], times[cross + 2], Q(1))
    mids, mtimes, _ = tube(m, x0, [times[k + 2]], Q(1, 10000), hmax,
                           fine=[onset_window, (times[k - 1], times[k + 2], Q(1))])
    k = [trapped([tuple(down(Q(v)) for v in p) for p in s["enclosure"]]) for s in mids].index(False)
    begin = Q(int(mtimes[k])) - 4
    windows = [onset_window, (begin, begin + 40, Q(1, 4))]

    prefix = tube(m, x0, [begin], tol, hmax, fine=windows)
    size = len(prefix[0])

    def reach(t, resume=prefix):
        return tube(m, x0, [t], tol, hmax, fine=windows, resume=resume)

    def safe(t):
        s, _, _ = reach(t)
        return all(trapped([tuple(down(Q(v)) for v in p) for p in r["enclosure"]]) for r in s[size - 8:])

    def corridor(t):
        X = reach(t)[2][-1]
        entry = round_to(frac(X[0][0]), Q(1, 1 << 12), False)
        zeta = [round_to(frac(X[i][1]), Q(1, 1 << 30), True) for i in (1, 2, 3, 4)]
        return funnel(entry, zeta, [(entry, on, P)], Ta, Q(1, 256), ratio=near, biggest=Q(1, 2))

    unit, near = Q(1, 4), Q(1, 40)
    lo, hi = int(begin / unit), int((begin + 40) / unit)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        lo, hi = (mid, hi) if safe(mid * unit) else (lo, mid)
    t_safe = lo * unit
    a, b = lo, int((begin + 40) / unit)
    while b - a > 1:
        mid = (a + b) // 2
        try:
            corridor(mid * unit)
            b = mid
        except SearchFailure:
            a = mid
    t_run = b * unit
    steps, times, states = reach(t_run, reach(t_safe))
    X = states[-1]
    entry = round_to(frac(X[0][0]), Q(1, 1 << 12), False)
    zeta = [round_to(frac(X[i][1]), Q(1, 1 << 30), True) for i in (1, 2, 3, 4)]
    nodes, dt, slow, last = funnel(entry, zeta, [(entry, on, P)], Ta, Q(1, 256), ratio=near, biggest=Q(1, 2))
    idx = times.index(t_safe)
    peak = max(Q(s["enclosure"][0][1]) for s in steps[:idx])
    below = Q(0)
    for t, step in zip(times[1:], steps):
        if Q(step["enclosure"][0][1]) >= ONSET:
            break
        below = t
    above = first_time(times, states, lambda s: s[0][0] > up(ONSET))
    statement = {
        "kind": "outage_bracket", "version": "1", "cell": cell_statement(),
        "thresholds": thresholds(),
        "scenario": {"ambient_K": str(Ta), "initial_K": str(T0), "heat_W": str(P),
                     "cooling_on_W_per_K": str(on), "cooling_off_W_per_K": str(off),
                     "recovered_K": str(rest)},
        "claims": {"recovers_for_outage_up_to_s": str(t_safe),
                   "runs_away_for_outage_from_s": str(t_run),
                   "recoverable_peak_below_K": str(round_to(peak, Q(1, 100), True)),
                   "no_return_from_K": str(entry),
                   "runaway_delay_at_most_s": str(round_to(dt, Q(1), True)),
                   "escape_rate_at_least_K_per_s": str(round_to(slow, Q(1, 10**6), False)),
                   "rate_at_runaway_at_least_K_per_s": str(round_to(last, Q(1), False)),
                   "stays_below_onset_for_outage_up_to_s": str(below),
                   "crosses_onset_for_outage_from_s": str(above)},
        "rate_brackets_per_s": rate_brackets([ONSET, entry, RUNAWAY]),
    }
    write("outage_bracket", statement, {"tube": steps, "corridor": dump_funnel(nodes)})
    return statement["claims"], len(steps), len(nodes)


PACK = {"cells": 4, "ambient": (Q(29315, 100), Q(30815, 100)), "cooling": (Q(2), Q(11, 5)),
        "heat": (Q(0), Q(20)), "rise": (Q(0), Q(10)), "release": (Q(3 * 10**6), Q(36 * 10**5))}


def pack_baseline():
    """Propagation witness at the mildest corner of the firewall box."""
    n, G = PACK["cells"], Q(8)
    Ta, hA, P = PACK["ambient"][0], PACK["cooling"][1], PACK["heat"][0]
    T0, release = Ta + PACK["rise"][0], PACK["release"][0]
    C = CELL["heat_capacity_J_per_K"]
    m = Pack(n, hA, Ta, P, G, inert=(0,))
    x0 = [T0 + release / C] + [T0] * (n - 1) + [Q(0)] * (4 * (n - 1))
    esc = Q(460)
    steps, times, states = tube(m, x0, [], Q(1, 1000), Q(16),
                                done=lambda X: X[1][0] >= down(esc))
    X = states[-1]
    entry = round_to(frac(X[1][0]), Q(1, 64), False)
    zeta = [Q(1)] + [round_to(frac(X[n + i][1]), Q(1, 1 << 20), True) for i in (1, 2, 3)]
    nodes, dt, slow, last = funnel(entry, zeta, [(entry, hA + 2 * G, P)], Ta, Q(1, 8))
    onset = first_time(times, states, lambda s: s[1][0] > up(ONSET))
    statement = {
        "kind": "pack_baseline", "version": "1", "cell": cell_statement(),
        "thresholds": thresholds(),
        "scenario": {"cells": str(n), "ambient_K": str(Ta), "initial_K": str(T0),
                     "cooling_W_per_K": str(hA), "heat_W": str(P),
                     "gap_conductance_W_per_K": str(G), "cell1_release_J": str(release)},
        "claims": {"cell2_onset_crossed_by_s": str(onset),
                   "cell2_runaway_crossed_by_s": str(round_to(times[-1] + dt, Q(1), True)),
                   "no_return_from_K": str(entry),
                   "escape_rate_at_least_K_per_s": str(round_to(slow, Q(1, 1000), False)),
                   "rate_at_runaway_at_least_K_per_s": str(round_to(last, Q(1), False))},
        "rate_brackets_per_s": rate_brackets([ONSET, entry, RUNAWAY]),
    }
    write("pack_baseline", statement, {"tube": steps, "corridor": dump_funnel(nodes)})
    return statement["claims"], len(steps), len(nodes)


def supersolution(n, glo, ghi, hlo, release, count, h):
    """Piecewise linear majorant of the impulse response of the chain."""
    C = CELL["heat_capacity_J_per_K"]
    unit = Q(1, 1 << 24)
    diag = [-(hlo + glo * ((j > 0) + (j < n - 1))) / C for j in range(n)]
    off = ghi / C

    def act(w):
        return [diag[j] * w[j] + off * ((w[j - 1] if j else 0) + (w[j + 1] if j < n - 1 else 0))
                for j in range(n)]
    w = [round_to(release / C, unit, True)] + [Q(0)] * (n - 1)
    nodes = [w]
    for _ in range(count):
        a = act(w)
        nxt = [round_to(x + h * y, unit, True) for x, y in zip(w, a)]
        for _ in range(60):
            b = act(nxt)
            want = [x + h * max(y, v) for x, y, v in zip(w, a, b)]
            if all(p >= q for p, q in zip(nxt, want)):
                break
            nxt = [round_to(q, unit, True) + unit if p < q else p for p, q in zip(nxt, want)]
        else:
            raise SearchFailure("supersolution did not settle")
        w = nxt
        nodes.append(w)
        if len(nodes) > 40 and all(v <= 0 for v in act(w)):
            return nodes, act
    raise SearchFailure("supersolution did not decay")


def firewall_case(label, G):
    n = PACK["cells"]
    C = CELL["heat_capacity_J_per_K"]
    hlo, P = PACK["cooling"][0], PACK["heat"][1]
    h = Q(32)
    nodes, act = supersolution(n, G[0], G[1], hlo, PACK["release"][1], 1200, h)
    peak = [max(w[j] for w in nodes) for j in range(n)]
    caps = [FIREWALL - Q(1, 1000)] * n
    for _ in range(12):
        load = [P / C]
        for j in range(1, n):
            chem = sum((H * frac(scaled_exp(A, E / GAS, up(caps[j]), True))
                        for _, A, E, H in CELL["reactions"]), Q(0))
            load.append((P + chem) / C)
        steady = [PACK["rise"][1]] * n
        for _ in range(4000):
            gap = [a + b for a, b in zip(act(steady), load)]
            if all(v <= 0 for v in gap):
                break
            steady = [s if v <= 0 else round_to(s + Q(9, 8) * v * C / (hlo + 2 * G[1]), Q(1, 1 << 16), True)
                      for s, v in zip(steady, gap)]
        else:
            raise SearchFailure("no steady majorant")
        total = [PACK["ambient"][1] + s + p for s, p in zip(steady, peak)]
        fresh = [round_to(v + Q(1, 1000), Q(1, 100), True) for v in total]
        if any(f > c for f, c in zip(fresh[1:], caps[1:])):
            raise SearchFailure("firewall case %s too hot: %s" % (label, fresh[1] * 1000 // 1000))
        if fresh[1:] == caps[1:]:
            break
        caps = fresh
    else:
        raise SearchFailure("firewall ceilings did not settle")
    claim = {"label": label, "conductance_W_per_K": [str(G[0]), str(G[1])],
             "cell_ceilings_K": [str(c) for c in caps[1:]],
             "margin_K": str(FIREWALL - max(caps[1:]))}
    proof = {"label": label, "h": str(h), "steady_rise_K": [str(s) for s in steady],
             "impulse_nodes_K": [[str(v) for v in w] for w in nodes]}
    return claim, proof, len(nodes)


def pack_firewall():
    design, p1, n1 = firewall_case("design", (Q(3, 20), Q(1, 5)))
    best = None
    for hundredths in range(40, 20, -1):
        try:
            best = firewall_case("stress", (Q(0), Q(hundredths, 100)))
            break
        except SearchFailure:
            continue
    if best is None:
        raise SearchFailure("no stress case")
    stress, p2, n2 = best

    def span(key):
        return [str(v) for v in PACK[key]]
    statement = {
        "kind": "pack_firewall", "version": "1", "cell": cell_statement(),
        "thresholds": thresholds(),
        "scenario": {"cells": str(PACK["cells"]), "ambient_K": span("ambient"),
                     "initial_rise_K": span("rise"), "cooling_W_per_K": span("cooling"),
                     "heat_W": span("heat"), "cell1_release_J": span("release")},
        "claims": {"cases": [design, stress]},
        "rate_brackets_per_s": rate_brackets([FIREWALL, ONSET]),
    }
    write("pack_firewall", statement, {"cases": [p1, p2]})
    return statement["claims"], n1, n2


BUILDERS = [linear_blindness, safe_basin, outage_bracket, pack_baseline, pack_firewall]


def main():
    wanted = set(sys.argv[1:])
    for build in BUILDERS:
        if wanted and build.__name__ not in wanted:
            continue
        claims, a, b = build()
        print("   ", json.dumps(claims), a, b)
    return 0


if __name__ == "__main__":
    sys.exit(main())
