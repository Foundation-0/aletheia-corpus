"""Exact verification harness for epidemic, mutation, catalysis and cooperation thresholds.

It builds genuine, tampered and malformed certificates, runs the checker on them, compares every
verdict with the tags named in advance, and tests the theorems by exhaustive search on small cases.
All numbers are integers or Fractions.

  python3 -I -B verify_bio_threshold.py            run and compare with the stored files
  python3 -I -B verify_bio_threshold.py --write    run and write certificates.json, Lean suite, receipt.json
"""
import ast
import copy
import hashlib
import importlib.util
import itertools
import json
import subprocess
import sys
from fractions import Fraction as F
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent
SUITE = HERE / "lean" / "BioThreshold" / "Suite"
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))


def require(ok, why):
    if not ok:
        raise RuntimeError(why)


def load_checker():
    spec = importlib.util.spec_from_file_location("bio_threshold_cert_checker",
                                                  HERE / "bio_threshold_cert_checker.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


CK = load_checker()


# ------------------------------------------------------------------ encoding
def enc(x):
    """Fractions as integers or strings in lowest terms, recursively."""
    if isinstance(x, F):
        return x.numerator if x.denominator == 1 else f"{x.numerator}/{x.denominator}"
    if isinstance(x, (list, tuple)):
        return [enc(v) for v in x]
    if isinstance(x, dict):
        return {k: enc(v) for k, v in x.items()}
    return x


def cert(kind, **fields):
    return enc({"kind": kind, **fields})


def fr(text):
    return [F(t) for t in text.split()]


# ------------------------------------------------------------------ builders
def left_step(v, k):
    return [sum(v[i] * k[i][j] for i in range(len(k))) for j in range(len(k))]


def right_step(k, w):
    return [sum(a * b for a, b in zip(r, w)) for r in k]


def extinction(k, v):
    return cert("extinction", matrix=k, weight=v, factor=max(a / b for a, b in zip(left_step(v, k), v)))


def outbreak(k, w):
    return cert("outbreak", matrix=k, profile=w,
                factor=min(a / b for a, b in zip(right_step(k, w), w) if b > 0))


def uniform(k, v):
    r = left_step(v, k)[0] / v[0]
    return cert("uniform", matrix=k, weight=v, number=r, threshold=1 - 1 / r)


def mixing(sizes, activity, scale):
    """Contacts split by activity: K[i][j] = a[i] b[j]."""
    whole = sum(n * k for n, k in zip(sizes, activity))
    a = [n * k / whole for n, k in zip(sizes, activity)]
    b = [scale * k for k in activity]
    return a, b, [[x * y for y in b] for x in a]


def targeted(k, sizes, cover, weight, minorants, slack, profile):
    growth = min(a / b for a, b in zip(right_step(k, profile), profile) if b > 0)
    floor = sum(y * (sum(p * q for p, q in zip(a, b)) - 1) for y, a, b in minorants) - sum(slack)
    return cert("targeted", matrix=k, sizes=sizes, cover=cover, weight=weight, minorants=minorants,
                slack=slack, profile=profile, growth=growth,
                doses=sum(n * p for n, p in zip(sizes, cover)), floor=floor,
                uniform=sum(sizes) * (1 - 1 / growth))


def star(to_hub, to_leaf, sizes, multiplier, root):
    return cert("star", toHub=to_hub, toLeaf=to_leaf, sizes=sizes, multiplier=multiplier, root=root,
                floor=sizes[0] * (1 - 1 / root ** 2), uniform=sum(sizes) * (1 - 1 / root))


def sis(b, g):
    return cert("sis", transmission=b, recovery=g, ratio=b / g, level=max(F(0), 1 - g / b),
                extinct=b <= g)


def network(k, g, v):
    n = range(len(g))
    b = [[k[i][j] * g[j] for j in n] for i in n]
    r = left_step(v, k)[0] / v[0]
    return cert("network", matrix=b, recovery=g, weight=v, number=r, extinct=r <= 1)


def rounded(x, digits, up):
    scale = 10 ** digits
    return F((x * scale).__ceil__() if up else (x * scale).__floor__(), scale)


def runner(b, g, i, digits):
    return CK.Run({"transmission": b, "recovery": g, "susceptible": 1 - i, "infected": i, "digits": digits})


def crossing(run):
    t = 0
    while run.at(t)[1] > run.herd:
        t += 1
    return t


def sir(b, g, i, digits, horizon, shown):
    run = runner(b, g, i, digits)
    peak = crossing(run)
    at_peak, end = run.at(peak), run.at(horizon)
    return cert("sir", transmission=b, recovery=g, susceptible=1 - i, infected=i, digits=digits,
                peakStep=peak, peakLow=rounded(at_peak[2], shown, False),
                peakHigh=rounded(at_peak[3], shown, True), horizon=horizon,
                finalLow=rounded(run.tail(end), shown, False), finalHigh=rounded(end[1], shown, True))


def timing(b, g, i, keep, digits, horizon, shown):
    run = runner(b, g, i, digits)
    peak = crossing(run)
    late = [run.late(u, keep, horizon) for u in range(2 * peak)]
    best = max(range(2 * peak), key=lambda u: late[u][0])
    level = rounded(run.tail(late[best]), shown, False)
    last = best
    while run.at(last + 1)[1] >= level:
        last += 1
    return cert("timing", transmission=b, recovery=g, susceptible=1 - i, infected=i, keep=keep,
                digits=digits, peakStep=peak, best=best, last=last, horizon=horizon, level=level)


def master(q, sites, high, low):
    level = (q ** sites * high - low) / (high - low)
    return cert("master", fidelity=q, length=sites, master=high, other=low, level=level, persists=level > 0)


def ceiling(q, s):
    m, power = 0, F(1)
    while s * power * q > 1:
        power *= q
        m += 1
    return m


def length(q, s):
    return cert("length", fidelity=q, superiority=s, longest=ceiling(q, s))


def collapse(sites, good, bad, high, low, m, fold):
    """The profile is an exact fixed point of the worst-case inflow, enlarged a little and rounded up."""
    columns = CK.shell_columns(bad, sites, m)
    inflow = [max(c[k] for c in columns[m:]) for k in range(m)]
    # solve x = P x + inflow by elimination
    rows = [[(1 if k == s else 0) - columns[s][k] * (high / low if s == 0 else 1) for s in range(m)] + [inflow[k]]
            for k in range(m)]
    for i in range(m):
        pivot = rows[i][i]
        rows[i] = [x / pivot for x in rows[i]]
        for j in range(m):
            if j != i:
                f = rows[j][i]
                rows[j] = [x - f * y for x, y in zip(rows[j], rows[i])]
    profile = [rounded(r[m] * F(1001, 1000), 12, True) for r in rows]
    return cert("collapse", length=sites, better=good, worse=bad, master=high, other=low, profile=profile,
                level=(good ** sites * high - low) / (high - low), fold=fold)


def raf(food, reactions, maximal):
    return cert("raf", food=food, reactions=reactions, maximal=maximal)


def obstruction(food, reactions, stages):
    return cert("obstruction", food=food, reactions=reactions, stages=stages)


def parasite(a, b, x, y, steps):
    z = y / x
    return cert("parasite", host=a, parasite=b, hosts=x, parasites=y, steps=steps,
                bound=z + steps * (b - a) * z / (1 + a + z))


def balance(groups):
    before, after, covariance, loss, spread = CK.moments(groups)
    return dict(before=before, after=after, covariance=covariance, loss=loss, rises=before < after), spread


def cells(a, b, groups):
    full = []
    for n, p in groups:
        w = 1 + p * (a * p + b * (1 - p))
        full.append((n, w, p, p * (1 + a * p) / w))
    fields, spread = balance(full)
    p = fields["before"]
    return cert("cells", host=a, parasite=b, groups=groups, spread=spread,
                threshold=(b - a) * p * p * (1 - p) / (a * (1 - p) + b * p), **fields)


def price(groups):
    return cert("price", groups=groups, **balance(groups)[0])


def founder_next(a, b, n, p):
    """Direct sum over the number of cooperators among the founders."""
    top = bottom = F(0)
    for k in range(n + 1):
        weight = comb(n, k) * p ** k * (1 - p) ** (n - k)
        x = F(k, n)
        top += weight * x * (1 + a * x)
        bottom += weight * (1 + a * x * x + b * x * (1 - x))
    return top / bottom


def founder(a, b, n, p, floor):
    after = founder_next(a, b, n, p)
    return cert("founder", host=a, parasite=b, founders=n, pool=p, next=after, rises=after > p, floor=floor)


# ------------------------------------------------------------------ genuine certificates
def genuine():
    h = F(1, 2)
    hub = [[F(0), F(1, 3), F(1, 3), F(1, 3)], [F(1), F(0), F(0), F(0)], [F(1), F(0), F(0), F(0)],
           [F(1), F(0), F(0), F(0)]]
    age = [fr("6/5 2/5 1/5"), fr("2/5 1 2/5"), fr("2/5 3/5 7/5")]
    out = {}
    out["extinction_pair"] = extinction([fr("1/2 1/4"), fr("1/5 2/5")], fr("1 1"))
    out["extinction_hub"] = extinction([[x / 2 for x in r] for r in hub], fr("5 2 2 2"))
    out["extinction_one_way"] = extinction([fr("1/2 9"), fr("0 1/2")], fr("1 36"))
    out["outbreak_pair"] = outbreak([fr("3/2 1/4"), fr("1/5 4/5")], fr("2 1"))
    out["outbreak_hub"] = outbreak([[2 * x for x in r] for r in hub], fr("1 1 1 1"))
    out["outbreak_one_way"] = outbreak([fr("3 1"), fr("0 1/2")], fr("1 0"))
    a, b, block = mixing(fr("1 9"), fr("10 1"), F(1))
    out["uniform_hubs"] = uniform(block, b)
    out["uniform_star"] = uniform([[3 * x for x in r] for r in hub], fr("3 1 1 1"))
    out["uniform_age"] = uniform(age, fr("1 1 1"))

    cover = fr("91/100 0")
    first = b[0] * a[0]
    out["targeted_hubs"] = targeted(block, fr("1 9"), cover, b,
                                    [(1 / first, a, b)], fr("0 0"), a)
    a3, b3, three = mixing(fr("1 4 15"), fr("12 5 1"), F(3, 5))
    product = [x * y for x, y in zip(a3, b3)]
    need = (sum(product) - 1 - product[0]) / product[1]
    cover = [F(1), need + F(1, 100), F(0)]
    y = F(4) / product[1]
    out["targeted_three"] = targeted(three, fr("1 4 15"), cover, b3,
                                     [(y, a3, b3)], [y * product[0] - 1, F(0), F(0)], a3)
    apart = [fr("3 1/10"), fr("1/10 2")]
    cover = fr("7/10 14/25")
    out["targeted_two_towns"] = targeted(apart, fr("2 5"), cover, fr("1 1"),
                                         [(F(2, 3), fr("3 0"), fr("1 0")), (F(5, 2), fr("0 2"), fr("0 1"))],
                                         fr("0 0"), fr("10 1"))
    out["star_nine"] = star([F(1, 3)] * 9, [F(3)] * 9, [F(1)] * 10, F(1), F(3))
    out["star_mixed"] = star(fr("2 1/2 1"), fr("1 2 1"), fr("3 2 1 5"), F(1), F(2))
    out["sis_endemic"] = sis(h, F(1, 5))
    out["sis_critical"] = sis(F(1, 3), F(1, 3))
    out["sis_extinct"] = sis(F(1, 5), h)
    out["network_critical"] = network([fr("3/5 2/5"), fr("2/5 3/5")], fr("1/4 1/5"), fr("1 1"))
    out["network_endemic"] = network([fr("1 1/2 1/2"), fr("1/2 1 1/2"), fr("1/2 1/2 1")],
                                     fr("1/5 1/6 1/4"), fr("1 1 1"))
    out["network_extinct"] = network([fr("1/2 1/4"), fr("1/4 1/2")], fr("1/4 1/3"), fr("1 1"))
    out["sir_double"] = sir(h, F(1, 4), F(1, 100), 15, 120, 6)
    out["sir_triple"] = sir(F(3, 5), F(1, 5), F(1, 100), 15, 120, 6)
    out["sir_fast"] = sir(F(4, 5), F(2, 5), F(1, 50), 15, 80, 6)
    out["timing_at_peak"] = timing(F(4, 5), F(2, 5), F(1, 50), F(1, 4), 12, 60, 4)
    out["timing_before_peak"] = timing(h, F(1, 4), F(1, 100), F(1, 4), 12, 90, 4)
    out["timing_slow"] = timing(F(2, 5), F(1, 5), F(1, 100), F(1, 4), 12, 120, 4)
    out["master_kept"] = master(F(99, 100), 100, F(4), F(1))
    out["master_lost"] = master(F(98, 100), 100, F(4), F(1))
    out["master_edge"] = master(h, 2, F(4), F(1))
    out["length_hundredth"] = length(F(99, 100), F(10))
    out["length_thousandth"] = length(F(999, 1000), F(10))
    out["length_twentieth"] = length(F(19, 20), F(10))
    out["collapse_forty"] = collapse(40, F(19, 20), F(47, 50), F(10), F(1), 6, F(40000))
    out["collapse_twenty"] = collapse(20, F(9, 10), F(22, 25), F(10), F(1), 6, F(380))
    # molecules are numbers; a reaction is [reactants, products, catalysts]
    ring = [[[0, 1], [2], [4]], [[2, 0], [3], [2]], [[3, 1], [4], [3]], [[4, 5], [6], [2]],
            [[2, 2], [7], [8]]]
    out["raf_ring"] = raf([0, 1], ring, [0, 1, 2])
    out["raf_pair"] = raf([0, 1, 2], [[[0], [3], [4]], [[1, 3], [4], [3]], [[4], [5], [9]], [[5], [9], [4]]],
                          [0, 1, 2, 3])
    out["raf_two_loops"] = raf([0, 1], [[[0], [2], [3]], [[0, 2], [3], [2]], [[1], [4], [5]], [[4], [5], [4]],
                                        [[6], [7], [2]]], [0, 1, 2, 3])
    broken = [[[0, 1], [2], [4]], [[2, 0], [3], [2]], [[3, 1], [4], [6]]]
    out["obstruction_ring"] = obstruction([0, 1], broken, [[0, 1, 2, 3, 4], [0, 1, 2, 3], [0, 1]])
    out["obstruction_starved"] = obstruction([0], [[[1], [2], [2]], [[2], [1], [1]]], [[0]])
    out["parasite_rare"] = parasite(F(1), F(2), F(99), F(1), 1000)
    out["parasite_strong"] = parasite(h, F(3), F(1), F(1), 50)
    out["parasite_only"] = parasite(F(0), F(1), F(10), F(1), 100)
    out["cells_rescue"] = cells(F(1), F(2), [fr("1 9/10"), fr("1 1/10")])
    out["cells_too_even"] = cells(F(1), F(2), [fr("1 3/5"), fr("1 2/5")])
    out["cells_edge"] = cells(F(1), F(5, 3), [fr("1 3/4"), fr("1 1/4")])
    out["cells_unequal"] = cells(h, F(1), [fr("3 1/6"), fr("1 1"), fr("2 1/2")])
    out["price_rises"] = price([fr("1 4 4/5 3/4"), fr("1 1 1/5 1/10")])
    out["price_falls"] = price([fr("1 11/10 4/5 3/5"), fr("1 1 1/5 1/10")])
    out["founder_few"] = founder(F(1), F(2), 3, F(1, 10), F(1, 10))
    out["founder_many"] = founder(F(1), F(2), 20, h, F(1, 19))
    out["founder_edge"] = founder(F(1), F(2), 5, F(1, 4), F(1, 4))
    return out


# ------------------------------------------------------------------ tampered certificates
def put(path, value):
    """A change that overwrites one entry, addressed by keys and positions."""
    def change(c):
        at = c
        for p in path[:-1]:
            at = at[p]
        at[path[-1]] = value
    return change


def tampered(good):
    """(name, base, changes, expected tags). The tags are written down here, not computed."""
    plan = [
        ("extinction_entry", "extinction_pair", [put(["matrix", 0, 1], "-1/4")], ["entryNegative"]),
        ("extinction_weight", "extinction_one_way", [put(["weight", 1], 0)], ["weightNotPositive", "witnessFails"]),
        ("extinction_factor", "extinction_pair", [put(["factor"], 1)], ["factorRange"]),
        ("extinction_greedy", "extinction_hub", [put(["factor"], "1/2")], ["witnessFails"]),
        ("outbreak_entry", "outbreak_one_way", [put(["matrix", 1, 1], "-1/2")], ["entryNegative"]),
        ("outbreak_profile", "outbreak_pair", [put(["profile", 1], -1)], ["weightNegative"]),
        ("outbreak_zero", "outbreak_pair", [put(["profile"], [0, 0])], ["weightZero"]),
        ("outbreak_factor", "outbreak_hub", [put(["factor"], 1)], ["factorRange"]),
        ("outbreak_greedy", "outbreak_one_way", [put(["factor"], 4)], ["witnessFails"]),
        ("uniform_entry", "uniform_age", [put(["matrix", 0, 0], "-6/5")], ["entryNegative", "eigenFails"]),
        ("uniform_weight", "uniform_star", [put(["weight"], [0, 0, 0, 0])], ["weightNotPositive"]),
        ("uniform_vector", "uniform_hubs", [put(["weight", 0], 9)], ["eigenFails"]),
        ("uniform_threshold", "uniform_hubs", [put(["threshold"], "4/5")], ["thresholdMismatch"]),
        ("uniform_small", "uniform_star", [put(["matrix"], [[0, "1/3", "1/3", "1/3"], [1, 0, 0, 0], [1, 0, 0, 0],
                                                            [1, 0, 0, 0]]), put(["weight"], [1, "1/3", "1/3", "1/3"]),
                                           put(["number"], 1), put(["threshold"], 0)], ["noOutbreak"]),
        ("targeted_entry", "targeted_two_towns", [put(["matrix", 0, 1], "-1/10")],
         ["entryNegative", "minorantFails", "growthFails"]),
        ("targeted_size", "targeted_hubs", [put(["sizes", 1], 0)],
         ["sizeNotPositive", "dualFails", "uniformMismatch"]),
        ("targeted_cover", "targeted_hubs", [put(["cover", 0], "11/10"), put(["doses"], "11/10")],
         ["allocationRange"]),
        ("targeted_weight", "targeted_hubs", [put(["weight", 0], 0)], ["weightNotPositive", "witnessFails"]),
        ("targeted_too_few", "targeted_hubs", [put(["cover", 0], "9/10"), put(["doses"], "9/10")],
         ["witnessFails"]),
        ("targeted_minorant", "targeted_two_towns", [put(["minorants", 0, 1, 0], 4)],
         ["minorantFails", "dualFails", "floorMismatch"]),
        ("targeted_multiplier", "targeted_two_towns", [put(["minorants", 0, 0], "-2/3")],
         ["multiplierNegative", "floorMismatch"]),
        ("targeted_slack", "targeted_three", [put(["slack", 0], 0)], ["dualFails", "floorMismatch"]),
        ("targeted_growth", "targeted_hubs", [put(["growth"], 6)], ["growthFails", "uniformMismatch"]),
        ("targeted_profile", "targeted_hubs", [put(["profile"], [0, 0])], ["weightZero"]),
        ("targeted_doses", "targeted_hubs", [put(["doses"], "1/2")], ["doseMismatch"]),
        ("targeted_floor", "targeted_hubs", [put(["floor"], "19/20")], ["floorMismatch"]),
        ("targeted_uniform", "targeted_three", [put(["uniform"], 20)], ["uniformMismatch"]),
        ("targeted_wasteful", "targeted_hubs", [put(["cover", 1], 1), put(["doses"], "991/100")],
         ["notCheaper"]),
        ("star_rate", "star_mixed", [put(["toHub", 2], -1), put(["toLeaf", 2], -1)], ["rateNegative"]),
        ("star_size", "star_nine", [put(["sizes", 0], 0), put(["floor"], 0), put(["uniform"], 6)],
         ["sizeNotPositive"]),
        ("star_root", "star_mixed", [put(["root"], 3)], ["rootMismatch", "floorMismatch", "uniformMismatch"]),
        ("star_quiet", "star_mixed", [put(["root"], -2), put(["uniform"], "33/2")], ["noOutbreak"]),
        ("star_leaf", "star_nine", [put(["sizes", 4], "1/2"), put(["uniform"], "19/3")], ["multiplierFails"]),
        ("star_hub", "star_mixed", [put(["sizes", 0], 5), put(["floor"], "15/4"), put(["uniform"], "13/2")],
         ["hubTooLarge"]),
        ("star_floor", "star_nine", [put(["floor"], 1)], ["floorMismatch"]),
        ("star_uniform", "star_nine", [put(["uniform"], 7)], ["uniformMismatch"]),
        ("star_large_hub", "star_nine", [put(["sizes", 0], 100), put(["floor"], "800/9"), put(["uniform"], "218/3")],
         ["hubTooLarge", "notCheaper"]),
        ("sis_rate", "sis_endemic", [put(["transmission"], "3/2"), put(["ratio"], "15/2"),
                                     put(["level"], "13/15")], ["rateRange"]),
        ("sis_ratio", "sis_endemic", [put(["ratio"], 2)], ["ratioMismatch"]),
        ("sis_level", "sis_endemic", [put(["level"], "1/2")], ["levelMismatch"]),
        ("sis_verdict", "sis_critical", [put(["extinct"], False)], ["verdictMismatch"]),
        ("network_entry", "network_extinct", [put(["matrix", 0, 1], "-1/12")], ["entryNegative", "eigenFails"]),
        ("network_rate", "network_critical", [put(["recovery", 0], 1)], ["rateRange", "eigenFails"]),
        ("network_self", "network_critical", [put(["matrix"], [[0, "1/5"], ["1/4", 0]])], ["selfTransmission"]),
        ("network_weight", "network_critical", [put(["weight"], [0, 0])], ["weightNotPositive"]),
        ("network_number", "network_endemic", [put(["number"], 3)], ["eigenFails"]),
        ("network_verdict", "network_endemic", [put(["extinct"], True)], ["verdictMismatch"]),
        ("sir_rate", "sir_double", [put(["recovery"], 0)],
         ["rateRange", "crossingWrong", "peakBracket", "horizonShort", "finalBracket"]),
        ("sir_state", "sir_fast", [put(["infected"], "3/50")], ["stateRange", "crossingWrong", "peakBracket",
                                                               "finalBracket"]),
        ("sir_no_outbreak", "sir_double", [put(["transmission"], "1/5")],
         ["noOutbreak", "crossingWrong", "peakBracket", "finalBracket"]),
        ("sir_step", "sir_double", [put(["peakStep"], 18)], ["crossingWrong", "peakBracket"]),
        ("sir_peak", "sir_triple", [put(["peakHigh"], "3/10")], ["peakBracket"]),
        ("sir_horizon", "sir_triple", [put(["horizon"], 15)], ["horizonShort", "finalBracket"]),
        ("sir_final", "sir_double", [put(["finalHigh"], "1/2")], ["finalBracket"]),
        ("timing_rate", "timing_at_peak", [put(["recovery"], 0)],
         ["rateRange", "crossingWrong", "bestNotProved"]),
        ("timing_state", "timing_at_peak", [put(["susceptible"], 1)], ["stateRange", "bestNotProved"]),
        ("timing_keep", "timing_at_peak", [put(["keep"], 0)], ["keepRange", "rivalTooGood"]),
        ("timing_crossing", "timing_before_peak", [put(["peakStep"], 18)], ["crossingWrong"]),
        ("timing_level", "timing_at_peak", [put(["level"], "2/5")], ["bestNotProved"]),
        ("timing_rival", "timing_before_peak", [put(["best"], 19)], ["bestNotProved", "rivalTooGood"]),
        ("timing_too_early", "timing_at_peak", [put(["last"], 10)], ["lateTimings"]),
        ("master_fidelity", "master_edge", [put(["fidelity"], 1), put(["level"], 1), put(["persists"], True)],
         ["fidelityRange"]),
        ("master_fitness", "master_edge", [put(["other"], -1), put(["level"], "2/5"), put(["persists"], True)],
         ["fitnessOrder"]),
        ("master_level", "master_kept", [put(["level"], "1/2")], ["levelMismatch"]),
        ("master_verdict", "master_lost", [put(["persists"], True)], ["verdictMismatch"]),
        ("length_fidelity", "length_hundredth", [put(["fidelity"], 1)], ["fidelityRange", "ceilingTooLow"]),
        ("length_fitness", "length_hundredth", [put(["superiority"], 1), put(["longest"], 0)],
         ["fitnessOrder", "ceilingTooHigh"]),
        ("length_long", "length_hundredth", [put(["longest"], 230)], ["ceilingTooHigh"]),
        ("length_short", "length_thousandth", [put(["longest"], 2300)], ["ceilingTooLow"]),
        ("collapse_fidelity", "collapse_twenty", [put(["better"], "22/25"), put(["level"], None)],
         ["fidelityRange", "notAbove", "foldTooLarge"]),
        ("collapse_fitness", "collapse_twenty", [put(["other"], 0), put(["level"], None)],
         ["fitnessOrder", "notBeyond", "envelopeFails"]),
        ("collapse_too_mild", "collapse_twenty", [put(["worse"], "17/19")], ["notBeyond", "envelopeFails"]),
        ("collapse_level", "collapse_twenty", [put(["level"], "1/40")], ["levelMismatch"]),
        ("collapse_profile", "collapse_twenty", [put(["profile", 5], 0)], ["profileNotPositive", "envelopeFails"]),
        ("collapse_envelope", "collapse_forty", [put(["profile", 0], "1/2000000")], ["envelopeFails"]),
        ("collapse_fold", "collapse_forty", [put(["fold"], 50000)], ["foldTooLarge"]),
        ("raf_empty", "raf_ring", [put(["maximal"], [])], ["emptyClaim", "maximalMismatch"]),
        ("raf_index", "raf_ring", [put(["maximal"], [0, 1, 5])], ["indexRange", "maximalMismatch"]),
        ("raf_extra", "raf_ring", [put(["maximal"], [0, 1, 2, 3])], ["maximalMismatch"]),
        ("raf_partial", "raf_two_loops", [put(["maximal"], [0, 1])], ["maximalMismatch"]),
        ("raf_food", "raf_ring", [put(["food"], [0])], ["maximalMismatch"]),
        ("obstruction_open", "obstruction_ring", [put(["stages", 0], [0, 1, 2, 3])], ["stageNotClosed"]),
        ("obstruction_partial", "obstruction_ring", [put(["stages"], [[0, 1, 2, 3, 4]])], ["notPeeled"]),
        ("obstruction_real_raf", "obstruction_ring", [put(["reactions", 2, 2], [3])], ["stageNotClosed"]),
        ("parasite_order", "parasite_only", [put(["host"], 1), put(["bound"], "1/10")], ["benefitOrder"]),
        ("parasite_population", "parasite_only", [put(["parasites"], 0), put(["bound"], 0)], ["populationRange"]),
        ("parasite_bound", "parasite_rare", [put(["bound"], 6)], ["boundMismatch"]),
        ("cells_order", "cells_edge", [put(["parasite"], 1), put(["after"], None), put(["threshold"], 0),
                                       put(["covariance"], None), put(["loss"], None), put(["rises"], True)],
         ["benefitOrder"]),
        ("cells_range", "cells_rescue", [put(["groups", 0, 1], "11/10")],
         ["cellRange", "meanMismatch", "nextMismatch", "varianceMismatch", "covarianceMismatch", "lossMismatch"]),
        ("cells_mean", "cells_rescue", [put(["before"], "3/5")], ["meanMismatch", "thresholdMismatch"]),
        ("cells_pool", "cells_rescue", [put(["groups"], [[1, 1], [2, 1]]), put(["before"], 1), put(["after"], 1),
                                        put(["spread"], 0), put(["threshold"], 0), put(["covariance"], 0),
                                        put(["loss"], 0), put(["rises"], False)], ["poolRange"]),
        ("cells_next", "cells_rescue", [put(["after"], "3/5")], ["nextMismatch"]),
        ("cells_spread", "cells_too_even", [put(["spread"], "1/20")], ["varianceMismatch"]),
        ("cells_threshold", "cells_too_even", [put(["threshold"], "1/50")], ["thresholdMismatch"]),
        ("cells_covariance", "cells_rescue", [put(["covariance"], "1/2")], ["covarianceMismatch"]),
        ("cells_loss", "cells_rescue", [put(["loss"], 0)], ["lossMismatch"]),
        ("cells_verdict", "cells_edge", [put(["rises"], True)], ["verdictMismatch"]),
        ("price_range", "price_rises", [put(["groups", 0, 0], -1)],
         ["cellRange", "meanMismatch", "nextMismatch", "covarianceMismatch", "lossMismatch"]),
        ("price_before", "price_rises", [put(["before"], "2/5")], ["meanMismatch"]),
        ("price_after", "price_rises", [put(["after"], "1/2")], ["nextMismatch"]),
        ("price_covariance", "price_falls", [put(["covariance"], "1/5")], ["covarianceMismatch", "verdictMismatch"]),
        ("price_loss", "price_falls", [put(["loss"], "1/100")], ["lossMismatch", "verdictMismatch"]),
        ("price_verdict", "price_falls", [put(["rises"], True)], ["verdictMismatch"]),
        ("founder_order", "founder_few", [put(["host"], 2), put(["next"], None)], ["benefitOrder"]),
        ("founder_none", "founder_few", [put(["founders"], 0)], ["founderRange", "nextMismatch"]),
        ("founder_pool", "founder_few", [put(["pool"], 1), put(["next"], 1), put(["rises"], False)], ["poolRange"]),
        ("founder_next", "founder_few", [put(["next"], "1/5")], ["nextMismatch"]),
        ("founder_verdict", "founder_edge", [put(["rises"], True)], ["verdictMismatch"]),
        ("founder_floor", "founder_many", [put(["floor"], "1/10")], ["floorFails"]),
    ]
    out = []
    for name, base, changes, expected in plan:
        c = copy.deepcopy(good[base])
        for change in changes:
            change(c)
        recompute(c)
        out.append({"name": name, "base": base, "expected": expected, "certificate": c})
    return out


def recompute(c):
    """Fields set to None are filled with the value that fits the other changes."""
    q = {k: F(v) for k, v in c.items() if isinstance(v, (int, str)) and k != "kind" and type(v) is not bool}
    for key in [k for k, v in c.items() if v is None]:
        if c["kind"] == "collapse":
            value = (q["better"] ** c["length"] * q["master"] - q["other"]) / (q["master"] - q["other"])
        elif c["kind"] == "founder":
            value = founder_next(q["host"], q["parasite"], c["founders"], q["pool"])
        else:
            groups = [(F(n), F(p)) for n, p in c["groups"]]
            value = F(cells(q["host"], q["parasite"], groups)[key])
        c[key] = enc(value)


# ------------------------------------------------------------------ malformed inputs
def malformed(good):
    base = good["sis_endemic"]
    text = json.dumps(base)

    def edit(name, *changes):
        c = copy.deepcopy(good[name])
        for change in changes:
            change(c)
        return json.dumps(c)

    def without(name, field):
        return json.dumps({k: v for k, v in good[name].items() if k != field})

    rows = [
        ("not_json", "notJson", text[:-1]),
        ("empty_text", "notJson", ""),
        ("deep_nesting", "notJson", "[" * 100000),
        ("top_level_list", "notObject", "[" + text + "]"),
        ("duplicate_key", "duplicateKey", text[:-1] + ', "ratio": "5/2"}'),
        ("kind_missing", "unknownKind", without("sis_endemic", "kind")),
        ("kind_unknown", "unknownKind", edit("sis_endemic", put(["kind"], "sird"))),
        ("kind_number", "unknownKind", edit("sis_endemic", put(["kind"], 3))),
        ("field_missing", "missingField", without("sis_endemic", "level")),
        ("field_extra", "unknownField", edit("sis_endemic", put(["note"], 1))),
        ("decimal", "floatNumber", text.replace('"1/2"', "0.5")),
        ("not_a_number", "floatNumber", text.replace('"1/2"', "NaN")),
        ("infinite", "floatNumber", text.replace('"1/2"', "Infinity")),
        ("exponent", "floatNumber", text.replace('"1/2"', "1e0")),
        ("decimal_string", "badRational", edit("sis_endemic", put(["transmission"], "0.5"))),
        ("zero_denominator", "badRational", edit("sis_endemic", put(["transmission"], "1/0"))),
        ("spaces", "badRational", edit("sis_endemic", put(["transmission"], " 1/2"))),
        ("other_digits", "badRational", edit("sis_endemic", put(["transmission"], "\u0661/2"))),
        ("truth_as_number", "badRational", edit("sis_endemic", put(["transmission"], True))),
        ("null_number", "badRational", edit("sis_endemic", put(["transmission"], None))),
        ("not_reduced", "notReduced", edit("sis_endemic", put(["transmission"], "2/4"))),
        ("whole_as_fraction", "notReduced", edit("sis_endemic", put(["transmission"], "1/1"))),
        ("negative_step", "badNatural", edit("sir_double", put(["peakStep"], -1))),
        ("fraction_step", "badNatural", edit("sir_double", put(["horizon"], "121/2"))),
        ("huge_step", "tooLarge", edit("sir_double", put(["horizon"], 10 ** 5))),
        ("huge_integer", "tooLarge", edit("sis_endemic", put(["ratio"], 0)).replace('"ratio": 0', '"ratio": ' + "9" * 5000)),
        ("huge_exponent", "tooLarge", edit("master_kept", put(["length"], 10 ** 9))),
        ("number_as_truth", "badBoolean", edit("sis_endemic", put(["extinct"], 0))),
        ("matrix_not_square", "badShape", edit("extinction_pair", put(["matrix", 1], ["1/5"]))),
        ("matrix_empty", "badShape", edit("extinction_pair", put(["matrix"], []), put(["weight"], []))),
        ("vector_too_short", "badShape", edit("extinction_pair", put(["weight"], [1]))),
        ("vector_as_object", "badShape", edit("extinction_pair", put(["weight"], {"0": 1, "1": 1}))),
        ("star_shape", "badShape", edit("star_mixed", put(["sizes"], [3, 2, 1]))),
        ("reaction_shape", "badShape", edit("raf_ring", put(["reactions", 0], [[0, 1], [2]]))),
        ("cell_shape", "badShape", edit("cells_rescue", put(["groups", 0], [1]))),
        ("molecule_name", "badNatural", edit("raf_ring", put(["food", 0], "water"))),
    ]
    return [{"name": n, "expected": [e], "text": t} for n, e, t in rows]


# ------------------------------------------------------------------ Lean suite
def lean_rat(x):
    return str(x) if isinstance(x, int) else x


def lean_row(x):
    return "#v[" + ", ".join(lean_rat(v) for v in x) + "]"


def lean_list(x, item):
    return "[" + ", ".join(item(v) for v in x) + "]"


def lean_naturals(x):
    return lean_list(x, str)


def lean_table(x):
    return "#v[" + ", ".join(lean_row(r) for r in x) + "]"


LEAN_FIELD = {
    "matrix": lean_table,
    "minorants": lambda x: lean_list(x, lambda m: f"({lean_rat(m[0])}, {lean_row(m[1])}, {lean_row(m[2])})"),
    "food": lean_naturals, "maximal": lean_naturals,
    "stages": lambda x: lean_list(x, lean_naturals),
    "reactions": lambda x: lean_list(x, lambda r: "\u27e8" + ", ".join(lean_naturals(p) for p in r) + "\u27e9"),
}
FILES = {
    "Contact": ("extinction", "outbreak", "uniform", "targeted", "star"),
    "Epidemic": ("sis", "network", "sir", "timing"),
    "Selection": ("master", "length", "collapse"),
    "Cooperation": ("raf", "obstruction", "parasite", "cells", "price", "founder"),
}


def lean_value(kind, field, x):
    if field == "groups":
        left, right = ("(", ")") if kind == "cells" else ("\u27e8", "\u27e9")
        return lean_list(x, lambda g: left + ", ".join(lean_rat(v) for v in g) + right)
    if field == "profile" and kind == "collapse":
        return lean_list(x, lean_rat)
    if field in LEAN_FIELD:
        return LEAN_FIELD[field](x)
    if isinstance(x, list):
        return lean_row(x)
    if isinstance(x, bool):
        return "true" if x else "false"
    return lean_rat(x)


def lean_definition(name, c):
    kind = c["kind"]
    size = f" {len(c['matrix'])}" if "matrix" in c else f" {len(c['toHub'])}" if kind == "star" else ""
    fields = ",\n   ".join(lean_value(kind, f, c[f]) for f in CK.KINDS[kind][1])
    return f"def {name} : {kind.capitalize()}Cert{size} :=\n  \u27e8{fields}\u27e9\n"


def lean_suite(good, bad):
    files = {}
    for file, kinds in FILES.items():
        lines = ["import BioThreshold.Checker",
                 "/- Written by verify_bio_threshold.py. The kernel recomputes every verdict. -/",
                 "namespace BioThreshold.Suite", "", "/-! ### Genuine certificates -/", ""]
        for name, c in good.items():
            if c["kind"] in kinds:
                lines += [lean_definition(name, c)
                          + f"theorem {name}_verdict : {name}.faults = [] := by decide +kernel\n"
                          + f"theorem {name}_claim : {name}.Claim := {name}.sound {name}_verdict\n"]
        lines += ["/-! ### Tampered certificates -/", ""]
        for item in bad:
            c, name = item["certificate"], "bad_" + item["name"]
            if c["kind"] in kinds:
                found = ", ".join("." + t for t in item["expected"])
                lines += [lean_definition(name, c)
                          + f"theorem {name}_verdict : {name}.faults = [{found}] := by decide +kernel\n"]
        lines += ["end BioThreshold.Suite", ""]
        files[file] = "\n".join(lines)
    return files


# ------------------------------------------------------------------ independent exhaustive checks
def subcritical(k):
    """Decide by elimination of one group at a time, without the checker and without eigenvalues."""
    k = [list(r) for r in k]
    while k:
        a = k[0][0]
        if a >= 1:
            return False
        k = [[k[i][j] + k[i][0] * k[0][j] / (1 - a) for j in range(1, len(k))] for i in range(1, len(k))]
    return True


def grid(steps):
    return [F(i, steps) for i in range(steps + 1)]


def scan_contacts():
    """Every allocation on a grid: exact laws for mixing and star networks, floors, and extinction."""
    n = 0
    a, b, k = mixing(fr("1 4 15"), fr("12 5 1"), F(3, 5))
    g = [x * y for x, y in zip(a, b)]
    f, h = fr("2 1/2 1"), fr("1 2 1")
    hub = [[F(0)] + f] + [[x, F(0), F(0), F(0)] for x in h]
    sizes = fr("3 2 1 5")
    for p in itertools.product(grid(10), repeat=3):
        left = [[(1 - q) * x for x in r] for q, r in zip(p, k)]
        ok = subcritical(left)
        require(ok == (sum(q * x for q, x in zip(p, g)) > sum(g) - 1), "mixing law")
        if ok:
            require(sum(x * q for x, q in zip(fr("1 4 15"), p)) > 4 * (sum(g) - 1 - g[0]) / g[1] + 1,
                    "three-group floor")
        n += 1
    for p in itertools.product(grid(6), repeat=4):
        left = [[(1 - q) * x for x in r] for q, r in zip(p, hub)]
        ok = subcritical(left)
        require(ok == ((1 - p[0]) * sum((1 - q) * x * y for q, x, y in zip(p[1:], f, h)) < 1), "star law")
        if ok:
            require(sum(x * q for x, q in zip(sizes, p)) > F(9, 4), "star floor")
        n += 1
    # the elimination test agrees with a long exact iteration
    for entries in itertools.product((F(0), F(1, 3), F(2, 3), F(1)), repeat=4):
        m = [list(entries[:2]), list(entries[2:])]
        x = [F(1), F(1)]
        for _ in range(40):
            x = right_step(m, x)
        ok = subcritical(m)
        require(ok == (x[0] + x[1] < F(1, 2)), "elimination against iteration")
        n += 1
    return n


def scan_epidemics():
    """Exact runs: conservation, both potentials, the overshoot margin, and the error recursion."""
    n = 0
    for b, g, i in itertools.product((F(1, 2), F(4, 5), F(1)), (F(1, 5), F(2, 5), F(1)), (F(1, 10), F(1, 2))):
        s, x, r, h = 1 - i, i, F(0), g / b
        start, most, first, low = s, x, x, s
        for _ in range(9):
            s2, x2, r2 = s - b * s * x, x + b * s * x - g * x, r + g * x
            require(s2 + x2 + r2 == 1 and min(s2, x2, r2) >= 0 and s2 < s, "conservation")
            require(x2 + (s2 - h) ** 2 / (2 * s2) >= x + (s - h) ** 2 / (2 * s), "lower potential")
            require(x2 + (s2 - h) ** 2 / (2 * h) <= x + (s - h) ** 2 / (2 * h) + (s - s2) ** 2 / (2 * h),
                    "upper potential")
            require((x2 >= x) == (s >= h) or x2 == x, "peak at the herd-immunity level")
            s, x, r = s2, x2, r2
            most, low = max(most, x), min(low, s)
            require(x + (s - h) ** 2 / (2 * h) <= first + (start - h) ** 2 / (2 * h)
                    + b * start * most / (2 * h) * (start - s), "upper bracket")
            n += 5
    for b, g, x in itertools.product(grid(6)[1:], grid(6)[1:], grid(12)[1:]):
        y = (1 - g) * x + b * (1 - x) * x
        require(0 <= y <= 1 and y - (1 - g / b) == (x - (1 - g / b)) * (1 - b * x), "endemic recursion")
        n += 1
    return n


def scan_selection():
    """Shell model against all sequences, the sequence-length ceiling, and the two-class recursion."""
    n = 0
    for sites, q in itertools.product(range(1, 6), (F(1, 2), F(9, 10), F(3, 4))):
        columns = CK.shell_columns(q, sites, sites + 1)
        for s in itertools.product((0, 1), repeat=sites):
            law = [F(0)] * (sites + 1)
            for t in itertools.product((0, 1), repeat=sites):
                chance = F(1)
                for x, y in zip(s, t):
                    chance *= q if x == y else 1 - q
                law[sum(t)] += chance
            require(law == columns[sum(s)], "lumping")
            n += 1
        back = max(columns[s][0] for s in range(1, sites + 1))
        require(back == (1 - q) * q ** (sites - 1), "largest back mutation")
        n += 1
    for q, s in itertools.product((F(1, 2), F(9, 10), F(19, 20), F(99, 100)), (F(3, 2), F(2), F(10), F(50))):
        top = ceiling(q, s)
        for sites in range(top + 20):
            require((s * q ** sites > 1) == (sites <= top), "length ceiling")
            n += 1
        require(top * (1 - q) / q < s - 1, "length bound without logarithms")
    for copies, high, x in itertools.product(grid(8)[1:], (F(2), F(5)), grid(8)[1:]):
        level = (copies * high - 1) / (high - 1)
        mean = high * x + 1 - x
        require(copies * high * x / mean - level == (x - level) / mean, "master recursion")
        n += 1
    # an exact shell run beyond the threshold ends below the certified profile
    x = [F(1)] + [F(0)] * 12
    columns = CK.shell_columns(F(4, 5), 12, 13)
    for _ in range(60):
        y = [sum(columns[s][k] * (4 * x[s] if s == 0 else x[s]) for s in range(13)) for k in range(13)]
        whole = sum(y)
        x = [rounded(v / whole, 25, False) for v in y]
    require(x[0] ** 2 * 3 <= F(1, 5) * F(4, 5) ** 11, "collapse bound")
    return n + 1


def scan_networks():
    """All subsets of small random catalytic networks, by brute force."""
    n, seed, nonempty = 0, 20241, 0

    def draw(k):
        nonlocal seed
        seed = (seed * 1103515245 + 12345) % 2 ** 31
        return (seed >> 8) % k

    def self_sustaining(food, chosen):
        have = set(food)
        while True:
            new = {m for r in chosen if set(r[0]) <= have for m in r[1]} - have
            if not new:
                return all(set(r[0]) <= have and set(r[2]) & have for r in chosen)
            have |= new

    for _ in range(400):
        reactions = [[[draw(6) for _ in range(1 + draw(2))], [draw(6)], [draw(6)]] for _ in range(5)]
        union = set()
        for mask in range(1, 32):
            chosen = [r for i, r in enumerate(reactions) if mask >> i & 1]
            if self_sustaining([0, 1], chosen):
                union |= {i for i in range(5) if mask >> i & 1}
            n += 1
        require([reactions[i] for i in sorted(union)] == CK.max_raf([0, 1], reactions), "largest subset")
        nonempty += bool(union)
    require(100 < nonempty < 300, "both outcomes are common")
    return n


def scan_cooperation():
    """Variance threshold, founder threshold and parasite gain on grids."""
    n = 0
    rises = set()
    for a, b in ((F(1), F(2)), (F(1, 2), F(3)), (F(0), F(1)), (F(2), F(9, 4))):
        for p, q, size in itertools.product(grid(8), grid(8), (F(1), F(3))):
            w = [1 + x * (a * x + b * (1 - x)) for x in (p, q)]
            before = (p + size * q) / (1 + size)
            if not 0 < before < 1:
                continue
            after = (p * (1 + a * p) + size * q * (1 + a * q)) / (w[0] + size * w[1])
            spread = (p * p + size * q * q) / (1 + size) - before ** 2
            threshold = (b - a) * before ** 2 * (1 - before) / (a * (1 - before) + b * before)
            require((after > before) == (spread > threshold), "variance threshold")
            rises.add(after > before)
            n += 1
        for founders, p in itertools.product(range(1, 9), grid(12)[1:-1]):
            after = founder_next(a, b, founders, p)
            require((after > p) == ((founders - 1) * (b - a) * p < a), "founder threshold")
            require((after == p) == ((founders - 1) * (b - a) * p == a), "founder edge")
            n += 2
        x, y = F(3), F(1)
        for _ in range(6):
            c = x / (x + y)
            x2, y2 = x * (1 + a * c), y * (1 + b * c)
            require(y2 / x2 > y / x, "parasite gain")
            x, y = x2, y2
            n += 1
    require(rises == {True, False}, "both sides of the variance threshold occur")
    return n


# ------------------------------------------------------------------ run
def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


def run():
    for name in ("bio_threshold_cert_checker.py", "verify_bio_threshold.py"):
        tree = ast.parse((HERE / name).read_text(encoding="utf-8"))
        require(not any(isinstance(node, ast.Assert) for node in ast.walk(tree)), "assert statement in " + name)
        require(not any(isinstance(node, ast.Constant) and isinstance(node.value, float)
                        for node in ast.walk(tree)), "decimal number in " + name)
    good = genuine()
    bad = tampered(good)
    broken = malformed(good)
    for name, c in good.items():
        got = CK.verdict(json.dumps(c))
        require(got == ("accepted", []), f"{name}: {got}")
    seen, alone = {}, set()
    for item in bad:
        got = CK.verdict(json.dumps(item["certificate"]))
        require(got == ("rejected", item["expected"]), f"{item['name']}: {got}")
        kind = item["certificate"]["kind"]
        seen.setdefault(kind, set()).update(item["expected"])
        if len(item["expected"]) == 1:
            alone.add((kind, item["expected"][0]))
    for item in broken:
        got = CK.verdict(item["text"])
        require(got == ("refused", item["expected"]), f"{item['name']}: {got}")
    for kind in CK.KINDS:
        declared = declared_tags(kind)
        require(declared == seen[kind], f"tags of {kind} not all exercised: {declared ^ seen[kind]}")
    pairs = sum(len(v) for v in seen.values())
    scans = {"contacts": scan_contacts(), "epidemics": scan_epidemics(), "selection": scan_selection(),
             "networks": scan_networks(), "cooperation": scan_cooperation()}
    suite = {"format": "bio-threshold-certificates",
             "genuine": [{"name": n, "certificate": c} for n, c in good.items()],
             "tampered": bad, "malformed": broken}
    stored = json.dumps(suite, indent=1, ensure_ascii=True) + "\n"
    lean = lean_suite(good, bad)
    summary = {
        "kinds": len(CK.KINDS), "genuine_accepted": len(good), "tampered_rejected": len(bad),
        "malformed_refused": len(broken),
        "fault_tags": len(set().union(*seen.values())), "kind_tag_pairs": pairs, "pairs_seen_alone": len(alone),
        "refusal_reasons": len({r["expected"][0] for r in broken}),
        "exhaustive_checks": scans, "exhaustive_total": sum(scans.values()),
        "headline": headline(good),
        "certificates_sha256": digest(stored),
        "lean_suite_sha256": {k: digest(v) for k, v in lean.items()},
    }
    return summary, stored, lean


def declared_tags(kind):
    """String constants that stand second in a pair inside the function that checks this kind."""
    tree = ast.parse((HERE / "bio_threshold_cert_checker.py").read_text(encoding="utf-8"))
    body = {node.name: node for node in tree.body if isinstance(node, ast.FunctionDef)}[kind]
    found = {node.elts[1].value for node in ast.walk(body) if isinstance(node, ast.Tuple)
             and len(node.elts) == 2 and isinstance(node.elts[1], ast.Constant)
             and isinstance(node.elts[1].value, str)}
    return found | ({"rateRange", "stateRange", "crossingWrong"} if kind in ("sir", "timing") else set())


def headline(good):
    """The numbers quoted in the prose files."""
    keep = {
        "targeted_hubs": ("doses", "floor", "uniform"), "star_nine": ("floor", "uniform"),
        "uniform_hubs": ("number", "threshold"), "sis_endemic": ("level",),
        "sir_double": ("peakStep", "peakLow", "peakHigh", "finalLow", "finalHigh"),
        "timing_at_peak": ("peakStep", "best", "level"), "timing_before_peak": ("peakStep", "best", "level"),
        "timing_slow": ("peakStep", "best", "level"),
        "collapse_forty": ("better", "worse", "fold"), "length_hundredth": ("longest",),
        "length_twentieth": ("longest",), "cells_rescue": ("before", "after", "spread", "threshold"),
        "cells_too_even": ("before", "after", "spread", "threshold"),
        "cells_edge": ("before", "after", "spread", "threshold"),
        "founder_few": ("pool", "next"), "founder_many": ("pool", "next"),
        "parasite_rare": ("steps", "bound"),
    }
    return {name: {f: good[name][f] for f in fields} for name, fields in keep.items()}


def show(summary):
    return json.dumps(summary, indent=1, sort_keys=True) + "\n"


def main(argv):
    if argv[1:] not in ([], ["--write"], ["--core"]):
        print("usage: verify_bio_threshold.py [--write]")
        return 2
    summary, stored, lean = run()
    text = show(summary)
    if argv[1:] == ["--core"]:
        sys.stdout.write(text)
        return 0
    if argv[1:] == ["--write"]:
        SUITE.mkdir(parents=True, exist_ok=True)
        (HERE / "certificates.json").write_text(stored, encoding="utf-8")
        for file, body in lean.items():
            (SUITE / f"{file}.lean").write_text(body, encoding="utf-8")
        modes = {}
        for mode in MODES:
            done = subprocess.run([sys.executable, *mode, str(Path(__file__).resolve()), "--core"],
                                  capture_output=True, check=False)
            require(done.returncode == 0 and done.stderr == b"" and done.stdout == text.encode(),
                    "interpreter modes disagree: " + " ".join(mode))
            modes["python3 " + " ".join(mode)] = {"exit": 0, "stderr_bytes": 0, "stdout_sha256": digest(text)}
        receipt = {"summary": summary, "modes": modes, "modes_identical": True}
        (HERE / "receipt.json").write_text(show(receipt), encoding="utf-8")
        sys.stdout.write(text)
        return 0
    receipt = CK.parse((HERE / "receipt.json").read_text(encoding="utf-8"))
    require(receipt["summary"] == summary, "receipt.json differs from this run")
    require(all(m["stdout_sha256"] == digest(text) for m in receipt["modes"].values()), "stored digest differs")
    require((HERE / "certificates.json").read_text(encoding="utf-8") == stored, "certificates.json differs")
    for file, body in lean.items():
        require((SUITE / f"{file}.lean").read_text(encoding="utf-8") == body, f"Suite/{file}.lean differs")
    sys.stdout.write(text)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
