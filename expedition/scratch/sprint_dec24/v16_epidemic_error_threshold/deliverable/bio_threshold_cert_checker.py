"""Exact checker for epidemic, mutation, catalysis and cooperation certificates.

A certificate is a JSON object with a "kind" and the fields of that kind. Numbers are JSON integers or
strings "p/q" in lowest terms. The checker answers in one of three ways:

  accepted   no fault was found, so the claim of that kind holds
  rejected   a list of fault tags, in a fixed order
  refused    the input does not fit the format; nothing was evaluated

The tags and their order are the same as in lean/BioThreshold/Checker.lean, where acceptance is proved
to imply the claim.

  python3 -I -B bio_threshold_cert_checker.py certificates.json
"""
import json
import re
import sys
from fractions import Fraction as F
from math import gcd

MAX_DIGITS = 4000      # digits in one integer
MAX_NATURAL = 100000   # exponents, steps, indices
MAX_STEPS = 400        # evaluated epidemic steps
MAX_GROUPS = 64        # vector length
MAX_ITEMS = 4000       # list length
MAX_LENGTH = 200       # sites in a shell model
RATIONAL = re.compile(r"(-?(?:0|[1-9][0-9]*))/([1-9][0-9]*)")


class Refused(Exception):
    """The input does not fit the format. The first argument is a reason code."""


# ------------------------------------------------------------------ reading
def no_duplicates(pairs):
    out = {}
    for key, value in pairs:
        if key in out:
            raise Refused("duplicateKey")
        out[key] = value
    return out


def bad_number(_):
    raise Refused("floatNumber")


def read_integer(text):
    if len(text) > MAX_DIGITS:
        raise Refused("tooLarge")
    return int(text)


def parse(text):
    """Read JSON strictly: no duplicate keys, no decimal numbers, no special constants."""
    try:
        return json.loads(text, object_pairs_hook=no_duplicates, parse_float=bad_number,
                          parse_constant=bad_number, parse_int=read_integer)
    except (ValueError, RecursionError):
        raise Refused("notJson") from None


def rational(x):
    if type(x) is int:
        return F(x)
    if type(x) is not str:
        raise Refused("badRational")
    if len(x) > 2 * MAX_DIGITS:
        raise Refused("tooLarge")
    match = RATIONAL.fullmatch(x)
    if match is None or not x.isascii():
        raise Refused("badRational")
    p, q = int(match[1]), int(match[2])
    if q == 1 or gcd(p, q) != 1:
        raise Refused("notReduced")
    return F(p, q)


def natural(x):
    if type(x) is not int or x < 0:
        raise Refused("badNatural")
    if x > MAX_NATURAL:
        raise Refused("tooLarge")
    return x


def boolean(x):
    if type(x) is not bool:
        raise Refused("badBoolean")
    return x


def listing(item, limit=MAX_ITEMS):
    def read(x):
        if type(x) is not list:
            raise Refused("badShape")
        if len(x) > limit:
            raise Refused("tooLarge")
        return [item(v) for v in x]
    return read


def fixed(*items):
    def read(x):
        if type(x) is not list or len(x) != len(items):
            raise Refused("badShape")
        return [item(v) for item, v in zip(items, x)]
    return read


row = listing(rational, MAX_GROUPS)
table = listing(row, MAX_GROUPS)
molecules = listing(natural)


def shape(ok):
    if not ok:
        raise Refused("badShape")


# ------------------------------------------------------------------ exact arithmetic
ZERO, ONE = F(0), F(1)


def div(a, b):
    """Division with x / 0 = 0, as in the formal library."""
    return a / b if b else ZERO


def total(values):
    return sum(values, ZERO)


def dot(u, v):
    return total(a * b for a, b in zip(u, v))


def mat_vec(m, x):
    return [dot(r, x) for r in m]


def vec_mat(v, m):
    return [total(v[i] * m[i][j] for i in range(len(m))) for j in range(len(m))]


def nonneg(m):
    return all(x >= 0 for r in m for x in r)


def treat(p, m):
    return [[(1 - q) * x for x in r] for q, r in zip(p, m)]


def tags(*checks):
    return [name for ok, name in checks if not ok]


# ------------------------------------------------------------------ contact networks
def extinction(c):
    k, v, g = c["matrix"], c["weight"], c["factor"]
    return tags((nonneg(k), "entryNegative"),
                (all(x > 0 for x in v), "weightNotPositive"),
                (0 <= g < 1, "factorRange"),
                (all(a <= g * b for a, b in zip(vec_mat(v, k), v)), "witnessFails"))


def outbreak(c):
    k, w, g = c["matrix"], c["profile"], c["factor"]
    return tags((nonneg(k), "entryNegative"),
                (all(x >= 0 for x in w), "weightNegative"),
                (any(x > 0 for x in w), "weightZero"),
                (g > 1, "factorRange"),
                (all(g * a <= b for a, b in zip(w, mat_vec(k, w))), "witnessFails"))


def uniform(c):
    k, v, r = c["matrix"], c["weight"], c["number"]
    return tags((nonneg(k), "entryNegative"),
                (len(v) > 0 and all(x > 0 for x in v), "weightNotPositive"),
                (all(a == r * b for a, b in zip(vec_mat(v, k), v)), "eigenFails"),
                (r > 1, "noOutbreak"),
                (1 - div(ONE, r) == c["threshold"], "thresholdMismatch"))


def targeted(c):
    k, size, p, v, w, g = (c[f] for f in ("matrix", "sizes", "cover", "weight", "profile", "growth"))
    n, pairs, slack = range(len(k)), c["minorants"], c["slack"]
    product = [[a[i] * b[i] for i in n] for _, a, b in pairs]
    return tags((nonneg(k), "entryNegative"),
                (all(x > 0 for x in size), "sizeNotPositive"),
                (all(0 <= x <= 1 for x in p), "allocationRange"),
                (all(x > 0 for x in v), "weightNotPositive"),
                (all(a < b for a, b in zip(vec_mat(v, treat(p, k)), v)), "witnessFails"),
                (all(a[i] >= 0 and b[i] >= 0 and all(a[i] * b[j] <= k[i][j] for j in n)
                     for _, a, b in pairs for i in n), "minorantFails"),
                (all(y >= 0 for y, _, _ in pairs) and all(x >= 0 for x in slack), "multiplierNegative"),
                (all(total(y * g_[i] for (y, _, _), g_ in zip(pairs, product)) <= size[i] + slack[i]
                     for i in n), "dualFails"),
                (all(x >= 0 for x in w) and g > 1 and all(g * a <= b for a, b in zip(w, mat_vec(k, w))),
                 "growthFails"),
                (any(x > 0 for x in w), "weightZero"),
                (dot(size, p) == c["doses"], "doseMismatch"),
                (total(y * (total(g_) - 1) for (y, _, _), g_ in zip(pairs, product)) - total(slack)
                 == c["floor"], "floorMismatch"),
                (total(size) * (1 - div(ONE, g)) == c["uniform"], "uniformMismatch"),
                (c["doses"] < c["uniform"], "notCheaper"))


def star(c):
    f, h, size, y, r = (c[x] for x in ("toHub", "toLeaf", "sizes", "multiplier", "root"))
    product = [a * b for a, b in zip(f, h)]
    return tags((all(x >= 0 for x in f + h), "rateNegative"),
                (all(x > 0 for x in size), "sizeNotPositive"),
                (total(product) == r * r, "rootMismatch"),
                (r > 1, "noOutbreak"),
                (all(y * s <= leaf for s, leaf in zip(product, size[1:])), "multiplierFails"),
                (size[0] <= y * (r * r), "hubTooLarge"),
                (size[0] * (1 - div(ONE, r * r)) == c["floor"], "floorMismatch"),
                (total(size) * (1 - div(ONE, r)) == c["uniform"], "uniformMismatch"),
                (c["floor"] < c["uniform"], "notCheaper"))


# ------------------------------------------------------------------ epidemics
def sis(c):
    b, g = c["transmission"], c["recovery"]
    return tags((0 <= b <= 1 and 0 < g <= 1, "rateRange"),
                (div(b, g) == c["ratio"], "ratioMismatch"),
                ((ZERO if b <= g else 1 - div(g, b)) == c["level"], "levelMismatch"),
                ((c["ratio"] <= 1) == c["extinct"], "verdictMismatch"))


def network(c):
    m, g, v, r = c["matrix"], c["recovery"], c["weight"], c["number"]
    n = range(len(m))
    k = [[div(m[i][j], g[j]) for j in n] for i in n]
    return tags((nonneg(m), "entryNegative"),
                (all(g[i] > 0 and g[i] + total(m[i]) <= 1 for i in n), "rateRange"),
                (all(m[i][i] > 0 for i in n), "selfTransmission"),
                (len(v) > 0 and all(x > 0 for x in v), "weightNotPositive"),
                (all(a == r * b for a, b in zip(vec_mat(v, k), v)), "eigenFails"),
                ((r <= 1) == c["extinct"], "verdictMismatch"))


class Run:
    """Brackets (sl, su, il, iu) of a run, rounded outward to a fixed number of decimals."""

    def __init__(self, c):
        self.b, self.g, self.scale = c["transmission"], c["recovery"], 10 ** c["digits"]
        self.herd = div(self.g, self.b)
        s, i = c["susceptible"], c["infected"]
        self.trace = [(s, s, i, i)]

    def down(self, x):
        return F((x * self.scale).__floor__(), self.scale)

    def up(self, x):
        return F((x * self.scale).__ceil__(), self.scale)

    def step(self, box):
        sl, su, il, iu = box
        b, g = self.b, self.g
        return (max(ZERO, self.down(sl * (1 - b * iu))), self.up(su * (1 - b * il)),
                max(ZERO, self.down(il * (1 - g + b * sl))), min(ONE, self.up(iu * (1 - g + b * su))))

    def at(self, t):
        while len(self.trace) <= t:
            self.trace.append(self.step(self.trace[-1]))
        return self.trace[t]

    def late(self, u, keep, horizon):
        sl, su, il, iu = self.at(u)
        box = (sl, su, keep * il, keep * iu)
        for _ in range(horizon):
            box = self.step(box)
        return box

    def tail(self, box):
        return box[0] * (1 - div(box[3], self.herd - box[1]))

    def settled(self, box):
        return box[1] < self.herd and box[3] < self.herd - box[1]

    def common(self, c):
        s, i, t = c["susceptible"], c["infected"], c["peakStep"]
        rates = (0 < self.b <= 1 and 0 < self.g <= 1, "rateRange")
        state = (s > 0 and i > 0 and s + i <= 1, "stateRange")
        crossing = (t > 0 and self.at(t)[1] <= self.herd < self.at(t - 1 if t else 0)[0], "crossingWrong")
        return rates, state, crossing


def sir(c):
    run = Run(c)
    rates, state, crossing = run.common(c)
    peak, end = run.at(c["peakStep"]), run.at(c["horizon"])
    return tags(rates, state, (run.herd < c["susceptible"], "noOutbreak"), crossing,
                (c["peakLow"] <= peak[2] and peak[3] <= c["peakHigh"], "peakBracket"),
                (run.settled(end), "horizonShort"),
                (c["finalLow"] <= run.tail(end) and end[1] <= c["finalHigh"] < run.herd, "finalBracket"))


def timing(c):
    run = Run(c)
    rates, state, crossing = run.common(c)
    keep, best, last, level = c["keep"], c["best"], c["last"], c["level"]
    chosen = run.late(best, keep, c["horizon"])
    return tags(rates, state, (0 < keep <= 1, "keepRange"), crossing,
                (run.settled(chosen) and level <= run.tail(chosen), "bestNotProved"),
                (all(run.late(u, keep, c["horizon"])[1] < level for u in range(last + 1) if u != best),
                 "rivalTooGood"),
                (best <= last and run.at(last + 1)[1] < level, "lateTimings"))


# ------------------------------------------------------------------ mutation and selection
def master(c):
    q, high, low = c["fidelity"], c["master"], c["other"]
    copies = q ** c["length"] * high
    return tags((0 < q < 1, "fidelityRange"),
                (0 < low < high, "fitnessOrder"),
                (div(copies - low, high - low) == c["level"], "levelMismatch"),
                ((low < copies) == c["persists"], "verdictMismatch"))


def length(c):
    q, s, m = c["fidelity"], c["superiority"], c["longest"]
    return tags((0 < q < 1, "fidelityRange"),
                (s > 1, "fitnessOrder"),
                (s * q ** m > 1, "ceilingTooHigh"),
                (s * q ** (m + 1) <= 1, "ceilingTooLow"))


def add_site(p, entries):
    """Distribution of the number of mutated sites after one more site, first entries only."""
    out, carry = [], ZERO
    for x in entries:
        out.append(carry + (1 - p) * x)
        carry = p * x
    return out


def shell_columns(q, sites, m):
    """For each distance s, the first m probabilities of the distance after copying."""
    columns = []
    for s in range(sites + 1):
        entries = [ONE if k == 0 else ZERO for k in range(m)]
        for _ in range(sites - s):
            entries = add_site(1 - q, entries)
        for _ in range(s):
            entries = add_site(q, entries)
        columns.append(entries)
    return columns


def collapse(c):
    sites, good, bad, high, low, x = (c[f] for f in
                                      ("length", "better", "worse", "master", "other", "profile"))
    m = len(x)
    columns = shell_columns(bad, sites, m)
    level = div(good ** sites * high - low, high - low)

    def row_ok(k):
        inflow = max([ZERO] + [column[k] for column in columns[m:]]) * low
        inside = total((columns[s][k] if s <= sites else ZERO) * ((high if s == 0 else low) * x[s])
                       for s in range(m))
        return inflow > 0 and inside + inflow <= low * x[k]

    return tags((0 < bad < good < 1, "fidelityRange"),
                (0 < low < high, "fitnessOrder"),
                (low < good ** sites * high, "notAbove"),
                (bad ** sites * high <= low, "notBeyond"),
                (level == c["level"], "levelMismatch"),
                (0 < m <= sites and all(v > 0 for v in x), "profileNotPositive"),
                (all(row_ok(k) for k in range(m)), "envelopeFails"),
                (c["fold"] * (x[0] if x else ONE) < c["level"], "foldTooLarge"))


# ------------------------------------------------------------------ catalytic networks
def closure(food, reactions):
    """All molecules that the reactions can build from the food."""
    have, rest = list(food), list(reactions)
    while True:
        ready = [r for r in rest if all(m in have for m in r[0])]
        if not ready:
            return set(have)
        rest = [r for r in rest if not all(m in have for m in r[0])]
        have += [m for r in ready for m in r[1]]


def max_raf(food, reactions):
    current = list(reactions)
    for _ in reactions:
        have = closure(food, current)
        current = [r for r in current if all(m in have for m in r[0]) and any(m in have for m in r[2])]
    return current


def raf(c):
    reactions, index = c["reactions"], c["maximal"]
    picked = [reactions[i] if i < len(reactions) else [[], [], []] for i in index]
    return tags((index != [], "emptyClaim"),
                (all(i < len(reactions) for i in index), "indexRange"),
                (picked == max_raf(c["food"], reactions), "maximalMismatch"))


def obstruction(c):
    rest, closed = c["reactions"], True
    for have in c["stages"]:
        closed = closed and all(m in have for m in c["food"]) and all(
            not all(m in have for m in r[0]) or all(m in have for m in r[1]) for r in rest)
        rest = [r for r in rest if all(m in have for m in r[0]) and any(m in have for m in r[2])]
    return tags((closed, "stageNotClosed"), (rest == [], "notPeeled"))


# ------------------------------------------------------------------ cooperation
def parasite(c):
    a, b, x, y = c["host"], c["parasite"], c["hosts"], c["parasites"]
    z = div(y, x)
    return tags((0 <= a < b, "benefitOrder"),
                (x > 0 and y > 0, "populationRange"),
                (z + c["steps"] * div((b - a) * z, 1 + a + z) == c["bound"], "boundMismatch"))


def moments(groups):
    """Global fraction before and after, covariance and inner loss of cells (size, grow, before, after)."""
    size = total(n for n, _, _, _ in groups)

    def avg(f):
        return div(total(g[0] * f(g) for g in groups), size)

    before = avg(lambda g: g[2])
    after = div(total(n * (w * q) for n, w, _, q in groups), total(n * w for n, w, _, _ in groups))
    covariance = avg(lambda g: g[1] * g[2]) - avg(lambda g: g[1]) * before
    loss = avg(lambda g: g[1] * (g[2] - g[3]))
    spread = avg(lambda g: g[2] * g[2]) - before * before
    return before, after, covariance, loss, spread


def cells(c):
    a, b, pool = c["host"], c["parasite"], c["before"]
    groups = []
    for n, p in c["groups"]:
        w = 1 + p * (a * p + b * (1 - p))
        groups.append((n, w, p, div(p * (1 + a * p), w)))
    before, after, covariance, loss, spread = moments(groups)
    threshold = div((b - a) * (pool * pool) * (1 - pool), a * (1 - pool) + b * pool)
    return tags((0 <= a < b, "benefitOrder"),
                (groups != [] and all(n > 0 and 0 <= p <= 1 for n, p in c["groups"]), "cellRange"),
                (before == pool, "meanMismatch"),
                (0 < pool < 1, "poolRange"),
                (after == c["after"], "nextMismatch"),
                (spread == c["spread"], "varianceMismatch"),
                (threshold == c["threshold"], "thresholdMismatch"),
                (covariance == c["covariance"], "covarianceMismatch"),
                (loss == c["loss"], "lossMismatch"),
                ((c["threshold"] < c["spread"]) == c["rises"], "verdictMismatch"))


def price(c):
    groups = c["groups"]
    before, after, covariance, loss, _ = moments(groups)
    return tags((groups != [] and all(n > 0 and w > 0 and 0 <= p <= 1 and 0 <= q <= 1
                                      for n, w, p, q in groups), "cellRange"),
                (before == c["before"], "meanMismatch"),
                (after == c["after"], "nextMismatch"),
                (covariance == c["covariance"], "covarianceMismatch"),
                (loss == c["loss"], "lossMismatch"),
                ((c["loss"] < c["covariance"]) == c["rises"], "verdictMismatch"))


def founder(c):
    a, b, n, p, low = c["host"], c["parasite"], c["founders"], c["pool"], c["floor"]
    moment = p * p + div(p * (1 - p), F(n))
    gain = (n - 1) * (b - a)
    return tags((0 <= a < b, "benefitOrder"),
                (n > 0, "founderRange"),
                (0 < p < 1, "poolRange"),
                (div(p + a * moment, 1 + a * moment + b * (p - moment)) == c["next"], "nextMismatch"),
                ((gain * p < a) == c["rises"], "verdictMismatch"),
                (0 <= low <= p and gain * low <= a, "floorFails"))


# ------------------------------------------------------------------ formats
reaction = fixed(molecules, molecules, molecules)
KINDS = {
    "extinction": (extinction, {"matrix": table, "weight": row, "factor": rational}),
    "outbreak": (outbreak, {"matrix": table, "profile": row, "factor": rational}),
    "uniform": (uniform, {"matrix": table, "weight": row, "number": rational, "threshold": rational}),
    "targeted": (targeted, {"matrix": table, "sizes": row, "cover": row, "weight": row,
                            "minorants": listing(fixed(rational, row, row)), "slack": row, "profile": row,
                            "growth": rational, "doses": rational, "floor": rational, "uniform": rational}),
    "star": (star, {"toHub": row, "toLeaf": row, "sizes": row, "multiplier": rational, "root": rational,
                    "floor": rational, "uniform": rational}),
    "sis": (sis, {"transmission": rational, "recovery": rational, "ratio": rational, "level": rational,
                  "extinct": boolean}),
    "network": (network, {"matrix": table, "recovery": row, "weight": row, "number": rational,
                          "extinct": boolean}),
    "sir": (sir, {"transmission": rational, "recovery": rational, "susceptible": rational,
                  "infected": rational, "digits": natural, "peakStep": natural, "peakLow": rational,
                  "peakHigh": rational, "horizon": natural, "finalLow": rational, "finalHigh": rational}),
    "timing": (timing, {"transmission": rational, "recovery": rational, "susceptible": rational,
                        "infected": rational, "keep": rational, "digits": natural, "peakStep": natural,
                        "best": natural, "last": natural, "horizon": natural, "level": rational}),
    "master": (master, {"fidelity": rational, "length": natural, "master": rational, "other": rational,
                        "level": rational, "persists": boolean}),
    "length": (length, {"fidelity": rational, "superiority": rational, "longest": natural}),
    "collapse": (collapse, {"length": natural, "better": rational, "worse": rational, "master": rational,
                            "other": rational, "profile": row, "level": rational, "fold": rational}),
    "raf": (raf, {"food": molecules, "reactions": listing(reaction), "maximal": molecules}),
    "obstruction": (obstruction, {"food": molecules, "reactions": listing(reaction),
                                  "stages": listing(molecules)}),
    "parasite": (parasite, {"host": rational, "parasite": rational, "hosts": rational,
                            "parasites": rational, "steps": natural, "bound": rational}),
    "cells": (cells, {"host": rational, "parasite": rational,
                      "groups": listing(fixed(rational, rational)), "before": rational, "after": rational,
                      "spread": rational, "threshold": rational, "covariance": rational, "loss": rational,
                      "rises": boolean}),
    "price": (price, {"groups": listing(fixed(rational, rational, rational, rational)),
                      "before": rational, "after": rational, "covariance": rational, "loss": rational,
                      "rises": boolean}),
    "founder": (founder, {"host": rational, "parasite": rational, "founders": natural, "pool": rational,
                          "next": rational, "rises": boolean, "floor": rational}),
}


def read(cert):
    """Turn a JSON object into exact values, or refuse it."""
    if type(cert) is not dict:
        raise Refused("notObject")
    kind = cert.get("kind")
    if type(kind) is not str or kind not in KINDS:
        raise Refused("unknownKind")
    fields = KINDS[kind][1]
    if any(f not in cert for f in fields):
        raise Refused("missingField")
    if any(f != "kind" and f not in fields for f in cert):
        raise Refused("unknownField")
    c = {f: reader(cert[f]) for f, reader in fields.items()}
    if "matrix" in c:
        n = len(c["matrix"])
        shape(n > 0 and all(len(r) == n for r in c["matrix"]))
        shape(all(len(c[f]) == n for f in ("weight", "profile", "sizes", "cover", "slack", "recovery")
                  if f in c))
        shape(all(len(a) == n and len(b) == n for _, a, b in c.get("minorants", [])))
    if kind == "star":
        shape(len(c["toLeaf"]) == len(c["toHub"]) and len(c["sizes"]) == len(c["toHub"]) + 1)
    if any(c.get(f, 0) > MAX_STEPS for f in ("digits", "peakStep", "best", "last", "horizon")):
        raise Refused("tooLarge")
    if kind == "collapse" and c["length"] > MAX_LENGTH:
        raise Refused("tooLarge")
    return kind, c


def check(cert):
    """Fault tags of a certificate given as a JSON object. An empty list means accepted."""
    kind, c = read(cert)
    return KINDS[kind][0](c)


def verdict(text):
    """("accepted", []), ("rejected", tags) or ("refused", [reason]) for one certificate as text."""
    try:
        found = check(parse(text))
    except Refused as error:
        return "refused", [error.args[0]]
    return ("rejected", found) if found else ("accepted", [])


def main(argv):
    if len(argv) != 2:
        print("usage: bio_threshold_cert_checker.py certificates.json")
        return 2
    with open(argv[1], encoding="utf-8") as handle:
        try:
            suite = parse(handle.read())
        except Refused as error:
            print(f"refused: {error.args[0]}")
            return 1
    if type(suite) is not dict or not all(type(suite.get(p)) is list
                                          for p in ("genuine", "tampered", "malformed")):
        print("refused: not a certificate suite")
        return 1
    wrong = 0
    for part, outcome in (("genuine", "accepted"), ("tampered", "rejected"), ("malformed", "refused")):
        for item in suite[part]:
            text = item["text"] if part == "malformed" else json.dumps(item["certificate"])
            got, detail = verdict(text)
            ok = got == outcome and detail == item.get("expected", [])
            wrong += not ok
            print(f"{'ok   ' if ok else 'WRONG'} {part:9} {item['name']}: {got} {' '.join(detail)}".rstrip())
    print(f"{wrong} unexpected verdicts")
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
