"""Exact checker for certificates about transport, balance, gradient flows and precision.

A certificate is a JSON object with a "kind" and the fields of that kind. Numbers are JSON integers or
strings "p/q" in lowest terms. The checker answers in one of three ways:

  accepted   no fault was found, so the claim of that kind holds
  rejected   a list of fault tags, in a fixed order
  refused    the input does not fit the format; nothing was evaluated

The tags and their order are the same as in lean/EqTransport/Checker.lean, where acceptance is proved to imply
the claim. The two programs share no code. Every test of a kind is always evaluated, so one certificate can
have several faults.

  python3 -I -B check_eq_transport.py certificates.json
"""
import itertools
import json
import re
import sys
from fractions import Fraction as F
from math import gcd

MAX_DIGITS = 400       # digits in one integer
MAX_NATURAL = 100000   # counts
MAX_SIZE = 16          # states, sources, targets
MAX_ITEMS = 400        # list length
MAX_MAPS = 20000       # maps that are listed one by one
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


def shape(ok):
    if not ok:
        raise Refused("badShape")


def rational(x):
    if type(x) is int:
        return F(x)
    if type(x) is not str:
        raise Refused("badRational")
    if len(x) > 2 * MAX_DIGITS:
        raise Refused("tooLarge")
    match = RATIONAL.fullmatch(x)
    if match is None:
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


def regime(x):
    if type(x) is not str or x not in ("settles", "alternates", "diverges"):
        raise Refused("badRegime")
    return x


def listing(item):
    def reader(x):
        shape(type(x) is list)
        if len(x) > MAX_ITEMS:
            raise Refused("tooLarge")
        return [item(v) for v in x]
    return reader


def fixed(*items):
    def reader(x):
        shape(type(x) is list and len(x) == len(items))
        return tuple(item(v) for item, v in zip(items, x))
    return reader


row = listing(rational)
table = listing(row)
pair_list = listing(fixed(natural, natural))


# ------------------------------------------------------------------ arithmetic
def div(x, y):
    """Division with the convention of the Lean library: a quotient by zero is zero."""
    return x / y if y else F(0)


def dot(x, y):
    return sum((a * b for a, b in zip(x, y)), F(0))


def total(table_a, table_b):
    return sum((dot(r, s) for r, s in zip(table_a, table_b)), F(0))


def column(t, j):
    return [r[j] for r in t]


def cells(t):
    return [(i, j) for i in range(len(t)) for j in range(len(t[0]))]


def steps(start, rest):
    """Consecutive pairs of start, rest[0], rest[1], ..."""
    return list(zip([start] + rest, rest))


def around(start, rest):
    """The steps of the closed walk from start through rest and back."""
    return steps(start, rest + [start])


def antisymmetric(t):
    return all(t[i][j] == -t[j][i] for i, j in cells(t))


# ------------------------------------------------------------------ transport
def plan_tests(c):
    p = c["plan"]
    return [
        (all(x >= 0 for r in p for x in r), "planNegative"),
        (all(sum(r) == a for r, a in zip(p, c["source"])), "rowMismatch"),
        (all(sum(column(p, j)) == b for j, b in enumerate(c["target"])), "columnMismatch"),
    ]


def transport(c):
    price = [[u + v for v in c["right"]] for u in c["left"]]
    return plan_tests(c) + [
        (all(price[i][j] <= c["cost"][i][j] for i, j in cells(price)), "priceTooHigh"),
        (all(price[i][j] == c["cost"][i][j] for i, j in cells(price) if c["plan"][i][j] > 0), "pairNotTight"),
        (total(c["cost"], c["plan"]) == c["total"], "totalMismatch"),
    ]


def reroute(c):
    cost, plan = c["cost"], c["plan"]
    used = [c["start"]] + c["rest"]
    extra = F(0)
    after = [list(r) for r in plan]
    for (i, j), (_, k) in around(c["start"], c["rest"]):
        extra += cost[i][k] - cost[i][j]
        after[i][k] += c["amount"]
        after[i][j] -= c["amount"]
    return plan_tests(c) + [
        (all(plan[i][j] > 0 for i, j in used), "pairUnused"),
        (-extra == c["saving"], "savingMismatch"),
        (c["saving"] > 0, "savingNotPositive"),
        (c["amount"] > 0, "amountNotPositive"),
        (all(x >= 0 for r in after for x in r), "amountTooLarge"),
    ]


def distance(c):
    size, d, n = c["length"], c["distance"], len(c["length"])
    f = c["potential"]

    def walk_ok(i, j):
        if i == j:
            return True
        way = steps(i, c["walks"][i][j] + [j])
        return all(size[a][b] > 0 for a, b in way) and sum(size[a][b] for a, b in way) == d[i][j]

    return [
        (all(x >= 0 for r in size for x in r), "lengthNegative"),
        (all(size[i][j] == size[j][i] for i, j in cells(size)), "lengthAsymmetric"),
        (all(d[i][i] == 0 for i in range(n)), "selfDistance"),
        (all(d[i][k] <= size[i][j] + d[j][k] for i, j in cells(size) if size[i][j] > 0 for k in range(n)),
         "shortcut"),
        (all(walk_ok(i, j) for i, j in cells(d)), "walkFails"),
    ] + plan_tests(c) + [
        (all(f[i] - f[j] <= d[i][j] for i, j in cells(d)), "potentialSteep"),
        (all(f[i] - f[j] == d[i][j] for i, j in cells(d) if c["plan"][i][j] > 0), "potentialLoose"),
        (total(d, c["plan"]) == c["total"], "totalMismatch"),
    ]


def split(c):
    a, b, cost = c["source"], c["target"], c["cost"]
    prices = []
    for t in itertools.product(range(len(b)), repeat=len(a)):
        got = [F(0)] * len(b)
        for i, j in enumerate(t):
            got[j] += a[i]
        if got == b:
            prices.append(sum(cost[i][j] * a[i] for i, j in enumerate(t)))
    return plan_tests(c) + [
        (len(prices) == c["maps"], "mapCountMismatch"),
        (c["margin"] > 0, "marginNotPositive"),
        (all(total(cost, c["plan"]) + c["margin"] <= x for x in prices), "mapTooCheap"),
    ]


# ------------------------------------------------------------------ jump networks
def rate_tests(c):
    w = c["rates"]
    return [
        (all(x >= 0 for r in w for x in r), "rateNegative"),
        (all(w[j][i] > 0 for i, j in cells(w) if w[i][j] > 0), "jumpNotUndoable"),
    ]


def weight_test(c):
    return [(all(x > 0 for x in c["weight"]), "weightNotPositive")]


def flows(c):
    """Jumps per unit of time from i to j."""
    return [[p * x for x in r] for p, r in zip(c["weight"], c["rates"])]


def steady_test(c):
    f = flows(c)
    return [(all(sum(column(f, i)) == sum(r) for i, r in enumerate(f)), "notSteady")]


def edges_once(f):
    """Current, traffic and position of every pair i < j."""
    return [(f[i][j] - f[j][i], f[i][j] + f[j][i], i, j) for i, j in cells(f) if i < j]


def dissipation(f):
    return sum((div(2 * x * x, a) for x, a, _, _ in edges_once(f)), F(0))


def balance(c):
    f = flows(c)
    return rate_tests(c) + weight_test(c) + [
        (all(f[i][j] == f[j][i] for i, j in cells(f)), "notBalanced"),
    ]


def affinity(c):
    w = c["rates"]
    ahead = back = F(1)
    for i, j in around(c["start"], c["rest"]):
        ahead *= w[i][j]
        back *= w[j][i]
    return rate_tests(c) + [
        (all(w[i][j] > 0 for i, j in around(c["start"], c["rest"])), "stepMissing"),
        (ahead == c["forward"] and back == c["backward"], "productMismatch"),
        (c["forward"] != c["backward"], "productsEqual"),
    ]


def steady(c):
    return rate_tests(c) + weight_test(c) + steady_test(c) + [
        (dissipation(flows(c)) == c["loss"], "lossMismatch"),
        (c["balanced"] == (c["loss"] == 0), "verdictMismatch"),
    ]


def entropy(c):
    f, factors = flows(c), c["factors"]
    along = [(f[i][j] - f[j][i], div(f[i][j], f[j][i]), factors[i][j])
             for i, j in cells(f) if f[i][j] > f[j][i]]
    ratios_ok = True
    low = high = F(0)
    for x, odds, parts in along:
        product = F(1)
        for r in parts:
            product *= r
            low += x * div(2 * (r - 1), r + 1)
            high += x * (r - 1)
        ratios_ok = ratios_ok and product == odds
    return rate_tests(c) + weight_test(c) + steady_test(c) + [
        (all(r >= 1 for line in factors for parts in line for r in parts), "factorBelowOne"),
        (ratios_ok, "factorProductWrong"),
        (c["lower"] <= low, "lowerTooHigh"),
        (high <= c["upper"], "upperTooLow"),
    ]


def circulation(c):
    x, n = c["flow"], len(c["flow"])
    built = [[F(0)] * n for _ in range(n)]
    whole = True
    for amount, start, rest in c["cycles"]:
        way = around(start, rest)
        whole = whole and len(rest) >= 2 and len(set([start] + rest)) == len(rest) + 1 \
            and all(x[i][j] > 0 for i, j in way)
        for i, j in way:
            built[i][j] += amount
            built[j][i] -= amount
    return [
        (antisymmetric(x), "notAntisymmetric"),
        (all(k[0] > 0 for k in c["cycles"]), "cycleNotPositive"),
        (whole, "cycleBroken"),
        (built == x, "sumMismatch"),
    ]


def forest(c):
    w, up = c["rates"], c["parent"]
    return rate_tests(c) + [
        (all(up[i] < i for i in range(1, len(up))), "parentOrder"),
        (all((i > 0 and up[i] == j) or (j > 0 and up[j] == i) for i, j in cells(w) if w[i][j] > 0),
         "edgeOutsideForest"),
    ]


# ------------------------------------------------------------------ gradient flows
def proximal(c):
    q, n, t = c["matrix"], len(c["matrix"]), c["step"]

    def slope(x):
        return [dot(r, x) - b for r, b in zip(q, c["linear"])]

    def built(i, j):
        return (c["modulus"] if i == j else 0) + sum(d * v[i] * v[j] for d, v in c["squares"])

    return [
        (all(q[i][j] == q[j][i] for i, j in cells(q)), "matrixAsymmetric"),
        (c["modulus"] >= 0, "modulusNegative"),
        (all(d >= 0 for d, _ in c["squares"]), "squareNegative"),
        (all(q[i][j] == built(i, j) for i, j in cells(q)), "squaresMismatch"),
        (t > 0, "stepNotPositive"),
        (all(slope(y)[i] + div(y[i] - x[i], t) == 0 for x, y in steps(c["start"], c["path"]) for i in range(n)),
         "pathBroken"),
        (not any(slope(c["rest"])), "restMoves"),
    ]


def explicit(c):
    v, size = c["direction"], c["curvature"]
    reach = c["step"] * size
    expected = "settles" if reach < 2 else "alternates" if reach == 2 else "diverges"
    return [
        (any(v), "directionZero"),
        (all(dot(r, v) == size * x for r, x in zip(c["matrix"], v)), "eigenFails"),
        (size > 0, "curvatureNotPositive"),
        (c["step"] > 0, "stepNotPositive"),
        (c["regime"] == expected, "regimeMismatch"),
    ]


def work(c):
    done = sum((dot(g, [b - a for a, b in zip(x, y)]) for (x, g), (y, _) in around(c["start"], c["rest"])), F(0))
    return [
        (done == c["work"], "workMismatch"),
        (c["work"] > 0, "workNotPositive"),
    ]


# ------------------------------------------------------------------ flows on graphs
def joined(c):
    n = len(c["flow"])
    out = [[False] * n for _ in range(n)]
    for i, j in c["edges"]:
        out[i][j] = out[j][i] = True
    return out


def gradient(c):
    x, q, e = c["flow"], c["potential"], joined(c)
    return [
        (antisymmetric(x), "notAntisymmetric"),
        (all(x[i][j] == q[j] - q[i] for i, j in cells(x) if e[i][j]), "differenceMismatch"),
    ]


def curl(c):
    x, e = c["flow"], joined(c)
    way = around(c["start"], c["rest"])
    return [
        (antisymmetric(x), "notAntisymmetric"),
        (all(e[i][j] for i, j in way), "stepMissing"),
        (sum(x[i][j] for i, j in way) == c["circulation"], "circulationMismatch"),
        (c["circulation"] != 0, "circulationZero"),
    ]


def hodge(c):
    x, q, r, e = c["flow"], c["potential"], c["remainder"], joined(c)
    slope = [[q[j] - q[i] if e[i][j] else F(0) for j in range(len(q))] for i in range(len(q))]
    return [
        (antisymmetric(x), "notAntisymmetric"),
        (all(e[i][j] for i, j in cells(x) if x[i][j] != 0), "flowOutsideGraph"),
        (all(x[i][j] == slope[i][j] + r[i][j] for i, j in cells(x)), "remainderMismatch"),
        (all(sum(line) == 0 for line in r), "remainderLeaks"),
        (total(slope, slope) == c["gradientPart"] and total(r, r) == c["circulationPart"], "partsMismatch"),
    ]


# ------------------------------------------------------------------ precision and response
def precision(c):
    f, k = flows(c), c["count"]
    seen = sum((k[i][j] * x for x, _, i, j in edges_once(f)), F(0))
    spread = sum((k[i][j] ** 2 * a for _, a, i, j in edges_once(f)), F(0))
    return rate_tests(c) + weight_test(c) + steady_test(c) + [
        (antisymmetric(k), "countAsymmetric"),
        (seen == c["current"], "currentMismatch"),
        (spread == c["variance"], "varianceMismatch"),
        (dissipation(f) == c["loss"], "lossMismatch"),
        (c["tight"] == (2 * c["current"] ** 2 == c["variance"] * c["loss"]), "verdictMismatch"),
    ]


def response(c):
    f, up, n = flows(c), c["parent"], len(c["weight"])
    ends = [i for i in range(n) if c["terminals"][i]]
    inner = [i for i in range(n) if not c["terminals"][i]]

    def leaving(x, i):
        return sum(f[i][j] * x[i] - f[j][i] * x[j] for j in range(n))

    m = c["matrix"]
    return rate_tests(c) + weight_test(c) + steady_test(c) + [
        (all(up[i] < i and c["rates"][up[i]][i] > 0 for i in range(1, n)), "notConnected"),
        (bool(ends), "terminalMissing"),
        (all(c["answer"][b][i] == (1 if i == b else 0) for b in ends for i in ends), "answerNotFixed"),
        (all(leaving(c["answer"][b], i) == 0 for b in ends for i in inner), "answerLeaks"),
        (all(leaving(c["answer"][b], a) == m[a][b] for a in ends for b in ends), "matrixMismatch"),
        (c["reciprocal"] == all(m[a][b] == m[b][a] for a in ends for b in ends), "verdictMismatch"),
    ]


# ------------------------------------------------------------------ format
PLAN = {"source": row, "target": row, "plan": table}
NETWORK = {"rates": table, "weight": row}
FLOW = {"edges": pair_list, "flow": table}
KINDS = {
    "transport": (transport, {"cost": table, **PLAN, "left": row, "right": row, "total": rational}),
    "reroute": (reroute, {"cost": table, **PLAN, "start": fixed(natural, natural), "rest": pair_list,
                          "amount": rational, "saving": rational}),
    "distance": (distance, {"length": table, "distance": table, "walks": listing(listing(listing(natural))),
                            **PLAN, "potential": row, "total": rational}),
    "split": (split, {"cost": table, **PLAN, "maps": natural, "margin": rational}),
    "balance": (balance, {**NETWORK}),
    "affinity": (affinity, {"rates": table, "start": natural, "rest": listing(natural), "forward": rational,
                            "backward": rational}),
    "steady": (steady, {**NETWORK, "loss": rational, "balanced": boolean}),
    "entropy": (entropy, {**NETWORK, "factors": listing(table), "lower": rational, "upper": rational}),
    "circulation": (circulation, {"flow": table, "cycles": listing(fixed(rational, natural, listing(natural)))}),
    "forest": (forest, {"rates": table, "parent": listing(natural)}),
    "proximal": (proximal, {"matrix": table, "linear": row, "modulus": rational,
                            "squares": listing(fixed(rational, row)), "step": rational, "start": row,
                            "path": table, "rest": row}),
    "explicit": (explicit, {"matrix": table, "direction": row, "curvature": rational, "step": rational,
                            "regime": regime}),
    "work": (work, {"start": fixed(row, row), "rest": listing(fixed(row, row)), "work": rational}),
    "gradient": (gradient, {**FLOW, "potential": row}),
    "curl": (curl, {**FLOW, "start": natural, "rest": listing(natural), "circulation": rational}),
    "hodge": (hodge, {**FLOW, "potential": row, "remainder": table, "gradientPart": rational,
                      "circulationPart": rational}),
    "precision": (precision, {**NETWORK, "count": table, "current": rational, "variance": rational,
                              "loss": rational, "tight": boolean}),
    "response": (response, {**NETWORK, "parent": listing(natural), "terminals": listing(boolean),
                            "answer": table, "matrix": table, "reciprocal": boolean}),
}


def index_lists(kind, c):
    """All positions that a certificate names, in one list."""
    if kind == "distance":
        return [i for line in c["walks"] for way in line for i in way]
    if kind == "circulation":
        return [i for _, start, rest in c["cycles"] for i in [start] + rest]
    out = [i for e in c.get("edges", []) for i in e]
    if kind in ("affinity", "curl"):
        out += [c["start"]] + c["rest"]
    return out + c.get("parent", [])


def check_sizes(kind, c):
    """The size conditions that Lean expresses in the types of the certificate."""
    if kind in ("transport", "reroute", "split"):
        m, n = len(c["source"]), len(c["target"])
    elif kind == "work":
        m = n = len(c["start"][0])
    else:
        first = next(f for f in ("length", "rates", "flow", "matrix") if f in c)
        m = n = len(c[first])
    shape(m > 0 and n > 0)
    if max(m, n) > MAX_SIZE:
        raise Refused("tooLarge")
    if kind == "split" and n ** m > MAX_MAPS:
        raise Refused("tooLarge")
    for f in ("cost", "plan", "length", "distance", "rates", "flow", "matrix", "remainder", "count", "answer",
              "walks", "factors"):
        if f in c:
            shape(len(c[f]) == m and all(len(r) == n for r in c[f]))
    shape(all(len(c[f]) == m for f in ("source", "left") if f in c))
    shape(all(len(c[f]) == n for f in ("target", "right", "weight", "potential", "parent", "terminals", "linear",
                                       "direction") if f in c))
    if kind == "proximal":
        shape(all(len(x) == n for x in [c["start"], c["rest"]] + c["path"] + [v for _, v in c["squares"]]))
    if kind == "work":
        shape(all(len(x) == n and len(g) == n for x, g in [c["start"]] + c["rest"]))
    if kind == "reroute":
        inside = all(i < m and j < n for i, j in [c["start"]] + c["rest"])
    else:
        inside = all(i < n for i in index_lists(kind, c))
    if not inside:
        raise Refused("badIndex")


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
    check_sizes(kind, c)
    return kind, c


def tests(cert):
    """All (outcome, tag) pairs of a certificate given as a JSON object, in the fixed order."""
    kind, c = read(cert)
    return KINDS[kind][0](c)


def verdict(text):
    """("accepted", []), ("rejected", tags) or ("refused", [reason]) for one certificate as text."""
    try:
        found = [tag for ok, tag in tests(parse(text)) if not ok]
    except Refused as error:
        return "refused", [error.args[0]]
    return ("rejected", found) if found else ("accepted", [])


def main(argv):
    if len(argv) != 2:
        print("usage: check_eq_transport.py certificates.json")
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
