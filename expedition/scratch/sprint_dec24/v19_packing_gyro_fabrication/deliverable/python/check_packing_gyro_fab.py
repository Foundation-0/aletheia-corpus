"""Exact checker for certificates about golden-ratio spacing, packings, spinning bodies and fabrication.

A certificate is a JSON object with a "kind" and the fields of that kind. Numbers are JSON integers or
strings "p/q" in lowest terms. The checker answers in one of three ways:

  accepted   no fault was found, so the claim of that kind holds
  rejected   a list of fault tags, in a fixed order
  refused    the input does not fit the format; nothing was evaluated

The tags and their order are the same as in lean/PackingGyroFab/Checker.lean, where acceptance is proved to
imply the claim. The two programs share no code. Every test of a kind is always evaluated, so one certificate
can have several faults.

  python3 -I -B check_packing_gyro_fab.py certificates.json
"""
import itertools
import json
import re
import sys
from fractions import Fraction as F
from math import gcd

MAX_DIGITS = 400       # digits in one integer
MAX_NATURAL = 100000   # counts
MAX_POINTS = 64        # points on a circle, corner radius, balls in a ring
MAX_ITEMS = 1000       # list length
MAX_BOX = 5000         # lattice vectors that are listed one by one
MAX_STOCK = 6          # half side of the raw cube
ROOTS = (2, 3, 5)      # the square roots that may occur
RATIONAL = re.compile(r"(-?(?:0|[1-9][0-9]*))/([1-9][0-9]*)")
DIRECTIONS = ("east", "west", "north", "south", "up", "down")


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


def integer(x):
    if type(x) is not int:
        raise Refused("badInteger")
    return x


def upto(limit):
    def reader(x):
        if type(x) is not int or x < 0:
            raise Refused("badNatural")
        if x > limit:
            raise Refused("tooLarge")
        return x
    return reader


natural = upto(MAX_NATURAL)


def boolean(x):
    if type(x) is not bool:
        raise Refused("badBoolean")
    return x


def word(reason, allowed):
    def reader(x):
        if type(x) is not str or x not in allowed:
            raise Refused(reason)
        return x
    return reader


def root(x):
    if type(x) is not int or x not in ROOTS:
        raise Refused("badRoot")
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


direction = word("badDirection", DIRECTIONS)
pair = fixed(rational, rational)
vector = fixed(rational, rational, rational)
cell = fixed(integer, integer, integer)
cell_list = listing(cell)
six_cells = fixed(*[cell] * 6)
cut_list = listing(fixed(direction, integer, integer, integer))


# ------------------------------------------------------------------ arithmetic
def div(x, y):
    """Division with the convention of the Lean library: a quotient by zero is zero."""
    return x / y if y else F(0)


def sign(x, d):
    """Sign of a + b * sqrt(d) for a whole number d that is not a square."""
    a, b = x
    if a >= 0 and b >= 0:
        return 1 if a or b else 0
    if a <= 0 and b <= 0:
        return -1
    larger = a * a > d * b * b
    return 1 if larger == (a > 0) else -1


def plus(x, y):
    return (x[0] + y[0], x[1] + y[1])


def minus(x, y):
    return (x[0] - y[0], x[1] - y[1])


def times(c, x):
    return (c * x[0], c * x[1])


ONE = (F(1), F(0))


def cross(u, v):
    return (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0])


def square(u):
    return sum(a * a for a in u)


# ------------------------------------------------------------------ golden ratio
def unit(c):
    (a, b), (u, v) = c["element"], c["inverse"]
    return [
        (a * a + a * b - b * b == c["norm"], "normMismatch"),
        (c["norm"] in (1, -1), "normNotUnit"),
        ((a * u + b * v, a * v + b * u + b * v) == (1, 0), "inverseFails"),
    ]


def miss(c):
    d, p, q = c["root"], c["p"], c["q"]
    error = minus(times(q, c["angle"]), (F(p), F(0)))
    if sign(error, d) < 0:
        error = times(-1, error)
    return [
        (q > 0, "denominatorNotPositive"),
        (times(q, error) == c["miss"], "missMismatch"),
        (c["below"] == (sign(minus((c["bound"], F(0)), c["miss"]), d) > 0), "verdictMismatch"),
    ]


def floor(c):
    square_bound, n = c["bound"] ** 2, c["largest"] + 1
    return [
        (c["bound"] > 0, "boundNotPositive"),
        (5 * square_bound < 1, "boundTooLarge"),
        (2 * square_bound < n * n * (1 - 5 * square_bound), "largestTooSmall"),
        (c["separates"] == (8 * square_bound >= 1), "verdictMismatch"),
    ]


def gaps(c):
    d, theta, n, a, b = c["root"], c["angle"], c["points"], c["first"], c["last"]
    # one step of theta for each point, with a whole turn taken off as soon as 1 is reached
    spots = [(F(0), F(0))]
    for _ in range(max(n, a + 1, b + 1)):
        ahead = plus(spots[-1], theta)
        spots.append(ahead if sign(minus(ONE, ahead), d) > 0 else minus(ahead, ONE))
    others = spots[1:n]
    return [
        (sign(theta, d) >= 0 and sign(minus(ONE, theta), d) > 0, "angleOutside"),
        (all(sign(x, d) > 0 for x in others), "pointRepeated"),
        (0 < a < n and 0 < b < n, "neighbourOutside"),
        (all(sign(minus(x, spots[a]), d) >= 0 for x in others), "firstNotNearest"),
        (all(sign(minus(spots[b], x), d) >= 0 for x in others), "lastNotNearest"),
        (spots[a] == c["after"] and minus(ONE, spots[b]) == c["before"], "gapMismatch"),
        (c["counts"] == (max(n - a, 0), max(n - b, 0), max(a + b - n, 0)), "countMismatch"),
    ]


# ------------------------------------------------------------------ packings
def determinant(m):
    if not m:
        return F(1)
    return sum(((-1) ** j * m[0][j] * determinant([r[:j] + r[j + 1:] for r in m[1:]]) for j in range(len(m))), F(0))


def lattice(c):
    g, m, r = c["gram"], c["shortest"], c["radius"]
    n = len(g)
    listed = {tuple(v) for v in c["vectors"]}

    def length(x):
        return sum(g[i][j] * x[i] * x[j] for i in range(n) for j in range(n))

    def box_ok(x):
        if not any(x):
            return True
        value = length(x)
        return value > m and x not in listed or value == m and x in listed

    def split(i, j, k):
        return (c["weights"][i] if i == j == k else 0) + sum(w * v[j] * v[k] for w, v in c["squares"][i])

    return [
        (all(g[i][j] == g[j][i] for i in range(n) for j in range(n)), "gramNotSymmetric"),
        (m > 0, "shortestNotPositive"),
        (all(w > 0 and m < w * (r + 1) ** 2 for w in c["weights"]), "weightTooSmall"),
        (all(w >= 0 for line in c["squares"] for w, _ in line), "squareNegative"),
        (all(split(i, j, k) == g[j][k] for i in range(n) for j in range(n) for k in range(n)), "squaresMismatch"),
        (all(box_ok(x) for x in itertools.product(range(-r, r + 1), repeat=n)), "boxMismatch"),
        (len(listed) == len(c["vectors"]), "vectorRepeated"),
        ((0,) * n not in listed, "zeroListed"),
        (all(len(v) == n and all(-r <= a <= r for a in v) for v in c["vectors"]), "vectorOutside"),
        (len(c["vectors"]) == c["contacts"], "contactMismatch"),
        (div(F(m, 4) ** n, determinant(g)) == c["density"], "densityMismatch"),
    ]


def contacts(c):
    w, m, points = c["weight"], c["length"], c["directions"]

    def dot(u, v):
        return u[0] * v[0] + w * u[1] * v[1]

    return [
        (w >= 0, "weightNegative"),
        (m > 0, "shortestNotPositive"),
        (len(set(points)) == len(points), "vectorRepeated"),
        (all(dot(u, u) == m for u in points), "lengthMismatch"),
        (all(2 * dot(u, v) <= m for u, v in itertools.permutations(points, 2) if u != v), "tooClose"),
        (len(points) == c["contacts"], "contactMismatch"),
        (c["full"] == (c["contacts"] == 6), "verdictMismatch"),
    ]


def bearing(c):
    a, b = c["inner"], c["outer"]
    orbit, spin = c["cage"] * (a + b) / 2, c["ball"] * (b - a) / 2
    return [
        (0 < a < b, "radiiNotOrdered"),
        (orbit - spin == c["innerSpin"] * a, "innerSlips"),
        (orbit + spin == c["outerSpin"] * b, "outerSlips"),
    ]


def apart(p, q):
    return (p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2


def ring(c):
    big, r, t, most, points = c["pitch"], c["ball"], c["slope"], c["most"], c["centres"]
    marks = [-div(F(1), t)]
    for _ in range(most):
        marks.append(div(marks[-1] + t, 1 - marks[-1] * t))
    last = max(most - 1, 0)
    return [
        (0 < r < big, "radiiNotOrdered"),
        (t > 0, "slopeNotPositive"),
        (t * t * (big * big - r * r) <= r * r, "slopeTooLarge"),
        (all(x * t < 1 for x in marks[:last]), "markPassed"),
        (most > 0 and marks[last] * t > 1, "markMissing"),
        (len(set(points)) == len(points), "centreRepeated"),
        (all(square(p) == big * big for p in points), "centreOffCircle"),
        (all(apart(p, q) >= 4 * r * r for p, q in itertools.combinations(points, 2) if p != q), "ballsOverlap"),
        (c["full"] == (len(points) == most), "verdictMismatch"),
    ]


def polygon(c):
    corners = [c["start"]] + c["rest"]
    lengths = [apart(p, q) for p, q in zip(corners, corners[1:] + corners[:1])]
    return [
        (all(square(p) == c["radius"] ** 2 for p in corners), "cornerOffCircle"),
        (all(x > 0 for x in lengths), "edgeEmpty"),
        ([x / 4 for x in lengths] == c["deficits"], "deficitMismatch"),
    ]


# ------------------------------------------------------------------ rigid bodies
def ordered(moments):
    return 0 < moments[0] < moments[1] < moments[2]


def spin_of(moments, state):
    return tuple(div(F(1), i) * x for i, x in zip(moments, state))


def energy_of(moments, state):
    return sum(a * b for a, b in zip(state, spin_of(moments, state)))


def body(c):
    def mean(f):
        return sum((m * f(x, y, z) for m, x, y, z in c["masses"]), F(0))

    first = (mean(lambda x, y, z: x), mean(lambda x, y, z: y), mean(lambda x, y, z: z))
    mixed = (mean(lambda x, y, z: x * y), mean(lambda x, y, z: y * z), mean(lambda x, y, z: z * x))
    second = (mean(lambda x, y, z: y * y + z * z), mean(lambda x, y, z: z * z + x * x),
              mean(lambda x, y, z: x * x + y * y))
    return [
        (all(m > 0 for m, _, _, _ in c["masses"]), "massNotPositive"),
        (first == (0, 0, 0), "centreOff"),
        (mixed == (0, 0, 0), "axesMixed"),
        (second == c["moments"], "momentMismatch"),
        (ordered(c["moments"]), "momentsNotOrdered"),
    ]


def energy(c):
    low, high = (div(F(1), c["moments"][i]) * c["momentum"] for i in (2, 0))
    place = "major" if c["energy"] == low else "minor" if c["energy"] == high else "between"
    return [
        (ordered(c["moments"]), "momentsNotOrdered"),
        (square(c["state"]) == c["momentum"], "momentumMismatch"),
        (energy_of(c["moments"], c["state"]) == c["energy"], "energyMismatch"),
        (c["place"] == place, "placeMismatch"),
    ]


def flip(c):
    one, two, three = (div(F(1), i) for i in c["moments"])
    a, b, l, rate = c["a"], c["c"], c["l"], c["rate"]
    return [
        (ordered(c["moments"]), "momentsNotOrdered"),
        (min(a, b, l, rate) > 0, "amplitudeNotPositive"),
        (a * rate == (two - three) * l * b, "firstFails"),
        (l * rate == (one - three) * a * b, "secondFails"),
        (b * rate == (one - two) * a * l, "thirdFails"),
    ]


def spin(c):
    states = [c["start"]] + [s for _, _, s in c["steps"]]

    def follows(old, time, friction, new):
        middle = tuple((x + y) / 2 for x, y in zip(old, new))
        turning = spin_of(c["moments"], middle)
        torque = cross(middle, turning)
        push = cross(middle, tuple(w + friction * e for w, e in zip(turning, torque)))
        return all(y == x + time * p for x, y, p in zip(old, new, push))

    return [
        (ordered(c["moments"]), "momentsNotOrdered"),
        (all(h > 0 for h, _, _ in c["steps"]), "timeNotPositive"),
        (all(k >= 0 for _, k, _ in c["steps"]), "frictionNegative"),
        (all(follows(old, h, k, new) for old, (h, k, new) in zip(states, c["steps"])), "stepFails"),
        (energy_of(c["moments"], states[0]) - energy_of(c["moments"], states[-1]) == c["loss"], "lossMismatch"),
    ]


# ------------------------------------------------------------------ building and cutting
def frame(name, p):
    """Height of a cell along a direction, and its two coordinates across it."""
    x, y, z = p
    return {"east": (x, y, z), "west": (-x, y, z), "north": (y, x, z), "south": (-y, x, z),
            "up": (z, x, y), "down": (-z, x, y)}[name]


def held(cells, name, p, allowed):
    h, a, b = frame(name, p)
    return any(k == h - 1 and allowed(abs(u - a), abs(v - b)) for k, u, v in (frame(name, q) for q in cells))


def build_tests(cells, name, reach, plate):
    return [
        (all(frame(name, p)[0] >= plate for p in cells), "cellBelowPlate"),
        (all(frame(name, p)[0] == plate or held(cells, name, p, lambda a, b: a + b <= reach) for p in cells),
         "cellUnsupported"),
    ]


def build(c):
    return build_tests(c["cells"], c["direction"], c["reach"], c["plate"])


def overhang_tests(cells, reach, blockers):
    pairs = list(zip(DIRECTIONS, blockers))
    return [
        (all(p in cells for p in blockers), "blockerMissing"),
        (all(any(frame(d, q)[0] < frame(d, p)[0] for q in cells) for d, p in pairs), "blockerLowest"),
        (not any(held(cells, d, p, lambda a, b: max(a, b) <= reach) for d, p in pairs), "blockerHeld"),
    ]


def overhang(c):
    return overhang_tests(c["cells"], c["reach"], c["blockers"])


def takes(cut, radius, p):
    name, x, y, depth = cut
    h, a, b = frame(name, p)
    return h >= depth and (a - x) ** 2 + (b - y) ** 2 <= radius ** 2


def cut_kind(c):
    n, solid = c["stock"], set(c["cells"])
    span = range(-n, n + 1)
    return [
        (all(abs(a) <= n for p in solid for a in p), "cellOutsideStock"),
        (not any(takes(k, c["radius"], p) for k in c["cuts"] for p in solid), "cutHitsSolid"),
        (all(p in solid or any(takes(k, c["radius"], p) for k in c["cuts"])
             for p in itertools.product(span, span, span)), "stockRemains"),
    ]


STEPS = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]


def cavity_tests(cells, void):
    inside = set(void)
    known = inside | set(cells)
    return [
        (bool(inside), "voidEmpty"),
        (not inside & set(cells), "voidFilled"),
        (all((x + a, y + b, z + e) in known for x, y, z in inside for a, b, e in STEPS), "voidLeaks"),
    ]


def cavity(c):
    return cavity_tests(c["cells"], c["void"])


def hybrid(c):
    cells, support = c["cells"], c["support"]
    return ([(not set(support) & set(cells), "supportInSolid")]
            + build_tests(cells + support, c["direction"], c["reach"], c["plate"])
            + [(not any(takes(k, c["radius"], p) for k in c["cuts"] for p in cells), "cutHitsSolid"),
               (all(any(takes(k, c["radius"], p) for k in c["cuts"]) for p in support), "supportRemains")]
            + overhang_tests(cells, c["reach"], c["blockers"])
            + cavity_tests(cells, c["void"]))


def corner(c):
    r = c["radius"]
    rest = [(a, b) for a in range(r) for b in range(r) if (r - a) ** 2 + (r - b) ** 2 > r * r]
    return [(rest == c["rest"], "restMismatch"), (len(c["rest"]) == c["count"], "countMismatch")]


def hidden(c):
    cells, way = c["cells"], [c["target"]] + c["walk"]
    end = way[-1]
    lines = [(frame(d, c["target"]), frame(d, p)) for d, p in zip(DIRECTIONS, c["blockers"])]
    return [
        (all(sum(abs(a - b) for a, b in zip(p, q)) == 1 for p, q in zip(way, way[1:])), "walkBroken"),
        (not set(way) & set(cells), "walkBlocked"),
        (any(all(frame(d, p)[0] < frame(d, end)[0] for p in cells) for d in DIRECTIONS), "endInside"),
        (all(p in cells for p in c["blockers"]), "blockerMissing"),
        (all(t[0] <= p[0] and t[1:] == p[1:] for t, p in lines), "blockerBeside"),
    ]


# ------------------------------------------------------------------ formats
SOLID = {"cells": cell_list}
KINDS = {
    "unit": (unit, {"element": fixed(integer, integer), "inverse": fixed(integer, integer), "norm": integer}),
    "miss": (miss, {"root": root, "angle": pair, "p": integer, "q": integer, "miss": pair, "bound": rational,
                    "below": boolean}),
    "floor": (floor, {"bound": rational, "largest": natural, "separates": boolean}),
    "gaps": (gaps, {"root": root, "angle": pair, "points": upto(MAX_POINTS), "first": upto(MAX_POINTS),
                    "last": upto(MAX_POINTS), "after": pair, "before": pair,
                    "counts": fixed(natural, natural, natural)}),
    "lattice": (lattice, {"gram": listing(listing(integer)), "shortest": integer,
                          "vectors": listing(listing(integer)), "weights": listing(rational),
                          "squares": listing(listing(fixed(rational, listing(rational)))), "radius": natural,
                          "contacts": natural, "density": rational}),
    "contacts": (contacts, {"weight": rational, "length": rational, "directions": listing(pair),
                            "contacts": natural, "full": boolean}),
    "bearing": (bearing, {"inner": rational, "outer": rational, "innerSpin": rational, "outerSpin": rational,
                          "cage": rational, "ball": rational}),
    "ring": (ring, {"pitch": rational, "ball": rational, "slope": rational, "most": upto(MAX_POINTS),
                    "centres": listing(pair), "full": boolean}),
    "polygon": (polygon, {"radius": rational, "start": pair, "rest": listing(pair), "deficits": listing(rational)}),
    "body": (body, {"masses": listing(fixed(rational, rational, rational, rational)), "moments": vector}),
    "energy": (energy, {"moments": vector, "state": vector, "momentum": rational, "energy": rational,
                        "place": word("badPlace", ("major", "minor", "between"))}),
    "flip": (flip, {"moments": vector, "a": rational, "c": rational, "l": rational, "rate": rational}),
    "spin": (spin, {"moments": vector, "start": vector, "steps": listing(fixed(rational, rational, vector)),
                    "loss": rational}),
    "build": (build, {**SOLID, "direction": direction, "reach": natural, "plate": integer}),
    "overhang": (overhang, {**SOLID, "reach": natural, "blockers": six_cells}),
    "cut": (cut_kind, {**SOLID, "radius": natural, "stock": upto(MAX_STOCK), "cuts": cut_list}),
    "cavity": (cavity, {**SOLID, "void": cell_list}),
    "hybrid": (hybrid, {**SOLID, "support": cell_list, "direction": direction, "reach": natural, "plate": integer,
                        "radius": natural, "cuts": cut_list, "blockers": six_cells, "void": cell_list}),
    "corner": (corner, {"radius": upto(MAX_POINTS), "rest": listing(fixed(integer, integer)), "count": natural}),
    "hidden": (hidden, {**SOLID, "target": cell, "walk": cell_list, "blockers": six_cells}),
}


def check_sizes(kind, c):
    """The size conditions that Lean expresses in the types of the certificate."""
    if kind == "lattice":
        n = len(c["gram"])
        shape(0 < n and all(len(r) == n for r in c["gram"]) and len(c["weights"]) == len(c["squares"]) == n
              and all(len(v) == n for line in c["squares"] for _, v in line))
        if n > 4 or (2 * c["radius"] + 1) ** n > MAX_BOX:
            raise Refused("tooLarge")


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
        print("usage: check_packing_gyro_fab.py certificates.json")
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
