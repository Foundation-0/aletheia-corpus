#!/usr/bin/env python3
"""Exact checker for certificates about frameworks, prestress, columns, the cusp and falling frames.

Every number is a fraction. Nothing is rounded. A certificate is

  accepted  when it is well formed and no check fails,
  rejected  when it is well formed and some checks fail; every failed check is listed by name,
  refused   when it is not a certificate at all; one reason is given.

The checks and their order are those of the function `faults` in lean/RigidityCollapse/Checker.lean, where an empty
fault list is proved to imply the mathematical claim.

Usage: python3 -I -B rigidity_collapse_cert_checker.py FILE
FILE holds one certificate or a suite {"format": ..., "certificates": [...]}.
Exit status: 0 all accepted, 1 some rejected, 2 some refused or the file cannot be read.
"""

import json
import re
import sys
from fractions import Fraction

FORMAT = "rigidity-collapse-certificates/1"
MAX_SIZE = 64          # largest number of joints, members, basis vectors or steps
MAX_DIGITS = 400       # longest fraction, in characters
MAX_BYTES = 8_000_000  # longest file

ZERO, ONE, TWO = Fraction(0), Fraction(1), Fraction(2)


class Refused(Exception):
    """The input is not a certificate. `code` names the reason, `where` the place."""

    def __init__(self, code, where):
        super().__init__(code + " at " + where)
        self.code = code
        self.where = where


# ---------------------------------------------------------------------------------------------------------------
# Schema. A shape is a leaf name, or a tuple whose first entry names a constructor. Sizes are named by letters.
# ---------------------------------------------------------------------------------------------------------------

def vec(size, item):
    return ("vec", size, item)


CFG = vec("n", vec("d", "q"))         # one vector per joint
PLANE = vec("n", ("fixed", 2, "q"))   # one plane vector per joint
ENDS = vec("e", ("pair", ("fin", "n"), ("fin", "n")))
KINDS_OF_MEMBER = ("bar", "cable", "strut")

RIGIDITY = [
    ("ends", ENDS), ("pos", CFG), ("flex", vec("m", CFG)), ("stress", vec("s", vec("e", "q"))),
    ("dualTriv", ("upper", "d", CFG)), ("dualFlex", vec("m", CFG)), ("dualStress", vec("s", vec("e", "q"))),
    ("inverse", vec("n", vec("d", vec("e", "q")))), ("flexes", "nat"), ("stresses", "nat"), ("index", "int")]

STEP = [
    ("dt", "q"), ("members", vec("e", "bool")), ("supports", vec("n", "bool")), ("tension", vec("e", "q")),
    ("reaction", PLANE), ("pos", PLANE), ("vel", PLANE)]

SCHEMA = {
    "rigidity": ("dnems", RIGIDITY),
    "prestress": ("dnems", [
        ("frame", ("record", RIGIDITY)), ("kind", vec("e", "member")), ("prestress", vec("e", "q")),
        ("stable", "bool"), ("low", vec("m", vec("m", "q"))), ("pivots", vec("m", "q"))]),
    "global": ("dner", [
        ("ends", ENDS), ("pos", CFG), ("kind", vec("e", "member")), ("prestress", vec("e", "q")),
        ("weights", vec("r", "q")), ("squares", vec("r", vec("n", "q"))), ("lift", vec("n", vec("r", "q"))),
        ("affine0", vec("n", "q")), ("affine", vec("d", vec("n", "q"))),
        ("conic", vec("d", vec("d", vec("e", "q"))))]),
    "column": ("n", [
        ("spring", "q"), ("link", "q"), ("load", "q"), ("evidence", ("variant", {
            "stable": [("low", vec("n", vec("n", "q"))), ("pivots", vec("n", "q"))],
            "critical": [("low", vec("n", vec("n", "q"))), ("pivots", vec("n", "q")), ("shape", vec("n", "q"))],
            "buckled": [("shape", vec("n", "q"))]}))]),
    "cusp": ("", [
        ("a", "q"), ("b", "q"), ("evidence", ("variant", {
            "single": [("lo", "q"), ("hi", "q")],
            "fold": [("r", "q"), ("jump", "q"), ("release", "q")],
            "wells": [("x", "q"), ("y", "q"), ("z", "q"), ("left", "q"), ("right", "q")],
            "signs": [("t0", "q"), ("t1", "q"), ("t2", "q"), ("t3", "q")]}))]),
    "trajectory": ("ne", [
        ("ends", ENDS), ("mass", vec("n", "q")), ("gravity", "q"), ("pos", PLANE), ("vel", PLANE),
        ("steps", ("list", ("record", STEP)))]),
    "mirror": ("ne", [
        ("ends", ENDS), ("mass", vec("n", "q")), ("pos", PLANE), ("vel", PLANE),
        ("swapMass", vec("n", ("fin", "n"))), ("swapMember", vec("e", ("fin", "e"))),
        ("schedule", ("list", ("pair", vec("e", "bool"), vec("n", "bool"))))]),
    "oneSided": ("n", [
        ("mass", "q"), ("gravity", "q"), ("sink", "q"), ("arm", "q"), ("offset", vec("n", "q")),
        ("reaction", vec("n", "q")), ("moment", "q")]),
    "release": ("", [
        ("mass", "q"), ("inertia", "q"), ("gravity", "q"), ("arm", "q"), ("spinUp", "q"), ("reaction", "q"),
        ("held", ("option", ("pair", "q", "q")))]),
    "counterCut": ("n", [
        ("offset", vec("n", "q")), ("force", vec("n", "q")), ("cut", vec("n", "q")), ("price", "q"),
        ("limitPrice", vec("n", "q")), ("total", "q")]),
    "delay": ("", [
        ("inertia", "q"), ("dt", "q"), ("moment", "q"), ("counter", "q"), ("wait", "nat"), ("hold", "nat"),
        ("tilt", "q")]),
    "latest": ("", [
        ("inertia", "q"), ("dt", "q"), ("moment", "q"), ("fall", "nat"), ("limit", "q"), ("delay", "nat")]),
}

FRACTION = re.compile(r"(0|-?[1-9][0-9]*)(?:/([1-9][0-9]*))?\Z", re.ASCII)


def parse_fraction(value, where):
    """Fractions are strings in lowest terms: "3", "-7/2"."""
    if isinstance(value, float):
        raise Refused("floatNumber", where)
    if not isinstance(value, str):
        raise Refused("wrongType", where)
    if len(value) > MAX_DIGITS:
        raise Refused("tooLarge", where)
    match = FRACTION.match(value)
    if match is None:
        raise Refused("badFraction", where)
    number = Fraction(int(match.group(1)), int(match.group(2) or 1))
    if str(number) != value:
        raise Refused("badFraction", where)
    return number


def parse_whole(value, where, low, high):
    if isinstance(value, float):
        raise Refused("floatNumber", where)
    if isinstance(value, bool) or not isinstance(value, int):
        raise Refused("wrongType", where)
    if not low <= value <= high:
        raise Refused("outOfRange", where)
    return value


def parse_items(value, where, length):
    if not isinstance(value, list):
        raise Refused("wrongType", where)
    if length is not None and len(value) != length:
        raise Refused("wrongLength", where)
    return value


def parse_record(value, where, fields, size):
    if not isinstance(value, dict):
        raise Refused("wrongType", where)
    names = [name for name, _ in fields]
    for name in names:
        if name not in value:
            raise Refused("missingField", where + "." + name)
    for name in value:
        if name not in names:
            raise Refused("unknownField", where + "." + name)
    return {name: parse(value[name], where + "." + name, shape, size) for name, shape in fields}


def parse(value, where, shape, size):
    """Read `value` as `shape`, or raise `Refused`."""
    if shape == "q":
        return parse_fraction(value, where)
    if shape == "nat":
        return parse_whole(value, where, 0, 10 ** 9)
    if shape == "int":
        return parse_whole(value, where, -10 ** 9, 10 ** 9)
    if shape == "bool":
        if not isinstance(value, bool):
            raise Refused("wrongType", where)
        return value
    if shape == "member":
        if not isinstance(value, str):
            raise Refused("wrongType", where)
        if value not in KINDS_OF_MEMBER:
            raise Refused("unknownMember", where)
        return value
    tag = shape[0]
    if tag == "fin":
        return parse_whole(value, where, 0, size[shape[1]] - 1)
    if tag in ("vec", "fixed"):
        length = size[shape[1]] if tag == "vec" else shape[1]
        items = parse_items(value, where, length)
        return [parse(item, where + "[" + str(i) + "]", shape[2], size) for i, item in enumerate(items)]
    if tag == "pair":
        first, second = parse_items(value, where, 2)
        return (parse(first, where + "[0]", shape[1], size), parse(second, where + "[1]", shape[2], size))
    if tag == "list":
        items = parse_items(value, where, None)
        if len(items) > MAX_SIZE:
            raise Refused("tooLarge", where)
        return [parse(item, where + "[" + str(i) + "]", shape[1], size) for i, item in enumerate(items)]
    if tag == "upper":
        # A square table where only the entries on and above the diagonal carry data. The others are null.
        side = size[shape[1]]
        table = []
        for i, row in enumerate(parse_items(value, where, side)):
            here = where + "[" + str(i) + "]"
            cells = []
            for j, cell in enumerate(parse_items(row, here, side)):
                spot = here + "[" + str(j) + "]"
                if j < i:
                    if cell is not None:
                        raise Refused("wrongType", spot)
                    cells.append(None)
                else:
                    cells.append(parse(cell, spot, shape[2], size))
            table.append(cells)
        return table
    if tag == "option":
        return None if value is None else parse(value, where, shape[1], size)
    if tag == "record":
        return parse_record(value, where, shape[1], size)
    # What is left is a variant: {"case": name, ...fields of that case}.
    if not isinstance(value, dict):
        raise Refused("wrongType", where)
    if "case" not in value:
        raise Refused("missingField", where + ".case")
    case = value["case"]
    if not isinstance(case, str) or case not in shape[1]:
        raise Refused("unknownCase", where + ".case")
    rest = {name: item for name, item in value.items() if name != "case"}
    return (case, parse_record(rest, where, shape[1][case], size))


def parse_certificate(value):
    """Return (kind, size, data) or raise `Refused`."""
    if not isinstance(value, dict):
        raise Refused("wrongType", "certificate")
    for name in ("kind", "size", "data"):
        if name not in value:
            raise Refused("missingField", name)
    for name in value:
        if name not in ("name", "note", "pillar", "expect", "kind", "size", "data"):
            raise Refused("unknownField", name)
    kind = value["kind"]
    if not isinstance(kind, str) or kind not in SCHEMA:
        raise Refused("unknownKind", "kind")
    letters, fields = SCHEMA[kind]
    if not isinstance(value["size"], dict):
        raise Refused("wrongType", "size")
    for name in letters:
        if name not in value["size"]:
            raise Refused("missingField", "size." + name)
    for name in value["size"]:
        if name not in tuple(letters):
            raise Refused("unknownField", "size." + name)
    size = {name: parse_whole(value["size"][name], "size." + name, 0, MAX_SIZE) for name in letters}
    return kind, size, parse_record(value["data"], "data", fields, size)


def unique_keys(pairs):
    table = {}
    for name, value in pairs:
        if name in table:
            raise Refused("duplicateKey", name)
        table[name] = value
    return table


def bad_constant(text):
    raise Refused("floatNumber", text)


def load(text):
    """Strict JSON: no duplicate keys, no NaN or Infinity."""
    if len(text) > MAX_BYTES:
        raise Refused("tooLarge", "file")
    try:
        return json.loads(text, object_pairs_hook=unique_keys, parse_constant=bad_constant)
    except RecursionError:
        raise Refused("notJson", "file") from None
    except ValueError:
        raise Refused("notJson", "file") from None


# ---------------------------------------------------------------------------------------------------------------
# Arithmetic
# ---------------------------------------------------------------------------------------------------------------

def total(items):
    return sum(items, ZERO)


def divide(a, b):
    """Division as in Lean: a quotient by zero is zero."""
    return ZERO if b == 0 else a / b


def delta(a, b):
    return ONE if a == b else ZERO


def dot(u, v):
    return total(x * y for x, y in zip(u, v) if x and y)


def flat(cfg):
    return [x for joint in cfg for x in joint]


def spans(ends, field):
    """Difference of a vector field across every member."""
    return [[x - y for x, y in zip(field[a], field[b])] for a, b in ends]


def rigidity_matrix(ends, pos, d):
    """One row per member, one column per joint coordinate."""
    rows = []
    for (a, b), gap in zip(ends, spans(ends, pos)):
        row = []
        for i in range(len(pos)):
            sign = (1 if i == a else 0) - (1 if i == b else 0)
            row.extend(sign * gap[c] for c in range(d))
        rows.append(row)
    return rows


def apply(rows, v):
    return [dot(row, v) for row in rows]


def transpose(rows, width):
    return [[row[x] for row in rows] for x in range(width)]


def trivial_motions(pos, d):
    """Translations (a, a) and rotations (a, b), a < b."""
    motions = []
    for a in range(d):
        for b in range(a, d):
            field = []
            for joint in pos:
                for c in range(d):
                    if a == b:
                        field.append(delta(c, a))
                    else:
                        field.append((joint[b] if c == a else ZERO) - (joint[a] if c == b else ZERO))
            motions.append(field)
    return motions


def mutual_energy(ends, weight, u, v):
    return total(w * dot(x, y) for w, x, y in zip(weight, spans(ends, u), spans(ends, v)))


def signs_ok(kind, weight):
    return all(k == "bar" or (w >= 0 if k == "cable" else w <= 0) for k, w in zip(kind, weight))


def is_triangular(low):
    n = len(low)
    return all(low[i][i] == 1 and all(low[i][k] == 0 for k in range(i + 1, n)) for i in range(n))


def is_factored(matrix, low, pivots):
    n = len(pivots)
    return all(matrix[i][j] == total(low[i][k] * pivots[k] * low[j][k] for k in range(n))
               for i in range(n) for j in range(n))


def collect(checks):
    return [tag for good, tag in checks if not good]


# ---------------------------------------------------------------------------------------------------------------
# The checks, one function per kind of certificate
# ---------------------------------------------------------------------------------------------------------------

def rigidity_faults(size, c):
    d, n, e, m, s = (size[k] for k in "dnems")
    ends, pos = c["ends"], c["pos"]
    width = n * d
    rig = rigidity_matrix(ends, pos, d)
    rig_t = transpose(rig, width)
    flex = [flat(v) for v in c["flex"]]
    motions = trivial_motions(pos, d) + flex
    dual = [flat(c["dualTriv"][a][b]) for a in range(d) for b in range(a, d)] + [flat(v) for v in c["dualFlex"]]
    stress, dual_stress = c["stress"], c["dualStress"]
    inverse = [row for joint in c["inverse"] for row in joint]
    inverse_t = transpose(inverse, e)

    def motions_complete():
        for x in range(width):
            for y in range(width):
                known = dot(inverse[x], rig_t[y]) + total(motions[i][x] * dual[i][y] for i in range(len(motions)))
                if known != delta(x, y):
                    return False
        return True

    def stresses_complete():
        for k in range(e):
            for l in range(e):
                known = dot(inverse_t[k], rig[l]) + total(stress[j][k] * dual_stress[j][l] for j in range(s))
                if known != delta(k, l):
                    return False
        return True

    return collect([
        (all(dot(gap, gap) != 0 for gap in spans(ends, pos)), "zeroLength"),
        (all(not any(apply(rig, v)) for v in flex), "flexNotMotion"),
        (all(not any(apply(rig_t, w)) for w in stress), "stressUnbalanced"),
        (all(dot(dual[i], motions[j]) == delta(i, j) for i in range(len(dual)) for j in range(len(motions))),
         "motionsDependent"),
        (all(dot(dual_stress[i], stress[j]) == delta(i, j) for i in range(s) for j in range(s)),
         "stressesDependent"),
        (motions_complete(), "motionsIncomplete"),
        (stresses_complete(), "stressesIncomplete"),
        (c["flexes"] == m and c["stresses"] == s and c["index"] == d * n - e - d * (d + 1) // 2, "countMismatch"),
    ])


def prestress_faults(size, c):
    d, n, m = size["d"], size["n"], size["m"]
    frame, weight = c["frame"], c["prestress"]
    ends = frame["ends"]
    sign = 1 if c["stable"] else -1
    gram = [[sign * mutual_energy(ends, weight, u, v) for v in frame["flex"]] for u in frame["flex"]]
    rig_t = transpose(rigidity_matrix(ends, frame["pos"], d), n * d)
    return rigidity_faults(size, frame) + collect([
        (m > 0, "noFlex"),
        (not any(apply(rig_t, weight)), "prestressUnbalanced"),
        (signs_ok(c["kind"], weight), "memberSign"),
        (is_triangular(c["low"]), "notTriangular"),
        (is_factored(gram, c["low"], c["pivots"]), "factorMismatch"),
        (all(x > 0 for x in c["pivots"]), "pivotNotPositive"),
    ])


def stress_matrix(ends, weight, n):
    table = [[ZERO] * n for _ in range(n)]
    for (a, b), w in zip(ends, weight):
        if a != b:
            table[a][a] += w
            table[b][b] += w
            table[a][b] -= w
            table[b][a] -= w
    return table


def global_faults(size, c):
    d, n, e, r = (size[k] for k in "dner")
    ends, pos, weight = c["ends"], c["pos"], c["prestress"]
    rig_t = transpose(rigidity_matrix(ends, pos, d), n * d)
    matrix = stress_matrix(ends, weight, n)
    squares, weights = c["squares"], c["weights"]
    gaps = spans(ends, pos)

    def affine_kernel():
        for i in range(n):
            for j in range(n):
                known = total(c["lift"][i][k] * squares[k][j] for k in range(r)) + c["affine0"][j] \
                    + total(pos[i][b] * c["affine"][b][j] for b in range(d))
                if known != delta(i, j):
                    return False
        return True

    def no_conic():
        for a in range(d):
            for b in range(d):
                for x in range(d):
                    for y in range(d):
                        known = 2 * total(c["conic"][a][b][k] * gaps[k][x] * gaps[k][y]
                                          for k in range(e) if weight[k] != 0)
                        if known != delta(a, x) * delta(b, y) + delta(b, x) * delta(a, y):
                            return False
        return True

    return collect([
        (not any(apply(rig_t, weight)), "prestressUnbalanced"),
        (signs_ok(c["kind"], weight), "memberSign"),
        (all(x > 0 for x in weights), "weightNotPositive"),
        (all(matrix[i][j] == total(weights[k] * squares[k][i] * squares[k][j] for k in range(r))
             for i in range(n) for j in range(n)), "squareMismatch"),
        (affine_kernel(), "affineKernelOpen"),
        (no_conic(), "conicOpen"),
    ])


def column_energy(k, link, load, inner):
    """Second-order energy of the column with lateral positions 0, inner..., 0."""
    x = [ZERO] + list(inner) + [ZERO]
    bend = total((x[j + 2] - 2 * x[j + 1] + x[j]) ** 2 for j in range(len(inner)))
    slope = total((x[j + 1] - x[j]) ** 2 for j in range(len(inner) + 1))
    return divide(k, 2 * link * link) * bend - divide(load, 2 * link) * slope


def column_matrix(k, link, load, n):
    def hinge(i, j):
        return ONE if j == i + 1 else ZERO

    def bend(i, b):
        return hinge(i, b + 2) - 2 * hinge(i, b + 1) + hinge(i, b)

    def slope(i, b):
        return hinge(i, b + 1) - hinge(i, b)

    return [[divide(k, 2 * link * link) * total(bend(i, b) * bend(j, b) for b in range(n))
             - divide(load, 2 * link) * total(slope(i, b) * slope(j, b) for b in range(n + 1))
             for j in range(n)] for i in range(n)]


def column_faults(size, c):
    k, link, load = c["spring"], c["link"], c["load"]
    case, v = c["evidence"]
    checks = [(k > 0 and link > 0 and load > 0, "parameterNotPositive")]
    if case != "buckled":
        matrix = column_matrix(k, link, load, size["n"])
        checks += [(is_triangular(v["low"]), "notTriangular"),
                   (is_factored(matrix, v["low"], v["pivots"]), "factorMismatch"),
                   (all(x > 0 if case == "stable" else x >= 0 for x in v["pivots"]), "pivotNotPositive")]
    if case != "stable":
        energy = column_energy(k, link, load, v["shape"])
        checks += [(any(v["shape"]), "shapeZero"),
                   (energy == 0 if case == "critical" else energy < 0, "shapeEnergy")]
    return collect(checks)


def cusp_v(a, b, x):
    return x ** 4 / 4 - a / 2 * x ** 2 - b * x


def cusp_f(a, b, x):
    return x ** 3 - a * x - b


def cusp_faults(size, c):
    a, b = c["a"], c["b"]
    case, v = c["evidence"]
    disc = 4 * a ** 3 - 27 * b ** 2
    if case == "single":
        lo, hi = v["lo"], v["hi"]
        return collect([(disc < 0 or a <= 0, "regionMismatch"), (lo < hi, "rootOrder"),
                        (cusp_f(a, b, lo) < 0 < cusp_f(a, b, hi), "signMismatch")])
    if case == "fold":
        r = v["r"]
        return collect([(r > 0 and a == 3 * r ** 2 and b == 2 * r ** 3, "regionMismatch"),
                        (v["jump"] == 3 * r, "rootWrong"),
                        (v["release"] == cusp_v(a, b, -r) - cusp_v(a, b, 2 * r), "energyMismatch")])
    if case == "wells":
        x, y, z = v["x"], v["y"], v["z"]
        top = cusp_v(a, b, y)
        return collect([(disc > 0, "regionMismatch"), (all(cusp_f(a, b, t) == 0 for t in (x, y, z)), "rootWrong"),
                        (x < y < z, "rootOrder"),
                        (v["left"] == top - cusp_v(a, b, x) and v["right"] == top - cusp_v(a, b, z),
                         "energyMismatch")])
    t = [v["t0"], v["t1"], v["t2"], v["t3"]]
    f = [cusp_f(a, b, x) for x in t]
    return collect([(disc > 0, "regionMismatch"), (t[0] < t[1] < t[2] < t[3], "rootOrder"),
                    (f[0] < 0 < f[1] and f[2] < 0 < f[3], "signMismatch")])


def center(mass, pos, axis):
    return divide(total(m * p[axis] for m, p in zip(mass, pos)), total(mass))


def momentum(mass, vel, axis):
    return total(m * v[axis] for m, v in zip(mass, vel))


def spin(mass, pos, vel):
    """Angular momentum about the centre of mass."""
    cx, cy = center(mass, pos, 0), center(mass, pos, 1)
    return total(m * ((p[0] - cx) * v[1] - (p[1] - cy) * v[0]) for m, p, v in zip(mass, pos, vel))


def advance(ends, mass, gravity, dt, tension, reaction, pos, vel):
    """One exact time step: velocities first, then positions with the new velocities."""
    pull = apply(transpose(rigidity_matrix(ends, pos, 2), 2 * len(pos)), tension)
    new_vel = [[vel[i][c] + dt * divide(reaction[i][c] - pull[2 * i + c] - (mass[i] * gravity if c == 1 else 0),
                                        mass[i]) for c in range(2)] for i in range(len(pos))]
    new_pos = [[pos[i][c] + dt * new_vel[i][c] for c in range(2)] for i in range(len(pos))]
    return new_pos, new_vel


def still_standing(earlier, later):
    return all(a or not b for a, b in zip(earlier, later))


def trajectory_faults(size, c):
    n = size["n"]
    mass, steps = c["mass"], c["steps"]
    before = [(c["pos"], c["vel"])] + [(t["pos"], t["vel"]) for t in steps[:-1]]
    stages = list(zip(before, steps))

    def level(pos, reaction):
        heights = {pos[i][1] for i in range(n) if reaction[i][0] != 0}
        return len(heights) <= 1

    def base_moment(pos, reaction):
        cx = center(mass, pos, 0)
        return total((pos[i][0] - cx) * reaction[i][1] for i in range(n))

    return collect([
        (n > 0 and all(m > 0 for m in mass), "massNotPositive"),
        (all(t["dt"] > 0 for t in steps), "stepNotPositive"),
        (all(on or w == 0 for t in steps for on, w in zip(t["members"], t["tension"])), "removedMemberLoaded"),
        (all(on or not any(r) for t in steps for on, r in zip(t["supports"], t["reaction"])),
         "removedSupportLoaded"),
        (all(still_standing(a["members"], b["members"]) and still_standing(a["supports"], b["supports"])
             for i, a in enumerate(steps) for b in steps[i + 1:]), "restored"),
        (all(r[1] >= 0 for t in steps for r in t["reaction"]), "supportPulls"),
        (momentum(mass, c["vel"], 0) == 0 and spin(mass, c["pos"], c["vel"]) == 0, "startMoving"),
        (all(total(r[0] for r in t["reaction"]) == 0 for t in steps), "horizontalImpulse"),
        (all(level(pos, t["reaction"]) for (pos, _), t in stages), "baseNotLevel"),
        (all(base_moment(pos, t["reaction"]) == 0 for (pos, _), t in stages), "baseMomentOpen"),
        (all(advance(c["ends"], mass, c["gravity"], t["dt"], t["tension"], t["reaction"], pos, vel)
             == (t["pos"], t["vel"]) for (pos, vel), t in stages), "stateMismatch"),
    ])


def mirror_faults(size, c):
    n, e = size["n"], size["e"]
    ends, mass, sm, se = c["ends"], c["mass"], c["swapMass"], c["swapMember"]

    def even(field):
        return all(field[sm[i]][0] == -field[i][0] and field[sm[i]][1] == field[i][1] for i in range(n))

    def reflected(j):
        a, b = ends[j]
        return ends[se[j]] in ((sm[a], sm[b]), (sm[b], sm[a]))

    return collect([
        (all(m > 0 for m in mass), "massNotPositive"),
        (all(sm[sm[i]] == i for i in range(n)) and all(se[se[j]] == j for j in range(e)), "notInvolution"),
        (all(mass[sm[i]] == mass[i] for i in range(n)) and all(reflected(j) for j in range(e)), "frameNotMirrored"),
        (even(c["pos"]) and even(c["vel"]), "stateNotMirrored"),
        (all(members[se[j]] == members[j] for members, _ in c["schedule"] for j in range(e))
         and all(supports[sm[i]] == supports[i] for _, supports in c["schedule"] for i in range(n)),
         "cutsNotMirrored"),
    ])


def one_sided_faults(size, c):
    mass, gravity, arm, reaction = c["mass"], c["gravity"], c["arm"], c["reaction"]
    return collect([
        (mass > 0 and gravity > 0 and arm > 0, "parameterNotPositive"),
        (all(arm <= x for x in c["offset"]), "supportInside"),
        (all(r >= 0 for r in reaction), "supportPulls"),
        (mass * c["sink"] == mass * gravity - total(reaction), "balanceMismatch"),
        (c["moment"] == dot(c["offset"], reaction), "momentMismatch"),
    ])


def release_faults(size, c):
    mass, inertia, gravity, arm = c["mass"], c["inertia"], c["gravity"], c["arm"]
    alpha, reaction = c["spinUp"], c["reaction"]
    down = mass * alpha * arm == mass * gravity - reaction
    if c["held"] is None:
        height_ok, laws = True, down and inertia * alpha == reaction * arm
    else:
        height, side = c["held"]
        height_ok = height > 0
        laws = down and -mass * alpha * height == side and inertia * alpha == reaction * arm + side * height
    return collect([
        (mass > 0 and inertia > 0 and gravity > 0 and arm > 0 and height_ok, "parameterNotPositive"),
        (laws, "releaseMismatch"),
    ])


def counter_cut_faults(size, c):
    offset, force, cut, limit_price = c["offset"], c["force"], c["cut"], c["limitPrice"]
    return collect([
        (all(0 <= x <= f for x, f in zip(cut, force)), "limitExceeded"),
        (total(x * (f - y) for x, f, y in zip(offset, force, cut)) == 0, "momentOpen"),
        (c["total"] == total(cut), "totalMismatch"),
        (all(z >= 0 and c["price"] * x <= 1 + z for x, z in zip(offset, limit_price)), "priceInfeasible"),
        (c["total"] <= c["price"] * dot(offset, force) - dot(force, limit_price), "notLeast"),
    ])


def delay_faults(size, c):
    inertia, dt, moment, counter, p, q = (c[k] for k in ("inertia", "dt", "moment", "counter", "wait", "hold"))
    return collect([
        (inertia > 0 and dt > 0 and moment > 0 and counter > 0 and p > 0, "parameterNotPositive"),
        (p * moment <= q * counter, "notStopped"),
        (q * counter < p * moment + counter, "notShortest"),
        (2 * inertia * c["tilt"] == dt * dt * (p * (p + 1 + 2 * q) * moment - q * (q + 1) * counter),
         "tiltMismatch"),
    ])


def latest_faults(size, c):
    inertia, dt, moment = c["inertia"], c["dt"], c["moment"]
    bound = divide(2 * inertia * c["limit"], dt * dt * moment)

    def reach(p):
        return p * (p + 1 + 2 * c["fall"])

    return collect([
        (inertia > 0 and dt > 0 and moment > 0, "parameterNotPositive"),
        (reach(c["delay"]) <= bound, "tiltExceeded"),
        (bound < reach(c["delay"] + 1), "notLatest"),
    ])


FAULTS = {
    "rigidity": rigidity_faults, "prestress": prestress_faults, "global": global_faults, "column": column_faults,
    "cusp": cusp_faults, "trajectory": trajectory_faults, "mirror": mirror_faults, "oneSided": one_sided_faults,
    "release": release_faults, "counterCut": counter_cut_faults, "delay": delay_faults, "latest": latest_faults,
}


def check(value):
    """Verdict on one decoded certificate."""
    try:
        kind, size, data = parse_certificate(value)
    except Refused as reason:
        return {"verdict": "refused", "reason": reason.code, "where": reason.where}
    faults = FAULTS[kind](size, data)
    return {"verdict": "rejected" if faults else "accepted", "faults": faults}


def check_text(text):
    """Verdict on the text of one certificate."""
    try:
        value = load(text)
    except Refused as reason:
        return {"verdict": "refused", "reason": reason.code, "where": reason.where}
    return check(value)


def read_file(path):
    with open(path, "rb") as handle:
        raw = handle.read(MAX_BYTES + 1)
    if len(raw) > MAX_BYTES:
        raise Refused("tooLarge", "file")
    try:
        return raw.decode("utf-8")
    except UnicodeDecodeError:
        raise Refused("notJson", "file") from None


def main(argv):
    if len(argv) != 2:
        sys.stderr.write("usage: rigidity_collapse_cert_checker.py FILE\n")
        return 2
    try:
        value = load(read_file(argv[1]))
    except Refused as reason:
        print(json.dumps({"verdict": "refused", "reason": reason.code, "where": reason.where}))
        return 2
    except OSError as problem:
        sys.stderr.write("cannot read the file: " + str(problem.strerror) + "\n")
        return 2
    if isinstance(value, dict) and "certificates" in value:
        if value.get("format") != FORMAT or not isinstance(value["certificates"], list):
            print(json.dumps({"verdict": "refused", "reason": "unknownFormat", "where": "format"}))
            return 2
        items = value["certificates"]
    else:
        items = [value]
    status = 0
    for i, item in enumerate(items):
        name = item.get("name") if isinstance(item, dict) else None
        verdict = check(item)
        print(json.dumps({"name": name if isinstance(name, str) else "#" + str(i), **verdict}))
        status = max(status, {"accepted": 0, "rejected": 1, "refused": 2}[verdict["verdict"]])
    return status


if __name__ == "__main__":
    sys.exit(main(sys.argv))
