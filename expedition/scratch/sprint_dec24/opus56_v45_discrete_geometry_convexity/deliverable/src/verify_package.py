#!/usr/bin/env python3
"""Independent verifier for the convexity, linear programming and lattice polygon certificates.

It uses the Python standard library, integers and exact fractions. It does five things.

1. It compares every file with SHA256SUMS.
2. It checks every stored certificate with a second implementation of the Lean checker and compares
   the exact fault code with the code that the Lean kernel confirmed.
3. It rebuilds the random mutants from a fixed seed and compares them with the stored ones.
4. It recomputes what each accepted certificate states with a different method.
5. It tests the lattice theorems on all small cases and rejects tampered packages.

Run `verify_package.py --write` to rebuild the stored data. Without arguments nothing is written.
"""

import hashlib
import json
import sys
from fractions import Fraction
from itertools import combinations, product
from math import gcd, lcm
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LIBRARY = "DiscreteGeometryConvexity"
MAX_SIZE = 12
MAX_STEPS = 40
MUTANT_COUNT = 1400
CODE_FLOOR = 8
CODE_CAP = 90
SEED = 20261228
PARTS = 8

FAULTS = {
    1: "unknownKind", 2: "badArity", 3: "badShape", 4: "badSize", 5: "badDenominator",
    6: "negativeWeight", 7: "indexRange", 8: "duplicateIndex",
    10: "weightSum", 11: "partsOverlap", 12: "pointMismatch", 13: "affineMismatch", 14: "supportTooLarge",
    20: "tooFewSets", 21: "witnessFails", 22: "multiplierFails",
    30: "systemMismatch", 31: "dualNegative", 32: "dualNotSeparating", 33: "pointBeyondPlane",
    34: "queryNotSeparated",
    40: "primalInfeasible", 41: "dualInfeasible", 42: "valueGap",
    50: "degenerate", 51: "notElementary", 52: "pointOutside", 53: "pointIsCorner",
    60: "notUnitTriangle", 61: "vertexRepeated", 62: "trianglesOverlap", 63: "badStep",
    64: "boundaryMismatch", 65: "areaMismatch", 66: "interiorMismatch",
    70: "badParameter", 71: "volumeMismatch", 72: "countMismatch",
    80: "notLeftTurn", 81: "pointOutsideHull",
}
CODE = {name: code for code, name in FAULTS.items()}

KINDS = {1: "Radon partition", 2: "no Radon partition", 3: "Caratheodory", 4: "Helly", 5: "Helly sharpness",
         6: "Farkas solution", 7: "Farkas refutation", 8: "separation", 9: "linear program",
         10: "elementary triangle", 11: "extra lattice point", 12: "Pick triangulation", 13: "Reeve tetrahedron",
         14: "convex hull"}


class Fault(Exception):
    """A refused certificate."""


def need(condition, message):
    """Stop the whole run when a condition fails."""
    if not condition:
        raise ValueError(message)


# ---------------------------------------------------------------------------
# The checker, written independently of the Lean source
# ---------------------------------------------------------------------------

def demand(condition, name):
    if not condition:
        raise Fault(name)


def inner(u, v):
    return sum(a * b for a, b in zip(u, v))


def combine(weights, rows, width):
    """The combination of the rows with the given weights."""
    total = [0] * width
    for weight, row in zip(weights, rows):
        total = [t + weight * entry for t, entry in zip(total, row)]
    return total


def is_table(rows, height, width):
    return len(rows) == height and {len(row) for row in rows} <= {width}


def demand_sizes(*values):
    demand(min(values) >= 0 and max(values) <= MAX_SIZE, "badSize")


def turn(a, b, c):
    """Twice the signed area of a triangle."""
    return a[0] * (b[1] - c[1]) + b[0] * (c[1] - a[1]) + c[0] * (a[1] - b[1])


def closed_area(cycle):
    """Twice the signed area inside a cycle."""
    return sum(p[0] * q[1] - q[0] * p[1] for p, q in zip(cycle, cycle[1:] + cycle[:1]))


def head_is(fields, count, rows, exact=False):
    """Whether the first row has the given length and there are enough rows."""
    demand(len(fields) == rows if exact else len(fields) >= rows, "badArity")
    demand(len(fields[0]) == count, "badArity")


def check_radon(fields):
    head_is(fields, 2, 3)
    (d, m), left, right, points = fields[0], fields[1], fields[2], fields[3:]
    demand_sizes(d, m)
    demand(len(left) == len(right) == m and is_table(points, m, d), "badShape")
    demand(min(left + right, default=0) >= 0, "negativeWeight")
    demand(sum(left) == sum(right) > 0, "weightSum")
    demand(not any(a and b for a, b in zip(left, right)), "partsOverlap")
    demand(combine(left, points, d) == combine(right, points, d), "pointMismatch")


def check_no_radon(fields):
    head_is(fields, 2, 3)
    (d, m), scale, shift, table = fields[0], fields[1], fields[2], fields[3:]
    demand_sizes(d, m)
    demand(len(scale) == len(shift) == m and is_table(table, 2 * m, d), "badShape")
    demand(all(value > 0 for value in scale), "badDenominator")
    for i in range(m):
        values = [inner(table[i], point) + shift[i] for point in table[m:]]
        demand(values == [0] * i + [scale[i]] + [0] * (m - 1 - i), "affineMismatch")


def check_caratheodory(fields):
    head_is(fields, 4, 4)
    (d, m, k, q), target, chosen, weights, points = fields[0], fields[1], fields[2], fields[3], fields[4:]
    demand_sizes(d, m, k)
    demand(len(target) == d and len(chosen) == len(weights) == k and is_table(points, m, d), "badShape")
    demand(k - 1 <= d, "supportTooLarge")
    demand(q >= 1, "badDenominator")
    demand(set(chosen) <= set(range(m)), "indexRange")
    demand(len(set(chosen)) == len(chosen), "duplicateIndex")
    demand(not any(weight < 0 for weight in weights), "negativeWeight")
    demand(sum(weights) == q, "weightSum")
    demand(combine(weights, [points[i] for i in chosen], d) == target, "pointMismatch")


def demand_witnesses(n, bounds, scale, rows, points):
    for j in range(n):
        for i in range(n):
            demand(i == j or inner(rows[i], points[j]) <= bounds[i] * scale[j], "witnessFails")


def check_helly(fields):
    head_is(fields, 2, 3)
    (d, n), bounds, scale, table = fields[0], fields[1], fields[2], fields[3:]
    demand_sizes(d, n)
    demand(len(bounds) == len(scale) == n and is_table(table, 2 * n, d), "badShape")
    demand(n > d + 1, "tooFewSets")
    demand(all(q >= 1 for q in scale), "badDenominator")
    demand_witnesses(n, bounds, scale, table[:n], table[n:])


def check_helly_sharp(fields):
    head_is(fields, 2, 4)
    (d, n), bounds, scale, factors, table = fields[0], fields[1], fields[2], fields[3], fields[4:]
    demand_sizes(d, n)
    demand(len(bounds) == len(scale) == len(factors) == n and is_table(table, 2 * n, d), "badShape")
    demand(all(q >= 1 for q in scale), "badDenominator")
    demand_witnesses(n, bounds, scale, table[:n], table[n:])
    demand(all(y >= 0 for y in factors), "negativeWeight")
    demand(not any(combine(factors, table[:n], d)) and inner(bounds, factors) < 0, "multiplierFails")


def check_farkas_solution(fields):
    head_is(fields, 3, 3)
    (m, n, q), bounds, x, rows = fields[0], fields[1], fields[2], fields[3:]
    demand_sizes(m, n)
    demand(len(bounds) == m and len(x) == n and is_table(rows, m, n), "badShape")
    demand(q >= 1, "badDenominator")
    demand(all(value >= 0 for value in x), "negativeWeight")
    demand([inner(row, x) for row in rows] == [q * b for b in bounds], "systemMismatch")


def check_farkas_refutation(fields):
    head_is(fields, 2, 3)
    (m, n), bounds, y, rows = fields[0], fields[1], fields[2], fields[3:]
    demand_sizes(m, n)
    demand(len(bounds) == len(y) == m and is_table(rows, m, n), "badShape")
    demand(min(combine(y, rows, n), default=0) >= 0, "dualNegative")
    demand(inner(y, bounds) < 0, "dualNotSeparating")


def check_separation(fields):
    head_is(fields, 4, 3)
    (d, m, q, level), normal, target, points = fields[0], fields[1], fields[2], fields[3:]
    demand_sizes(d, m)
    demand(len(normal) == len(target) == d and is_table(points, m, d), "badShape")
    demand(q >= 1, "badDenominator")
    demand(all(inner(normal, point) <= level for point in points), "pointBeyondPlane")
    demand(inner(normal, target) > level * q, "queryNotSeparated")


def check_program(fields):
    head_is(fields, 4, 5)
    (m, n, qx, qy), bounds, gains, x, y, rows = (fields[0], fields[1], fields[2], fields[3], fields[4],
                                                 fields[5:])
    demand_sizes(m, n)
    demand([len(bounds), len(gains), len(x), len(y)] == [m, n, n, m] and is_table(rows, m, n), "badShape")
    demand(min(qx, qy) >= 1, "badDenominator")
    demand(min(x + y, default=0) >= 0, "negativeWeight")
    demand(all(inner(row, x) <= qx * b for row, b in zip(rows, bounds)), "primalInfeasible")
    demand(all(value >= qy * c for value, c in zip(combine(y, rows, n), gains)), "dualInfeasible")
    demand(qy * inner(gains, x) == qx * inner(bounds, y), "valueGap")


def corners_of(row):
    return tuple(row[0:2]), tuple(row[2:4]), tuple(row[4:6])


def check_elementary(fields):
    head_is(fields, 6, 1, exact=True)
    area = turn(*corners_of(fields[0]))
    demand(area != 0, "degenerate")
    demand(area in (1, -1), "notElementary")


def check_extra_point(fields):
    head_is(fields, 6, 2, exact=True)
    demand(len(fields[1]) == 2, "badArity")
    a, b, c = corners_of(fields[0])
    p = tuple(fields[1])
    area = turn(a, b, c)
    demand(area != 0, "degenerate")
    demand(all(part * area >= 0 for part in (turn(a, b, p), turn(b, c, p), turn(c, a, p))), "pointOutside")
    demand(p not in (a, b, c), "pointIsCorner")


def split_by_edge(s, t):
    """Whether the line through some edge of s has t on the side away from s."""
    return any(max(turn(s[i], s[(i + 1) % 3], corner) for corner in t) <= 0 for i in range(3))


def grow(steps, first):
    """Glue the triangles one by one. Returns the boundary, the interior points and the triangles."""
    boundary, inside, triangles = list(first), [], [first]
    for row in steps:
        ear = len(row) == 4 and row[1] == 0
        demand(ear or (len(row) == 2 and row[1] == 1), "badStep")
        cut = max(row[0], 0) % (len(boundary) + 1)
        cycle = boundary[cut:] + boundary[:cut]
        demand(len(cycle) >= (2 if ear else 3), "badStep")
        if ear:
            corner = tuple(row[2:])
            new = (cycle[1], cycle[0], corner)
            demand(turn(*new) == 1, "notUnitTriangle")
            demand(corner not in cycle[2:] + inside, "vertexRepeated")
            boundary = cycle[1:] + [cycle[0], corner]
        else:
            new = (cycle[2], cycle[1], cycle[0])
            demand(turn(*new) == 1, "notUnitTriangle")
            boundary = cycle[2:] + [cycle[0]]
        demand(all(split_by_edge(old, new) or split_by_edge(new, old) for old in triangles), "trianglesOverlap")
        if not ear:
            inside.append(cycle[1])
        triangles.append(new)
    return boundary, inside, triangles


def check_pick(fields):
    head_is(fields, 2, 4)
    demand(len(fields[3]) == 6, "badArity")
    area, inner_count = fields[0]
    demand(len(fields[1]) == len(fields[2]), "badShape")
    demand(len(fields) - 4 <= MAX_STEPS, "badSize")
    first = corners_of(fields[3])
    demand(turn(*first) == 1, "notUnitTriangle")
    boundary, inside, _ = grow(fields[4:], first)
    demand(boundary == list(zip(fields[1], fields[2])), "boundaryMismatch")
    demand(closed_area(boundary) == area, "areaMismatch")
    demand(len(inside) == inner_count, "interiorMismatch")


def check_reeve(fields):
    head_is(fields, 4, 1, exact=True)
    r, inside, border, volume = fields[0]
    demand(r > 0, "badParameter")
    demand(volume == r, "volumeMismatch")
    demand((inside, border) == (0, 4), "countMismatch")


def check_hull(fields):
    head_is(fields, 3, 2)
    (m, k, area), chosen, points = fields[0], fields[1], fields[2:]
    demand_sizes(m, k)
    demand(len(chosen) == k and is_table(points, m, 2), "badShape")
    demand(k > 2, "tooFewSets")
    demand(set(chosen) <= set(range(m)), "indexRange")
    cycle = [points[i] for i in chosen]
    demand(all(turn(cycle[i - 2], cycle[i - 1], cycle[i]) > 0 for i in range(k)), "notLeftTurn")
    demand(all(turn(cycle[i - 1], cycle[i], p) >= 0 for i in range(k) for p in points), "pointOutsideHull")
    demand(closed_area(cycle) == area, "areaMismatch")


CHECKS = {1: check_radon, 2: check_no_radon, 3: check_caratheodory, 4: check_helly, 5: check_helly_sharp,
          6: check_farkas_solution, 7: check_farkas_refutation, 8: check_separation, 9: check_program,
          10: check_elementary, 11: check_extra_point, 12: check_pick, 13: check_reeve, 14: check_hull}


def verdict(kind, fields):
    """Zero for an accepted certificate, the fault code otherwise."""
    if kind not in CHECKS:
        return CODE["unknownKind"]
    try:
        CHECKS[kind](fields)
    except Fault as fault:
        return CODE[str(fault)]
    return 0


# ---------------------------------------------------------------------------
# Exact linear algebra
# ---------------------------------------------------------------------------

def solve(columns, target):
    """The solution of a system with independent columns, or None."""
    height = len(target)
    rows = [[Fraction(column[i]) for column in columns] + [Fraction(target[i])] for i in range(height)]
    for j in range(len(columns)):
        pivot = next((i for i in range(j, height) if rows[i][j]), None)
        if pivot is None:
            return None
        rows[j], rows[pivot] = rows[pivot], rows[j]
        factor = Fraction(1) * rows[j][j].denominator * Fraction(1, rows[j][j].numerator)
        rows[j] = [entry * factor for entry in rows[j]]
        for i in range(height):
            if i != j and rows[i][j]:
                factor = rows[i][j]
                rows[i] = [entry - factor * other for entry, other in zip(rows[i], rows[j])]
    if any(row[-1] for row in rows[len(columns):]):
        return None
    return [row[-1] for row in rows[:len(columns)]]


def basic_solutions(columns, target):
    """All nonnegative solutions supported on independent columns."""
    for size in range(min(len(columns), len(target)) + 1):
        for chosen in combinations(range(len(columns)), size):
            values = solve([columns[j] for j in chosen], target)
            if values is not None and all(value >= 0 for value in values):
                full = [Fraction(0)] * len(columns)
                for j, value in zip(chosen, values):
                    full[j] = value
                yield full


def solvable(columns, target):
    """Whether a nonnegative solution exists. A solvable system has a basic solution."""
    return next(basic_solutions(columns, target), None) is not None


def in_hull(points, target):
    return solvable([list(p) + [1] for p in points], list(target) + [1])


def eliminate(rows, d):
    """Fourier-Motzkin elimination: whether the inequalities row[:d] . x <= row[d] have a solution."""
    rows = {tuple(row) for row in rows}
    for k in range(d):
        lower = [row for row in rows if row[k] < 0]
        upper = [row for row in rows if row[k] > 0]
        rows = {row for row in rows if row[k] == 0}
        for low, high in product(lower, upper):
            new = [high[k] * a - low[k] * b for a, b in zip(low, high)]
            common = gcd(*new) or 1
            rows.add(tuple(entry // common for entry in new))
    return all(row[d] >= 0 for row in rows)


def transpose(rows, width):
    return [[row[j] for row in rows] for j in range(width)]


def best_program(bounds, gains, rows):
    """An optimal basic solution of: maximise gains . x with rows x <= bounds and x >= 0."""
    n = len(gains)
    columns = transpose(rows, n) + [[int(i == j) for i in range(len(bounds))] for j in range(len(bounds))]
    return max((x[:n] for x in basic_solutions(columns, bounds)), key=lambda x: inner(gains, x))


# ---------------------------------------------------------------------------
# Lattice geometry by scanning
# ---------------------------------------------------------------------------

def segment_has(a, b, p):
    return (turn(a, b, p) == 0 and min(a[0], b[0]) <= p[0] <= max(a[0], b[0])
            and min(a[1], b[1]) <= p[1] <= max(a[1], b[1]))


def scan_polygon(cycle):
    """The numbers of interior and boundary lattice points, by the crossing rule for every point of the box."""
    edges = list(zip(cycle, cycle[1:] + cycle[:1]))
    xs = [p[0] for p in cycle]
    ys = [p[1] for p in cycle]
    inside = border = 0
    for p in product(range(min(xs), max(xs) + 1), range(min(ys), max(ys) + 1)):
        if any(segment_has(a, b, p) for a, b in edges):
            border += 1
            continue
        crossings = 0
        for a, b in edges:
            low, high = (a, b) if a[1] < b[1] else (b, a)
            if low[1] <= p[1] < high[1] and turn(low, high, p) > 0:
                crossings += 1
        inside += crossings % 2
    return inside, border


def border_count(cycle):
    return sum(gcd(p[0] - q[0], p[1] - q[1]) for p, q in zip(cycle, cycle[1:] + cycle[:1]))


def hull_cycle(points):
    """The corners of the convex hull in counterclockwise order, by Andrew's sweep."""
    points = sorted(set(map(tuple, points)))
    chains = []
    for order in (points, points[::-1]):
        chain = []
        for p in order:
            while len(chain) > 1 and turn(chain[-2], chain[-1], p) <= 0:
                chain.pop()
            chain.append(p)
        chains.append(chain[:-1])
    return chains[0] + chains[1]


def det3(u, v, w):
    return (u[0] * (v[1] * w[2] - v[2] * w[1]) - u[1] * (v[0] * w[2] - v[2] * w[0])
            + u[2] * (v[0] * w[1] - v[1] * w[0]))


def tetrahedron_counts(corners):
    """Interior and boundary lattice points of a tetrahedron, by signs of determinants."""
    def volume(a, b, c, d):
        return det3(*[[x - y for x, y in zip(p, a)] for p in (b, c, d)])
    whole = volume(*corners)
    inside = border = 0
    box = [range(min(p[k] for p in corners), max(p[k] for p in corners) + 1) for k in range(3)]
    for p in product(*box):
        parts = [volume(*(p if j == i else corner for j, corner in enumerate(corners))) * whole for i in range(4)]
        if min(parts) > 0:
            inside += 1
        elif min(parts) == 0:
            border += 1
    return inside, border, abs(whole)


def reeve_corners(r):
    return (0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, r)


# ---------------------------------------------------------------------------
# Meaning of the accepted certificates, by another method
# ---------------------------------------------------------------------------

def scaled(values, q):
    return [Fraction(value, q) for value in values]


def recheck_meaning(kind, fields):
    """Confirm the statement behind an accepted certificate without using the checker."""
    h = fields[0]
    if kind == 1:
        d, m = h
        left = [fields[3 + j] for j in range(m) if fields[1][j] > 0]
        right = [fields[3 + j] for j in range(m) if fields[1][j] <= 0]
        point = scaled(combine(fields[1], fields[3:], d), sum(fields[1]))
        need(in_hull(left, point) and in_hull(right, point), "Radon point")
    elif kind == 2:
        points = [list(p) + [1] for p in fields[3 + h[1]:]]
        need(solve(points, [0] * (h[0] + 1)) is not None, "affine independence")
    elif kind == 3:
        used = [fields[4 + i] for i in fields[2]]
        need(len(used) <= h[0] + 1 and in_hull(used, scaled(fields[1], h[3])), "hull of the chosen points")
    elif kind in (4, 5):
        d, n = h
        start = 3 if kind == 4 else 4
        rows = [row + [bound] for row, bound in zip(fields[start:start + n], fields[1])]
        need(eliminate(rows, d) == (kind == 4), "common point of all half spaces")
        need(all(eliminate(rows[:j] + rows[j + 1:], d) for j in range(n)), "common points of the others")
    elif kind in (6, 7):
        need(solvable(transpose(fields[3:], h[1]), fields[1]) == (kind == 6), "nonnegative solution")
    elif kind == 8:
        need(not in_hull(fields[3:], scaled(fields[2], h[2])), "point outside the hull")
    elif kind == 9:
        m, n, qx, qy = h
        bounds, gains, x, y, rows = fields[1], fields[2], fields[3], fields[4], fields[5:]
        value = inner(gains, best_program(bounds, gains, rows))
        need(value == Fraction(inner(gains, x), qx) == Fraction(inner(bounds, y), qy), "optimal value")
    elif kind == 10:
        need(scan_polygon(list(corners_of(h))) == (0, 3), "lattice points of the triangle")
    elif kind == 11:
        inside, border = scan_polygon(list(corners_of(h)))
        need(inside + border > 3 and abs(turn(*corners_of(h))) > 1, "extra lattice point")
    elif kind == 12:
        cycle = list(zip(fields[1], fields[2]))
        inside, border = scan_polygon(cycle)
        need((inside, border) == (h[1], len(cycle)) and border == border_count(cycle), "lattice points")
        need(closed_area(cycle) == h[0] == 2 * inside + border - 2, "Pick's formula")
    elif kind == 13:
        need(tetrahedron_counts(reeve_corners(h[0])) == tuple(h[1:]), "Reeve's tetrahedron")
    else:
        corners = hull_cycle(fields[2:])
        listed = [tuple(fields[2 + i]) for i in fields[1]]
        start = listed.index(corners[0])
        need(listed[start:] + listed[:start] == corners and closed_area(corners) == h[2], "convex hull")


# ---------------------------------------------------------------------------
# Generated certificates
# ---------------------------------------------------------------------------

class Rng:
    """A small generator with a fixed rule, so the mutants do not depend on the Python version."""

    def __init__(self, seed):
        self.state = seed

    def below(self, bound):
        """A number from 0 to bound - 1."""
        self.state = (self.state * 6364136223846793005 + 1442695040888963407) % (1 << 64)
        return (self.state >> 33) % bound

    def pick(self, items):
        return items[self.below(len(items))]

    def vector(self, size, reach):
        return [self.below(2 * reach + 1) - reach for _ in range(size)]


def clear(values):
    """Integers and a positive common denominator."""
    q = lcm(*(Fraction(value).denominator for value in values)) if values else 1
    return [int(value * q) for value in values], q


def dependence(points, d):
    """Integer coefficients of an affine dependence of d + 2 points."""
    lifted = [list(p) + [1] for p in points]
    for size in range(1, d + 3):
        values = solve(lifted[:size - 1], lifted[size - 1])
        if values is not None:
            return clear(values + [Fraction(-1)] + [Fraction(0)] * (d + 2 - size))[0]
    raise ValueError("no affine dependence")


def radon_cert(points, d):
    c = dependence(points, d)
    return 1, [[d, len(points)], [max(v, 0) for v in c], [max(-v, 0) for v in c]] + points


def no_radon_cert(points, d):
    m = d + 1
    lifted = transpose([list(p) + [1] for p in points], m)
    rows = []
    for i in range(m):
        rows.append(clear(solve(lifted, [int(i == j) for j in range(m)])))
    return 2, [[d, m], [q for _, q in rows], [w[d] for w, _ in rows]] + [w[:d] for w, _ in rows] + points


def simplex_points(d):
    return [[0] * d] + [[int(i == k) for k in range(d)] for i in range(d)]


def helly_cert(rng, d, n):
    rows = [rng.vector(d, 2) for _ in range(n)]
    bounds = [rng.below(3) for _ in range(n)]
    box = [list(p) for p in product(range(-3, 4), repeat=d)]
    points = []
    for j in range(n):
        good = [p for p in box if all(i == j or inner(rows[i], p) <= bounds[i] for i in range(n))]
        points.append(rng.pick([p for p in good if inner(rows[j], p) > bounds[j]] or good))
    return 4, [[d, n], bounds, [1] * n] + rows + points


def helly_sharp_cert(rng, d):
    n = d + 1
    rows = [[-1] * d] + simplex_points(d)[1:]
    points = simplex_points(d)
    for _ in range(d):
        i, j = rng.below(d), rng.below(d)
        if i != j:
            rows = [[v - row[i] if k == j else v for k, v in enumerate(row)] for row in rows]
            points = [[v + p[j] if k == i else v for k, v in enumerate(p)] for p in points]
    factors = [1 + rng.below(2) for _ in range(n)]
    whole = lcm(*factors)
    bounds = [-1] + [0] * d
    return 5, [[d, n], [b * f for b, f in zip(bounds, factors)], [1] * n,
               [whole // f for f in factors]] + [[v * f for v in row] for row, f in zip(rows, factors)] + points


def farkas_cert(rng, m, n):
    q = 1 + rng.below(3)
    base = [rng.vector(n, 3) for _ in range(m)]
    x = [rng.below(4) for _ in range(n)]
    return 6, [[m, n, q], [inner(row, x) for row in base], x] + [[q * v for v in row] for row in base]


def refutation_cert(rng, m, n):
    while True:
        y = rng.vector(m, 2)
        columns = [rng.vector(m, 3) for _ in range(n)]
        columns = [[-v for v in c] if inner(y, c) < 0 else c for c in columns]
        bounds = rng.vector(m, 3)
        if inner(y, bounds) > 0:
            bounds = [-v for v in bounds]
        if inner(y, bounds) < 0:
            return 7, [[m, n], bounds, y] + transpose(columns, m)


def separation_cert(rng, d, m):
    while True:
        normal, target = rng.vector(d, 2), rng.vector(d, 6)
        q = 1 + rng.below(2)
        points = [rng.vector(d, 3) for _ in range(m)]
        level = max(inner(normal, p) for p in points)
        if inner(normal, target) > level * q:
            return 8, [[d, m, q, level], normal, target] + points


def program_cert(bounds, gains, rows):
    m, n = len(bounds), len(gains)
    x = best_program(bounds, gains, rows)
    negated = [[-v for v in column] for column in transpose(rows, n)]
    y = best_program([-c for c in gains], [-b for b in bounds], negated)
    (x, qx), (y, qy) = clear(x), clear(y)
    return 9, [[m, n, qx, qy], bounds, gains, x, y] + rows


def shear(rng, points, rounds):
    """Apply random integer maps of determinant one and a translation."""
    for _ in range(rounds):
        s = rng.pick([-2, -1, 1, 2])
        points = [(x + s * y, y) for x, y in points]
        points = [(-y, x) for x, y in points]
    a, b = rng.vector(2, 4)
    return [(x + a, y + b) for x, y in points]


def extra_point_cert(rng):
    while True:
        a, b, c = [tuple(rng.vector(2, 4)) for _ in range(3)]
        area = turn(a, b, c)
        if area:
            found = [p for p in product(range(-4, 5), repeat=2) if p not in (a, b, c)
                     and min(area * turn(a, b, p), area * turn(b, c, p), area * turn(c, a, p)) >= 0]
            if found:
                return 11, [[*a, *b, *c], list(rng.pick(found))]


def glue_order(triangles):
    """Steps that build the union of the triangles, by a search with backtracking."""
    first, rest = triangles[0], frozenset(triangles[1:])

    def options(boundary, inside, left):
        k = len(boundary)
        for tri, cut in product(sorted(left), range(k)):
            cycle = boundary[cut:] + boundary[:cut]
            for new in (tri, tri[1:] + tri[:1], tri[2:] + tri[:2]):
                if k > 2 and new == (cycle[2], cycle[1], cycle[0]):
                    yield [cut, 1], cycle[2:] + [cycle[0]], inside + [cycle[1]], left - {tri}
                elif new[:2] == (cycle[1], cycle[0]) and new[2] not in cycle + inside:
                    yield [cut, 0, *new[2]], cycle[1:] + [cycle[0], new[2]], inside, left - {tri}

    def search(boundary, inside, left):
        if not left:
            return []
        for row, border, points, others in options(boundary, inside, left):
            tail = search(border, points, others)
            if tail is not None:
                return [row] + tail
        return None

    steps = search(list(first), [], rest)
    need(steps is not None, "no gluing order")
    return steps


def pick_cert(first, steps):
    boundary, inside, _ = grow(steps, first)
    return 12, [[closed_area(boundary), len(inside)], [p[0] for p in boundary], [p[1] for p in boundary],
                [v for p in first for v in p]] + steps


def cells(squares, halves=()):
    """The unit triangles of a union of unit squares and lower left half squares."""
    squares = list(squares)
    triangles = [((x, y), (x + 1, y), (x, y + 1)) for x, y in squares + list(halves)]
    return triangles + [((x + 1, y), (x + 1, y + 1), (x, y + 1)) for x, y in squares]


def polygon_cert(triangles):
    return pick_cert(triangles[0], glue_order(triangles))


def random_polygon(rng, size):
    first = tuple(shear(rng, [(0, 0), (1, 0), (0, 1)], 1))
    steps = []
    boundary = list(first)
    while len(steps) < size:
        cut = rng.below(len(boundary))
        cycle = boundary[cut:] + boundary[:cut]
        if rng.below(3) == 0:
            row = [cut, 1]
        else:
            row = [cut, 0, cycle[0][0] + rng.below(5) - 2, cycle[0][1] + rng.below(5) - 2]
        try:
            boundary = grow(steps + [row], first)[0]
        except Fault:
            continue
        steps.append(row)
    return pick_cert(first, steps)


def hull_cert(points):
    corners = hull_cycle(points)
    return 14, [[len(points), len(corners), closed_area(corners)], [points.index(list(p)) for p in corners]] + points


def named_polygons():
    """Polygons with known shapes: square, right triangles, parallelograms, L shapes, a U shape and a frame part."""
    square = cells([(0, 0)])
    triangle3 = cells([(0, 0), (1, 0), (0, 1)], [(2, 0), (1, 1), (0, 2)])
    triangle4 = cells([(x, y) for x, y in product(range(3), repeat=2) if x + y < 3], [(x, 3 - x) for x in range(4)])
    big_square = cells(product(range(3), repeat=2))
    l_shape = cells([(0, 0), (1, 0), (2, 0), (0, 1), (0, 2)])
    thick_l = cells([(x, y) for x, y in product(range(4), repeat=2) if x < 2 or y < 2])
    u_shape = cells([(0, 0), (1, 0), (2, 0), (0, 1), (2, 1)])
    slanted = [tuple((x + 2 * y, y) for x, y in t) for t in cells([(0, 0), (1, 0), (0, 1), (1, 1)])]
    steep = [tuple((x + y, x + 2 * y) for x, y in t) for t in cells([(0, 0), (1, 0), (2, 0)])]
    return [square, triangle3, triangle4, big_square, l_shape, thick_l, u_shape, slanted, steep]


def valid_certificates():
    """Certificates that must be accepted."""
    rng = Rng(SEED + 1)
    certs = []
    for d in (1, 1, 2, 2, 2, 3, 3, 4, 5):
        certs.append(radon_cert([rng.vector(d, 4) for _ in range(d + 2)], d))
    certs.append(radon_cert([[0, 0], [2, 0], [2, 2], [0, 2]], 2))
    for d in range(6):
        certs.append(no_radon_cert(simplex_points(d), d))
    for d in (1, 2, 2, 3, 3):
        points = [rng.vector(d, 3) for _ in range(d + 1)]
        while solve([p + [1] for p in points], [0] * (d + 1)) is None:
            points = [rng.vector(d, 3) for _ in range(d + 1)]
        certs.append(no_radon_cert(points, d))
    for d, m in ((1, 4), (2, 5), (2, 6), (2, 7), (3, 6), (3, 8), (4, 7), (5, 9)):
        points = [rng.vector(d, 5) for _ in range(m)]
        chosen = sorted(range(m), key=lambda _: rng.below(1000))[:d + 1]
        weights = [rng.below(5) + 1 for _ in chosen]
        target = combine(weights, [points[i] for i in chosen], d)
        certs.append((3, [[d, m, d + 1, sum(weights)], target, chosen, weights] + points))
    for d in range(1, 6):
        certs.append((3, [[d, d + 1, d + 1, d + 1], [1] * d, list(range(d + 1)), [1] * (d + 1)] + simplex_points(d)))
    for d, n in ((1, 3), (1, 4), (2, 4), (2, 4), (2, 5), (2, 5), (3, 5), (3, 5)):
        certs.append(helly_cert(rng, d, n))
    certs += [helly_sharp_cert(rng, d) for d in (1, 2, 2, 3, 3, 4, 5)]
    for m, n in ((1, 2), (2, 2), (2, 3), (3, 3), (3, 4), (2, 5), (4, 4)):
        certs.append(farkas_cert(rng, m, n))
        certs.append(refutation_cert(rng, m, n))
    for d, m in ((1, 3), (2, 3), (2, 4), (2, 6), (3, 4), (3, 6), (4, 5)):
        certs.append(separation_cert(rng, d, m))
    certs.append(program_cert([4, 5], [3, 2], [[1, 2], [2, 1]]))
    for m, n in ((1, 1), (1, 3), (2, 2), (2, 3), (3, 2), (3, 3), (3, 3), (4, 3)):
        rows = [[rng.below(4) + 1 for _ in range(n)] for _ in range(m)]
        certs.append(program_cert([rng.below(9) + 1 for _ in range(m)], [rng.below(6) + 1 for _ in range(n)], rows))
    certs.append(program_cert([4, -1, 3], [1, 1], [[1, 1], [-1, 0], [0, 1]]))
    for rounds in range(8):
        p, q, r = shear(rng, [(0, 0), (1, 0), (0, 1)], rounds % 4)
        certs.append((10, [[*p, *q, *r] if rounds % 3 else [*p, *r, *q]]))
    certs += [extra_point_cert(rng) for _ in range(8)]
    certs += [polygon_cert(triangles) for triangles in named_polygons()]
    certs += [random_polygon(rng, size) for size in (1, 2, 3, 5, 8, 12, 16)]
    certs += [(13, [[r, 0, 4, r]]) for r in (1, 2, 3, 4, 5, 7, 12, 30, 97)]
    for m in (3, 4, 5, 6, 8, 9, 10, 12):
        points = [rng.vector(2, 5) for _ in range(m)]
        while len(hull_cycle(points)) < 3 or len(set(map(tuple, points))) < m:
            points = [rng.vector(2, 5) for _ in range(m)]
        certs.append(hull_cert(points))
    certs.append(hull_cert([[0, 0], [1, 0], [2, 0], [2, 1], [2, 2], [1, 2], [0, 2], [0, 1], [1, 1]]))
    return certs


def edge_cases():
    """Certificates at the exact limit of a test, each with the verdict worked out by hand."""
    first = ((0, 0), (1, 0), (0, 1))
    boundary = list(first)
    strip = []
    for _ in range(41):
        # the free edge joins the last lower and the last upper point of a strip of width one
        low, high = (max(p for p in boundary if p[1] == level) for level in (0, 1))
        new = (high[0] + 1, 1) if low[0] > high[0] else (low[0] + 1, 0)
        cut = boundary.index(low)
        strip.append([cut, 0, *new])
        boundary = boundary[cut + 1:] + boundary[:cut] + [low, new]
    return [
        (0, pick_cert(first, strip[:40])),
        (4, pick_cert(first, strip)),
        (2, (1, [[0, 0], []])),
        (10, (1, [[0, 0], [], []])),
        (0, (3, [[1, 1, 1, 1], [3], [0], [1], [3]])),
        (5, (3, [[1, 1, 1, 0], [0], [0], [0], [3]])),
        (6, (3, [[1, 2, 2, 1], [3], [0, 1], [-1, 2], [1], [2]])),
        (0, (5, [[1, 2], [-1, 0], [1, 1], [1, 1], [-1], [1], [0], [1]])),
        (22, (5, [[1, 2], [-1, 0], [1, 1], [0, 0], [-1], [1], [0], [1]])),
        (5, (6, [[1, 1, 0], [5], [0], [3]])),
        (5, (8, [[1, 1, 0, 2], [1], [5], [2]])),
        (34, (8, [[1, 1, 1, 2], [1], [2], [2]])),
        (5, (9, [[1, 1, 0, 1], [1], [1], [0], [1], [1]])),
        (5, (9, [[1, 1, 1, 0], [1], [1], [1], [0], [1]])),
        (20, (14, [[3, 2, 0], [0, 1], [0, 0], [1, 0], [0, 1]])),
        (0, (14, [[3, 3, 1], [0, 1, 2], [0, 0], [1, 0], [0, 1]])),
        (81, (14, [[4, 3, 1], [0, 1, 2], [0, 0], [1, 0], [0, 1], [1, 1]])),
        (80, (14, [[4, 4, 4], [0, 1, 2, 3], [0, 0], [1, 0], [2, 0], [0, 2]])),
    ]


def restructure(rng, kind, fields):
    """A change that keeps the shape of the certificate intact: one more or one fewer building block."""
    if kind == 1:
        i = rng.below(fields[0][1])
        fields[1][i] += 1
        fields[2][rng.below(fields[0][1])] += 1
    elif kind == 3:
        fields[0][2] += 1
        fields[2].append(rng.below(fields[0][1]))
        fields[3].append(rng.below(2))
    elif kind == 4:
        n = fields[0][1]
        fields[0][1] -= 1
        del fields[2 + 2 * n], fields[2 + n], fields[2][-1], fields[1][-1]
    elif kind == 12:
        i = rng.below(len(fields[1]))
        fields.append([rng.below(len(fields[1])), 0, fields[1][i] + rng.below(3) // 2, fields[2][i]])
    else:
        fields[0][0] += 1


def mutate(rng, base):
    """One random change of a random certificate."""
    kind, fields = rng.pick(base)
    fields = [list(row) for row in fields]
    index = rng.below(len(fields)) if rng.below(2) else rng.below(min(len(fields), 5))
    row = fields[index]
    action = rng.below(17)
    if action == 16:
        restructure(rng, kind, fields)
    elif action == 0:
        kind = rng.below(18)
    elif action == 1:
        del fields[index]
    elif action == 2:
        fields.append(list(row))
    elif action == 3 and row:
        row.pop()
    elif action == 4 and len(row) > 1:
        i, j = rng.below(len(row)), rng.below(len(row))
        row[i], row[j] = row[j], row[i]
    elif action == 5 and row:
        row[rng.below(len(row))] = 0
    elif action == 6 and len(row) > 1:
        row[rng.below(len(row))] = rng.pick(row)
    elif action == 7 and len(fields) > 5:
        i, j = 3 + rng.below(len(fields) - 3), 3 + rng.below(len(fields) - 3)
        fields[i], fields[j] = fields[j], fields[i]
    elif action == 8 and row:
        i = rng.below(len(row))
        row[i] = -row[i]
    elif action == 9:
        fields[index] = [2 * v for v in row]
    elif action == 10 and row:
        row[rng.below(len(row))] += rng.pick([-13, 13])
    elif row:
        row[rng.below(len(row))] += rng.pick([-2, -1, 1, 2])
    return kind, fields


def wanted_mutants(rng, base, count, floor, cap):
    """Different changed certificates: at least `count` of them, every fault at least `floor` times."""
    seen = {json.dumps(item) for item in base}
    tally = dict.fromkeys(FAULTS, 0)
    tally[0] = 0
    found = []
    while len(found) < count or min(tally.values()) < floor:
        kind, fields = mutate(rng, base)
        key = json.dumps((kind, fields))
        if key in seen:
            continue
        seen.add(key)
        code = verdict(kind, fields)
        if tally[code] >= (cap if len(found) < count else floor):
            continue
        tally[code] += 1
        found.append({"kind": kind, "fields": fields, "code": code})
    return found


# ---------------------------------------------------------------------------
# Theorems on all small cases
# ---------------------------------------------------------------------------

def small_case_report():
    """Exhaustive tests. Every returned line is a count of confirmed cases."""
    lines = []
    grid = list(product(range(4), repeat=2))
    checked = unit = 0
    for a, b, c in combinations(grid, 3):
        area = abs(turn(a, b, c))
        if area:
            inside, border = scan_polygon([a, b, c])
            need(area == 2 * inside + border - 2, "Pick's formula for triangles")
            need((inside + border == 3) == (area == 1), "elementary triangles")
            checked += 1
            unit += area == 1
    lines.append(f"lattice triangles in a 4 by 4 grid with Pick's formula: {checked}, elementary: {unit}")
    for r in range(1, 61):
        need(tetrahedron_counts(reeve_corners(r)) == (0, 4, r), "Reeve's tetrahedron")
    lines.append("Reeve tetrahedra r = 1..60 with counts (0, 4) and six-fold volume r: 60")
    solved = refuted = 0
    entries = (-1, 0, 1)
    directions = [y for y in product((-2, -1, 0, 1, 2), repeat=2) if any(y)]
    for a, b, c, d in product(entries, repeat=4):
        for target in product(entries, repeat=2):
            columns = [(a, c), (b, d)]
            primal = solvable(columns, target)
            dual = any(min(inner(y, column) for column in columns) >= 0 > inner(y, target) for y in directions)
            need(primal != dual, "Farkas alternative")
            solved += primal
            refuted += dual
    lines.append(f"2 by 2 systems with entries -1, 0, 1: {solved} solvable, {refuted} refuted, none both or neither")
    split = 0
    for points in combinations(product(range(3), repeat=2), 4):
        parts = sum(meets(points, chosen) for size in (1, 2) for chosen in combinations(range(4), size))
        need(parts > 0, "Radon's theorem")
        split += 1
    lines.append(f"sets of 4 points in a 3 by 3 grid with a Radon partition: {split}")
    for d in range(1, 6):
        centre = [Fraction(1, d + 1)] * d
        points = simplex_points(d)
        need(in_hull(points, centre), "barycentre")
        need(not any(in_hull(points[:j] + points[j + 1:], centre) for j in range(d + 1)), "sharpness")
    lines.append("dimensions 1..5 in which the barycentre needs all d + 1 corners of the simplex: 5")
    return lines


def meets(points, chosen):
    """Whether the hulls of the chosen and of the other points have a common point."""
    left = [points[i] for i in chosen]
    right = [points[i] for i in range(len(points)) if i not in chosen]
    columns = [list(p) + [1, 0] for p in left] + [[-v for v in p] + [0, 1] for p in right]
    return solvable(columns, [0] * len(points[0]) + [1, 1])


# ---------------------------------------------------------------------------
# Stored data
# ---------------------------------------------------------------------------

def build_package():
    """The certificates, the mutants and their codes."""
    base = valid_certificates()
    for kind, fields in base:
        need(verdict(kind, fields) == 0, f"generated certificate refused: {kind} {fields}")
    certificates = [{"class": "accepted", "kind": kind, "fields": fields, "code": 0} for kind, fields in base]
    for code, (kind, fields) in edge_cases():
        need(verdict(kind, fields) == code, f"edge case with verdict {verdict(kind, fields)}: {kind} {fields}")
        certificates.append({"class": "tampered" if code else "accepted", "kind": kind, "fields": fields, "code": code})
    tampered = wanted_mutants(Rng(SEED + 2), base, 1, 2, 2)
    certificates += [{"class": "tampered", **item} for item in tampered if item["code"]]
    return certificates, wanted_mutants(Rng(SEED), base, MUTANT_COUNT, CODE_FLOOR, CODE_CAP)


def json_lines(items):
    return "[\n" + ",\n".join("  " + json.dumps(item) for item in items) + "\n]\n"


def in_row_order(entries):
    """The order of the rows in Lean: part number i holds every eighth entry, starting at i."""
    return [item for start in range(PARTS) for item in entries[start::PARTS]]


def render_lean(entries):
    """The Lean files that make the kernel evaluate the checker on every row, spread over several files."""
    note = "This file is written by `src/verify_package.py --write`."
    files = {}
    for part in range(PARTS):
        text = ",\n  ".join(f"({item['kind']}, {json.dumps(item['fields'])}, {item['code']})"
                            for item in entries[part::PARTS])
        files[f"Parity/Part{part}.lean"] = "\n".join([
            f"import {LIBRARY}.Soundness\n",
            f"/-! {note} A row is a kind, the fields, and the verdict code. -/\n",
            f"namespace {LIBRARY}\n",
            f"/-- Part {part} of the parity rows. -/\n"
            f"def rows{part} : List (Nat × List (List Int) × Nat) := [\n  {text}]\n",
            f"theorem parity{part} : rows{part}.all rowOk = true := by decide +kernel\n",
            f"end {LIBRARY}\n"])
    names = " ++ ".join(f"rows{part}" for part in range(PARTS))
    lemmas = ", ".join(f"parity{part}" for part in range(PARTS))
    files["ParityData.lean"] = "\n".join([
        "\n".join(f"import {LIBRARY}.Parity.Part{part}" for part in range(PARTS)) + "\n",
        f"/-!\n# Parity of the Lean checker and the Python checker\n\n{note}\n-/\n",
        f"namespace {LIBRARY}\n",
        "/-- All rows. -/\ndef allRows : List (Nat × List (List Int) × Nat) :=\n"
        f"  {names}\n",
        "/-- **Parity.** On every row the verdict of the Lean checker, computed by the kernel, "
        "equals the\nverdict of the Python program, fault code included. -/\n"
        "theorem parity : allRows.all rowOk = true := by\n"
        f"  simp only [allRows, List.all_append, {lemmas},\n    Bool.and_self]\n",
        f"theorem allRows_length : allRows.length = {len(entries)} := by decide +kernel\n",
        "/-- Every accepted row states a true theorem. -/\n"
        "theorem accepted_rows_valid (r : Nat × List (List Int) × Nat) (hr : r ∈ allRows)\n"
        "    (h0 : r.2.2 = 0) : Valid ⟨r.1, r.2.1⟩ := by\n"
        "  have h := List.all_eq_true.1 parity r hr\n"
        "  rw [rowOk, beq_iff_eq, h0, code_eq_zero] at h\n"
        "  exact check_sound _ h\n",
        f"end {LIBRARY}\n"])
    return files


def write_files():
    certificates, mutants = build_package()
    (ROOT / "certificates.json").write_text(json_lines(certificates), encoding="utf-8")
    (ROOT / "mutants.json").write_text(json_lines(mutants), encoding="utf-8")
    (ROOT / LIBRARY / "Parity").mkdir(exist_ok=True)
    for name, text in render_lean(certificates + mutants).items():
        (ROOT / LIBRARY / name).write_text(text, encoding="utf-8")


def check_sums():
    """Every file is listed with its digest, and nothing else is listed. The build directory is skipped."""
    listed = {}
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        listed[name.removeprefix("./")] = digest
    present = {path.relative_to(ROOT).as_posix(): path for path in ROOT.rglob("*")
               if path.is_file() and ".lake" not in path.relative_to(ROOT).parts}
    del present["SHA256SUMS"]
    need(set(listed) == set(present), f"SHA256SUMS: file lists differ {sorted(set(listed) ^ set(present))}")
    for name, path in present.items():
        need(hashlib.sha256(path.read_bytes()).hexdigest() == listed[name], f"SHA256SUMS: digest of {name}")
    return len(listed)


def compare_package(entries, lean_codes):
    """Every entry must have its recorded code, in Python and in Lean."""
    need(len(entries) == len(lean_codes), "row counts differ")
    for index, (item, code) in enumerate(zip(entries, lean_codes)):
        ours = verdict(item["kind"], item["fields"])
        need(ours == item["code"], f"row {index}: recorded {item['code']}, computed {ours}")
        need(ours == code, f"row {index}: Lean says {code}, Python says {ours}")


def reject_tampered_packages(entries, lean_codes):
    """Change one accepted certificate of every kind and the lists as a whole. Each change must be noticed."""
    first_bad = next(index for index, item in enumerate(entries) if item["code"])

    def changed(index, key, value):
        copy = list(entries)
        copy[index] = {**copy[index], key: value}
        return copy

    attempts = [(changed(first_bad, "code", 0), lean_codes), (entries[:-1], lean_codes),
                (entries, lean_codes[:first_bad] + [0] + lean_codes[first_bad + 1:]),
                (entries, lean_codes[1:] + lean_codes[:1])]
    for kind in KINDS:
        index = next(i for i, item in enumerate(entries) if item["kind"] == kind and item["code"] == 0)
        fields = entries[index]["fields"]
        attempts.append((changed(index, "fields", [fields[0][:-1]] + fields[1:]), lean_codes))
        attempts.append((changed(index, "code", CODE["pointMismatch"]), lean_codes))
    refused = 0
    for package, codes in attempts:
        try:
            compare_package(package, codes)
        except ValueError:
            refused += 1
    need(refused == len(attempts), "a tampered package was accepted")
    return refused


def main():
    if sys.argv[1:] == ["--write"]:
        write_files()
        return
    need(not sys.argv[1:], "usage: verify_package.py [--write]")
    files = check_sums()
    certificates = json.loads((ROOT / "certificates.json").read_text(encoding="utf-8"))
    mutants = json.loads((ROOT / "mutants.json").read_text(encoding="utf-8"))
    entries = certificates + mutants
    lean_codes = [int(line) for line in (ROOT / "lean_verdicts.txt").read_text(encoding="utf-8").split()]
    compare_package(in_row_order(entries), lean_codes)
    for name, text in render_lean(entries).items():
        need((ROOT / LIBRARY / name).read_text(encoding="utf-8") == text, f"Lean rows differ: {name}")
    built_certificates, built_mutants = build_package()
    need(json_lines(built_certificates) == json_lines(certificates), "stored certificates differ")
    need(json_lines(built_mutants) == json_lines(mutants), "stored mutants differ")

    accepted = [item for item in entries if item["code"] == 0]
    for item in accepted:
        recheck_meaning(item["kind"], item["fields"])
    expected = set(FAULTS)
    need({item["code"] for item in mutants} - {0} == expected, "a fault code is missing: mutants")
    need({item["code"] for item in certificates} - {0} == expected, "a fault code is missing: stored")

    stored_ok = sum(item["code"] == 0 for item in certificates)
    mutant_ok = sum(item["code"] == 0 for item in mutants)
    print(f"files that match SHA256SUMS: {files}")
    print(f"stored certificates: {len(certificates)} ({stored_ok} accepted, "
          f"{len(certificates) - stored_ok} tampered and refused with the expected code)")
    print(f"random mutants: {len(mutants)} ({len(mutants) - mutant_ok} refused, {mutant_ok} still true)")
    print(f"Lean kernel and Python agree on {len(entries)} of {len(lean_codes)} verdicts, "
          "fault codes included")
    print(f"accepted statements recomputed by another method: {len(accepted)}")
    for kind, name in KINDS.items():
        print(f"  kind {kind:2d} {name}: {sum(item['kind'] == kind for item in accepted)}")
    print(f"fault codes hit by the mutants: {len(expected)} of {len(FAULTS)}")
    for code, name in FAULTS.items():
        print(f"  {code:3d} {name}: {sum(item['code'] == code for item in mutants)}")
    for line in small_case_report():
        print(line)
    print(f"tampered packages refused: {reject_tampered_packages(in_row_order(entries), lean_codes)}")
    print("all checks passed")


if __name__ == "__main__":
    main()
