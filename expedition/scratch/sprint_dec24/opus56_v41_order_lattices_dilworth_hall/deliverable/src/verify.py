#!/usr/bin/env python3
"""Independent verifier for the order, lattice and matching certificates.

It uses the Python standard library and exact integers and fractions only. It does four things.

1. It checks every stored certificate with a second implementation of the Lean checker and compares
   the exact fault code with the code that the Lean kernel confirmed.
2. It rebuilds the random mutants from a fixed seed and compares them with the stored ones.
3. It recomputes what each accepted certificate states with a different method (longest paths,
   exhaustive search, augmenting paths, fractions).
4. It tests the general theorems on all small cases and rejects tampered packages.

Run `verify.py --write` to rebuild the stored data. Without arguments nothing is written.
"""

import json
import sys
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, factorial
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MAX_SIZE = 32
MUTANT_COUNT = 1000
SEED = 20261228
PARTS = 8

FAULTS = {
    1: "unknownKind", 2: "badArity", 3: "badShape", 4: "outOfRange", 5: "duplicateEntry",
    10: "notReflexive", 11: "notAntisymmetric", 12: "notTransitive",
    20: "adjunctionFails", 21: "closureMismatch",
    30: "notLeast", 31: "notMonotone", 32: "notFixedPoint", 33: "iterationMismatch",
    34: "stepsNotLeast", 35: "notGreatest",
    40: "pairNotOrdered", 41: "pairMonotone", 42: "hasFixedPoint",
    50: "joinMismatch", 51: "meetMismatch", 52: "notDistributive", 53: "irreducibleMismatch",
    60: "notDiamond", 61: "notPentagon",
    70: "notChain", 71: "primalSizeMismatch", 72: "classNotAntichain", 73: "notAntichain",
    74: "classNotChain",
    80: "notSpernerFamily", 81: "lymSumMismatch",
    90: "notAnEdge", 91: "matchingClash", 92: "uncoveredEdge", 93: "coverSizeMismatch",
    100: "neighbourMissing", 101: "notViolation",
    110: "notOddCycle",
    120: "notPermutation", 121: "factorSumMismatch",
}
CODE = {name: code for code, name in FAULTS.items()}

KINDS = {
    1: "galois", 2: "kleene", 3: "no_fixed_point", 4: "birkhoff", 5: "obstruction", 6: "mirsky",
    7: "dilworth", 8: "sperner", 9: "konig", 10: "hall_violator", 11: "odd_cycle", 12: "factor",
}


class Fault(Exception):
    """A refused certificate."""


def need(cond, message):
    """Stop the whole verification when a fact does not hold."""
    if not cond:
        raise ValueError(message)


def ensure(cond, name):
    """Refuse the certificate with the given fault when a test fails."""
    if not cond:
        raise Fault(name)


# ---------------------------------------------------------------------------
# The checker, written a second time
# ---------------------------------------------------------------------------

def rows(table, count, width):
    """Cut a flat table into rows."""
    return [table[start * width:(start + 1) * width] for start in range(count)]


def below(bound, *lists):
    return all(value < bound for values in lists for value in values)


def order_matrix(n, table):
    """Read an order table and test the three order axioms."""
    le = [[value == 1 for value in row] for row in rows(table, n, n)]
    ensure(all(le[a][a] for a in range(n)), "notReflexive")
    ensure(not any(le[a][b] and le[b][a] for a, b in combinations(range(n), 2)), "notAntisymmetric")
    for a in range(n):
        for b in range(n):
            if le[a][b]:
                ensure(all(le[a][c] for c in range(n) if le[b][c]), "notTransitive")
    return le


def least_member(le, members):
    """The least element of a set, or None."""
    found = [a for a in members if all(le[a][b] for b in members)]
    return found[0] if found else None


def greatest_member(le, members):
    """The greatest element of a set, or None."""
    found = [a for a in members if all(le[b][a] for b in members)]
    return found[0] if found else None


def lattice_tables(n, table, join, meet):
    """Test the join and meet tables against bounds computed from the order."""
    le = order_matrix(n, table)
    for a, b in product(range(n), repeat=2):
        ensure(least_member(le, [c for c in range(n) if le[a][c] and le[b][c]]) == join[a * n + b],
               "joinMismatch")
    for a, b in product(range(n), repeat=2):
        ensure(greatest_member(le, [c for c in range(n) if le[c][a] and le[c][b]]) == meet[a * n + b],
               "meetMismatch")
    return le


def check_galois(h, p, q, f, g, c):
    n, m = h
    ensure([len(p), len(q), len(f), len(g), len(c)] == [n * n, m * m, n, m, n], "badShape")
    ensure(below(2, p, q) and below(m, f) and below(n, g, c), "outOfRange")
    lower = order_matrix(n, p)
    upper = order_matrix(m, q)
    ensure(all(upper[f[a]][b] == lower[a][g[b]] for a in range(n) for b in range(m)),
           "adjunctionFails")
    ensure([g[value] for value in f] == c, "closureMismatch")


def orbit(f, start, steps):
    """The points start, f(start), ... up to the given number of steps."""
    points = [start]
    for _ in range(steps):
        points.append(f[points[-1]])
    return points


def check_kleene(h, p, f):
    n, bot, k, x = h
    ensure(len(p) == n * n and len(f) == n, "badShape")
    ensure(bot < n and x < n and below(2, p) and below(n, f), "outOfRange")
    le = order_matrix(n, p)
    ensure(all(le[bot]), "notLeast")
    ensure(all(le[f[a]][f[b]] for a in range(n) for b in range(n) if le[a][b]), "notMonotone")
    points = orbit(f, bot, k)
    ensure(points[k] == x, "iterationMismatch")
    ensure(f[x] == x, "notFixedPoint")
    ensure(x not in points[:k], "stepsNotLeast")


def check_no_fixed_point(h, p, f):
    n, x, y = h
    ensure(len(p) == n * n and len(f) == n, "badShape")
    ensure(x < n and y < n and below(2, p) and below(n, f), "outOfRange")
    le = order_matrix(n, p)
    ensure(le[x][y], "pairNotOrdered")
    ensure(not le[f[x]][f[y]], "pairMonotone")
    ensure(all(f[a] != a for a in range(n)), "hasFixedPoint")


def join_irreducibles(n, bot, join):
    """Elements that are not the least one and not a join of two other elements."""
    return [j for j in range(n) if j != bot and
            not any(join[a * n + b] == j for a in range(n) if a != j for b in range(n) if b != j)]


def check_birkhoff(h, p, s, m, js):
    n, bot, top = h
    ensure(len(p) == n * n and len(s) == n * n and len(m) == n * n, "badShape")
    ensure(bot < n and top < n and below(2, p) and below(n, s, m, js), "outOfRange")
    le = lattice_tables(n, p, s, m)
    ensure(all(le[bot]), "notLeast")
    ensure(all(le[a][top] for a in range(n)), "notGreatest")
    ensure(all(m[a * n + s[b * n + c]] == s[m[a * n + b] * n + m[a * n + c]]
               for a, b, c in product(range(n), repeat=3)), "notDistributive")
    ensure(set(js) == set(join_irreducibles(n, bot, s)), "irreducibleMismatch")


def check_obstruction(h, p, s, m, w):
    n, shape = h
    o, a, b, c, i = w
    ensure(len(p) == n * n and len(s) == n * n and len(m) == n * n, "badShape")
    ensure(shape < 2 and below(n, w, s, m) and below(2, p), "outOfRange")
    le = lattice_tables(n, p, s, m)
    if shape == 0:
        pairs = [(a, b), (b, c), (a, c)]
        ensure(o != i and all(m[x * n + y] == o and s[x * n + y] == i for x, y in pairs),
               "notDiamond")
    else:
        ensure(a != b and le[a][b] and all(m[x * n + c] == o and s[x * n + c] == i for x in (a, b)),
               "notPentagon")


def check_mirsky(h, p, c, f):
    n, k = h
    ensure(len(p) == n * n and len(f) == n, "badShape")
    ensure(below(2, p) and below(n, c) and below(k, f), "outOfRange")
    le = order_matrix(n, p)
    ensure(len(set(c)) == len(c), "duplicateEntry")
    ensure(all(le[x][y] or le[y][x] for x, y in combinations(c, 2)), "notChain")
    ensure(len(c) == k, "primalSizeMismatch")
    ensure(not any(f[x] == f[y] and (le[x][y] or le[y][x]) for x, y in combinations(range(n), 2)),
           "classNotAntichain")


def check_dilworth(h, p, c, f):
    n, k = h
    ensure(len(p) == n * n and len(f) == n, "badShape")
    ensure(below(2, p) and below(n, c) and below(k, f), "outOfRange")
    le = order_matrix(n, p)
    ensure(len(set(c)) == len(c), "duplicateEntry")
    ensure(not any(le[x][y] or le[y][x] for x, y in combinations(c, 2)), "notAntichain")
    ensure(len(c) == k, "primalSizeMismatch")
    ensure(all(le[x][y] or le[y][x] for x, y in combinations(range(n), 2) if f[x] == f[y]),
           "classNotChain")


def lym_weight(n, mask):
    size = mask.bit_count()
    return factorial(size) * factorial(n - size)


def check_sperner(h, masks):
    n, total = h
    ensure(below(1 << n, masks), "outOfRange")
    ensure(len(set(masks)) == len(masks), "duplicateEntry")
    ensure(not any(a & b in (a, b) for a, b in combinations(masks, 2)), "notSpernerFamily")
    ensure(sum(lym_weight(n, mask) for mask in masks) == total, "lymSumMismatch")


def check_konig(h, e, xs, ys, cl, cr):
    l, r, k = h
    ensure(len(e) == l * r and len(xs) == len(ys), "badShape")
    ensure(below(2, e) and below(l, xs, cl) and below(r, ys, cr), "outOfRange")
    edges = {divmod(index, r) for index, value in enumerate(e) if value == 1}
    ensure(all(pair in edges for pair in zip(xs, ys)), "notAnEdge")
    ensure(len(set(xs)) == len(xs) and len(set(ys)) == len(ys), "matchingClash")
    ensure(len(xs) == k, "primalSizeMismatch")
    ensure(all(x in cl or y in cr for x, y in edges), "uncoveredEdge")
    ensure(len(cl) + len(cr) == k, "coverSizeMismatch")


def check_hall(h, e, s, t):
    l, r = h
    ensure(len(e) == l * r, "badShape")
    ensure(below(2, e) and below(l, s) and below(r, t), "outOfRange")
    ensure(len(set(s)) == len(s), "duplicateEntry")
    neighbours = {y for x in s for y in range(r) if e[x * r + y] == 1}
    ensure(neighbours <= set(t), "neighbourMissing")
    ensure(len(t) < len(s), "notViolation")


def check_odd_cycle(h, xs, ys, c):
    n, k = h
    ensure(len(xs) == len(ys), "badShape")
    ensure(below(n, xs, ys, c), "outOfRange")
    ensure(k > 0 and n == 2 * k + 1, "notOddCycle")
    ensure(all((x - y) % n in (1, n - 1) for x, y in zip(xs, ys)), "notAnEdge")
    ensure(len(set(xs + ys)) == 2 * len(xs), "matchingClash")
    ensure(len(xs) == k, "primalSizeMismatch")
    ensure(all(v in c or (v + 1) % n in c for v in range(n)), "uncoveredEdge")
    ensure(len(c) == k + 1, "coverSizeMismatch")


def check_factor(h, a, f):
    n, k = h
    ensure(len(a) == n * n and len(f) == k * n, "badShape")
    ensure(below(n, f), "outOfRange")
    maps = rows(f, k, n)
    ensure(all(len(set(row)) == n for row in maps), "notPermutation")
    ensure(all(a[x * n + y] == sum(row[x] == y for row in maps)
               for x in range(n) for y in range(n)), "factorSumMismatch")


# kind: (checker, number of fields, header length, positions of the bounded header entries)
CHECKERS = {
    1: (check_galois, 6, 2, (0, 1)), 2: (check_kleene, 3, 4, (0, 2)),
    3: (check_no_fixed_point, 3, 3, (0,)), 4: (check_birkhoff, 5, 3, (0,)),
    5: (check_obstruction, 5, 2, (0,)), 6: (check_mirsky, 4, 2, (0, 1)),
    7: (check_dilworth, 4, 2, (0, 1)), 8: (check_sperner, 2, 2, (0,)),
    9: (check_konig, 6, 3, (0, 1, 2)), 10: (check_hall, 4, 2, (0, 1)),
    11: (check_odd_cycle, 4, 2, (0, 1)), 12: (check_factor, 3, 2, (0, 1)),
}


def verdict(kind, fields):
    """The numeric verdict: 0 for accepted, the fault code otherwise."""
    try:
        ensure(kind in CHECKERS, "unknownKind")
        checker, arity, header, bounded = CHECKERS[kind]
        ensure(len(fields) == arity, "badArity")
        ensure(len(fields[0]) == header and (kind != 5 or len(fields[4]) == 5), "badShape")
        ensure(all(fields[0][position] <= MAX_SIZE for position in bounded), "outOfRange")
        checker(*fields)
    except Fault as fault:
        return CODE[fault.args[0]]
    return 0


# ---------------------------------------------------------------------------
# Exact solvers used to build certificates and to recheck their meaning
# ---------------------------------------------------------------------------

def flat(matrix):
    return [int(value) for row in matrix for value in row]


def closure_of(n, pairs):
    """The order generated by pairs a < b with a smaller than b as a number."""
    le = [[a == b or (a, b) in pairs for b in range(n)] for a in range(n)]
    for mid, low, high in product(range(n), repeat=3):
        if le[low][mid] and le[mid][high]:
            le[low][high] = True
    return le


def downsets(le):
    """All downsets of an order, as bit masks, sorted by size."""
    n = len(le)
    found = [mask for mask in range(1 << n)
             if all(mask >> a & 1 for b in range(n) if mask >> b & 1 for a in range(n) if le[a][b])]
    return sorted(found, key=lambda mask: (mask.bit_count(), mask))


def inclusion(masks):
    return [[a & b == a for b in masks] for a in masks]


def tables_of(le):
    """Join and meet tables of a lattice order."""
    n = len(le)
    join = [least_member(le, [c for c in range(n) if le[a][c] and le[b][c]])
            for a in range(n) for b in range(n)]
    meet = [greatest_member(le, [c for c in range(n) if le[c][a] and le[c][b]])
            for a in range(n) for b in range(n)]
    return join, meet


def heights(le):
    """Length of the longest chain that ends in each element."""
    n = len(le)
    order = sorted(range(n), key=lambda a: sum(le[b][a] for b in range(n)))
    height = [1] * n
    for a in order:
        for b in range(n):
            if b != a and le[b][a]:
                height[a] = max(height[a], height[b] + 1)
    return height


def longest_chain(le):
    """A longest chain, found by going down through the heights."""
    height = heights(le)
    if not height:
        return []
    chain = [height.index(max(height))]
    while height[chain[-1]] > 1:
        last = chain[-1]
        chain.append(next(b for b in range(len(le))
                          if b != last and le[b][last] and height[b] == height[last] - 1))
    return chain[::-1]


def matching_of(l, r, edges):
    """A largest matching by augmenting paths: the partner of every right vertex."""
    partner = {}

    def augment(x, seen):
        for y in range(r):
            if (x, y) in edges and y not in seen:
                seen.add(y)
                if y not in partner or augment(partner[y], seen):
                    partner[y] = x
                    return True
        return False

    for left in range(l):
        augment(left, set())
    return partner


def cover_of(l, r, edges, partner):
    """A smallest cover from a largest matching, by alternating search."""
    matched = set(partner.values())
    left = {x for x in range(l) if x not in matched}
    right = set()
    frontier = list(left)
    while frontier:
        x = frontier.pop()
        for y in range(r):
            if (x, y) in edges and y not in right:
                right.add(y)
                if y in partner and partner[y] not in left:
                    left.add(partner[y])
                    frontier.append(partner[y])
    return [x for x in range(l) if x not in left], sorted(right)


def chain_partition(le):
    """A smallest chain partition through the split graph, as a colour list."""
    n = len(le)
    edges = {(a, b) for a in range(n) for b in range(n) if a != b and le[a][b]}
    partner = matching_of(n, n, edges)
    colour = [None] * n
    used = 0
    for a in sorted(range(n), key=lambda v: sum(le[b][v] for b in range(n))):
        if a in partner:
            colour[a] = colour[partner[a]]
        else:
            colour[a] = used
            used += 1
    return colour, used


def largest_antichain(le):
    """A largest antichain by exhaustive search."""
    n = len(le)
    for size in range(n, -1, -1):
        for subset in combinations(range(n), size):
            if not any(le[a][b] or le[b][a] for a, b in combinations(subset, 2)):
                return list(subset)
    return []


# ---------------------------------------------------------------------------
# A small deterministic generator, so that data do not depend on the Python version
# ---------------------------------------------------------------------------

class Rng:
    """The 64-bit splitmix generator."""

    def __init__(self, seed):
        self.state = seed

    def below(self, bound):
        self.state = (self.state + 0x9E3779B97F4A7C15) % (1 << 64)
        z = self.state
        z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9 % (1 << 64)
        z = (z ^ (z >> 27)) * 0x94D049BB133111EB % (1 << 64)
        return (z ^ (z >> 31)) % bound

    def pick(self, items):
        return items[self.below(len(items))]

    def shuffled(self, items):
        pool = list(items)
        for index in range(len(pool) - 1, 0, -1):
            other = self.below(index + 1)
            pool[index], pool[other] = pool[other], pool[index]
        return pool


def random_order(rng, n, density):
    pairs = {(a, b) for a, b in combinations(range(n), 2) if rng.below(100) < density}
    return closure_of(n, pairs)


# ---------------------------------------------------------------------------
# Building valid certificates
# ---------------------------------------------------------------------------

CHAIN = {n: closure_of(n, {(a, b) for a, b in combinations(range(n), 2)}) for n in range(0, 9)}
DIAMOND = closure_of(5, {(0, a) for a in range(1, 5)} | {(a, 4) for a in range(4)})
PENTAGON = closure_of(5, {(0, a) for a in range(1, 5)} | {(a, 4) for a in range(4)} | {(1, 2)})


def relabelled(le, names):
    """The same order with element a called names[a]."""
    n = len(le)
    copy = [[False] * n for _ in range(n)]
    for a, b in product(range(n), repeat=2):
        copy[names[a]][names[b]] = le[a][b]
    return copy


def boolean_order(n):
    return inclusion(list(range(1 << n)))


def galois_cert(le_p, le_q, f, g):
    n, m = len(le_p), len(le_q)
    return 1, [[n, m], flat(le_p), flat(le_q), f, g, [g[value] for value in f]]


def right_adjoint(le_p, le_q, f):
    """The right adjoint of f, when every fibre set has a greatest element."""
    return [greatest_member(le_p, [a for a in range(len(le_p)) if le_q[f[a]][b]])
            for b in range(len(le_q))]


def image_cert(source, target, h):
    """Image and preimage of a map between small sets."""
    f = [sum(1 << y for y in {h[x] for x in range(source) if mask >> x & 1})
         for mask in range(1 << source)]
    g = [sum(1 << x for x in range(source) if mask >> h[x] & 1) for mask in range(1 << target)]
    return galois_cert(boolean_order(source), boolean_order(target), f, g)


def kleene_cert(le, f, bot):
    points = orbit(f, bot, len(le))
    x = points[-1]
    return 2, [[len(le), bot, points.index(x), x], flat(le), f]


def closure_map(n, successors, start):
    """The monotone map S -> S | successors(S) | start on subsets."""
    return [mask | start | sum(1 << v for v in {successors[x] for x in range(n) if mask >> x & 1})
            for mask in range(1 << n)]


def no_fixed_cert(le, f):
    n = len(le)
    x, y = next((a, b) for a in range(n) for b in range(n) if le[a][b] and not le[f[a]][f[b]])
    return 3, [[n, x, y], flat(le), f]


def birkhoff_cert(le):
    n = len(le)
    join, meet = tables_of(le)
    bot = least_member(le, range(n))
    top = greatest_member(le, range(n))
    return 4, [[n, bot, top], flat(le), join, meet, join_irreducibles(n, bot, join)]


def find_obstruction(le, join, meet, shape):
    n = len(le)
    for a, b, c in product(range(n), repeat=3):
        o, i = meet[a * n + c], join[a * n + c]
        if meet[b * n + c] != o or join[b * n + c] != i or a == b:
            continue
        if shape == 0 and o != i and meet[a * n + b] == o and join[a * n + b] == i:
            return [o, a, b, c, i]
        if shape == 1 and le[a][b]:
            return [o, a, b, c, i]
    return None


def obstruction_cert(le, shape):
    join, meet = tables_of(le)
    return 5, [[len(le), shape], flat(le), join, meet, find_obstruction(le, join, meet, shape)]


def mirsky_cert(le):
    height = heights(le)
    chain = longest_chain(le)
    return 6, [[len(le), len(chain)], flat(le), chain, [value - 1 for value in height]]


def dilworth_cert(le):
    colour, used = chain_partition(le)
    return 7, [[len(le), used], flat(le), largest_antichain(le), colour]


def sperner_cert(n, masks):
    return 8, [[n, sum(lym_weight(n, mask) for mask in masks)], masks]


def konig_cert(l, r, edges):
    partner = matching_of(l, r, edges)
    ys = sorted(partner)
    cl, cr = cover_of(l, r, edges, partner)
    table = [int((x, y) in edges) for x in range(l) for y in range(r)]
    return 9, [[l, r, len(ys)], table, [partner[y] for y in ys], ys, cl, cr]


def hall_cert(l, r, edges):
    """The largest violating set, or None when Hall's condition holds."""
    best = None
    for size in range(l + 1):
        for subset in combinations(range(l), size):
            near = {y for x in subset for y in range(r) if (x, y) in edges}
            gap = size - len(near)
            if gap > 0 and (best is None or gap > best[0]):
                best = (gap, subset, sorted(near))
    if best is None:
        return None
    table = [int((x, y) in edges) for x in range(l) for y in range(r)]
    return 10, [[l, r], table, list(best[1]), best[2]]


def odd_cycle_cert(k, shift):
    n = 2 * k + 1
    xs = [(2 * index + shift) % n for index in range(k)]
    ys = [(2 * index + 1 + shift) % n for index in range(k)]
    return 11, [[n, k], xs, ys, [(2 * index + shift) % n for index in range(k + 1)]]


def factor_cert(n, maps):
    total = [sum(row[x] == y for row in maps) for x in range(n) for y in range(n)]
    return 12, [[n, len(maps)], total, [value for row in maps for value in row]]


def valid_certificates():
    """All accepted certificates, in a fixed order."""
    rng = Rng(SEED)
    found = []
    # Galois connections
    for h_map in ([0], [0, 0], [1, 0], [0, 1, 1], [1, 1, 0]):
        found.append(image_cert(len(h_map), max(h_map) + 1, h_map))
    for n, m, f in ((4, 3, [0, 0, 1, 2]), (3, 5, [0, 2, 3]), (5, 5, [0, 1, 1, 3, 3]), (1, 4, [0]),
                    (6, 2, [0, 0, 0, 1, 1, 1])):
        found.append(galois_cert(CHAIN[n], CHAIN[m], f, right_adjoint(CHAIN[n], CHAIN[m], f)))
    # Kleene iteration
    for n in range(1, 7):
        found.append(kleene_cert(CHAIN[n], [min(a + 1, n - 1) for a in range(n)], 0))
    found.append(kleene_cert(CHAIN[4], [0, 0, 1, 2], 0))
    for successors, start in (([1, 2, 0], 1), ([1, 1, 2], 1), ([0, 0, 1], 4), ([0, 1, 2], 2)):
        found.append(kleene_cert(boolean_order(3), closure_map(3, successors, start), 0))
    found.append(kleene_cert(DIAMOND, [1, 1, 4, 4, 4], 0))
    # no fixed point
    found.append(no_fixed_cert(CHAIN[2], [1, 0]))
    found.append(no_fixed_cert(CHAIN[3], [1, 2, 0]))
    found.append(no_fixed_cert(CHAIN[4], [3, 2, 1, 0]))
    found.append(no_fixed_cert(DIAMOND, [4, 2, 3, 1, 0]))
    found.append(no_fixed_cert(boolean_order(2), [3, 2, 1, 0]))
    found.append(no_fixed_cert(PENTAGON, [4, 3, 3, 1, 0]))
    # Birkhoff representation
    for n in range(1, 6):
        found.append(birkhoff_cert(CHAIN[n]))
    for n in (2, 3):
        found.append(birkhoff_cert(boolean_order(n)))
    for _ in range(40):
        lattice = inclusion(downsets(random_order(rng, 2 + rng.below(4), 55)))
        if len(lattice) <= 8:
            found.append(birkhoff_cert(lattice))
        if len(found) >= 48:
            break
    # obstructions
    found.append(obstruction_cert(DIAMOND, 0))
    found.append(obstruction_cert(PENTAGON, 1))
    wide = closure_of(6, {(0, a) for a in range(1, 6)} | {(a, 5) for a in range(5)})
    found.append(obstruction_cert(wide, 0))
    hexagon = closure_of(6, {(0, a) for a in range(1, 6)} | {(a, 5) for a in range(5)}
                         | {(1, 2), (3, 4)})
    found.append(obstruction_cert(hexagon, 1))
    tail = closure_of(6, {(a, b) for a, b in combinations(range(5), 2) if DIAMOND[a][b]}
                      | {(a, 5) for a in range(5)})
    found.append(obstruction_cert(tail, 0))
    long_side = closure_of(6, {(0, a) for a in range(1, 6)} | {(a, 5) for a in range(5)}
                           | {(1, 2), (2, 3), (1, 3)})
    found.append(obstruction_cert(long_side, 1))
    # Mirsky and Dilworth on the same orders
    orders = [CHAIN[0], CHAIN[1], CHAIN[5], closure_of(5, set()), boolean_order(3), DIAMOND, PENTAGON]
    orders += [random_order(rng, 5 + rng.below(4), 15 + 10 * index) for index in range(5)]
    for le in orders:
        found.append(mirsky_cert(le))
        found.append(dilworth_cert(le))
    # Sperner families
    for n in range(6):
        found.append(sperner_cert(n, [mask for mask in range(1 << n) if mask.bit_count() == n // 2]))
    found.append(sperner_cert(4, []))
    found.append(sperner_cert(4, [15]))
    found.append(sperner_cert(5, [3, 5, 9, 14, 22, 28]))
    found.append(sperner_cert(6, [7, 24, 40, 48, 11, 19, 37]))
    # Koenig and Hall
    for _ in range(12):
        l, r = 2 + rng.below(4), 2 + rng.below(4)
        edges = {(x, y) for x in range(l) for y in range(r) if rng.below(100) < 45}
        found.append(konig_cert(l, r, edges))
    count = 0
    while count < 7:
        l, r = 3 + rng.below(3), 2 + rng.below(4)
        edges = {(x, y) for x in range(l) for y in range(r) if rng.below(100) < 35}
        candidate = hall_cert(l, r, edges)
        if candidate is not None:
            found.append(candidate)
            count += 1
    # odd cycles
    for k in range(1, 8):
        found.append(odd_cycle_cert(k, (3 * k) % (2 * k + 1)))
    # regular decompositions
    for n, k in ((0, 0), (3, 0), (1, 4), (2, 3), (3, 3), (4, 2), (4, 4), (5, 3)):
        found.append(factor_cert(n, [rng.shuffled(range(n)) for _ in range(k)]))
    return found


# ---------------------------------------------------------------------------
# Tampered certificates, one or more for every fault code
# ---------------------------------------------------------------------------

def altered(cert, field, position, value):
    kind, fields = cert
    copy = [list(entries) for entries in fields]
    copy[field][position] = value
    return kind, copy


def tampered_certificates():
    """Pairs of an expected fault name and a certificate with exactly one thing wrong."""
    adjoint = galois_cert(CHAIN[4], CHAIN[3], [0, 0, 1, 2], [1, 2, 3])
    steps = kleene_cert(CHAIN[4], [1, 2, 3, 3], 0)
    square = birkhoff_cert(boolean_order(2))
    diamond = obstruction_cert(DIAMOND, 0)
    pentagon = obstruction_cert(PENTAGON, 1)
    vee = closure_of(3, {(0, 1), (0, 2)})
    long_part = mirsky_cert(vee)
    wide_part = dilworth_cert(vee)
    family = sperner_cert(4, [3, 5, 6])
    match = 9, [[2, 2, 2], [1, 1, 1, 0], [0, 1], [1, 0], [0, 1], []]
    violator = 10, [[3, 2], [1, 0, 1, 0, 1, 1], [0, 1], [0]]
    five = odd_cycle_cert(2, 0)
    factor = factor_cert(3, [[0, 1, 2], [1, 2, 0]])
    diamond_as_birkhoff = birkhoff_cert(DIAMOND)
    return [
        ("unknownKind", (0, adjoint[1])),
        ("unknownKind", (13, [[1]])),
        ("badArity", (1, adjoint[1][:5])),
        ("badArity", (8, [])),
        ("badShape", (6, [[3]] + long_part[1][1:])),
        ("badShape", (1, adjoint[1][:3] + [[0, 0, 1]] + adjoint[1][4:])),
        ("badShape", (5, diamond[1][:4] + [[0, 1, 2, 3]])),
        ("outOfRange", altered(adjoint, 3, 3, 3)),
        ("outOfRange", (11, [[33, 16], [], [], []])),
        ("duplicateEntry", altered(long_part, 2, 1, long_part[1][2][0])),
        ("notReflexive", altered(long_part, 1, 4, 0)),
        ("notAntisymmetric", altered(long_part, 1, 3, 1)),
        ("notTransitive", altered(steps, 1, 2, 0)),
        ("adjunctionFails", altered(adjoint, 4, 0, 0)),
        ("closureMismatch", altered(adjoint, 5, 0, 0)),
        ("notLeast", altered(steps, 0, 1, 1)),
        ("notMonotone", altered(steps, 2, 0, 3)),
        ("notFixedPoint", (2, [[4, 0, 2, 2]] + steps[1][1:])),
        ("iterationMismatch", altered(steps, 0, 2, 2)),
        ("stepsNotLeast", altered(steps, 0, 2, 4)),
        ("notGreatest", altered(square, 0, 2, 1)),
        ("pairNotOrdered", (3, [[2, 1, 0], flat(CHAIN[2]), [1, 0]])),
        ("pairMonotone", (3, [[3, 0, 1], flat(CHAIN[3]), [1, 2, 0]])),
        ("hasFixedPoint", (3, [[3, 0, 2], flat(CHAIN[3]), [2, 1, 0]])),
        ("joinMismatch", altered(square, 2, 6, 1)),
        ("meetMismatch", altered(square, 3, 6, 1)),
        ("notDistributive", diamond_as_birkhoff),
        ("irreducibleMismatch", (4, square[1][:4] + [[1]])),
        ("notDiamond", altered(diamond, 4, 3, 2)),
        ("notDiamond", (5, [[5, 0]] + pentagon[1][1:])),
        ("notPentagon", (5, [[5, 1]] + diamond[1][1:])),
        ("notChain", (6, [[3, 2], flat(vee), [1, 2], [0, 1, 1]])),
        ("primalSizeMismatch", (6, [[3, 2], flat(vee), [0], [0, 1, 1]])),
        ("classNotAntichain", (6, [[3, 2], flat(vee), [0, 1], [0, 1, 0]])),
        ("notAntichain", (7, [[3, 2], flat(vee), [0, 1], wide_part[1][3]])),
        ("classNotChain", (7, [[3, 2], flat(vee), [1, 2], [0, 1, 1]])),
        ("notSpernerFamily", sperner_cert(4, [3, 5, 7])),
        ("lymSumMismatch", altered(family, 0, 1, family[1][0][1] + 1)),
        ("notAnEdge", (9, [[2, 2, 2], [1, 1, 1, 0], [0, 1], [0, 1], [0, 1], []])),
        ("matchingClash", (9, [[2, 2, 2], [1, 1, 1, 0], [0, 1], [0, 0], [0, 1], []])),
        ("uncoveredEdge", (9, match[1][:4] + [[0], [1]])),
        ("coverSizeMismatch", (9, match[1][:4] + [[0, 1], [1]])),
        ("neighbourMissing", (10, violator[1][:3] + [[1]])),
        ("notViolation", (10, violator[1][:3] + [[0, 1]])),
        ("notOddCycle", (11, [[4, 2], [0, 2], [1, 3], [0, 2]])),
        ("matchingClash", (11, [[5, 2], [0, 1], [1, 2], five[1][3]])),
        ("notPermutation", altered(factor, 2, 1, 0)),
        ("factorSumMismatch", altered(factor, 1, 0, 2)),
    ]


# ---------------------------------------------------------------------------
# Random mutants
# ---------------------------------------------------------------------------

def replace_entry(rng, kind, fields):
    """Change one entry of one field by a small amount or to a random small value."""
    places = [(f, i) for f, entries in enumerate(fields) for i in range(len(entries))]
    if places:
        f, i = rng.pick(places)
        old = fields[f][i]
        fields[f][i] = rng.pick([old + 1, max(old - 1, 0), rng.below(7), 1 - min(old, 1)])
    return kind, fields


def resize_field(rng, kind, fields):
    """Remove, repeat or insert an entry."""
    f = rng.below(len(fields)) if fields else 0
    if fields:
        entries = fields[f]
        action = rng.below(3)
        if entries and action == 0:
            del entries[rng.below(len(entries))]
        elif entries and action == 1:
            entries.append(rng.pick(entries))
        else:
            entries.insert(rng.below(len(entries) + 1), rng.below(5))
    return kind, fields


def swap_entries(rng, kind, fields):
    """Exchange two entries of one field."""
    usable = [entries for entries in fields if len(entries) > 1]
    if usable:
        entries = rng.pick(usable)
        i, j = rng.below(len(entries)), rng.below(len(entries))
        entries[i], entries[j] = entries[j], entries[i]
    return kind, fields


def change_frame(rng, kind, fields):
    """Change the kind, or drop or repeat a field."""
    action = rng.below(4)
    if action == 0:
        return rng.pick([0, 13, 14, 99]), fields
    if action == 1:
        return 1 + rng.below(12), fields
    if action == 2 and fields:
        del fields[rng.below(len(fields))]
        return kind, fields
    return kind, fields + [[rng.below(3)]]


def change_order(rng, kind, fields):
    """Flip one entry of the order table."""
    if kind <= 7 and len(fields) > 1 and fields[1]:
        n = fields[0][0]
        i, j = rng.below(n), rng.below(n)
        fields[1][i * n + j] = 1 - fields[1][i * n + j]
    return kind, fields


def change_meaning(rng, kind, fields):
    """Changes that keep the shape and aim at the later tests of each kind."""
    h = fields[0]
    n = h[0]
    if kind == 1 and n > 0:
        f = rng.pick([3, 4, 5])
        i = rng.below(len(fields[f]))
        fields[f][i] = rng.below(h[1] if f == 3 else n)
    elif kind == 2:
        action = rng.below(5)
        points = orbit(fields[2], h[1], n + 2)
        if action == 0:
            h[2] += 1 + rng.below(2)
        elif action == 1:
            h[2] = rng.below(h[2] + 1)
            h[3] = points[h[2]]
        elif action == 2:
            h[1] = rng.below(n)
        elif action == 3:
            fields[2][rng.below(n)] = rng.below(n)
        else:
            h[3] = rng.below(n)
    elif kind == 3:
        if rng.below(2):
            h[1], h[2] = rng.below(n), rng.below(n)
        else:
            i = rng.below(n)
            fields[2][i] = rng.pick([i, rng.below(n)])
    elif kind == 4:
        action = rng.below(5)
        if action == 0:
            return birkhoff_cert(relabelled(rng.pick([DIAMOND, PENTAGON]), rng.shuffled(range(5))))
        if action == 1:
            h[1 + rng.below(2)] = rng.below(n)
        elif action == 2:
            fields[4] = [j for j in range(n) if rng.below(2)]
        else:
            fields[action - 1][rng.below(n * n)] = rng.below(n)
    elif kind == 5:
        if rng.below(3) == 0:
            h[1] = 1 - h[1]
        elif rng.below(3) == 0:
            fields[4] = rng.shuffled(fields[4])
        else:
            fields[2 + rng.below(3)][rng.below(5)] = rng.below(n)
    elif kind in (6, 7) and n > 0:
        action = rng.below(4)
        if action == 0:
            fields[2] = rng.shuffled(range(n))[:1 + rng.below(3)]
            h[1] = rng.pick([h[1], len(fields[2])])
        elif action == 1:
            fields[2].pop()
        elif action == 2:
            fields[3][rng.below(n)] = rng.below(h[1])
        else:
            return 13 - kind, fields
    elif kind == 8:
        action = rng.below(4)
        if action == 0:
            h[1] += rng.pick([1, 2, 24])
        elif action == 1 and fields[1]:
            fields[1][rng.below(len(fields[1]))] = rng.below(1 << n)
        else:
            return sperner_cert(n, sorted({rng.below(1 << n) for _ in range(1 + rng.below(4))}))
    elif kind == 9:
        action = rng.below(5)
        if action == 0 and h[2] > 0:
            side = rng.pick([2, 3])
            fields[side][rng.below(h[2])] = rng.below(h[side - 2])
        elif action == 1 and h[2] > 0:
            i = rng.below(h[2])
            del fields[2][i]
            del fields[3][i]
        elif action == 2:
            fields[1][rng.below(h[0] * h[1])] = 1
        elif action == 3:
            side = rng.pick([4, 5])
            fields[side].append(rng.below(h[side - 4]))
        elif fields[4]:
            fields[4].pop()
    elif kind == 10:
        action = rng.below(4)
        if action == 0 and fields[3]:
            fields[3].pop()
        elif action == 1:
            fields[3] = list(range(h[1]))
        elif action == 2:
            fields[1][rng.below(h[0] * h[1])] = 1
        else:
            fields[2][rng.below(len(fields[2]))] = rng.below(h[0])
    elif kind == 11:
        action = rng.below(6)
        if action == 0:
            h[rng.below(2)] += 1
        elif action == 1:
            i = rng.below(h[1])
            del fields[1][i]
            del fields[2][i]
        elif action == 2:
            fields[3].pop()
        elif action == 3:
            fields[3].append(rng.below(n))
        elif action == 4:
            i = rng.below(h[1])
            fields[1][i], fields[2][i] = (fields[2][i] + 1) % n, fields[2][i]
        else:
            fields[3][rng.below(len(fields[3]))] = rng.below(n)
    elif kind == 12 and n > 0 and h[1] > 0:
        if rng.below(2):
            fields[2][rng.below(n * h[1])] = rng.below(n)
        else:
            i = rng.below(h[1])
            row = rng.shuffled(fields[2][i * n:(i + 1) * n])
            fields[2][i * n:(i + 1) * n] = row
    return kind, fields


def random_mutants(base):
    """Change random accepted certificates in one to two ways."""
    rng = Rng(SEED + 1)
    plan = [replace_entry, resize_field, swap_entries, change_frame, change_order,
            change_meaning, change_meaning, change_meaning, change_meaning]
    small = [cert for cert in base if sum(len(entries) for entries in cert[1]) <= 130]
    mutants = []
    seen = {json.dumps(cert) for cert in base}
    while len(mutants) < MUTANT_COUNT:
        kind, fields = rng.pick(small)
        first = rng.pick(plan)
        mutant = first(rng, kind, [list(entries) for entries in fields])
        if rng.below(4) == 0:
            mutant = replace_entry(rng, *mutant)
        key = json.dumps(mutant)
        if key not in seen:
            seen.add(key)
            mutants.append((mutant[0], mutant[1]))
    return mutants


# ---------------------------------------------------------------------------
# The meaning of accepted certificates, recomputed in another way
# ---------------------------------------------------------------------------

def recheck_meaning(kind, fields):
    """Confirm the statement behind an accepted certificate by a different method."""
    h = fields[0]
    n = h[0]
    if kind <= 7:
        le = [[value == 1 for value in row] for row in rows(fields[1], n, n)]
    if kind == 1:
        upper = [[value == 1 for value in row] for row in rows(fields[2], h[1], h[1])]
        need(right_adjoint(le, upper, fields[3]) == fields[4], "right adjoint is not the greatest")
        closed = fields[5]
        need(all(le[a][closed[a]] and closed[closed[a]] == closed[a] for a in range(n)), "closure")
    elif kind == 2:
        fixed = [a for a in range(n) if fields[2][a] == a]
        need(least_member(le, fixed) == h[3] and h[2] <= n - 1, "least fixed point")
    elif kind == 3:
        need(not any(a == b for a, b in enumerate(fields[2])), "fixed point")
    elif kind == 4:
        js = sorted(set(fields[4]))
        sub = [[le[a][b] for b in js] for a in js]
        traces = {sum(1 << i for i, j in enumerate(js) if le[j][x]) for x in range(n)}
        need(traces == set(downsets(sub)) and len(traces) == n, "Birkhoff bijection")
    elif kind == 5:
        # a finite lattice is distributive exactly when it has as many elements as J(L) has downsets
        bot = least_member(le, range(n))
        js = join_irreducibles(n, bot, fields[2])
        sub = [[le[a][b] for b in js] for a in js]
        need(len(downsets(sub)) > n, "obstruction in a distributive lattice")
        modular = all(fields[2][a * n + fields[3][b * n + c]] == fields[3][fields[2][a * n + b] * n + c]
                      for a, b, c in product(range(n), repeat=3) if le[a][c])
        need(h[1] == 0 or not modular, "pentagon in a modular lattice")
    elif kind == 6:
        need(max(heights(le), default=0) == h[1], "height")
    elif kind == 7:
        need(len(largest_antichain(le)) == h[1] == chain_partition(le)[1], "width")
    elif kind == 8:
        lym = sum((Fraction(1, comb(n, mask.bit_count())) for mask in fields[1]), Fraction(0))
        need(lym == Fraction(h[1], factorial(n)) and lym <= 1, "LYM sum")
        need(len(fields[1]) <= comb(n, n // 2), "Sperner bound")
    elif kind in (9, 10):
        l, r = h[0], h[1]
        edges = {divmod(index, r) for index, value in enumerate(fields[1]) if value == 1}
        best = len(matching_of(l, r, edges))
        if kind == 9:
            deficiency = max(size - len({y for x in subset for y in range(r) if (x, y) in edges})
                             for size in range(l + 1) for subset in combinations(range(l), size))
            need(best == h[2] and best + deficiency == l, "matching number or deficiency")
        else:
            need(best + len(fields[2]) <= l + len(fields[3]), "Hall bound")
    elif kind == 11:
        need(cycle_numbers(n) == (h[1], h[1] + 1), "cycle numbers")
    elif kind == 12:
        matrix = rows(fields[1], n, n)
        need(all(sum(row) == h[1] for row in matrix), "row sums")
        need(all(sum(column) == h[1] for column in zip(*matrix)), "column sums")


def cycle_numbers(n):
    """Matching and cover number of a cycle by exhaustive search over vertex sets."""
    edges = [(v, (v + 1) % n) for v in range(n)]
    cover = min(mask.bit_count() for mask in range(1 << n)
                if all(mask >> a & 1 or mask >> b & 1 for a, b in edges))
    best = 0
    states = {(0, 0)}
    for a, b in edges:
        bits = 1 << a | 1 << b
        states |= {(used | bits, size + 1) for used, size in states if not used & bits}
        best = max(size for _, size in states)
    return best, cover


# ---------------------------------------------------------------------------
# General theorems on all small cases
# ---------------------------------------------------------------------------

def natural_orders(n):
    """All orders on n points in which a below b implies a <= b as numbers."""
    pairs = list(combinations(range(n), 2))
    found = []
    for mask in range(1 << len(pairs)):
        chosen = {pair for index, pair in enumerate(pairs) if mask >> index & 1}
        le = closure_of(n, chosen)
        if sum(map(sum, le)) == n + len(chosen):
            found.append(le)
    return found


def small_case_report():
    """Exhaustive tests. Every returned line is a count of confirmed cases."""
    lines = []
    orders = [le for n in range(6) for le in natural_orders(n)]
    lattices = []
    for le in orders:
        n = len(le)
        height = max(heights(le), default=0)
        colour, used = chain_partition(le)
        need(used == len(largest_antichain(le)), "Dilworth")
        need(height == len(longest_chain(le)), "Mirsky")
        need(all(le[a][b] or le[b][a] for a, b in combinations(range(n), 2)
                 if colour[a] == colour[b]), "chain partition")
        need(n <= height * used, "height times width")
        if n and all(least_member(le, [c for c in range(n) if le[a][c] and le[b][c]]) is not None and
                     greatest_member(le, [c for c in range(n) if le[c][a] and le[c][b]]) is not None
                     for a, b in combinations(range(n), 2)):
            lattices.append(le)
    lines.append(f"orders on at most 5 points with Mirsky and Dilworth confirmed: {len(orders)}")
    bad = {}
    for le in lattices:
        n = len(le)
        join, meet = tables_of(le)
        distributive = all(meet[a * n + join[b * n + c]] == join[meet[a * n + b] * n + meet[a * n + c]]
                           for a, b, c in product(range(n), repeat=3))
        shapes = [find_obstruction(le, join, meet, shape) is not None for shape in (0, 1)]
        need(distributive == (not any(shapes)), "pentagon and diamond test")
        js = join_irreducibles(n, least_member(le, range(n)), join)
        count = len(downsets([[le[a][b] for b in js] for a in js]))
        need((count == n) == distributive, "Birkhoff map is onto exactly when distributive")
        if not distributive:
            bad[n] = bad.get(n, 0) + 1
    need(set(bad) == {5}, "smallest non-distributive size is 5")
    lines.append(f"lattices on at most 5 points: {len(lattices)}, not distributive: {bad[5]}, "
                 "all of size 5")
    five_downsets = sum(len(downsets(le)) == 5 for le in orders)
    need(len(downsets(CHAIN[4])) == 5, "the chain with 4 elements has 5 downsets")
    lines.append(f"orders on at most 5 points with exactly 5 downsets: {five_downsets}")
    families = 0
    for n in range(4):
        sharp = 0
        for size in range(comb(n, n // 2) + 2):
            for family in combinations(range(1 << n), size):
                if any(a & b in (a, b) for a, b in combinations(family, 2)):
                    continue
                families += 1
                need(sum(lym_weight(n, mask) for mask in family) <= factorial(n), "LYM")
                sharp = max(sharp, size)
        need(sharp == comb(n, n // 2), "Sperner")
    lines.append(f"antichains of subsets for n at most 3 with LYM confirmed: {families}")
    graphs = 0
    for l, r in ((2, 2), (2, 3), (3, 2), (3, 3)):
        for table in product((0, 1), repeat=l * r):
            edges = {divmod(index, r) for index, value in enumerate(table) if value}
            partner = matching_of(l, r, edges)
            cl, cr = cover_of(l, r, edges, partner)
            need(all(x in cl or y in cr for x, y in edges), "cover")
            need(len(partner) == len(cl) + len(cr), "Koenig")
            gap = max(size - len({y for x in subset for y in range(r) if (x, y) in edges})
                      for size in range(l + 1) for subset in combinations(range(l), size))
            need(len(partner) + gap == l, "deficiency form of Hall")
            graphs += 1
    lines.append(f"bipartite graphs with Koenig and the deficiency form confirmed: {graphs}")
    sequences = 0
    for r, s in ((1, 1), (1, 2), (2, 1), (2, 2)):
        for sequence in permutations(range(r * s + 1)):
            up = max(size for size in range(1, r * s + 2) for part in combinations(sequence, size)
                     if list(part) == sorted(part))
            down = max(size for size in range(1, r * s + 2) for part in combinations(sequence, size)
                       if list(part) == sorted(part, reverse=True))
            need(up > r or down > s, "Erdos-Szekeres")
            sequences += 1
    lines.append(f"permutations with Erdos-Szekeres confirmed: {sequences}")
    paw = [(0, 1), (1, 2), (0, 2), (0, 3)]
    cover = min(size for size in range(5) for part in combinations(range(4), size)
                if all(a in part or b in part for a, b in paw))
    need(cover == 2 and not {0, 3} & {1, 2}, "paw")
    need(not any(all(side[a] != side[b] for a, b in paw) for side in product((0, 1), repeat=4)),
         "the paw is not bipartite")
    lines.append("paw graph: matching number 2, cover number 2, not bipartite")
    return lines


# ---------------------------------------------------------------------------
# Stored data
# ---------------------------------------------------------------------------

def build_package():
    """The certificates, the mutants and their codes."""
    base = valid_certificates()
    for kind, fields in base:
        need(verdict(kind, fields) == 0, f"generated certificate refused: {kind} {fields}")
    certificates = [{"class": "accepted", "kind": kind, "fields": fields, "code": 0}
                    for kind, fields in base]
    for name, (kind, fields) in tampered_certificates():
        need(verdict(kind, fields) == CODE[name], f"tampered certificate: expected {name}")
        certificates.append({"class": "tampered", "kind": kind, "fields": fields, "code": CODE[name]})
    mutants = [{"kind": kind, "fields": fields, "code": verdict(kind, fields)}
               for kind, fields in random_mutants(base)]
    return certificates, mutants


def json_lines(items):
    body = ",\n".join("  " + json.dumps(item) for item in items)
    return "[\n" + body + "\n]\n"


def in_row_order(entries):
    """The order of the rows in Lean: part number i holds every eighth entry, starting at i."""
    return [item for start in range(PARTS) for item in entries[start::PARTS]]


def render_lean(entries):
    """The Lean files that make the kernel evaluate the checker on every row.

    The rows are spread over several files, so that they are checked in parallel.
    """
    note = "This file is written by `src/verify.py --write`."
    files = {}
    for part in range(PARTS):
        text = ",\n  ".join(f"({item['kind']}, {json.dumps(item['fields'])}, {item['code']})"
                            for item in entries[part::PARTS])
        files[f"Parity/Part{part}.lean"] = "\n".join([
            "import OrderLatticeCombinatorics.Soundness\n",
            f"/-! {note} A row is a kind, the fields, and the verdict code. -/\n",
            "namespace OrderLatticeCombinatorics\n",
            f"/-- Part {part} of the parity rows. -/\n"
            f"def rows{part} : List (Nat × List (List Nat) × Nat) := [\n  {text}]\n",
            f"theorem parity{part} : rows{part}.all rowOk = true := by decide +kernel\n",
            "end OrderLatticeCombinatorics\n"])
    names = " ++ ".join(f"rows{part}" for part in range(PARTS))
    lemmas = ", ".join(f"parity{part}" for part in range(PARTS))
    files["ParityData.lean"] = "\n".join([
        "\n".join(f"import OrderLatticeCombinatorics.Parity.Part{part}" for part in range(PARTS)) + "\n",
        f"/-!\n# Parity of the Lean checker and the Python checker\n\n{note}\n-/\n",
        "namespace OrderLatticeCombinatorics\n",
        "/-- All rows. -/\ndef allRows : List (Nat × List (List Nat) × Nat) :=\n"
        f"  {names}\n",
        "/-- **Parity.** On every row the verdict of the Lean checker, computed by the kernel, "
        "equals the\nverdict of the Python program, fault code included. -/\n"
        "theorem parity : allRows.all rowOk = true := by\n"
        f"  simp only [allRows, List.all_append, {lemmas},\n    Bool.and_self]\n",
        f"theorem allRows_length : allRows.length = {len(entries)} := by decide +kernel\n",
        "/-- Every accepted row states a true theorem. -/\n"
        "theorem accepted_rows_valid (r : Nat × List (List Nat) × Nat) (hr : r ∈ allRows)\n"
        "    (h0 : r.2.2 = 0) : Valid ⟨r.1, r.2.1⟩ := by\n"
        "  have h := List.all_eq_true.1 parity r hr\n"
        "  rw [rowOk, beq_iff_eq, h0, code_eq_zero] at h\n"
        "  exact check_sound _ h\n",
        "end OrderLatticeCombinatorics\n"])
    return files


def paths():
    return (ROOT / "certificates.json", ROOT / "mutants.json",
            ROOT / "OrderLatticeCombinatorics", ROOT / "lean_verdicts.txt")


def write_files():
    certificates, mutants = build_package()
    cert_path, mutant_path, lean_dir, _ = paths()
    cert_path.write_text(json_lines(certificates), encoding="utf-8")
    mutant_path.write_text(json_lines(mutants), encoding="utf-8")
    (lean_dir / "Parity").mkdir(exist_ok=True)
    for name, text in render_lean(certificates + mutants).items():
        (lean_dir / name).write_text(text, encoding="utf-8")


def compare_package(entries, lean_codes):
    """Every entry must have its recorded code, in Python and in Lean."""
    need(len(entries) == len(lean_codes), "row counts differ")
    for index, (item, code) in enumerate(zip(entries, lean_codes)):
        ours = verdict(item["kind"], item["fields"])
        need(ours == item["code"], f"row {index}: recorded {item['code']}, computed {ours}")
        need(ours == code, f"row {index}: Lean says {code}, Python says {ours}")


def reject_tampered_packages(entries, lean_codes):
    """Change the stored package in six ways. Each change must be noticed."""
    first_bad = next(index for index, item in enumerate(entries) if item["code"])

    def changed(index, key, value):
        copy = list(entries)
        copy[index] = {**copy[index], key: value}
        return copy

    chain = next(item for item in entries if item["kind"] == 6 and item["fields"][0][0] == 5)
    position = entries.index(chain)
    longer = [[5, chain["fields"][0][1] + 1]] + chain["fields"][1:]
    attempts = [
        (changed(first_bad, "code", 0), lean_codes),
        (changed(0, "code", 20), lean_codes),
        (changed(0, "kind", 7), lean_codes),
        (changed(position, "fields", longer), lean_codes),
        (entries[:-1], lean_codes),
        (entries, lean_codes[:first_bad] + [0] + lean_codes[first_bad + 1:]),
        (entries, lean_codes[1:] + lean_codes[:1]),
    ]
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
    need(not sys.argv[1:], "usage: verify.py [--write]")
    cert_path, mutant_path, lean_dir, verdict_path = paths()
    certificates = json.loads(cert_path.read_text(encoding="utf-8"))
    mutants = json.loads(mutant_path.read_text(encoding="utf-8"))
    entries = certificates + mutants
    lean_codes = [int(line) for line in verdict_path.read_text(encoding="utf-8").split()]
    compare_package(in_row_order(entries), lean_codes)
    for name, text in render_lean(entries).items():
        need((lean_dir / name).read_text(encoding="utf-8") == text, f"Lean rows differ: {name}")
    built_certificates, built_mutants = build_package()
    need(built_certificates == certificates, "stored certificates differ from the generated ones")
    need(built_mutants == mutants, "stored mutants differ from the generated ones")

    accepted = [item for item in entries if item["code"] == 0]
    for item in accepted:
        recheck_meaning(item["kind"], item["fields"])
    expected = set(FAULTS)
    need({item["code"] for item in mutants} - {0} == expected, "a fault code is missing: mutants")
    need({item["code"] for item in certificates} - {0} == expected, "a fault code is missing: stored")

    stored_ok = sum(item["code"] == 0 for item in certificates)
    mutant_ok = sum(item["code"] == 0 for item in mutants)
    print(f"stored certificates: {len(certificates)} ({stored_ok} accepted, "
          f"{len(certificates) - stored_ok} tampered and refused with the expected code)")
    print(f"random mutants: {len(mutants)} ({len(mutants) - mutant_ok} refused, "
          f"{mutant_ok} still true)")
    print(f"Lean kernel and Python agree on {len(entries)} of {len(lean_codes)} verdicts, "
          "fault codes included")
    print(f"fault codes hit by the mutants: {len(expected)} of {len(FAULTS)}")
    for code, name in sorted(FAULTS.items()):
        total = sum(item["code"] == code for item in mutants)
        print(f"  {code:3d} {name}: {total}")
    print(f"accepted statements recomputed by another method: {len(accepted)}")
    for line in small_case_report():
        print(line)
    print(f"tampered packages refused: {reject_tampered_packages(in_row_order(entries), lean_codes)}")
    print("all checks passed")


if __name__ == "__main__":
    main()
