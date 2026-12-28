#!/usr/bin/env python3
"""Independent verifier for the graph, colouring and set family certificates.

It uses the Python standard library and exact integers only. It does four things.

1. It checks every stored certificate with a second implementation of the Lean checker and compares
   the exact fault code with the code that the Lean kernel confirmed.
2. It rebuilds the random mutants from a fixed seed and compares them with the stored ones.
3. It recomputes what each accepted certificate states with a different method.
4. It tests the general theorems on all small cases and rejects tampered packages.

Run `verify.py --write` to rebuild the stored data. Without arguments nothing is written.
"""

import json
import sys
from itertools import combinations, permutations, product
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LIBRARY = "ExtremalRamsey"
MAX_SIZE = 20
MUTANT_COUNT = 1200
SEED = 20261228
PARTS = 8

FAULTS = {
    1: "unknownKind", 2: "badArity", 3: "badShape", 4: "outOfRange", 5: "duplicateEntry",
    6: "tooLarge", 7: "badParameter",
    10: "hasLoop", 11: "notSymmetric", 12: "edgeCountMismatch",
    20: "cliqueFound", 21: "turanGapMismatch", 22: "notNonEdge", 23: "cliqueSizeMismatch",
    24: "notClique",
    30: "fourCycleFound", 31: "rectangleFound", 32: "cherryGapMismatch", 33: "notFourCycle",
    40: "independentFound", 41: "notIndependent", 42: "notForced",
    50: "monochromaticSum", 51: "notASum", 52: "notMonochromatic",
    60: "wrongSetSize", 61: "disjointPair", 62: "outsideRange", 63: "missesCentre",
    64: "familySizeMismatch",
}
CODE = {name: code for code, name in FAULTS.items()}

# The number of header entries and the number of fields of each kind.
SHAPES = {1: (4, 2), 2: (4, 2), 3: (2, 2), 4: (3, 2), 5: (5, 2), 6: (3, 2), 7: (4, 3), 8: (2, 2),
          9: (5, 2), 10: (2, 2), 11: (3, 2), 12: (2, 2)}
GRAPH_KINDS = (1, 3, 5, 6, 7)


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
# The checker, written a second time with sets instead of bit arithmetic
# ---------------------------------------------------------------------------

def members(mask):
    """The set stored in a mask."""
    return {index for index, digit in enumerate(reversed(bin(mask)[2:])) if digit == "1"}


def mask_of(items):
    """The mask that stores a set."""
    return sum(1 << item for item in set(items))


def read_graph(n, rows):
    """Turn the rows into neighbour sets and test that they describe a graph."""
    ensure(len(rows) == n, "badShape")
    ensure(all(row < 1 << n for row in rows), "outOfRange")
    near = [members(row) for row in rows]
    ensure(all(x not in near[x] for x in range(n)), "hasLoop")
    ensure(all((y in near[x]) == (x in near[y]) for x, y in combinations(range(n), 2)), "notSymmetric")
    return near


def complement(near):
    """Neighbour sets of the complement."""
    everything = set(range(len(near)))
    return [everything - near[x] - {x} for x in range(len(near))]


def clique_number(near):
    """The size of a largest clique, by extending cliques with later common neighbours."""
    best = 0
    stack = [(0, frozenset(range(len(near))))]
    while stack:
        size, pool = stack.pop()
        best = max(best, size)
        if size + len(pool) > best:
            stack.extend((size + 1, frozenset(y for y in pool if y > x and y in near[x])) for x in pool)
    return best


def class_sizes(n, r):
    """The sizes of the residue classes."""
    return [len(range(c, n, r)) for c in range(r)]


def turan_number(n, r):
    """Edges of the Turan graph: all pairs without the pairs inside a class."""
    return comb(n, 2) - sum(comb(size, 2) for size in class_sizes(n, r))


def has_four_cycle(near):
    """Two vertices with two common neighbours."""
    return any(len(near[x] & near[y]) >= 2 for x, y in combinations(range(len(near)), 2))


def all_related(items, related):
    """The relation holds for any two entries at different positions."""
    return all(related(x, y) for x, y in combinations(items, 2))


def small_header(*values):
    ensure(all(value <= MAX_SIZE for value in values), "tooLarge")


def check_turan(h, rows):
    n, r, e, d = h
    small_header(n, r)
    ensure(r >= 1, "badParameter")
    near = read_graph(n, rows)
    ensure(sum(map(len, near)) == 2 * e, "edgeCountMismatch")
    ensure(clique_number(near) <= r, "cliqueFound")
    ensure(e + d == turan_number(n, r), "turanGapMismatch")


def check_saturated(h, clique):
    n, r, u, v = h
    small_header(n, r)
    ensure(r >= 1, "badParameter")
    ensure(max([u, v] + clique) < n, "outOfRange")
    ensure(u != v and (u - v) % r == 0, "notNonEdge")
    ensure(len(clique) == r + 1, "cliqueSizeMismatch")
    ensure(all_related(clique, lambda x, y: (x - y) % r != 0 or {x, y} == {u, v}), "notClique")


def check_c4_free(h, rows):
    n, e = h
    small_header(n)
    near = read_graph(n, rows)
    ensure(sum(map(len, near)) == 2 * e, "edgeCountMismatch")
    ensure(not has_four_cycle(near), "fourCycleFound")


def check_incidence(h, rows):
    m, n, d = h
    small_header(m, n)
    ensure(len(rows) == m, "badShape")
    ensure(all(row < 1 << n for row in rows), "outOfRange")
    lines = [members(row) for row in rows]
    ensure(all_related(lines, lambda a, b: len(a & b) <= 1), "rectangleFound")
    covered = {pair for line in lines for pair in combinations(sorted(line), 2)}
    ensure(len(covered) + d == comb(n, 2), "cherryGapMismatch")


def check_four_cycle(h, rows):
    n, a, b, c, d = h
    small_header(n)
    near = read_graph(n, rows)
    ensure(max(a, b, c, d) < n, "outOfRange")
    ensure(a != c and b != d and {b, d} <= near[a] and {b, d} <= near[c], "notFourCycle")


def check_avoid(h, rows):
    n, s, t = h
    small_header(n, s, t)
    near = read_graph(n, rows)
    ensure(clique_number(near) < s, "cliqueFound")
    ensure(clique_number(complement(near)) < t, "independentFound")


def check_forced(h, rows, chosen):
    n, s, t, side = h
    small_header(n, s, t)
    ensure(s >= 1 and t >= 1 and side in (0, 1), "badParameter")
    near = read_graph(n, rows)
    ensure(n >= comb(s + t - 2, s - 1), "notForced")
    ensure(all(x < n for x in chosen), "outOfRange")
    if side == 0:
        ensure(len(chosen) == s, "cliqueSizeMismatch")
        ensure(all_related(chosen, lambda x, y: y in near[x]), "notClique")
    else:
        ensure(len(chosen) == t, "cliqueSizeMismatch")
        far = complement(near)
        ensure(all_related(chosen, lambda x, y: y in far[x]), "notIndependent")


def colour_classes(k, colours):
    """The numbers of each colour. The first entry is the colour of 1."""
    return [{x for x, colour in enumerate(colours, 1) if colour == c} for c in range(k)]


def check_schur(h, colours):
    n, k = h
    small_header(n, k)
    ensure(len(colours) == n, "badShape")
    ensure(all(colour < k for colour in colours), "outOfRange")
    ensure(not any(x + y in part for part in colour_classes(k, colours) for x in part for y in part),
           "monochromaticSum")


def check_mono_sum(h, colours):
    n, k, x, y, z = h
    small_header(n, k)
    ensure(len(colours) == n, "badShape")
    ensure(all(colour < k for colour in colours), "outOfRange")
    ensure(min(x, y) > 0 and z - x == y and z <= n, "notASum")
    ensure(any({x, y, z} <= part for part in colour_classes(k, colours)), "notMonochromatic")


def read_family(n, k, masks):
    """Turn masks into sets and test that they are different sets of size k."""
    ensure(all(mask < 1 << n for mask in masks), "outOfRange")
    ensure(len(set(masks)) == len(masks), "duplicateEntry")
    family = [members(mask) for mask in masks]
    ensure(all(len(part) == k for part in family), "wrongSetSize")
    return family


def check_intersecting(h, masks):
    n, k = h
    small_header(n, k)
    ensure(k >= 1, "badParameter")
    ensure(n >= 2 * k, "outsideRange")
    family = read_family(n, k, masks)
    ensure(all_related(family, lambda a, b: not a.isdisjoint(b)), "disjointPair")


def check_star(h, masks):
    n, k, x = h
    small_header(n, k)
    ensure(k >= 1, "badParameter")
    ensure(x < n, "outOfRange")
    family = read_family(n, k, masks)
    ensure(all(x in part for part in family), "missesCentre")
    ensure(len(family) == comb(n - 1, k - 1), "familySizeMismatch")


def check_full(h, masks):
    n, k = h
    small_header(n, k)
    ensure(k < n < 2 * k, "outsideRange")
    family = read_family(n, k, masks)
    ensure(len(family) == comb(n, k), "familySizeMismatch")


CHECKERS = {1: check_turan, 2: check_saturated, 3: check_c4_free, 4: check_incidence,
            5: check_four_cycle, 6: check_avoid, 7: check_forced, 8: check_schur, 9: check_mono_sum,
            10: check_intersecting, 11: check_star, 12: check_full}


def verdict(kind, fields):
    """The verdict code; zero means accepted."""
    try:
        ensure(kind in CHECKERS, "unknownKind")
        width, count = SHAPES[kind]
        ensure(len(fields) == count and len(fields[0]) == width, "badArity")
        CHECKERS[kind](*fields)
    except Fault as fault:
        return CODE[str(fault)]
    return 0


# ---------------------------------------------------------------------------
# Building graphs, colourings and families
# ---------------------------------------------------------------------------

def rows_from(n, edges):
    """The rows of the graph with the given edges."""
    near = [set() for _ in range(n)]
    for x, y in edges:
        near[x].add(y)
        near[y].add(x)
    return [mask_of(part) for part in near]


def edges_of(rows):
    return [(x, y) for x, row in enumerate(rows) for y in sorted(members(row)) if x < y]


def turan_rows(n, r):
    return rows_from(n, [(x, y) for x, y in combinations(range(n), 2) if (x - y) % r])


def circulant_rows(n, steps):
    return rows_from(n, [(x, (x + step) % n) for x in range(n) for step in steps])


def complement_rows(rows):
    return [mask_of(part) for part in complement([members(row) for row in rows])]


def find_clique(near, size):
    """The first clique of the given size, or None."""
    return next((list(part) for part in combinations(range(len(near)), size)
                 if all_related(part, lambda x, y: y in near[x])), None)


def turan_cert(r, rows):
    n = len(rows)
    e = len(edges_of(rows))
    return 1, [[n, r, e, turan_number(n, r) - e], rows]


def saturated_cert(n, r, u, v):
    others = [c for c in range(r) if c != u % r]
    return 2, [[n, r, u, v], [u, v] + others]


def c4_free_cert(n, edges):
    return 3, [[n, len(edges)], rows_from(n, edges)]


def incidence_cert(n, lines):
    covered = sum(comb(len(line), 2) for line in lines)
    return 4, [[len(lines), n, comb(n, 2) - covered], [mask_of(line) for line in lines]]


def forced_cert(s, t, rows):
    n = len(rows)
    near = [members(row) for row in rows]
    clique = find_clique(near, s)
    if clique is not None:
        return 7, [[n, s, t, 0], rows, clique]
    return 7, [[n, s, t, 1], rows, find_clique(complement(near), t)]


def schur_cert(k, colours):
    return 8, [[len(colours), k], colours]


def mono_sum_cert(k, colours):
    n = len(colours)
    x, y = next((x, y) for x in range(1, n + 1) for y in range(x, n + 1 - x)
                if colours[x - 1] == colours[y - 1] == colours[x + y - 1])
    return 9, [[n, k, x, y, x + y], colours]


def family_masks(n, k, keep):
    return [mask_of(part) for part in combinations(range(n), k) if keep(set(part))]


def windmill(k):
    return [(0, x) for x in range(1, 2 * k + 1)] + [(2 * i + 1, 2 * i + 2) for i in range(k)]


PAW = [(0, 1), (0, 2), (1, 2), (0, 3)]
EIGHT = [(0, 2), (0, 6), (1, 4), (1, 5), (1, 6), (2, 3), (2, 6), (3, 5), (3, 7), (4, 6), (5, 7)]
TEN = [(0, 1), (0, 7), (0, 8), (1, 5), (1, 8), (2, 4), (2, 8), (2, 9), (3, 6), (3, 7), (3, 9), (4, 5),
       (4, 6), (5, 6), (6, 7), (8, 9)]
PETERSEN = ([(i, (i + 1) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)]
            + [(i + 5, (i + 2) % 5 + 5) for i in range(5)])
FANO = [[(i + step) % 7 for step in (0, 1, 3)] for i in range(7)]
PLANE_OF_ORDER_3 = [[(i + step) % 13 for step in (0, 1, 3, 9)] for i in range(13)]
HEAWOOD = [(i, 7 + j) for i, line in enumerate(FANO) for j in line]
POLARITY = [(x, y) for x, y in combinations(range(7), 2) if (x + y) % 7 in (0, 1, 3)]
CYCLE5 = [(i, (i + 1) % 5) for i in range(5)]
PALEY = [1, 2, 4, 8]
SCHUR3 = [0, 1, 1, 0, 2, 2, 2, 2, 2, 0, 1, 1, 0]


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


def random_rows(rng, n, percent):
    return rows_from(n, [pair for pair in combinations(range(n), 2) if rng.below(100) < percent])


def valid_certificates():
    """Certificates that must be accepted."""
    rng = Rng(SEED + 1)
    certs = []
    for n, r in ((0, 1), (1, 1), (4, 1), (4, 2), (5, 2), (6, 3), (7, 3), (8, 2), (8, 5), (9, 4), (10, 3),
                 (12, 5), (3, 6)):
        certs.append(turan_cert(r, turan_rows(n, r)))
    certs.append(turan_cert(2, rows_from(5, CYCLE5)))
    certs.append(turan_cert(2, rows_from(10, PETERSEN)))
    certs.append(turan_cert(3, circulant_rows(13, [1, 5])))
    for n, r in ((6, 2), (7, 3), (8, 3), (9, 4)):
        kept = [edge for edge in edges_of(turan_rows(n, r)) if rng.below(4)]
        certs.append(turan_cert(r, rows_from(n, kept)))
    for n, r in ((2, 1), (4, 2), (5, 2), (6, 3), (7, 3), (9, 4), (12, 5), (20, 7)):
        pairs = [(u, v) for u, v in combinations(range(n), 2) if (u - v) % r == 0]
        certs.append(saturated_cert(n, r, *pairs[0]))
        u, v = pairs[-1]
        certs.append(saturated_cert(n, r, v, u))
    for n, edges in ((3, [(0, 1), (0, 2), (1, 2)]), (4, PAW), (5, CYCLE5), (5, windmill(2)),
                     (6, windmill(2) + [(0, 5)]), (7, POLARITY), (7, windmill(3)), (8, EIGHT), (10, TEN),
                     (10, PETERSEN), (14, HEAWOOD), (11, windmill(5)), (0, []), (6, [])):
        certs.append(c4_free_cert(n, edges))
    for n, lines in ((7, FANO), (13, PLANE_OF_ORDER_3), (7, FANO[:4]), (7, [FANO[0][:2]] + FANO[1:]),
                     (3, [[0, 1], [0, 2], [1, 2]]), (4, []), (4, [[0, 1, 2, 3]]),
                     (9, [[0, 1, 2], [3, 4, 5], [6, 7, 8], [0, 3, 6], [1, 4, 7], [2, 5, 8]])):
        certs.append(incidence_cert(n, lines))
    for n, r, cycle in ((4, 2, [0, 1, 2, 3]), (6, 3, [0, 1, 3, 2]), (7, 2, [0, 1, 2, 3])):
        certs.append((5, [[n] + cycle, turan_rows(n, r)]))
    certs.append((5, [[4, 0, 1, 2, 3], rows_from(4, [(0, 1), (1, 2), (2, 3), (0, 3)])]))
    for s, t, rows in ((3, 3, circulant_rows(5, [1])), (3, 4, circulant_rows(8, [1, 4])),
                       (4, 3, complement_rows(circulant_rows(8, [1, 4]))),
                       (3, 5, circulant_rows(13, [1, 5])), (4, 4, circulant_rows(17, PALEY)),
                       (2, 6, [0] * 5), (1, 1, []), (3, 4, circulant_rows(7, [1])),
                       (3, 3, [2, 1, 8, 4]), (4, 4, turan_rows(9, 3)), (6, 2, turan_rows(5, 5))):
        certs.append((6, [[len(rows), s, t], rows]))
    for s, t, n in ((1, 1, 1), (2, 3, 3), (3, 2, 4), (3, 3, 6), (3, 3, 6), (3, 3, 7), (3, 4, 10),
                    (4, 3, 10), (3, 5, 15), (4, 4, 20)):
        certs.append(forced_cert(s, t, random_rows(rng, n, 50)))
    certs.append(forced_cert(3, 3, turan_rows(6, 2)))
    certs.append(forced_cert(3, 4, turan_rows(10, 2)))
    for k, colours in ((1, [0]), (2, [0, 1, 1, 0]), (3, SCHUR3), (3, SCHUR3[:9]), (4, SCHUR3), (0, []),
                       (2, [1, 0, 0]), (3, [(c + 1) % 3 for c in SCHUR3])):
        certs.append(schur_cert(k, colours))
    for k, n in ((1, 2), (1, 5), (2, 5), (2, 5), (2, 8), (3, 14), (3, 14), (3, 17), (3, 20)):
        certs.append(mono_sum_cert(k, [rng.below(k) for _ in range(n)]))
    for n, k in ((2, 1), (4, 2), (5, 2), (6, 3), (7, 3), (8, 2)):
        certs.append((10, [[n, k], family_masks(n, k, lambda part: 0 in part)]))
        certs.append((11, [[n, k, n - 1], family_masks(n, k, lambda part, top=n - 1: top in part)]))
    certs.append((10, [[6, 3], family_masks(6, 3, lambda part: len(part & {0, 1, 2}) >= 2)]))
    certs.append((10, [[7, 3], family_masks(7, 3, lambda part: (0 in part and part & {1, 2, 3})
                                            or part == {1, 2, 3})]))
    certs.append((10, [[7, 3], [mask_of(line) for line in FANO]]))
    certs.append((10, [[5, 2], []]))
    certs.append((11, [[3, 3, 1], [7]]))
    certs.append((11, [[5, 3, 2], family_masks(5, 3, lambda part: 2 in part)]))
    for n, k in ((3, 2), (4, 3), (5, 3), (5, 4), (6, 4), (6, 5)):
        certs.append((12, [[n, k], family_masks(n, k, lambda part: True)]))
    return certs


def altered(cert, field, position, value):
    """A copy with one entry changed."""
    kind, fields = cert
    copy = [list(part) for part in fields]
    copy[field][position] = value
    return kind, copy


def tampered_certificates():
    """Certificates with one planted error, together with the expected fault."""
    t63 = turan_cert(3, turan_rows(6, 3))
    c5 = c4_free_cert(5, CYCLE5)
    fano = incidence_cert(7, FANO)
    c8 = (6, [[8, 3, 4], circulant_rows(8, [1, 4])])
    sat = saturated_cert(7, 3, 0, 3)
    forced = forced_cert(3, 3, turan_rows(6, 2))
    clique = forced_cert(3, 3, turan_rows(6, 3))
    schur = schur_cert(3, SCHUR3)
    star = (11, [[5, 2, 0], family_masks(5, 2, lambda part: 0 in part)])
    meet = (10, [[6, 3], family_masks(6, 3, lambda part: 0 in part)])
    full = (12, [[5, 3], family_masks(5, 3, lambda part: True)])
    path = rows_from(4, [(0, 1), (1, 2), (2, 3)])
    square = rows_from(4, [(0, 1), (1, 2), (2, 3), (0, 3)])
    return [
        ("unknownKind", (0, t63[1])),
        ("unknownKind", (13, c5[1])),
        ("badArity", (3, [[5], c5[1][1]])),
        ("badArity", (7, forced[1][:2])),
        ("badShape", (3, [[6, 5], c5[1][1]])),
        ("badShape", (8, [[14, 3], SCHUR3])),
        ("outOfRange", altered(c5, 1, 0, 32)),
        ("outOfRange", altered(schur, 1, 4, 3)),
        ("duplicateEntry", altered(star, 1, 1, star[1][1][0])),
        ("tooLarge", (3, [[21, 0], [0] * 21])),
        ("tooLarge", altered(c8, 0, 2, 21)),
        ("badParameter", altered(t63, 0, 1, 0)),
        ("badParameter", altered(forced, 0, 3, 2)),
        ("hasLoop", altered(c5, 1, 0, c5[1][1][0] | 1)),
        ("notSymmetric", altered(c5, 1, 0, c5[1][1][0] ^ 4)),
        ("edgeCountMismatch", altered(t63, 0, 2, 11)),
        ("edgeCountMismatch", altered(c5, 0, 1, 6)),
        ("cliqueFound", altered(t63, 0, 1, 2)),
        ("cliqueFound", (6, [[6, 3, 3], turan_rows(6, 3)])),
        ("turanGapMismatch", altered(t63, 0, 3, 1)),
        ("notNonEdge", altered(sat, 0, 3, 4)),
        ("notNonEdge", altered(sat, 0, 3, 0)),
        ("cliqueSizeMismatch", (2, [sat[1][0], sat[1][1][:3]])),
        ("cliqueSizeMismatch", (7, [forced[1][0], forced[1][1], forced[1][2] + [5]])),
        ("notClique", altered(sat, 1, 2, 6)),
        ("notClique", altered(clique, 2, 2, 3)),
        ("fourCycleFound", (3, [[4, 4], square])),
        ("fourCycleFound", c4_free_cert(6, edges_of(turan_rows(6, 2)))),
        ("rectangleFound", altered(fano, 1, 0, mask_of([1, 2, 3]))),
        ("cherryGapMismatch", altered(fano, 0, 2, 1)),
        ("notFourCycle", (5, [[4, 0, 1, 2, 3], path])),
        ("notFourCycle", (5, [[4, 0, 1, 0, 3], square])),
        ("independentFound", altered(c8, 0, 2, 3)),
        ("notIndependent", altered(forced, 2, 2, 1)),
        ("notForced", forced_cert(3, 3, turan_rows(5, 2))),
        ("monochromaticSum", altered(schur, 1, 4, 0)),
        ("monochromaticSum", schur_cert(1, [0, 0])),
        ("notASum", (9, [[5, 1, 1, 2, 4], [0] * 5])),
        ("notASum", (9, [[5, 1, 0, 2, 2], [0] * 5])),
        ("notASum", (9, [[5, 1, 3, 3, 6], [0] * 5])),
        ("notMonochromatic", (9, [[5, 2, 1, 2, 3], [0, 1, 1, 0, 0]])),
        ("wrongSetSize", altered(star, 1, 0, 7)),
        ("disjointPair", altered(meet, 1, 1, mask_of([3, 4, 5]))),
        ("outsideRange", (10, [[5, 3], full[1][1]])),
        ("outsideRange", (12, [[6, 3], family_masks(6, 3, lambda part: True)])),
        ("missesCentre", altered(star, 1, 0, mask_of([1, 2]))),
        ("familySizeMismatch", (11, [star[1][0], star[1][1][1:]])),
        ("familySizeMismatch", (12, [full[1][0], full[1][1][1:]])),
    ]


# ---------------------------------------------------------------------------
# Random mutants
# ---------------------------------------------------------------------------

def replace_entry(rng, kind, fields):
    """Change one number a little, or replace it."""
    field = rng.pick([index for index, part in enumerate(fields) if part])
    position = rng.below(len(fields[field]))
    old = fields[field][position]
    fields[field][position] = rng.pick([old + 1, max(old, 1) - 1, rng.below(8), old + 1 + rng.below(40)])
    return kind, fields


def resize_field(rng, kind, fields):
    """Remove or add an entry, or remove or add a field."""
    choice = rng.below(6)
    field = rng.below(len(fields))
    if choice == 0:
        fields.pop()
    elif choice == 1:
        fields.append([rng.below(3)])
    elif choice < 4 and fields[field]:
        fields[field].pop(rng.below(len(fields[field])))
    else:
        fields[field].append(rng.below(8))
    return kind, fields


def change_kind(rng, _, fields):
    return rng.pick([0, 13, 14, 1 + rng.below(12)]), fields


def flip_bits(rng, kind, fields):
    """Flip a bit in one mask: a loop, a missing symmetric entry or a wrong set size."""
    if not fields[1]:
        return kind, fields
    position = rng.below(len(fields[1]))
    bit = position if rng.below(3) == 0 else rng.below(max(fields[0][0], 1))
    fields[1][position] ^= 1 << bit
    return kind, fields


def toggle_edge(rng, kind, fields):
    """Add or remove an edge, and correct the edge count and the gap most of the time."""
    n = fields[0][0]
    if n < 2:
        return kind, fields
    x = rng.below(n)
    y = (x + 1 + rng.below(n - 1)) % n
    change = -1 if y in members(fields[1][x]) else 1
    fields[1][x] ^= 1 << y
    fields[1][y] ^= 1 << x
    if kind == 1 and rng.below(5):
        fields[0][2] += change
        if rng.below(4) and fields[0][3] >= change:
            fields[0][3] -= change
    if kind == 3 and rng.below(5):
        fields[0][1] += change
    return kind, fields


def change_family(rng, kind, fields):
    """Replace, remove or repeat a member of a family."""
    masks = fields[1]
    n = fields[0][0]
    if not masks:
        return kind, fields
    position = rng.below(len(masks))
    choice = rng.below(5)
    if choice == 0:
        masks.pop(position)
    elif choice == 1:
        masks[position] = masks[rng.below(len(masks))]
    else:
        # move one element of the set, which keeps its size
        part = members(masks[position])
        outside = sorted(set(range(n)) - part)
        if part and outside:
            masks[position] = mask_of(part - {rng.pick(sorted(part))} | {rng.pick(outside)})
    return kind, fields


def move_header(rng, kind, fields):
    """Change a parameter that gives the certificate its meaning."""
    position = rng.below(len(fields[0]))
    old = fields[0][position]
    fields[0][position] = rng.pick([old + 1, max(old, 1) - 1])
    return kind, fields


def change_line(rng, kind, fields):
    """Move one point of a line, or remove a point and correct the gap."""
    position = rng.below(max(len(fields[1]), 1))
    line = sorted(members(fields[1][position])) if fields[1] else []
    if len(line) < 2:
        return kind, fields
    if rng.below(3) == 0:
        fields[1][position] ^= 1 << rng.pick(line)
        fields[0][2] += len(line) - 1
    else:
        fields[1][position] ^= (1 << rng.pick(line)) | (1 << rng.below(fields[0][1]))
    return kind, fields


def change_chosen(rng, kind, fields):
    """Change a vertex of a chosen clique."""
    chosen = fields[-1]
    if chosen:
        chosen[rng.below(len(chosen))] = rng.below(max(fields[0][0], 1))
    return kind, fields


def recolour(rng, kind, fields):
    """Give one number another colour."""
    if fields[1]:
        fields[1][rng.below(len(fields[1]))] = rng.below(max(fields[0][1], 1))
    return kind, fields


SPECIAL = {
    1: (toggle_edge, toggle_edge, flip_bits, move_header), 2: (change_chosen, move_header),
    3: (toggle_edge, toggle_edge, flip_bits), 4: (change_line, change_line, move_header),
    5: (toggle_edge, move_header), 6: (toggle_edge, toggle_edge, move_header),
    7: (change_chosen, toggle_edge, move_header), 8: (recolour,), 9: (recolour, move_header),
    10: (change_family, change_family, move_header), 11: (change_family, move_header),
    12: (change_family, move_header),
}
GENERAL = (replace_entry, resize_field, change_kind, replace_entry)


def random_mutants(base):
    """Changed certificates. Kinds are drawn evenly, and two in three changes fit the kind."""
    rng = Rng(SEED)
    by_kind = {kind: [cert for cert in base if cert[0] == kind and cert[1][0][0] <= 14] for kind in SHAPES}
    known = {json.dumps(cert) for cert in base}
    found = []
    while len(found) < MUTANT_COUNT:
        kind = 1 + rng.below(len(SHAPES))
        _, fields = rng.pick(by_kind[kind])
        fields = [list(part) for part in fields]
        change = rng.pick(SPECIAL[kind]) if rng.below(3) else rng.pick(GENERAL)
        mutant = change(rng, kind, fields)
        key = json.dumps(mutant)
        if key not in known:
            known.add(key)
            found.append(mutant)
    return found


# ---------------------------------------------------------------------------
# What accepted certificates state, computed another way
# ---------------------------------------------------------------------------

def recheck_meaning(kind, fields):
    """Confirm an accepted certificate by listing cases, without the checker."""
    h = fields[0]
    n = h[0]
    if kind in GRAPH_KINDS:
        joined = {frozenset(edge) for edge in edges_of(fields[1])}

        def is_clique(part):
            return all(frozenset(pair) in joined for pair in combinations(part, 2))

        def is_independent(part):
            return not any(frozenset(pair) in joined for pair in combinations(part, 2))
    if kind == 1:
        r = h[1]
        need(len(joined) == h[2], "edge count")
        need(not any(is_clique(part) for part in combinations(range(n), r + 1)), "clique")
        need(2 * r * (h[2] + h[3]) + n % r * (r - n % r) == (r - 1) * n * n, "Turan number")
    elif kind == 2:
        r, u, v = h[1:]
        plain = [pair for pair in combinations(fields[1], 2) if pair[0] % r == pair[1] % r]
        need(len(set(fields[1])) == r + 1 and [set(pair) for pair in plain] == [{u, v}], "saturation")
    elif kind == 3:
        need(not any(is_four_cycle(joined, part) for part in combinations(range(n), 4)), "four-cycle")
        need(4 * len(joined) ** 2 - 2 * n * len(joined) <= n * n * (n - 1), "edge bound")
    elif kind == 4:
        on_lines = [sum({x, y} <= members(row) for row in fields[1]) for x, y in combinations(range(h[1]), 2)]
        need(max(on_lines, default=0) <= 1 and on_lines.count(0) == h[2], "pairs of points")
    elif kind == 5:
        need(len(set(h[1:])) == 4 and is_four_cycle(joined, h[1:]), "listed four-cycle")
    elif kind == 6:
        need(not any(is_clique(part) for part in combinations(range(n), h[1])), "clique")
        need(not any(is_independent(part) for part in combinations(range(n), h[2])), "independent set")
    elif kind == 7:
        need(is_independent(fields[2]) if h[3] else is_clique(fields[2]), "chosen set")
        need(len(set(fields[2])) == h[1 + h[3]], "size of the chosen set")
    elif kind == 8:
        need(not any(fields[1][x - 1] == fields[1][y - 1] == fields[1][x + y - 1]
                     for x in range(1, n + 1) for y in range(1, n + 1 - x)), "sum of one colour")
    elif kind == 9:
        need(h[2] + h[3] == h[4] and len({fields[1][x - 1] for x in h[2:]}) == 1, "sum of one colour")
    else:
        k = h[1]
        family = {frozenset(members(mask)) for mask in fields[1]}
        need(all(a & b for a in family for b in family), "intersecting family")
        everything = {frozenset(part) for part in combinations(range(n), k)}
        need(family <= everything, "sizes")
        if kind == 10:
            need(len(family) * n <= k * len(everything), "bound")
        elif kind == 11:
            need(family == {part for part in everything if h[2] in part}, "star")
        else:
            need(family == everything and len(family) * n > k * len(everything), "full family")


def is_four_cycle(joined, part):
    """Some cyclic order of the four vertices is a cycle."""
    first = part[0]
    return any({frozenset((first, x)), frozenset((x, y)), frozenset((y, z)), frozenset((z, first))} <= joined
               for x, y, z in permutations([v for v in part if v != first]))


# ---------------------------------------------------------------------------
# General theorems on all small cases
# ---------------------------------------------------------------------------

def all_graphs(n):
    """Neighbour masks of every graph on n vertices."""
    pairs = list(combinations(range(n), 2))
    for choice in range(1 << len(pairs)):
        near = [0] * n
        for index, (x, y) in enumerate(pairs):
            if choice >> index & 1:
                near[x] |= 1 << y
                near[y] |= 1 << x
        yield choice.bit_count(), near


def mask_clique(near, pool, size):
    """Whether the vertices in a pool contain a clique of the given size."""
    if size == 0:
        return True
    while pool:
        x = pool.bit_length() - 1
        pool ^= 1 << x
        if mask_clique(near, pool & near[x], size - 1):
            return True
    return False


def largest_intersecting(n, k):
    """The size of a largest intersecting family, by exhaustive search."""
    sets = [mask_of(part) for part in combinations(range(n), k)]
    near = [mask_of(j for j, b in enumerate(sets) if j != i and a & b) for i, a in enumerate(sets)]
    best = 1
    while mask_clique(near, (1 << len(sets)) - 1, best + 1):
        best += 1
    return best


def schur_search(k):
    """The largest n with a sum-free colouring of 1..n, by building all colourings step by step."""
    level = {()}
    n = 0
    while level:
        n += 1
        level = {colours + (c,) for colours in level for c in range(k)
                 if not any(colours[x - 1] == c == colours[n - x - 1] for x in range(1, n))}
    return n - 1


def small_case_report():
    """Exhaustive tests. Every returned line is a count of confirmed cases."""
    lines = []
    graphs = 0
    best_free = {}
    best_c4 = {}
    ramsey_six = 0
    for n in range(7):
        full = (1 << n) - 1
        for e, near in all_graphs(n):
            graphs += 1
            if all((near[x] & near[y]).bit_count() <= 1 for x, y in combinations(range(n), 2)):
                best_c4[n] = max(best_c4.get(n, 0), e)
                need(4 * e * e - 2 * n * e <= n * n * (n - 1), "edge bound without four-cycles")
                need(sum(comb(row.bit_count(), 2) for row in near) <= comb(n, 2), "pairs of neighbours")
            if n < 6:
                largest = next(size for size in range(n, -1, -1) if mask_clique(near, full, size))
                for r in range(max(largest, 1), 6):
                    best_free[n, r] = max(best_free.get((n, r), 0), e)
            else:
                far = [full ^ row ^ (1 << x) for x, row in enumerate(near)]
                need(mask_clique(near, full, 3) or mask_clique(far, full, 3), "R(3,3) <= 6")
                ramsey_six += 1
    need(all(value == turan_number(n, r) for (n, r), value in best_free.items()), "Turan's theorem")
    need([best_c4[n] for n in range(7)] == [0, 0, 1, 3, 4, 6, 7], "extremal numbers without four-cycles")
    lines.append(f"graphs on at most 6 vertices with the four-cycle bounds confirmed: {graphs}")
    lines.append(f"pairs n <= 5, r <= 5 with Turan's theorem confirmed over all graphs: {len(best_free)}")
    lines.append(f"graphs on 6 vertices with a triangle or 3 independent vertices: {ramsey_six}")
    added = 0
    for n, r in product(range(1, 9), range(1, 8)):
        near = [members(row) for row in turan_rows(n, r)]
        need(sum(map(len, near)) == 2 * turan_number(n, r) and clique_number(near) == min(n, r), "Turan graph")
        for u, v in combinations(range(n), 2):
            if v not in near[u]:
                bigger = [part | ({v} if x == u else {u} if x == v else set()) for x, part in enumerate(near)]
                need(clique_number(bigger) == r + 1, "saturation")
                added += 1
    lines.append(f"missing edges of Turan graphs that create a larger clique: {added}")
    need([schur_search(k) for k in range(4)] == [0, 1, 4, 13], "Schur numbers")
    lines.append("Schur numbers by listing all colourings: S(1) = 1, S(2) = 4, S(3) = 13")
    arcs = 0
    for n in range(2, 13):
        for k in range(1, n // 2 + 1):
            sets = [mask_of((i + j) % n for j in range(k)) for i in range(n)]
            near = [mask_of(j for j, b in enumerate(sets) if j != i and a & b) for i, a in enumerate(sets)]
            everything = (1 << n) - 1
            need(mask_clique(near, everything, k) and not mask_clique(near, everything, k + 1), "arcs")
            arcs += 1
    lines.append(f"pairs n <= 12, k <= n / 2 with at most k intersecting arcs: {arcs}")
    families = 0
    for n, k in ((2, 1), (3, 1), (4, 2), (5, 2), (6, 2), (6, 3), (3, 2), (4, 3), (5, 3), (5, 4), (3, 3)):
        expected = comb(n - 1, k - 1) if n >= 2 * k or n == k else comb(n, k)
        need(largest_intersecting(n, k) == expected, "largest intersecting family")
        families += 1
    lines.append(f"pairs n, k with the largest intersecting family found by search: {families}")
    cubes = {x ** 3 % 13 for x in range(1, 13)}
    squares = {x * x % 13 for x in range(1, 13)}
    need(cubes == {1, 5, 8, 12} and cubes & squares == {1, 12}, "residues modulo 13")
    need({x * x % 17 for x in range(1, 17)} == {1, 2, 4, 8, 9, 13, 15, 16}, "squares modulo 17")
    lines.append("differences 1, 5, 8, 12 modulo 13 are the cubes; 1 and 12 are squares, 5 and 8 are not")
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
            f"import {LIBRARY}.Soundness\n",
            f"/-! {note} A row is a kind, the fields, and the verdict code. -/\n",
            f"namespace {LIBRARY}\n",
            f"/-- Part {part} of the parity rows. -/\n"
            f"def rows{part} : List (Nat × List (List Nat) × Nat) := [\n  {text}]\n",
            f"theorem parity{part} : rows{part}.all rowOk = true := by decide +kernel\n",
            f"end {LIBRARY}\n"])
    names = " ++ ".join(f"rows{part}" for part in range(PARTS))
    lemmas = ", ".join(f"parity{part}" for part in range(PARTS))
    files["ParityData.lean"] = "\n".join([
        "\n".join(f"import {LIBRARY}.Parity.Part{part}" for part in range(PARTS)) + "\n",
        f"/-!\n# Parity of the Lean checker and the Python checker\n\n{note}\n-/\n",
        f"namespace {LIBRARY}\n",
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
        f"end {LIBRARY}\n"])
    return files


def paths():
    return ROOT / "certificates.json", ROOT / "mutants.json", ROOT / LIBRARY, ROOT / "lean_verdicts.txt"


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
    """Change the stored package in eight ways. Each change must be noticed."""
    first_bad = next(index for index, item in enumerate(entries) if item["code"])

    def changed(index, key, value):
        copy = list(entries)
        copy[index] = {**copy[index], key: value}
        return copy

    def position(kind, n):
        return next(index for index, item in enumerate(entries)
                    if item["kind"] == kind and item["fields"][0][0] == n and item["code"] == 0)

    paley = position(6, 17)
    paley_rows = entries[paley]["fields"][1]
    star = position(11, 5)
    star_fields = entries[star]["fields"]
    attempts = [
        (changed(first_bad, "code", 0), lean_codes),
        (changed(paley, "code", CODE["cliqueFound"]), lean_codes),
        (changed(paley, "kind", 3), lean_codes),
        (changed(paley, "fields", [[17, 4, 3], paley_rows]), lean_codes),
        (changed(star, "fields", [star_fields[0], star_fields[1][:-1]]), lean_codes),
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
    need([[m["kind"], m["fields"], m["code"]] for m in built_mutants]
         == [[m["kind"], m["fields"], m["code"]] for m in mutants],
         "stored mutants differ from the generated ones")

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
