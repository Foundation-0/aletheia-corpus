#!/usr/bin/env python3
"""Exploratory search: find octonion table + lattice L closed under multiplication.

L = Z-span{1, e_1..e_7, (1 + e_a + e_b + e_c)/2 : lines of the Fano plane}.
Search over Fano planes x orientation flips for:
  (a) composition property |xy|^2 = |x|^2 |y|^2 (exact, complete check),
  (b) closure of L under multiplication,
  (c) unit count of L (expect 240), loop closure, E8 Gram match.
"""
import sys
from fractions import Fraction as F
from itertools import product, combinations
from collections import Counter


def idx7(x):
    return (x - 1) % 7 + 1


# Plane A: cyclic/Paley lines {i, i+1, i+3}, base orientation e_i e_{i+1} = e_{i+3}
BASE_OR_A = [(i, idx7(i + 1), idx7(i + 3)) for i in range(1, 8)]
# Plane B: Cayley-Dickson lines (as used in existing swarm primitives)
BASE_OR_B = [(1, 2, 3), (1, 4, 5), (1, 7, 6), (2, 4, 6), (2, 5, 7), (3, 4, 7), (3, 6, 5)]


def line_sets(oriented):
    return [tuple(sorted(t)) for t in oriented]


def build_mult(oriented, flips):
    """mult[(i,j)] = (sign, k) meaning e_i * e_j = sign * e_k, for i,j in 1..7, i != j."""
    mult = {}
    for li, (a, b, c) in enumerate(oriented):
        s = -1 if li in flips else 1
        for (x, y, z) in ((a, b, c), (b, c, a), (c, a, b)):
            mult[(x, y)] = (s, z)
            mult[(y, x)] = (-s, z)
    return mult


def omul(x, y, mult):
    """Fraction/int tuples in, Fraction tuple out. Correct full implementation."""
    out = [F(0)] * 8
    x0 = x[0]
    if x0:
        for j in range(8):
            if y[j]:
                out[j] += x0 * y[j]
    for i in range(1, 8):
        xi = x[i]
        if not xi:
            continue
        out[0] -= xi * y[i]
        if y[0]:
            out[i] += xi * y[0]
        for j in range(1, 8):
            if j == i:
                continue
            yj = y[j]
            if yj:
                s, k = mult[(i, j)]
                out[k] += s * xi * yj
    return tuple(out)


def norm2(x):
    return sum(c * c for c in x)


# ---- exact complete composition check ----
BASIS = [tuple(1 if i == k else 0 for i in range(8)) for k in range(8)]
TESTPTS = BASIS + [tuple(BASIS[i][k] + BASIS[j][k] for k in range(8))
                   for i in range(8) for j in range(i + 1, 8)]


def composition_ok(mult):
    for x in TESTPTS:
        nx = norm2(x)
        for y in TESTPTS:
            if norm2(omul(x, y, mult)) != nx * norm2(y):
                return False
    return True


# ---- lattice L machinery ----
def build_S(ls_list):
    """S = span over Z/2 of (1 + line indicator) mod 2, as set of 8-tuples of 0/1."""
    gens = []
    for ls in ls_list:
        v = [0] * 8
        v[0] = 1
        for p in ls:
            v[p] = 1
        gens.append(tuple(v))
    S = {tuple([0] * 8)}
    for g in gens:
        S |= {tuple((a + b) % 2 for a, b in zip(s, g)) for s in list(S)}
    return S


def make_generators(ls_list):
    gens = [tuple(F(1) if i == k else F(0) for i in range(8)) for k in range(8)]
    for ls in ls_list:
        w = [F(0)] * 8
        w[0] = F(1, 2)
        for p in ls:
            w[p] = F(1, 2)
        gens.append(tuple(w))
    return gens


def member(x, S):
    """x Fraction 8-tuple; True iff x in L."""
    p = []
    for c in x:
        two = c * 2
        if two.denominator != 1:
            return False
        p.append(two.numerator)
    return tuple(v % 2 for v in p) in S


def closure_ok(mult, gens, S):
    n = len(gens)
    for i in range(n):
        for j in range(n):
            if not member(omul(gens[i], gens[j], mult), S):
                return False, (i, j)
    return True, None


def enumerate_units(S):
    """All p/2 with |p|^2 = 4 and p mod 2 in S."""
    units = []
    for i in range(8):
        for s in (1, -1):
            p = [0] * 8
            p[i] = 2 * s
            if tuple(v % 2 for v in p) in S:
                units.append(tuple(F(v, 2) for v in p))
    for quad in combinations(range(8), 4):
        for signs in product((1, -1), repeat=4):
            p = [0] * 8
            for c, s in zip(quad, signs):
                p[c] = s
            if tuple(v % 2 for v in p) in S:
                units.append(tuple(F(v, 2) for v in p))
    return units


def gram_check(units):
    ok = True
    dist0 = None
    for u in units:
        c = Counter()
        for v in units:
            ip = sum(a * b for a, b in zip(u, v))
            c[ip] += 1
        key = tuple(sorted((str(k), v) for k, v in c.items()))
        if dist0 is None:
            dist0 = key
        elif key != dist0:
            ok = False
    return ok, dist0


def rank_mod2(gens):
    """rank over Z/2 of list of 8-tuples."""
    rows = [list(g) for g in gens]
    rank = 0
    for col in range(8):
        piv = None
        for r in range(rank, len(rows)):
            if rows[r][col]:
                piv = r
                break
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        for r in range(len(rows)):
            if r != rank and rows[r][col]:
                rows[r] = [(a + b) % 2 for a, b in zip(rows[r], rows[rank])]
        rank += 1
    return rank


def run_plane(name, base_or, do_search=True):
    ls = line_sets(base_or)
    S = build_S(ls)
    print("plane %s: line sets %s" % (name, ls))
    sgens = []
    for l in ls:
        v = [0] * 8
        v[0] = 1
        for p in l:
            v[p] = 1
        sgens.append(tuple(v))
    print("  |S| = %d, mod2 rank of generators = %d" % (len(S), rank_mod2(sgens)))
    weights = Counter(sum(s) for s in S)
    print("  S weight distribution: %s" % sorted(weights.items()))
    gens = make_generators(ls)
    units = enumerate_units(S)
    print("  units of L: %d" % len(units))
    if not do_search:
        return [], S, units, ls
    nvalid = 0
    nclosed = 0
    for flips_mask in range(128):
        flips = {i for i in range(7) if flips_mask >> i & 1}
        mult = build_mult(base_or, flips)
        if not composition_ok(mult):
            continue
        nvalid += 1
        ok, bad = closure_ok(mult, gens, S)
        if ok:
            nclosed += 1
            print("  VALID + CLOSED: flips mask %d (flipped lines: %s)" %
                  (flips_mask, sorted(flips)))
    print("  composition-valid tables: %d; closed under multiplication: %d" % (nvalid, nclosed))
    return [], S, units, ls


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "A"
    if which in ("A", "both"):
        run_plane("A", BASE_OR_A)
    if which in ("B", "both"):
        run_plane("B", BASE_OR_B)
