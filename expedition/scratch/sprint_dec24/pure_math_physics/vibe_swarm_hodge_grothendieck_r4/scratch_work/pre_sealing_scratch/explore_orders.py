#!/usr/bin/env python3
"""Verify the swarm order construction independently + unit loop + E8 Gram.

Order L_code = {u/2 : u in Z^8, u mod 2 in code} where code is the XOR-closed
set of 16 masks built from the oriented Fano lines with a 0<->a transpose.
Table: LINES cyclic (a,b,c) positive, as in existing swarm primitives.
"""
from fractions import Fraction as F
from itertools import product, combinations
from collections import Counter

LINES = [(1, 2, 3), (1, 4, 5), (1, 7, 6), (2, 4, 6), (2, 5, 7), (3, 4, 7), (3, 6, 5)]


def unit_product(i, j):
    """e_i * e_j = s * e_k as (k, s); indices 0..7 with e_0 = 1."""
    if not i or not j:
        return i + j, 1
    if i == j:
        return 0, -1
    for t in LINES:
        if i in t and j in t:
            return sum(t) - i - j, 1 if (t.index(i) + 1) % 3 == t.index(j) else -1
    raise ValueError("line")


# build mult table mult[(i,j)] = (s,k)
MULT = {}
for i in range(8):
    for j in range(8):
        k, s = unit_product(i, j)
        MULT[(i, j)] = (s, k)


def omul(x, y):
    out = [F(0)] * 8
    for i in range(8):
        xi = x[i]
        if not xi:
            continue
        for j in range(8):
            yj = y[j]
            if yj:
                s, k = MULT[(i, j)]
                out[k] += s * xi * yj
    return tuple(out)


def norm2(x):
    return sum(c * c for c in x)


def make_code(a):
    def transpose(i):
        return {0: a, a: 0}.get(i, i)
    planes = set()
    for t in LINES:
        m = 0
        for i in (0,) + t:
            m |= 1 << transpose(i)
        planes.add(m)
    code = set(planes) | {255 - x for x in planes} | {0, 255}
    return code, planes


def mask_to_vec(m):
    return tuple((m >> i) & 1 for i in range(8))


def build_S_from_code(code):
    return {mask_to_vec(m) for m in code}


def member(x, S):
    p = []
    for c in x:
        two = c * 2
        if two.denominator != 1:
            return False
        p.append(two.numerator)
    return tuple(v % 2 for v in p) in S


def enumerate_units(S):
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


def generators_of_L(code, planes):
    """Z-generators of L = {u/2 : u mod 2 in code}: e_i and w/2 for w in planes."""
    gens = [tuple(F(1) if i == k else F(0) for i in range(8)) for k in range(8)]
    for m in sorted(planes):
        w = mask_to_vec(m)
        gens.append(tuple(F(v, 2) for v in w))
    return gens


def main():
    # composition check of the table (exact, complete)
    BASIS = [tuple(1 if i == k else 0 for i in range(8)) for k in range(8)]
    TESTPTS = BASIS + [tuple(BASIS[i][k] + BASIS[j][k] for k in range(8))
                       for i in range(8) for j in range(i + 1, 8)]
    bad = 0
    for x in TESTPTS:
        nx = norm2(x)
        for y in TESTPTS:
            if norm2(omul(x, y)) != nx * norm2(y):
                bad += 1
    print("composition failures on test grid: %d (of %d)" % (bad, len(TESTPTS) ** 2))

    for a in range(1, 8):
        code, planes = make_code(a)
        xor_ok = all((x ^ y) in code for x in code for y in code)
        weights = Counter(bin(m).count("1") for m in code)
        S = build_S_from_code(code)
        gens = generators_of_L(code, planes)
        # ring closure on generators
        closure_bad = []
        for i in range(len(gens)):
            for j in range(len(gens)):
                if not member(omul(gens[i], gens[j]), S):
                    closure_bad.append((i, j))
        units = enumerate_units(S)
        print("a=%d: |code|=%d xor_ok=%s weights=%s |planes|=%d closure_bad=%d units=%d"
              % (a, len(code), xor_ok, sorted(weights.items()), len(planes),
                 len(closure_bad), len(units)))
        if a == 1:
            # loop closure of units
            uset = set(units)
            loop_bad = 0
            comp_bad = 0
            for u in units:
                nu = norm2(u)
                for v in units:
                    w = omul(u, v)
                    if w not in uset:
                        loop_bad += 1
                    if norm2(w) != nu * norm2(v):
                        comp_bad += 1
            print("  unit loop closure failures: %d; composition failures: %d (of %d)"
                  % (loop_bad, comp_bad, len(units) ** 2))
            # Gram distribution
            dists = set()
            for u in units:
                c = Counter()
                for v in units:
                    c[sum(x * y for x, y in zip(u, v))] += 1
                dists.add(tuple(sorted((str(k), v) for k, v in c.items())))
            print("  distinct Gram distributions: %d" % len(dists))
            for d in list(dists)[:1]:
                print("  distribution: %s" % (d,))
            # inverses: u * conj(u) = 1?
            def conj(x):
                return (x[0],) + tuple(-t for t in x[1:])
            inv_bad = sum(1 for u in units if omul(u, conj(u)) != tuple([F(1)] + [F(0)] * 7))
            print("  u*conj(u) != 1 count: %d" % inv_bad)


if __name__ == "__main__":
    main()
