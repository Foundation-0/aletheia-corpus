#!/usr/bin/env python3
"""Independent exact flag-complex referee. Run with python3 -I -B.

Graphs and simplices are bitsets. Both Gram summands and their sum
use integers. No external inputs or precomputed graph tables.
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import gcd
from typing import NamedTuple


def check(ok, *detail):
    if not ok:
        raise ArithmeticError(detail)


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def index(bit):
    return bit.bit_length() - 1


def graph(n, edges):
    adj = [0] * n
    for u, v in edges:
        check(0 <= u < n and 0 <= v < n and u != v, "bad edge", u, v)
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return tuple(adj)


def pairs(g):
    for u, row in enumerate(g):
        for bit in bits(row & (-2 << u)):
            yield u, index(bit)


def connected(g, subset=None):
    if subset is None:
        subset = (1 << len(g)) - 1
    seen = front = subset & -subset
    while front:
        bit = front & -front
        fresh = g[index(bit)] & subset & ~seen
        seen |= fresh
        front = (front ^ bit) | fresh
    return seen == subset


def common(g, cell):
    pool = (1 << len(g)) - 1
    for bit in bits(cell):
        pool &= g[index(bit)]
    return pool


def flag(g, top):
    """Enumerate through dimension top, only appending larger vertices."""
    levels = [[1 << i for i in range(len(g))]]
    for _ in range(top):
        levels.append([s | b for s in levels[-1]
                       for b in bits(common(g, s) & (-1 << s.bit_length()))])
    return levels


def boundary(faces, cells, previous):
    """Signed boundary columns, checking the chain condition."""
    lookup = {s: i for i, s in enumerate(faces)}
    columns = []
    for s in cells:
        col = {lookup[s ^ b]: (-1) ** j for j, b in enumerate(bits(s))}
        residual = Counter()
        for i, sign in col.items():
            for h, val in previous[i].items():
                residual[h] += sign * val
        check(not any(residual.values()), "boundary squared", s)
        columns.append(col)
    return columns


def outer_sum(n, vectors):
    matrix = [dict() for _ in range(n)]
    for col in vectors:
        for i, a in col.items():
            row = matrix[i]
            for j, b in col.items():
                row[j] = row.get(j, 0) + a * b
    return matrix


def hodge(g, cells, lower, upper, k):
    """Assemble B_k^T B_k + B_{k+1} B_{k+1}^T. Independently predict full
    signed rows by vertex exchanges. Test both diagonals and the margins.
    """
    location = {s: i for i, s in enumerate(cells)}
    transpose = {}
    for j, col in enumerate(lower):
        for h, a in col.items():
            transpose.setdefault(h, {})[j] = a
    down = outer_sum(len(cells), transpose.values())
    up = outer_sum(len(cells), upper)
    curvature = {}
    for i, s in enumerate(cells):
        row = down[i]
        q = common(g, s).bit_count()
        check(row[i] == k + 1 and up[i].get(i, 0) == q, "diagonals", k, s)
        for j, z in up[i].items():
            if i != j:
                check(abs(z) == 1 and row.get(j) == -z, "bad cancellation", s, cells[j])
                del row[j]
        row[i] += q
        expected = {i: k + 1 + q}
        total = 0
        for b in bits(s):
            face = s ^ b
            candidates = common(g, face)
            total += candidates.bit_count()
            for c in bits(candidates & ~(b | g[index(b)])):
                # Inserting c instead of b changes sign for each crossed vertex.
                between = face & ((b - 1) ^ (c - 1))
                expected[location[face | c]] = (-1) ** between.bit_count()
        radius = sum(abs(z) for j, z in row.items() if i != j)
        f = 2 * (k + 1) - total + (k + 2) * q
        check(row == expected and radius == total - (k + 1) * (1 + q)
              and row[i] - radius == f, "row", k, s, row, expected, f)
        curvature[s] = f
    return down, curvature


def rational_rank(vectors):
    """Fraction-free elimination. Dividing out content preserves Q-span."""
    basis = {}
    for original in vectors:
        v = original.copy()
        while v:
            i = max(v)
            if i not in basis:
                basis[i] = v
                break
            pivot = basis[i]
            h = gcd(v[i], pivot[i])
            a, b = pivot[i] // h, v[i] // h
            if a != 1:
                v = {j: a * x for j, x in v.items()}
            for j, x in pivot.items():
                y = v.get(j, 0) - b * x
                if y:
                    v[j] = y
                else:
                    v.pop(j, None)
            if v and (abs(a) > 1 or abs(b) > 1):
                h = gcd(*v.values())
                if h > 1:
                    v = {j: x // h for j, x in v.items()}
    return len(basis)


def binary_rank(vectors):
    pivots = {}
    for v in vectors:
        word = sum(1 << j for j, x in v.items() if x & 1)
        while word:
            i = word.bit_length()
            if i not in pivots:
                pivots[i] = word
                break
            word ^= pivots[i]
    return len(pivots)


class Audit(NamedTuple):
    counts: tuple
    betti: tuple
    margins: tuple


def audit(g, top=2):
    n = len(g)
    check(n and all(0 <= r < (1 << n) and not r & (1 << i)
                    and all(g[index(b)] & (1 << i) for b in bits(r))
                    for i, r in enumerate(g)), "simple undirected graph", g)
    levels = flag(g, top + 1)
    counts = tuple(map(len, levels))
    matrices = [[{} for _ in g]]
    ranks = [(0, 0)]
    for faces, cells in zip(levels, levels[1:]):
        b = boundary(faces, cells, matrices[-1])
        matrices.append(b)
        ranks.append((rational_rank(b), binary_rank(b)))
    betti = tuple(tuple(counts[k] - a - b for a, b in zip(ranks[k], ranks[k+1]))
                  for k in range(top + 1))
    check((betti[0] == (1, 1)) == connected(g), "components", g)
    margins = [{}]
    for k in range(1, top + 1):
        delta, f = hodge(g, levels[k], matrices[k], matrices[k+1], k)
        margins.append(f)
        check(len(delta) - rational_rank(delta) == betti[k][0], "Hodge", k, g)
        check(min(betti[k]) >= 0 and (min(f.values(), default=1) <= 0 or not betti[k][0]),
              "vanishing", g, k)
    check(margins[1] == {(1 << u) | (1 << v): edge_f(g, u, v)
                         for u, v in pairs(g)}, "edge formula", g)
    return Audit(counts, betti, tuple(margins))


def edge_f(g, u, v):
    return 4 - g[u].bit_count() - g[v].bit_count() + 3 * (g[u] & g[v]).bit_count()


def cycle(n):
    return graph(n, ((i, (i + 1) % n) for i in range(n)))


def expand(g, sizes):
    owners = [i for i, size in enumerate(sizes) for _ in range(size)]
    return graph(len(owners), ((x, y) for x, y in combinations(range(len(owners)), 2)
                               if owners[x] == owners[y] or g[owners[x]] & (1 << owners[y])))


def uniform(g, a):
    return expand(g, [a] * len(g))


def line(g):
    edges = list(pairs(g))
    return graph(len(edges), ((i, j) for i, j in combinations(range(len(edges)), 2)
                              if any(v in edges[j] for v in edges[i])))


def square(g):
    return graph(len(g), ((i, j) for i, j in combinations(range(len(g)), 2)
                          if g[i] & (1 << j) or g[i] & g[j]))


def degrees(g):
    return {r.bit_count() for r in g}


def cycle_fibres(g):
    # Closed-neighbourhood classes are cliques joined all-or-nothing.
    sizes = Counter(row | (1 << i) for i, row in enumerate(g))
    if len(sizes) < 4 or len(set(sizes.values())) != 1:
        return False
    return connected(g) and degrees(g) == {3 * next(iter(sizes.values())) - 1}


def classify(g):
    if cycle_fibres(g):
        return "cycle"
    if degrees(g) == {4} and connected(g):
        # Exactly one triangle per edge gives two triangles per vertex.
        # Their intersection graph is then a simple cubic triangle-free root.
        if all((g[i] & g[j]).bit_count() == 1 for i, j in pairs(g)):
            return "line"
        spine = graph(len(g), ((i, j) for i, j in pairs(g) if (g[i] & g[j]).bit_count() == 2))
        if len(g) >= 7 and degrees(spine) == {2} and connected(spine) and square(spine) == g:
            return "square"
    return "other"


def laws(g, data, vt=False):
    check(connected(g) and len(degrees(g)) == 1, "regular domain", g)
    d = g[0].bit_count()
    f = set(data.margins[1].values())
    m = min(f, default=1)
    b = data.betti[1]
    check(all((z - 1 - d) % 3 == 0 for z in f), "congruence", g)
    if m >= 0:
        cyc = cycle_fibres(g)
        check((b[0] > 0) == cyc and (not cyc or (m == 0 and b == (1, 1))),
              "regular equality", g, b)
    if m >= -1:
        if d % 3 == 0:
            check(m >= 1 and not b[0], "degree 0 mod 3", g)
        if d % 3 == 2:
            check(m >= 0, "degree 2 mod 3", g)
        if vt and b[0]:
            family = classify(g)
            check(family != "other", "VT counterexample", g, b)
            rank = len(g) // 3 + 1 if family == "line" else 1
            check(b == (rank, rank), "VT rank", family, g)
            return family
    return "zero" if b[0] == 0 else "outside"


def show(name, g, top=2, vt=False):
    data = audit(g, top)
    if connected(g) and len(degrees(g)) == 1:
        laws(g, data, vt)
    values = tuple(sorted(set(f.values())) for f in data.margins[1:])
    print(name, data.counts, "F", values, "b(Q,2)", data.betti[1:])
    return data


def cycles_and_escapes():
    for n, t in product((4, 5, 9, 17), (1, 2, 3)):
        g = uniform(cycle(n), t)
        r = show(f"C{n}[{t}]", g, vt=True)
        check(degrees(g) == {3*t-1} and r.betti[1] == (1, 1), "cycle lift", n, t)
        for u, v in pairs(g):
            check(edge_f(g, u, v) == (3*t if u//t == v//t else 0), "cycle edge", u, v)
    for k, t in product((2, 3, 5), (1, 2, 3, 4)):
        g = expand(cycle(3*k), [t, t+1, t+1] * k)
        r = show(f"period({k},{t})", g)
        hist = Counter(r.margins[1].values())
        expected = {-1: 2*k*t*(t+1), 2: k*(t+1)**2, 3*t+2: k*t*(3*t+1)//2}
        neg = {sum(edge_f(g, i, index(b)) == -1 for b in bits(row)) for i, row in enumerate(g)}
        check(degrees(g) == {3*t+1} and hist == expected and neg == {t, 2*t+2}
              and r.betti[1] == (1, 1) and classify(g) == "other", "periodic", k, t, hist)
        if k == 2 and t <= 3:
            check(r.counts[2] == (0, 12, 76, 234)[t], "periodic triangles", t, r.counts)
    hybrid = graph(8, [(0, 1), *product(range(2), range(2, 5)), *combinations(range(5, 8), 2),
                       *((i+2, j+5) for i in range(3) for j in range(3) if i != j)])
    prism = graph(6, [*combinations(range(3), 2), *combinations(range(3, 6), 2),
                      *((i, i+3) for i in range(3))])
    for name, g, high, counts in (("hybrid", hybrid, 5, (8, 16, 7)),
                                  ("prism-line", line(prism), 2, (9, 18, 8))):
        r = show(name, g)
        check(r.counts[:3] == counts and degrees(g) == {4} and r.betti[1] == (2, 2)
              and set(r.margins[1].values()) == {-1, 2, high} and classify(g) == "other", name)
    irregular = expand(cycle(6), [1, 2]*3)
    r = show("irregular", irregular)
    check(degrees(irregular) == {3, 4} and r.betti[1] == (1, 1)
          and set(r.margins[1].values()) == {0, 4}, "regularity control")
    split = graph(14, [*pairs(uniform(cycle(4), 2)), *combinations(range(8, 14), 2)])
    r = show("disconnected", split)
    check(degrees(split) == {5} and r.betti[:2] == ((2, 2), (1, 1))
          and min(r.margins[1].values()) == 0 and not cycle_fibres(split), "connectivity control")


def suspension(g):
    n = len(g)
    return graph(n+2, [*pairs(g), *product(range(n), (n, n+1))])


def icosahedron():
    # Two offset pentagons, capped at opposite poles.
    edges = []
    for j in range(5):
        h = (j+1) % 5
        edges.extend(((10, j), (11, j+5), (j, h), (j+5, h+5), (j, j+5), (h, j+5)))
    return graph(12, edges)


def torus():
    def at(x, y):
        return (x % 4) + 4*(y % 4)

    return graph(16, ((at(x, y), at(x+u, y+v)) for x, y in product(range(4), repeat=2)
                      for u, v in ((1, 0), (0, 1), (1, 1))))


def projective_plane():
    # Six-point triangulation directly from a pentagon and a pole.
    # Verify the four children of each facet give the ENTIRE flag complex.
    facets = [(i, (i+1) % 5, z) for i in range(5) for z in (5, (i+3) % 5)]
    mid = {frozenset(e): i+6 for i, e in enumerate(combinations(range(6), 2))}
    triangles = []
    for f in facets:
        centers = [mid[frozenset(f) - {i}] for i in f]
        triangles.append(centers)
        for i, x in enumerate(f):
            triangles.append([x] + centers[:i] + centers[i+1:])
    g = graph(21, (e for tri in triangles for e in combinations(tri, 2)))
    check(set(flag(g, 2)[2]) == {sum(1 << i for i in tri) for tri in triangles}, "RP faces")
    return g


def integral_rp_certificate(g):
    # Eliminate a unit entry at a time by unimodular column operations.
    # Once a pivot row has no other entries, clear its column by row
    # operations (equivalent to deleting the row and column). H1 has the
    # same torsion as coker B2, since im B1 is free.
    vertices, edges, triangles = flag(g, 2)
    columns = boundary(edges, triangles, boundary(vertices, edges, [{} for _ in g]))
    for _ in range(39):
        unit = next(((j, i) for j, c in enumerate(columns) for i, z in c.items()
                     if abs(z) == 1), None)
        check(unit is not None, "missing integral pivot")
        j, i = unit
        pivot = columns.pop(j)
        for c in columns:
            scale = c.get(i, 0) * pivot[i]
            if scale:
                for r, a in pivot.items():
                    z = c.get(r, 0) - scale*a
                    if z:
                        c[r] = z
                    else:
                        c.pop(r, None)
    check(len(columns) == 1 and gcd(*columns[0].values()) == 2, "integral residue", columns)
    print("RP2 B2 Smith nonzeros 39x1, 1x2")


def blowup_rule(base, a, data, k):
    def size(support):
        return len(support) + common(base, sum(1 << i for i in support)).bit_count()

    for cell, f in data.margins[k].items():
        counts = Counter(index(b)//a for b in bits(cell))
        support = set(counts)
        n = size(support)
        loss = sum(size(support - {i}) - n for i in support if counts[i] == 1)
        check(f == a * (n - loss), "multiplicities", k, cell, f)
        if len(support) == k+1:
            check(f == 0, "cross facet", k, cell)
        if k == 2 and len(support) == 2:
            p = next(i for i in support if counts[i] == 2)
            check(f == a * (7 - base[p].bit_count()), "doubled vertex", p, f)


def higher():
    for r in range(2, 7):
        cp = cycle(4)
        for _ in range(r-2):
            cp = suspension(cp)
        result = show(f"cross({r})", cp, r-1, vt=True)
        for k in range(1, r):
            b = int(k == r-1)
            check(set(result.margins[k].values()) == {2*(r-k-1)}
                  and result.betti[k] == (b, b), "cross-polytope", k, r)

    sphere = ((0, 0), (1, 1))
    rp = projective_plane()
    integral_rp_certificate(rp)
    for name, base, betti, expected in (
        ("octahedron", suspension(cycle(4)), sphere, {0, 6}),
        ("icosahedron", icosahedron(), sphere, {0, 4}),
        ("T44", torus(), ((2, 2), (1, 1)), {0, 2}),
        ("RP2", rp, ((0, 1), (0, 1)), {0, 2, 4}),
        ("susp-C8", suspension(cycle(8)), sphere, {-2, 0, 6}),
    ):
        check(connected(base) and all(connected(base, row) and row.bit_count() >= 4
                                      and all((row & base[index(j)]).bit_count() == 2
                                              for j in bits(row)) for row in base),
              "surface links", name)
        for a in (1, 2):
            result = show(f"{name}[{a}]", uniform(base, a))
            check(result.betti[1:] == betti and set(result.margins[2].values())
                  == (expected if a == 2 else {0}), name, a)
            blowup_rule(base, a, result, 2)
            if name == "RP2" and a == 1:
                check(result.counts == (21, 60, 40, 0), name)
            if name == "susp-C8" and a == 2:
                hist = Counter(result.margins[2].values())
                check(hist == {-2: 32, 0: 128, 6: 64} and result.counts == (20, 106, 224, 216),
                      "sphere counterexample", hist)
                check(result.margins[2][(3 << 16) | 1] == -2, "explicit pole witness")
                print("F2 counterexample histogram", sorted(hist.items()))
    base = suspension(suspension(cycle(8)))
    r = show("double-susp-C8[2]", uniform(base, 2), 3)
    blowup_rule(base, 2, r, 3)
    check(r.betti[3] == (1, 1) and r.margins[3][(3 << 16) | (1 << 20) | 1] == -2,
          "dimension three counterexample")


def link_feasible(link):
    """Necessary triangle condition for a graph with identical open links.

    Each local chart labels the neighbours by the vertices of link. In a
    directed edge state (i, a, f), v has label i at u and u label a at v,
    and f is the relabelling on their common neighbours. Retain a state
    only when each shared vertex w can carry a consistent pair of labels
    for u and v. All charts of any actual graph survive every round.
    """
    neighbours = [tuple(map(index, bits(r))) for r in link]
    labels = range(len(link))
    states = []
    for i, a in product(labels, repeat=2):
        if len(neighbours[i]) != len(neighbours[a]):
            continue
        for image in permutations(neighbours[a]):
            f = tuple(zip(neighbours[i], image))
            if all(bool(link[j] & (1 << h)) == bool(link[b] & (1 << c))
                   for (j, b), (h, c) in combinations(f, 2)):
                states.append((i, a, f))

    while len({i for i, _, _ in states}) == len(link):
        # For edge u->w indexed j at u and a further neighbour v
        # indexed i at u, possible (u,v) labels in the chart of w.
        across = {(j, i): set() for j in labels for i in neighbours[j]}
        for j, x, f in states:
            for i, y in f:
                across[j, i].add((x, y))
        keep = [(i, a, f) for i, a, f in states if all(
            any((y, x) in across[b, a] for x, y in across[j, i]) for j, b in f)]
        if len(keep) == len(states):
            return True
        states = keep
    return False


def degree_seven():
    # Mark a K_{2,3} in the missing edges of the open link. Vertices
    # 0,1 have now reached the missing-degree cap, leaving ten free pairs.
    forced = tuple(product((0, 1), (2, 3, 4)))
    free = tuple(combinations(range(2, 7), 2))
    tests = 0
    for mask in range(1 << len(free)):
        missing = graph(7, (*forced, *(free[index(b)] for b in bits(mask))))
        if not degrees(missing) <= {1, 2, 3}:
            continue
        link = tuple(127 ^ (1 << i) ^ row for i, row in enumerate(missing))
        tests += 1
        check(not link_feasible(link), "unresolved VT link", link)
    check(tests == 46, "marked link count", tests)
    for control in (uniform(cycle(4), 2), square(cycle(7)), icosahedron(), torus()):
        vs = list(map(index, bits(control[0])))
        link = graph(len(vs), ((i, j) for i, j in combinations(range(len(vs)), 2)
                               if control[vs[i]] & (1 << vs[j])))
        check(link_feasible(link), "false exclusion", link)
    print("d=7 marked links", tests, "survivors 0, positive controls 4")


def regular_graphs(n, d):
    """Cover every isomorphism class. Repetitions are intentional.

    Process vertices in order. Within each remaining block all adjacencies
    to processed vertices agree, so any choice of r neighbours can be moved
    to the first r positions. Split that block and recurse. A vertex with
    insufficient remaining slots to reach d cannot extend.
    """
    rows = [0] * n

    def choices(blocks, need):
        if not blocks:
            if need == 0:
                yield 0, ()
            return
        first, *rest = blocks
        start = first[0]
        available = n - start - len(first)
        for r in range(max(need - available, 0), min(need, len(first)) + 1):
            split = tuple(part for part in (first[:r], first[r:]) if part)
            for mask, tail in choices(rest, need - r):
                yield (((1 << r) - 1) << start) | mask, split + tail

    def extend(i, blocks):
        if i == n:
            yield tuple(rows)
            return
        tail = blocks[1:]
        if len(blocks[0]) > 1:
            tail = (blocks[0][1:],) + tail
        for mask, new in choices(tail, d - rows[i].bit_count()):
            rows[i] |= mask
            for bit in bits(mask):
                rows[index(bit)] |= 1 << i
            if all(d - (n-i-2) <= rows[cell[0]].bit_count() <= d for cell in new):
                yield from extend(i+1, new)
            for bit in bits(mask):
                rows[index(bit)] ^= 1 << i
            rows[i] ^= mask

    yield from extend(0, (tuple(range(n)),))


def regular_sweep():
    counts = Counter()
    for n in range(1, 11):
        for d in range(n):
            if n*d % 2:
                continue
            for g in regular_graphs(n, d):
                check(degrees(g) == {d}, "generator", g)
                if not connected(g):
                    continue
                counts["connected"] += 1
                data = audit(g)
                laws(g, data)
                m = min(data.margins[1].values(), default=1)
                if m >= -1:
                    counts["at_least_-1"] += 1
                    if data.betti[1][0]:
                        counts[classify(g)] += 1
                if m >= 0:
                    counts["nonnegative"] += 1
    print("regular n<=10 with repetitions", sorted(counts.items()))
    check(counts["other"] and counts["cycle"] and counts["square"] and counts["line"],
          "missing controls", counts)


def main():
    cycles_and_escapes()
    higher()
    degree_seven()
    regular_sweep()
    print("PASS")


if __name__ == "__main__":
    main()
