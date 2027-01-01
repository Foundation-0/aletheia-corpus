#!/usr/bin/env python3
"""Independent audit of signed simplex chains and max-difference dynamics.

Run with python3 -I -B verify_wild4_guillotine.py. No data files needed.
Pass --full to include the slow graph census and extended sweeps.
Boundary matrices are sequences of sparse columns, with zero-based row IDs.
"""
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, islice, permutations, product
from math import factorial, gcd, prod
from sys import argv


def check(ok, *context):
    if not ok:
        raise ArithmeticError(context)


def same(actual, expected, *context):
    if actual != expected:
        raise ArithmeticError((*context, actual, "expected", expected))


def dense_smith(a):
    """Nonzero invariant factors. Mutates a rectangular row-major array."""
    if not a or not a[0]:
        return ()
    m, n = len(a), len(a[0])
    out = []
    for k in range(min(m, n)):
        pos = next(((i, j) for i in range(k, m)
                    for j in range(k, n) if a[i][j]), None)
        if pos is None:
            break
        i, j = pos
        a[k], a[i] = a[i], a[k]
        for row in a:
            row[k], row[j] = row[j], row[k]
        while True:
            if a[k][k] < 0:
                a[k] = [-x for x in a[k]]
            d = a[k][k]
            i = next((r for r in range(k+1, m) if a[r][k]), None)
            if i is not None:
                q = a[i][k] // d
                a[i] = [x-q*y for x, y in zip(a[i], a[k])]
                if a[i][k]:
                    a[k], a[i] = a[i], a[k]
                continue
            j = next((s for s in range(k+1, n) if a[k][s]), None)
            if j is not None:
                q = a[k][j] // d
                for row in a:
                    row[j] -= q*row[k]
                if a[k][j]:
                    for row in a:
                        row[k], row[j] = row[j], row[k]
                continue
            # Expose any indivisible entry in the pivot row to restart descent.
            i = next((r for r in range(k+1, m)
                      if any(x % d for x in a[r][k+1:])), None)
            if i is None:
                out.append(d)
                break
            a[k] = [x+y for x, y in zip(a[k], a[i])]
    check(all(y % x == 0 for x, y in zip(out, out[1:])), out)
    return tuple(out)


def add_scaled(dst, src, c):
    for i, x in src.items():
        v = dst.get(i, 0) + c*x
        if v:
            dst[i] = v
        else:
            dst.pop(i, None)


def smith(cols):
    """Split off triangular unit columns first, then use exact integer SNF.

    At pivot r the normalized column is e_r + a tail supported below r.
    These columns together with unpivoted unit vectors form a Z-basis.
    Descending substitution gives coordinates modulo their span, even for
    a column deferred before some of the pivots were discovered.
    """
    piv, deferred = {}, []
    for source in cols:
        v = source.copy()
        while v:
            r = max(v)
            x = v.pop(r)
            if r in piv:
                add_scaled(v, piv[r], -x)
            elif x == 1 or x == -1:
                piv[r] = v if x == 1 else {i: -t for i, t in v.items()}
                break
            else:
                v[r] = x
                deferred.append(v)
                break
    units = (1,)*len(piv)
    if not deferred:
        return units
    for r in sorted(piv, reverse=True):
        for v in deferred:
            if r in v:
                add_scaled(v, piv[r], -v.pop(r))
    rows = sorted(set().union(*deferred))
    return units + dense_smith([[v.get(r, 0) for v in deferred] for r in rows])


def rank2(cols):
    basis = {}
    for col in cols:
        x = sum(1 << r for r, a in col.items() if a % 2)
        while x:
            i = x.bit_length()
            if i not in basis:
                basis[i] = x
                break
            x ^= basis[i]
    return len(basis)


def small_smith_tests():
    # Independent gcds of all minors, including rank-deficient inputs.
    def minor(rows):
        if not rows:
            return 1
        return sum((-1)**j*x*minor([r[:j]+r[j+1:] for r in rows[1:]])
                   for j, x in enumerate(rows[0]))
    def test(a):
        m, n = len(a), len(a[0])
        d = [1]
        for k in range(1, min(m, n)+1):
            g = gcd(*(minor([[a[i][j] for j in J] for i in I])
                      for I in combinations(range(m), k)
                      for J in combinations(range(n), k)))
            if g == 0:
                break
            d.append(g)
        cols = [{i: x for i, x in enumerate(col) if x} for col in zip(*a)]
        same(smith(cols), tuple(y//x for x, y in zip(d, d[1:])), a)
    for a, b, c, d in product(range(-2, 3), repeat=4):
        test([[a, b], [c, d]])
    for k in range(60):
        test([[((i+3*k+2)*(j*k+7)+i*j) % 19-9 for i in range(4)] for j in range(3)])
    test([[6, 0, 0], [0, -10, 0], [0, 0, 15]])


def pairs(vertices):
    return tuple(combinations(vertices, 2))


def ordered(u, v):
    return (u, v) if u < v else (v, u)


def indexed(items):
    return {x: i for i, x in enumerate(items)}


def compose(matrix, vector):
    ans = {}
    for j, coeff in vector.items():
        add_scaled(ans, matrix[j], coeff)
    return ans


def chain_check(lower, upper):
    for j, col in enumerate(upper):
        same(compose(lower, col), {}, "boundary squared", j, col)


def homology(size, outgoing, incoming):
    # Coker(incoming) maps onto im(outgoing), a free group. Its kernel
    # therefore has precisely the torsion factors of coker(incoming).
    b = size - len(outgoing) - len(incoming)
    check(b >= 0, size, outgoing, incoming)
    return b, tuple(d for d in incoming if d > 1)


def chains(n, edges, minus):
    """Generate balanced cliques via a potential based at their least vertex."""
    sign = {e: -1 if e in minus else 1 for e in edges}
    check(minus <= sign.keys(), "nonedge in signing")
    cells = [tuple((i,) for i in range(n)), edges]
    for k in (3, 4):
        cells.append(tuple(v for v in combinations(range(n), k)
                           if all((v[0], j) in sign for j in v[1:])
                           and all(sign.get((i, j)) == sign[v[0], i]*sign[v[0], j]
                                   for i, j in combinations(v[1:], 2))))
    maps = [[]]
    for k in range(1, 4):
        ix = indexed(cells[k-1])
        maps.append([{ix[v[:i]+v[i+1:]]: (-1)**i * (sign[v[-2:]] if i == k else 1)
                      for i in range(k+1)} for v in cells[k]])
        if k >= 2:
            chain_check(maps[k-1], maps[k])
    return cells, maps


def canonical(adj):
    """Canonical adjacency in degree/neighbour-degree order. Count automorphisms."""
    deg = [len(row) for row in adj]
    blocks = defaultdict(list)
    for i, row in enumerate(adj):
        blocks[deg[i], tuple(sorted(deg[j] for j in row))].append(i)
    best, count = None, 0
    for chunks in product(*(permutations(blocks[b]) for b in sorted(blocks))):
        p = sum(chunks, ())
        code = tuple((i, j) for i, x in enumerate(p)
                     for j in range(i) if p[j] in adj[x])
        if best is None or code < best:
            best, count = code, 1
        elif code == best:
            count += 1
    return tuple(sorted((j, i) for i, j in best)), count


def extend(prev, n):
    # Deleting a vertex gives a relabeling of a previous representative.
    # Extend it by every neighbourhood, including the empty set.
    out = {}
    for edges in prev:
        for mask in range(1 << (n-1)):
            adj = [set() for _ in range(n)]
            for i, j in edges:
                adj[i].add(j)
                adj[j].add(i)
            for i in range(n-1):
                if mask >> i & 1:
                    adj[i].add(n-1)
                    adj[n-1].add(i)
            e, aut = canonical(adj)
            out[e] = aut
    same(sum(factorial(n)//a for a in out.values()), 1 << (n*(n-1)//2), "orbit mass", n)
    return out


def free_signs(n, edges):
    label = list(range(n))
    chords = {}
    for e in edges:
        a, b = (label[i] for i in e)
        if a == b:
            chords[e] = 1 << len(chords)
        else:
            label = [a if t == b else t for t in label]
    same(len(chords), len(edges)-n+len(set(label)))
    return chords


def signing_census(n, edges):
    """All switch classes without identifying automorphic signings.

    Build a separate triangle table in the original edge basis. An edge
    of the forest has bit zero for every class. Sum mod two of the three
    signs selects a column. Last edge bit selects the first coefficient.
    """
    chords = free_signs(n, edges)
    ix = indexed(edges)
    table = []
    for u, v, w in combinations(range(n), 3):
        e, f, g = (u, v), (u, w), (v, w)
        if e in ix and f in ix and g in ix:
            z = chords.get(g, 0)
            mask = chords.get(e, 0) | chords.get(f, 0) | z
            table.append((mask, z, {ix[g]: 1, ix[f]: -1, ix[e]: 1},
                           {ix[g]: 1, ix[f]: -1, ix[e]: -1}))
    total = 1 << len(chords)
    hits, empty = [], 0
    for s in range(total):
        cols = [neg if s & z else pos for mask, z, pos, neg in table
                if (s & mask).bit_count() % 2 == 0]
        empty += not cols
        d = smith(cols)
        if d and d[-1] > 1:
            minus = frozenset(e for e, bit in chords.items() if s & bit)
            cells, maps = chains(n, edges, minus)
            same(maps[2], cols)
            hits.append((minus, homology(len(edges), smith(maps[1]), d)))
    return total, empty, hits


def multipartite(parts):
    ids = [i for i, k in enumerate(parts) for _ in range(k)]
    return tuple((i, j) for i, j in pairs(range(len(ids))) if ids[i] != ids[j])


def census():
    prev = {(): 1}
    for n, count in enumerate((1, 2, 4, 11, 34, 156, 1044), start=1):
        prev = extend(prev, n)
        same(len(prev), count, n)
        total = empty = 0
        for edges in sorted(prev):
            size, blank, hits = signing_census(n, edges)
            same(hits, [], n, edges)
            total += size
            empty += blank
        print("census n graphs gauges empty hits", n, count, total, empty, 0, flush=True)
    for parts, expected in [((2, 2, 2), 128), ((2, 2, 3), 1024),
                            ((2, 3, 3), 16384), ((2, 2, 2, 2), 131072)]:
        size, empty, hits = signing_census(sum(parts), multipartite(parts))
        same(size, expected)
        same([group for _, group in hits], [(0, (2,))]*(12 if len(parts) == 4 else 0))
        print("multipartite parts gauges empty hits", parts, size, empty, len(hits), flush=True)
    return {s for s, _ in hits}


def graph_components(vertices, edges):
    nbr = {v: set() for v in vertices}
    for i, j in edges:
        nbr[i].add(j)
        nbr[j].add(i)
    unseen = set(nbr)
    count = 0
    while unseen:
        count += 1
        todo = [unseen.pop()]
        while todo:
            for w in nbr[todo.pop()]:
                if w in unseen:
                    unseen.remove(w)
                    todo.append(w)
    return count


def sigma_complex(n, h):
    """Construct the Gallai graph and polygons directly from H."""
    vertices = sorted(h)
    gamma = {}
    for e, f in pairs(vertices):
        outside = tuple(sorted(set(e) ^ set(f)))
        if len(outside) == 2 and outside not in h:
            gamma[e, f] = len(gamma)
    inc = [{e: -1, f: 1} for e, f in gamma]
    polygons = {}
    for four in combinations(range(1, n), 4):
        es = [e for e in pairs(four) if e in h]
        deg = sorted(sum(i in e for e in es) for i in four)
        if deg not in ([1, 1, 1, 3], [2, 2, 2, 2]):
            continue
        path = [es[0]]
        while len(path) < len(es):
            path.append(next(e for e in es if e not in path and ordered(path[-1], e) in gamma))
        polygons[four] = {gamma[ordered(a, b)]: 1 if a < b else -1
                          for a, b in zip(path, path[1:]+path[:1])}
    chain_check(inc, polygons.values())
    return gamma, inc, polygons


def reduction(n, h, cells, maps, diag):
    """Check both basis changes locally, then compare global Smith factors."""
    gamma, inc, polygons = sigma_complex(n, h)
    c = graph_components(h, gamma)
    ie = indexed(cells[1])
    inverse = []  # old generators in the (s,z,y) basis, keyed by edge
    for e, j in ie.items():
        u, v = e
        change = {j: 1}
        if u:
            change[ie[0, v]] = -1
            change[ie[0, u]] = -1 if e in h else 1
        same(max(change), j)
        reverse = {cells[1][i]: -x for i, x in change.items()}
        reverse[e] = 1
        inverse.append(reverse)
        same(compose(maps[1], change), ({0: 2} if e in h else {}) if u else {0: -1, v: 1})
    # Replace noncone t by t minus a combination of cone triangles
    # killing its positive coordinates. Save the orientation of its edge.
    it = indexed(cells[2])
    cones = {(u, v): j for (a, u, v), j in it.items() if a == 0}
    same(set(cones), set(pairs(range(1, n)))-h)
    orientation, shifts, shifted = {}, {}, {}
    for t, j in it.items():
        b = compose(inverse, maps[2][j])
        if not t[0]:
            same(b, {t[1:]: 1})
            continue
        col = {j: 1}
        for e in list(b):
            if e in cones:
                col[cones[e]] = -b.pop(e)
        same(max(col), j)
        same(compose(inverse, compose(maps[2], col)), b)
        shifted[j] = col
        if not b:
            shifts[t] = col
        else:
            e, f = sorted(b)
            same(b[e], -b[f])
            same(abs(b[e]), 1)
            orientation[j] = gamma[e, f], b[f]
    same(sorted(i for i, _ in orientation.values()), list(range(len(gamma))))
    same({q[1:] for q in cells[3] if q[0] == 0}, set(shifts))
    found = set()
    for q, col in zip(cells[3], maps[3]):
        if q[0] == 0:
            same(col, shifts[q[1:]], "cone orientation")
        # In the shifted basis all noncone coordinates are unchanged.
        # Chain cancellation forces the remaining cone coordinates to vanish.
        residual = col.copy()
        for j, x in col.items():
            if j in shifted:
                add_scaled(residual, shifted[j], -x)
        same(residual, {}, q)
        cycle = {orientation[j][0]: x*orientation[j][1]
                 for j, x in col.items() if j in orientation}
        if cycle:
            found.add(q)
            poly = polygons[q]
            check(cycle == poly or cycle == {i: -x for i, x in poly.items()}, q, cycle)
    same(found, set(polygons))
    # inc uses edge pairs as labels. Replace them with integer row indices.
    iv = indexed(sorted(h))
    a = smith([{iv[e]: x for e, x in col.items()} for col in inc])
    b = smith(polygons.values())
    same(a, (1,)*(len(h)-c))
    same(diag[2], (1,)*len(cones)+a)
    same(diag[3], (1,)*len(shifts)+b)
    same(homology(len(ie), diag[1], diag[2]), (max(0, c-1), ()))
    same(homology(len(it), diag[2], diag[3]), homology(len(gamma), a, b))
    return len(gamma), Counter(map(len, polygons.values())), b


def complete(n, h, detailed=True):
    cells, maps = chains(n, pairs(range(n)), h)
    diag = [smith(d) for d in maps]
    same(diag[1], (1,)*(n-1)+((2,) if h else ()))
    same(diag[2], (1,)*len(diag[2]), h)
    if detailed:
        reduced = reduction(n, h, cells, maps, diag)
    else:
        reduced = None
    return tuple(map(len, cells)), diag, rank2(maps[3]), reduced


def switch(edges, neg, tau):
    return frozenset((u, v) for u, v in edges if ((u, v) in neg) != (tau[u] != tau[v]))


def subsets(items):
    for k in range(len(items)+1):
        for x in combinations(items, k):
            yield frozenset(x)


def arbitrary_order(v, minus):
    # Transform [v] to sorted order. Transport coefficient between last vertices.
    s = (-1)**sum(a > b for a, b in combinations(v, 2))
    return -s if ordered(v[-1], max(v)) in minus else s


def local_tests():
    edges = pairs(range(5))
    for neg in subsets(edges):
        tau = [1]+[-1 if (0, i) in neg else 1 for i in range(1, 5)]
        h = switch(edges, neg, tau)
        cells, old = chains(5, edges, neg)
        new_cells, new = chains(5, edges, h)
        same(cells, new_cells)
        for k in (1, 2, 3):
            same(smith(old[k]), smith(new[k]))
            for v, a, b in zip(cells[k], old[k], new[k]):
                same({i: x*tau[cells[k-1][i][-1]] for i, x in a.items()},
                     {i: x*tau[v[-1]] for i, x in b.items()})
    # All balanced labeled edges, triangles and tetrahedra in every order.
    for n in (2, 3, 4):
        edges = pairs(range(n))
        for bits in product((1, -1), repeat=n-1):
            neg = switch(edges, set(), (1,)+bits)
            cells, maps = chains(n, edges, neg)
            ix = indexed(cells[n-2])
            for p in permutations(range(n)):
                b = {}
                for j in range(n):
                    w = p[:j]+p[j+1:]
                    c = -1 if j == n-1 and ordered(*p[-2:]) in neg else 1
                    b[ix[tuple(sorted(w))]] = (-1)**j*c*arbitrary_order(w, neg)
                same(b, {i: x*arbitrary_order(p, neg) for i, x in maps[n-1][0].items()})
    print("K5 raw gauges 1024 and all local orderings OK")


class Stream:
    """Fixed, integer-only reproducible test data."""
    def __init__(self, seed):
        self.state = seed

    def draw(self, n):
        self.state = self.state*48271 % 2147483647
        return self.state % n


def complete_sweep(full):
    local_tests()
    for n in range(1, 8 if full else 6):
        seen = Counter()
        for h in subsets(pairs(range(1, n))):
            size, diag, _, _ = complete(n, h, n <= 5)
            same(diag[3], (1,)*len(diag[3]), n, h)
            seen[homology(size[1], diag[1], diag[2])[0]] += 1
        same(sum(seen.values()), 1 << ((n-1)*(n-2)//2))
        print("complete n gauges beta1", n, sum(seen.values()), sorted(seen), flush=True)
    rng = Stream(73913)
    for n, count in ((6, 0), (7, 0), (8, 1000), (9, 800), (10, 500)):
        if not full:
            if n > 8:
                break
            count = 0
        e = pairs(range(1, n))
        hard = [set(), set(e), {a for a in e if a[1] < n-1},
                {a for a in e if a[1] == a[0]+1},
                {a for a in e if a[0] % 2 == a[1] % 2},
                {a for a in e if a[0] % 2 != a[1] % 2},
                {a for a in e if a[0] % 2 != a[1] % 2 and sum(a) % 3}]
        hard.extend({a for a in e if a[0] <= k < a[1]} for k in range(1, n-1))
        hard.extend({a for a in e if rng.draw(2)} for _ in range(count))
        for h in hard:
            _, diag, _, _ = complete(n, h)
            same(diag[3], (1,)*len(diag[3]), n, sorted(h))
        print("complete n structured+sampled reductions", n, len(hard), flush=True)


def check_surface(n, edges, triangles, orientable):
    """Verify links are single circles. H2 detects orientability for closed surfaces."""
    same(graph_components(range(n), edges), 1)
    ie = indexed(edges)
    valency = Counter(e for t in triangles for e in pairs(t))
    same(valency, Counter({e: 2 for e in edges}))
    for v in range(n):
        link = [tuple(x for x in t if x != v) for t in triangles if v in t]
        same(graph_components({x for e in link for x in e}, link), 1, "link", v)
    b = [{ie[a, b]: 1, ie[b, c]: 1, ie[a, c]: -1} for a, b, c in triangles]
    same(len(b)-len(smith(b)), int(orientable))


def torus8(hits=None):
    edges = multipartite((2, 2, 2, 2))
    # Z/8 Cayley graph with steps 1,2,3. Put antipodes in the same part.
    label = [2*(x % 4)+x//4 for x in range(8)]
    cyclic = {ordered(label[i], label[(i+d) % 8]) for i in range(8) for d in (2, 3)}
    note = {(1, 4), (1, 5), (2, 5), (2, 7), (3, 5), (3, 6), (4, 6), (4, 7)}
    def normalize(h):
        # Forest chosen by free_signs is the 0-star plus edge (1,2).
        tau = [1]*8
        for j in range(2, 8):
            tau[j] = -1 if (0, j) in h else 1
        tau[1] = tau[2]*(-1 if (1, 2) in h else 1)
        return switch(edges, h, tau)

    # Generate the witness orbit without enumerating all switch classes.
    orbit_hits = set()
    for parts in permutations(range(4)):
        for flips in product(range(2), repeat=4):
            p = [2*parts[j]+(i ^ flips[j]) for j in range(4) for i in range(2)]
            orbit_hits.add(normalize({ordered(p[u], p[v]) for u, v in cyclic}))
    same(len(orbit_hits), 12)
    if hits is not None:
        same(orbit_hits, hits)
    hits = orbit_hits
    patterns = set()
    for h in [*sorted(hits, key=sorted), cyclic, note]:
        cells, maps = chains(8, edges, h)
        same(tuple(map(len, cells)), (8, 24, 16, 0))
        check_surface(8, edges, cells[2], True)
        d1, d2 = map(smith, maps[1:3])
        same(d1, (1,)*7+(2,))
        same(d2, (1,)*15+(2,))
        same(homology(24, d1, d2), (0, (2,)))
        check(normalize(h) in hits, h)
        patterns.add(cells[2])
    same(len(patterns), 12)
    print("K2222 cyclic and source SNF 1^7*2 1^15*2, distinct tori", len(patterns))


def lattice_torus(order, diag, p, q):
    """Reduce lifted lattice endpoints, returning vertex and transport sign."""
    def vertex(x, y):
        if order == 9:
            a, r = divmod(x, 3)
            b, s = divmod(y, 3)
            i = r+3*s
        else:
            i = (x-3*y) % 10
            a, b = (3*(x-i)+y)//10, (i-x+3*y)//10
            same((i+3*a-b, a+3*b), (x, y))
        return i, -1 if (p*a+q*b) % 2 else 1
    signs = {}
    for i in range(order):
        x, y = (i % 3, i//3) if order == 9 else (i, 0)
        a, b, c, d = [vertex(x+dx, y+dy) for dx, dy in ((0, 0), (1, 0), (0, 1), (1, 1))]
        for (u, s), (v, t) in ((a, b), (a, c), (b, c) if diag >> i & 1 else (a, d)):
            e = ordered(u, v)
            check(u != v and e not in signs, e)
            signs[e] = s*t
    edges = tuple(sorted(signs))
    cells, maps = chains(order, edges, {e for e in signs if signs[e] < 0})
    a, b = smith(maps[1]), smith(maps[2])
    group = homology(len(edges), a, b)
    if group[1]:
        same(group, (0, (2,)))
        same(len(cells[2]), 2*order)
        check_surface(order, edges, cells[2], True)
    return bool(group[1])


def extra_tori():
    counts = [sum(lattice_torus(9, i, p, q) for i in range(512))
              for p, q in product(range(2), repeat=2)]
    same(counts, [0, 0, 0, 174])
    same(lattice_torus(10, 0, 1, 1), True)
    print("lattice n9 hits by twist 00 01 10 11 per 512", counts, "n10 NE 11 hit")


def projective_plane():
    triangles = tuple(sorted(tuple(sorted(t)) for i in range(5)
                             for t in ((5, i, (i+1) % 5), (i, (i+1) % 5, (i+3) % 5))))
    check_surface(6, pairs(range(6)), triangles, False)
    same(6-15+len(triangles), 1)
    return triangles


def radial():
    faces = projective_plane()
    h = {(i+1, j+7) for j, t in enumerate(faces) for i in t}
    ix = indexed(sorted(h))
    squares = []
    def centres(i, j):
        return [k+7 for k, t in enumerate(faces) if i in t and j in t]
    for i, j in pairs(range(6)):
        a, b = centres(i, j)
        squares.append({ix[v+1, f]: 1 for v in (i, j) for f in (a, b)})
    # A missing triangle gives a hexagon. Certify noncontractibility by H1 mod 2.
    t = next(t for t in combinations(range(6), 3) if t not in faces)
    hexagon = {ix[v+1, centres(i, j)[0]]: 1 for i, j in pairs(t) for v in (i, j)}
    same(len(hexagon), 6)
    same(rank2(squares+[hexagon]), rank2(squares)+1)
    return h


def torsion_examples():
    # Ten nonroot vertices, written as decimal digits before shifting the root.
    witness = "01 04 06 08 12 15 23 26 27 34 35 38 45 47 59 69 79 89"
    small = {(int(a)+1, int(b)+1) for a, b in witness.split()}
    for n, h, expected, ranks in [(11, small, (11, 55, 95, 58), (44, 51, 50)),
                                  (17, radial(), (17, 136, 410, 625), (119, 291, 290))]:
        size, d, r, reduced = complete(n, h)
        same(size, expected)
        same((len(d[2]), len(d[3]), r), ranks)
        same(d[3], (1,)*r+(2,))
        same(homology(size[1], d[1], d[2]), (0, ()))
        same(homology(size[2], d[2], d[3]), (0, (2,)))
        ne, polygons, b = reduced
        if n == 17:
            same((ne, polygons), (90, Counter({3: 70, 4: 15})))
        print("torsion counts", size, "r2Q r3Q r3F2", ranks, "Gamma edges", ne,
              "polygons", sorted(polygons.items()), "Sigma SNF", sorted(Counter(b).items()))


def lift_b(n, neg):
    cells, maps = chains(n, pairs(range(n)), set())
    b = [col for col in maps[3] if sum(cells[2][i] in neg for i in col) % 2 == 0]
    return homology(len(cells[2]), smith(maps[2]), smith(b))


def other_lift():
    rng = Stream(42317)
    for n, trials in [(7, 500), (8, 150)]:
        faces = tuple(combinations(range(n), 3))
        explicit = lift_b(n, set(projective_plane()))
        same(explicit[1], (2,))
        count = sum(bool(lift_b(n, {t for t in faces if rng.draw(2)})[1])
                    for _ in range(trials))
        print("triangle signs n explicit H2 new hits/trials", n, explicit, count, trials)


@dataclass(frozen=True)
class R:
    """a + b sqrt(2) in its positive real embedding."""
    a: int
    b: int

    def __add__(self, y):
        return R(self.a+y.a, self.b+y.b)

    def __sub__(self, y):
        return R(self.a-y.a, self.b-y.b)

    def __neg__(self):
        return R(-self.a, -self.b)

    def __mul__(self, y):
        return R(self.a*y.a+2*self.b*y.b, self.a*y.b+self.b*y.a)

    def __lt__(self, y):
        a, b = self.a-y.a, self.b-y.b
        if b == 0:
            return a < 0
        if b > 0:
            return a < 0 and a*a > 2*b*b
        return a <= 0 or a*a < 2*b*b


def step(a, b, x):
    # Omitted coordinates (None) have max-plus weight minus infinity.
    def row(t):
        return max(w+v for w, v in zip(t, x) if w is not None)
    return tuple(row(s)-row(t) for s, t in zip(a, b))


def difference(x):
    return x[0]-x[1]


def orbit(a, b, x):
    """First return in full state space, cross-check scalar dynamics and bounds."""
    seen = {}
    cuts = [(s[1]-s[0], t[1]-t[0]) for s, t in zip(a, b)]
    c = a[0][0]-b[0][0]-(a[1][0]-b[1][0])
    bounds = [tuple(sorted((s[0]-t[0], s[1]-t[1]))) for s, t in zip(a, b)]
    while x not in seen:
        check(len(seen) < 65536, "unresolved orbit", a, b, x)
        seen[x] = len(seen)
        u = difference(x)
        x = step(a, b, x)
        for y, (lo, hi) in zip(x, bounds):
            check(not (y < lo or hi < y), "range", a, b, x)
        h, k = (max(u, p)-max(u, q) for p, q in cuts)
        same(difference(x), c+h-k, "scalar mismatch")
    t = seen[x]
    period = len(seen)-t
    check(period in (1, 2), "long cycle", a, b, x, period)
    return t, period


def flow_tests(full):
    # Starting differences hit every possible ternary breakpoint.
    counts = Counter()
    for z in islice(product((-1, 0, 1), repeat=8), 0, None, 1 if full else 41):
        a = z[:2], z[2:4]
        b = z[4:6], z[6:]
        for u in range(-3, 4):
            counts[orbit(a, b, (u, 0))[1]] += 1
    if full:
        same(counts, {1: 33387, 2: 12540})
    print("ternary flow periods", sorted(counts.items()))
    rng = Stream(172319)

    def irrational():
        return R(rng.draw(41)-20, (rng.draw(20)+1)*(-1)**rng.draw(2))

    counts.clear()
    for i in range(2100):
        a, b = [tuple((irrational(), irrational()) for _ in range(2)) for _ in range(2)]
        x = irrational(), irrational()
        if i < 100:
            zero = R(0, 0)
            if i % 5 == 0:
                b = ((zero, zero),)*2
            elif i % 5 == 1:
                a = b
            elif i % 5 == 2:
                a, b = (a[0],)*2, (b[0],)*2
            elif i % 5 == 3:
                x = x[0], x[0]
                b = ((x[0], x[0]), b[1])
            else:
                x = a[0][1], a[0][0]  # exact tie, including irrational entries
        else:
            check(all(t.b for row in a+b+(x,) for t in row), "rational sample")
        t, p = orbit(a, b, x)
        counts[p] += 1
        if i in (99, 2099):
            same(counts, {1: 79, 2: 21} if i == 99 else {1: 1280, 2: 720})
            print("degenerate" if i == 99 else "irrational", "periods", sorted(counts.items()))
            counts.clear()

    identity = ((1, 0), (0, 1))
    exchange = ((0, 1), (1, 0))
    ones = ((1, 1), (1, 1))
    for k in (*range(21), 100, 300, 1024):
        x = Fraction(1, 1 << k), Fraction(0)
        same(orbit(identity, exchange, x), (k+1, 1), k)
        same(orbit(exchange, identity, x), (k+1, 2), k)
        same(orbit(identity, ones, x), (1, 1), k)
        same(orbit(ones, identity, x), (0, 2), k)
    print("dyadic K=0..20,100,300,1024 exchange (K+1,1)/(K+1,2) ones (1,1)/(0,2)")
    for length in (2, 13, 201, 4096):
        a = ((1, 1), (0, length))
        b = ((0, length), (0, 2*length))
        t, p = orbit(a, b, (0, 0))
        check(t >= length and p == 2, "opposite ramps", length, t, p)
    x = (1, 0)
    for k in range(101):
        same(difference(x), 1 << k)
        x = step(((0, None), (None, 0)), ((None, 0), (0, None)), x)
    print("opposite ramps through L=4096 and nonfinite doubling OK")


def pell():
    """Audit the d=3 aside using the explicit matrix data in the earlier math note."""
    a = ((1, 1, 1), (2, 1, 3), (1, 1, 1))
    b = ((0, 3, 0), (2, 3, 3), (3, 1, 0))
    def lift(matrix):
        return tuple(tuple(R(i, 0) for i in row) for row in matrix)
    x = R(0, 0), R(0, 1), R(1, 0)
    ratio = R(3, -2)
    first = step(lift(a), lift(b), x)
    x = first
    for _ in range(6):
        old = x
        for _ in range(6):
            x = step(lift(a), lift(b), x)
        same(x, (R(-2, 0), ratio*old[1], ratio*old[2]))
    same(x, (R(-2, 0), R(47321, -33461), R(-66922, 47321)))
    s = Fraction(1, 4)
    x = (-2, -s, -s)
    for y in [(-2, 0, -s), (-2, -s, 0), (-2+s, 0, 0), (-2, 0, -s)]:
        x = step(a, b, x)
        same(x, y)
    print("d3 first", first, "Pell x37 OK, rational equality enters period 3")


if __name__ == "__main__":
    check(argv[1:] in ([], ["--full"]), "expected no arguments or --full")
    full = bool(argv[1:])
    print("WILD4", "full" if full else "fast")
    small_smith_tests()
    complete_sweep(full)
    torus8(census() if full else None)
    torsion_examples()
    flow_tests(full)
    if full:
        extra_tori()
        other_lift()
        pell()
    print("PASS")
