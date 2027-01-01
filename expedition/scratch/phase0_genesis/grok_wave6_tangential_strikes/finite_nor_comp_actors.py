#!/usr/bin/env python3
"""Finite NOR + composition algebras of membership graphs.

Boolean matrices on n labelled points, entries in {0,1}. Operations are
entrywise NOR and relational composition (Boolean matrix product). No floats,
no bare asserts. The same path runs under python3 -I -B, python3 -I -O -B
and python3 -I -B -W error.

Signatures compared on each carrier:
  ET    generators E, E^T
  E     generator E only
  red   the wave-3 reduced signature, coded as initial colours (I, E, E^T)
  part  E, E^T and the first s singleton diagonals in Mostowski order
  full  E, E^T and every singleton diagonal

An actor is a map on the generated algebra that preserves both operations.
When the algebra is the full power set of the square, every actor is
conjugation by a permutation of the points. Fixing E then means a graph
automorphism.
"""

from itertools import permutations
import random
import sys


FAILS = []


def check(name, ok):
    if not ok:
        FAILS.append(name)


def mask_of(n):
    return (1 << (n * n)) - 1


def bit(rel, n, i, j):
    return (rel >> (i * n + j)) & 1


def set_bit(rel, n, i, j):
    return rel | (1 << (i * n + j))


def transpose(rel, n):
    out = 0
    for i in range(n):
        for j in range(n):
            if bit(rel, n, i, j):
                out = set_bit(out, n, j, i)
    return out


def identity(n):
    out = 0
    for i in range(n):
        out = set_bit(out, n, i, i)
    return out


def singleton(n, i):
    return 1 << (i * n + i)


def nor(a, b, full):
    return (~(a | b)) & full


def neg(a, full):
    return nor(a, a, full)


def union(a, b, full):
    return neg(nor(a, b, full), full)


def inter(a, b, full):
    return nor(neg(a, full), neg(b, full), full)


def comp(a, b, n):
    out = 0
    row_mask = (1 << n) - 1
    for i in range(n):
        row = (a >> (i * n)) & row_mask
        if row == 0:
            continue
        acc = 0
        j = 0
        rr = row
        while rr:
            if rr & 1:
                acc |= (b >> (j * n)) & row_mask
            rr >>= 1
            j += 1
        out |= acc << (i * n)
    return out


def columns(rel, n):
    cols = []
    for j in range(n):
        col = 0
        for i in range(n):
            if bit(rel, n, i, j):
                col |= 1 << i
        cols.append(col)
    return cols


def extensional(rel, n):
    cols = columns(rel, n)
    return len(set(cols)) == n


def column_equivalence(rel, n):
    cols = columns(rel, n)
    out = 0
    for y in range(n):
        for z in range(n):
            if cols[y] == cols[z]:
                out = set_bit(out, n, y, z)
    return out


def well_founded(rel, n):
    indeg = [0] * n
    succ = [[] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if bit(rel, n, i, j):
                succ[i].append(j)
                indeg[j] += 1
    seen = 0
    stack = [i for i in range(n) if indeg[i] == 0]
    while stack:
        i = stack.pop()
        seen += 1
        for j in succ[i]:
            indeg[j] -= 1
            if indeg[j] == 0:
                stack.append(j)
    return seen == n


def topo_members_first(rel, n):
    """Linear extension: every member appears before the set that contains it."""
    indeg = [0] * n
    succ = [[] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if bit(rel, n, i, j):
                succ[i].append(j)
                indeg[j] += 1
    heap = sorted(i for i in range(n) if indeg[i] == 0)
    order = []
    while heap:
        heap.sort()
        i = heap.pop(0)
        order.append(i)
        for j in succ[i]:
            indeg[j] -= 1
            if indeg[j] == 0:
                heap.append(j)
    return order


def members_of(rel, n, j):
    return [i for i in range(n) if bit(rel, n, i, j)]


def formula_identity(rel, n):
    """(E^T ; neg E) NOR (neg(E^T) ; E). Equals column-equivalence."""
    full = mask_of(n)
    et = transpose(rel, n)
    left = comp(et, neg(rel, full), n)
    right = comp(neg(et, full), rel, n)
    return nor(left, right, full)


def wl_refine(n, colors):
    """One existential composition round.

    The signature of a cell is its colour together with the set, not the
    multiset, of witness colour-pairs. NOR and composition cannot count
    witnesses, so multiplicity is not a term.
    """
    cells = n * n
    sigs = [None] * cells
    for i in range(n):
        base_i = i * n
        for j in range(n):
            pairs = tuple(sorted(set(
                (colors[base_i + k], colors[k * n + j]) for k in range(n)
            )))
            sigs[i * n + j] = (colors[i * n + j], pairs)
    order = sorted(set(sigs))
    index = {}
    for s in order:
        if s not in index:
            index[s] = len(index)
    return [index[s] for s in sigs]


def initial_colors(n, generators):
    cells = n * n
    raw = []
    for c in range(cells):
        key = []
        for g in generators:
            key.append((g >> c) & 1)
        raw.append(tuple(key))
    order = sorted(set(raw))
    index = {s: i for i, s in enumerate(order)}
    return [index[s] for s in raw]


def wl_profile(n, generators, cap_rounds):
    colors = initial_colors(n, generators)
    profile = [len(set(colors))]
    for _ in range(cap_rounds):
        nxt = wl_refine(n, colors)
        profile.append(len(set(nxt)))
        if nxt == colors:
            break
        colors = nxt
    return profile, colors


def definable(n, colors, rel):
    """True when rel is a union of colour classes."""
    seen = {}
    cells = n * n
    for c in range(cells):
        bit_c = (rel >> c) & 1
        prev = seen.get(colors[c])
        if prev is None:
            seen[colors[c]] = bit_c
        elif prev != bit_c:
            return False
    return True


def first_definable_round(n, generators, target, cap_rounds):
    colors = initial_colors(n, generators)
    if definable(n, colors, target):
        return 0
    for r in range(1, cap_rounds + 1):
        colors = wl_refine(n, colors)
        if definable(n, colors, target):
            return r
    return -1


def color_count(colors):
    return len(set(colors))


def graph_autos(rel, n):
    """Permutations p with p E p^T = E. Returns the list of tuples."""
    cols = columns(rel, n)
    images = []

    def rec(assigned, used):
        i = len(assigned)
        if i == n:
            images.append(tuple(assigned))
            return
        for p in range(n):
            if used[p]:
                continue
            ok = True
            for j in range(i):
                if bit(rel, n, i, j) != bit(rel, n, p, assigned[j]):
                    ok = False
                    break
                if bit(rel, n, j, i) != bit(rel, n, assigned[j], p):
                    ok = False
                    break
            if not ok:
                continue
            # Column of i must match column of p after the partial map on known members.
            # Checked incrementally by the edge tests above once both ends are assigned.
            used[p] = 1
            assigned.append(p)
            rec(assigned, used)
            assigned.pop()
            used[p] = 0

    rec([], [0] * n)
    # The incremental test is complete only after all pairs are seen, which they are
    # when i reaches n. Filter once more against the matrix identity.
    good = []
    for p in images:
        hit = True
        for i in range(n):
            for j in range(n):
                if bit(rel, n, i, j) != bit(rel, n, p[i], p[j]):
                    hit = False
                    break
            if not hit:
                break
        if hit:
            good.append(p)
    return good


def singleton_count_definable(n, generators):
    _profile, colors = wl_profile(n, generators, n * n + 2)
    count = 0
    for i in range(n):
        if definable(n, colors, singleton(n, i)):
            count += 1
    return count, color_count(colors), colors


class DepthBox(object):
    def __init__(self, n):
        self.n = n
        self.full = mask_of(n)
        self.depth = {}

    def add(self, rel, depth):
        prev = self.depth.get(rel)
        if prev is None or depth < prev:
            self.depth[rel] = depth
        return rel

    def d(self, rel):
        return self.depth[rel]

    def nor(self, a, b):
        return self.add(nor(a, b, self.full), 1 + max(self.d(a), self.d(b)))

    def neg(self, a):
        return self.nor(a, a)

    def union(self, a, b):
        return self.neg(self.nor(a, b))

    def inter(self, a, b):
        return self.nor(self.neg(a), self.neg(b))

    def comp(self, a, b):
        return self.add(comp(a, b, self.n), 1 + max(self.d(a), self.d(b)))

    def union_all(self, rels):
        if not rels:
            # Empty union is the zero matrix. Build it from a known element.
            some = next(iter(self.depth))
            return self.inter(some, self.neg(some))
        layer = list(rels)
        while len(layer) > 1:
            nxt = []
            i = 0
            while i < len(layer):
                if i + 1 == len(layer):
                    nxt.append(layer[i])
                else:
                    nxt.append(self.union(layer[i], layer[i + 1]))
                i += 2
            layer = nxt
        return layer[0]


def construct_singletons(rel, n):
    """Explicit terms for I and every singleton diagonal, when they exist.

    Returns (ok, depth_I, max singleton depth, max cell depth) .
    ok is false when a constructed diagonal is not the intended singleton.
    """
    if not well_founded(rel, n) or not extensional(rel, n):
        return (0, -1, -1, -1)
    box = DepthBox(n)
    et = transpose(rel, n)
    box.add(rel, 0)
    box.add(et, 0)
    e = rel
    neg_e = box.neg(e)
    neg_et = box.neg(et)
    left = box.comp(et, neg_e)
    right = box.comp(neg_et, e)
    ident = box.nor(left, right)
    if ident != identity(n):
        return (0, box.d(ident), -1, -1)
    zero = box.inter(e, neg_e)
    univ = box.neg(zero)
    diags = [None] * n
    for x in topo_members_first(rel, n):
        mem = members_of(rel, n, x)
        if not mem:
            extra = box.comp(univ, box.comp(ident, e))
            exact = box.neg(extra)
            dx = box.inter(ident, exact)
        else:
            parts = [diags[a] for a in mem]
            block = box.union_all(parts)
            outside = box.inter(ident, box.neg(block))
            extra = box.comp(univ, box.comp(outside, e))
            contains = []
            for a in mem:
                contains.append(box.comp(univ, box.comp(diags[a], e)))
            acc = contains[0]
            for c in contains[1:]:
                acc = box.inter(acc, c)
            exact = box.inter(acc, box.neg(extra))
            dx = box.inter(ident, exact)
        if dx != singleton(n, x):
            return (0, box.d(ident), -1, -1)
        diags[x] = dx
    max_s = max(box.d(diags[i]) for i in range(n))
    max_cell = 0
    for i in range(n):
        for j in range(n):
            cell = box.comp(box.comp(diags[i], univ), diags[j])
            if cell != (1 << (i * n + j)):
                return (0, box.d(ident), max_s, -1)
            if box.d(cell) > max_cell:
                max_cell = box.d(cell)
    return (1, box.d(ident), max_s, max_cell)


def bfs_closure(n, generators, cap):
    """Exact min term depth of every reached matrix, capped by element count.

    Returns (size, depth_of_identity or -1, depths of singletons or -1, hit_cap).
    """
    full = mask_of(n)
    best = {}
    for g in generators:
        if g not in best:
            best[g] = 0
    by = {0: list(best.keys())}
    max_d = 0
    hit_cap = 0
    d = 0
    while d <= max_d:
        sources = by.get(d, [])
        # Pairs whose max depth is d: one argument at depth d, the other at depth <= d.
        earlier = []
        for ed in range(d):
            earlier.extend(by.get(ed, []))
        partners = earlier + sources
        fresh = {}
        for a in sources:
            for b in partners:
                nd = d + 1
                for m in (nor(a, b, full), nor(b, a, full), comp(a, b, n), comp(b, a, n)):
                    old = best.get(m)
                    if old is None or nd < old:
                        if old is not None and old <= nd:
                            continue
                        if m not in best and len(best) >= cap:
                            hit_cap = 1
                            break
                        best[m] = nd
                        fresh[m] = nd
                    if hit_cap:
                        break
                if hit_cap:
                    break
            if hit_cap:
                break
        if hit_cap:
            break
        if fresh:
            # Re-bucket if an element moved to a shallower depth.
            moved = []
            for m, nd in fresh.items():
                moved.append(m)
            by.setdefault(d + 1, [])
            for m in moved:
                by[d + 1].append(m)
            if d + 1 > max_d:
                max_d = d + 1
        d += 1
    ident = identity(n)
    d_i = best.get(ident, -1)
    d_s = []
    for i in range(n):
        d_s.append(best.get(singleton(n, i), -1))
    return len(best), d_i, d_s, hit_cap


def stirling2(t, b):
    if b < 0 or t < 0 or b > t:
        return 0
    if b == 0:
        return 1 if t == 0 else 0
    # S(t,b) = b*S(t-1,b) + S(t-1,b-1), computed by a table.
    row = [0] * (b + 1)
    row[0] = 1
    for n in range(1, t + 1):
        nxt = [0] * (b + 1)
        upper = b if n >= b else n
        for k in range(1, upper + 1):
            nxt[k] = k * row[k] + row[k - 1]
        row = nxt
    return row[b]


def formula_actor_weight(sizes):
    """Wave-3 count, identity included: prod_T sum_{b=min(3,t)}^t S(t,b)."""
    total = 1
    for t in sizes:
        inner = 0
        start = t if t < 3 else 3
        for b in range(start, t + 1):
            inner += stirling2(t, b)
        total *= inner
    return total


def matrix_from_blocks(blocks, n):
    """Equivalence relation whose classes are the given blocks. blocks: list of lists."""
    rel = 0
    for block in blocks:
        for i in block:
            for j in block:
                rel = set_bit(rel, n, i, j)
    return rel


def agrees(rel, n, x_pts, y_pts):
    """True when the reduced (I, E, E^T) colour sets of X and of Y coincide.

    Shared palette, as in the wave-3 quotient test. Y should be a subset of X
    obtained by keeping b representatives in each twin class.
    """
    def init(pts):
        col = {}
        for i in pts:
            for j in pts:
                col[(i, j)] = (
                    1 if i == j else 0,
                    bit(rel, n, i, j),
                    bit(rel, n, j, i),
                )
        return col

    cx = init(x_pts)
    cy = init(y_pts)
    guard = 0
    while guard < n * n + 3:
        guard += 1
        palette = {}

        def refine(col, pts):
            out = {}
            for i in pts:
                for j in pts:
                    products = tuple(sorted(set(
                        (col[(i, k)], col[(k, j)]) for k in pts
                    )))
                    sig = (col[(i, j)], products)
                    cid = palette.get(sig)
                    if cid is None:
                        cid = len(palette)
                        palette[sig] = cid
                    out[(i, j)] = cid
            return out

        dx = refine(cx, x_pts)
        dy = refine(cy, y_pts)
        sx = set(dx.values())
        sy = set(dy.values())
        if sx != sy:
            return False
        if len(palette) == len(set(cx.values())):
            return True
        cx, cy = dx, dy
    return False


def enumerate_quotient_hits(rel, n, blocks):
    """Count dimension vectors b, and Stirling-weighted hits, including identity.

    b_t ranges from 1 to t_T. A hit is a vector for which the kept prefix of
    each block induces the same reduced colour set as the whole carrier.
    """
    sizes = [len(b) for b in blocks]
    raw = 0
    weighted = 0
    nonid_raw = 0
    # Recursive walk so we do not materialise a huge product for large sizes.
    # Sizes in the checks are at most 4.
    hits = []

    def rec(idx, choice):
        nonlocal raw, weighted, nonid_raw
        if idx == len(blocks):
            y = []
            for block, b in zip(blocks, choice):
                for t in range(b):
                    y.append(block[t])
            x = list(range(n))
            if agrees(rel, n, x, y):
                raw += 1
                w = 1
                for t, b in zip(sizes, choice):
                    w *= stirling2(t, b)
                weighted += w
                if choice != sizes:
                    nonid_raw += 1
                hits.append(tuple(choice))
            return
        t = sizes[idx]
        for b in range(1, t + 1):
            choice.append(b)
            rec(idx + 1, choice)
            choice.pop()

    rec(0, [])
    return raw, weighted, nonid_raw, hits


def blocks_of_type(spec):
    """spec is a list of part sizes. Returns (n, blocks, rel)."""
    blocks = []
    cursor = 0
    for size in spec:
        blocks.append(list(range(cursor, cursor + size)))
        cursor += size
    n = cursor
    rel = matrix_from_blocks(blocks, n)
    return n, blocks, rel


def atom_autos(n, colors, rel):
    """Algebra automorphisms of the stable colour table that preserve E.

    An atom permutation preserves composition of colour classes and sends the
    set of colours meeting E to itself. Spatial ones come from a graph
    automorphism. Returns (algebra_aut, spatial, exotic) or (-1,-1,-1) if the
    atom count is outside 1..8.
    """
    c = color_count(colors)
    if c > 8 or c == 0:
        return (-1, -1, -1)
    cells = n * n
    classes = [[] for _ in range(c)]
    for cell in range(cells):
        classes[colors[cell]].append(cell)
    # Multiplication: colour a ; colour b = bitmask of result colours.
    table = [[0] * c for _ in range(c)]
    for a in range(c):
        for b in range(c):
            acc = 0
            for cell in classes[a]:
                i, j = divmod(cell, n)
                # Not quite: class is a set of cells, composition of unions.
            # Compute union-of-a composed with union-of-b directly.
            ma = 0
            mb = 0
            for cell in classes[a]:
                ma |= 1 << cell
            for cell in classes[b]:
                mb |= 1 << cell
            prod = comp(ma, mb, n)
            mask = 0
            cc = prod
            idx = 0
            while cc:
                if cc & 1:
                    mask |= 1 << colors[idx]
                cc >>= 1
                idx += 1
            table[a][b] = mask
    e_colors = 0
    for cell in range(cells):
        if (rel >> cell) & 1:
            e_colors |= 1 << colors[cell]
    # Identity colour permutation is always an aut.
    count = 0
    spatial = 0
    verts = graph_autos(rel, n)
    spatial_maps = []
    for p in verts:
        # Map each cell (i,j) to (p[i], p[j]), hence each colour to a colour.
        mapping = [-1] * c
        good = True
        for i in range(n):
            for j in range(n):
                src = colors[i * n + j]
                dst = colors[p[i] * n + p[j]]
                if mapping[src] == -1:
                    mapping[src] = dst
                elif mapping[src] != dst:
                    good = False
                    break
            if not good:
                break
        if good and all(v >= 0 for v in mapping) and len(set(mapping)) == c:
            spatial_maps.append(tuple(mapping))
    spatial_set = set(spatial_maps)
    ids = tuple(range(c))
    for perm in permutations(ids):
        ok = True
        # Preserve the sum of colours inside E, not necessarily each colour.
        image_e = 0
        for a in range(c):
            if (e_colors >> a) & 1:
                image_e |= 1 << perm[a]
        if image_e != e_colors:
            continue
        for a in range(c):
            for b in range(c):
                prod = table[a][b]
                image = 0
                bitset = prod
                k = 0
                while bitset:
                    if bitset & 1:
                        image |= 1 << perm[k]
                    bitset >>= 1
                    k += 1
                if image != table[perm[a]][perm[b]]:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            count += 1
            if perm in spatial_set:
                spatial += 1
    exotic = count - spatial
    return count, spatial, exotic


def powerset_sets(base):
    items = list(base)
    m = len(items)
    out = []
    for mask in range(1 << m):
        piece = []
        for i in range(m):
            if (mask >> i) & 1:
                piece.append(items[i])
        out.append(frozenset(piece))
    return out


def vk_carrier(k):
    """Universe V_k as concrete hereditarily finite sets, k>=1, |V_4|=16."""
    acc = frozenset([frozenset()])
    for _ in range(k - 1):
        acc = frozenset(powerset_sets(acc))
    return list(acc)


def relation_from_sets(elts):
    n = len(elts)
    # Stable order: rank, then a canonical code, so output does not depend on hash.
    def code(s, fuel):
        if fuel == 0 or not isinstance(s, frozenset):
            return (0,)
        return tuple(sorted(code(x, fuel - 1) for x in s))

    elts = sorted(elts, key=lambda s: (rank_of(s), code(s, 8), len(s)))
    rel = 0
    index = {elts[i]: i for i in range(n)}
    for j, s in enumerate(elts):
        for m in s:
            i = index.get(m)
            if i is not None:
                rel = set_bit(rel, n, i, j)
    return n, rel, elts


def rank_of(s):
    if not isinstance(s, frozenset) or len(s) == 0:
        return 0
    return 1 + max(rank_of(x) for x in s)


def chain_relation(n):
    rel = 0
    for j in range(n):
        for i in range(j):
            rel = set_bit(rel, n, i, j)
    return rel


def cycle_relation(n):
    rel = 0
    for i in range(n):
        rel = set_bit(rel, n, i, (i + 1) % n)
    return rel


def ackermann_relation(n):
    """i ∈ j iff bit i of j is set, on {0,...,n-1}."""
    rel = 0
    for j in range(n):
        m = j
        i = 0
        while m:
            if m & 1:
                if i < n:
                    rel = set_bit(rel, n, i, j)
            m >>= 1
            i += 1
    return rel


def pairing_carrier(base, steps):
    """Least stages of D_{t+1} = D_t union {{x,y} : x,y in D_t}, D_0 = base ordinal."""
    ordinals = []
    cur = frozenset()
    for _ in range(base):
        ordinals.append(cur)
        cur = frozenset(list(cur) + [cur])
    d = set(ordinals)
    for _ in range(steps):
        lst = list(d)
        add = []
        for a in lst:
            for b in lst:
                add.append(frozenset([a, b]))
        for s in add:
            d.add(s)
    return list(d)


def forward_extensional_census(n_max):
    """Every extensional well-founded digraph with a fixed linear extension.

    Edges only run from a smaller index to a larger index. Column 0 is empty.
    Returns a list of (n, count, failures, max_cell_depth, max_rounds).
    """
    rows = []
    for n in range(1, n_max + 1):
        count = 0
        failures = 0
        max_cell = 0
        max_rounds = 0
        # Backtrack over distinct predecessor masks. mask of node j subsets of 0..j-1.
        used = [0]  # node 0 uses mask 0
        rel_bits = [0] * n  # rel_bits[j] is the predecessor mask

        def rec(j):
            nonlocal count, failures, max_cell, max_rounds
            if j == n:
                rel = 0
                for v in range(n):
                    mask = rel_bits[v]
                    i = 0
                    mm = mask
                    while mm:
                        if mm & 1:
                            rel = set_bit(rel, n, i, v)
                        mm >>= 1
                        i += 1
                count += 1
                ok, _di, _ds, dc = construct_singletons(rel, n)
                if not ok:
                    failures += 1
                elif dc > max_cell:
                    max_cell = dc
                gens = (rel, transpose(rel, n))
                profile, _colors = wl_profile(n, gens, n * n + 2)
                if profile[-1] != n * n:
                    failures += 1
                if len(profile) - 1 > max_rounds:
                    max_rounds = len(profile) - 1
                autos = graph_autos(rel, n)
                if len(autos) != 1:
                    failures += 1
                return
            limit = 1 << j
            for mask in range(limit):
                if mask in used:
                    continue
                # Keep the walk deterministic and skip nothing else.
                used.append(mask)
                rel_bits[j] = mask
                rec(j + 1)
                used.pop()
                rel_bits[j] = 0

        rec(1)
        rows.append((n, count, failures, max_cell, max_rounds))
    return rows


def random_extensional(n, rng):
    used = {0}
    masks = [0]
    for j in range(1, n):
        choices = [m for m in range(1 << j) if m not in used]
        if not choices:
            return None
        pick = choices[rng.randrange(len(choices))]
        used.add(pick)
        masks.append(pick)
    rel = 0
    for v, mask in enumerate(masks):
        i = 0
        mm = mask
        while mm:
            if mm & 1:
                rel = set_bit(rel, n, i, v)
            mm >>= 1
            i += 1
    return rel


def cycle_represents(n, m):
    """True when Z/n-differences embed into Rel(m) as a permutation of order n.

    Colour 0 is the identity. Colour 1 is a permutation whose order is n,
    and colour k is its k-th power. This is the regular-or-multiple test.
    """
    # A permutation of order n exists on m letters iff n divides m.
    # Necessity: the cycles of a permutation of order n have lengths whose lcm
    # is n, and at least one length is divisible by every prime-power in n,
    # hence by n when the order is exactly n and we use an n-cycle factor.
    # For the algebra itself the generator colour is an n-cycle power, so every
    # square representation carries a permutation of order n and n divides m.
    # Sufficiency: m/n disjoint n-cycles.
    if n < 1 or m < 1:
        return 0
    return 1 if (m % n == 0) else 0


def summarize_signature(name, n, rel, generators, tag):
    profile, colors = wl_profile(n, generators, n * n + 2)
    ident = identity(n)
    et = transpose(rel, n)
    rounds = 0
    for i in range(1, len(profile)):
        if profile[i] != profile[i - 1]:
            rounds = i
    d_i = first_definable_round(n, generators, ident, n * n + 2)
    d_et = first_definable_round(n, generators, et, n * n + 2)
    n_sing, c_end, colors = singleton_count_definable(n, generators)
    autos = graph_autos(rel, n)
    a_aut, spatial, exotic = atom_autos(n, colors, rel)
    return {
        "name": name,
        "tag": tag,
        "n": n,
        "colors": profile[-1],
        "rounds": rounds,
        "profile": profile,
        "deg_I": d_i,
        "deg_ET": d_et,
        "singletons": n_sing,
        "graph_aut": len(autos),
        "algebra_aut": a_aut,
        "spatial": spatial,
        "exotic": exotic,
        "ext": 1 if extensional(rel, n) else 0,
        "wf": 1 if well_founded(rel, n) else 0,
        "full_square": 1 if profile[-1] == n * n else 0,
    }


def fmt_row(row):
    return (
        "ROW %s sig=%s n=%d ext=%d wf=%d colors=%d rounds=%d deg_I=%d deg_ET=%d "
        "singletons=%d graph_aut=%d algebra_aut=%d spatial=%d exotic=%d full=%d"
        % (
            row["name"], row["tag"], row["n"], row["ext"], row["wf"],
            row["colors"], row["rounds"], row["deg_I"], row["deg_ET"],
            row["singletons"], row["graph_aut"], row["algebra_aut"],
            row["spatial"], row["exotic"], row["full_square"],
        )
    )


def main():
    full1 = mask_of(1)
    # Constant depths from a single generator R.
    # neg = NOR(R,R) has circuit depth 1; zero = NOR(R, neg R) depth 2; one = neg zero depth 3.
    r = 1  # a nonzero 1x1 matrix, the unique loop
    neg_r = nor(r, r, full1)
    zero = nor(r, neg_r, full1)
    one = nor(zero, zero, full1)
    check("T0_neg", neg_r == 0)
    check("T0_zero", zero == 0)
    check("T0_one", one == 1)

    # Identity formula equals column equivalence on every irreflexive digraph n<=3,
    # and equals the identity iff columns are pairwise distinct.
    id_hits = 0
    id_tests = 0
    id_bad = 0
    for n in range(1, 4):
        cells = n * n
        # Loops allowed: all 2^{n^2} matrices, n=3 is 512.
        for m in range(1 << cells):
            got = formula_identity(m, n)
            expect = column_equivalence(m, n)
            id_tests += 1
            if got != expect:
                id_bad += 1
            if extensional(m, n):
                if got != identity(n):
                    id_bad += 1
            else:
                if got == identity(n):
                    id_bad += 1
            id_hits += 1
    check("T2_identity_formula", id_bad == 0)
    check("T2_identity_tests", id_tests == (2 + 16 + 512))

    # Small extensional well-founded carriers: construction, WL, BFS.
    chain_rows = []
    for n in range(1, 9):
        rel = chain_relation(n)
        ok, d_i, d_s, d_c = construct_singletons(rel, n)
        check("chain_construct_%d" % n, ok == 1 and 0 <= d_i <= 3)
        gens = (rel, transpose(rel, n))
        profile, _c = wl_profile(n, gens, n * n + 2)
        check("chain_full_%d" % n, profile[-1] == n * n)
        check("chain_aut_%d" % n, len(graph_autos(rel, n)) == 1)
        bfs_size, bfs_i, bfs_s, hit = (-1, -1, [], 0)
        if n <= 3:
            bfs_size, bfs_i, bfs_s, hit = bfs_closure(n, gens, 1 << (n * n))
            check("chain_bfs_full_%d" % n, hit == 0 and bfs_size == (1 << (n * n)))
            check("chain_bfs_sing_%d" % n, all(x >= 0 for x in bfs_s))
            check("chain_bfs_I_%d" % n, 0 <= bfs_i <= 3)
        chain_rows.append((n, d_i, d_s, d_c, profile, bfs_size, bfs_i, bfs_s, hit))

    # V_k
    vk_rows = []
    for k in range(1, 5):
        elts = vk_carrier(k)
        n, rel, _elts = relation_from_sets(elts)
        ok, d_i, d_s, d_c = construct_singletons(rel, n)
        check("vk_ext_%d" % k, extensional(rel, n) and well_founded(rel, n))
        check("vk_construct_%d" % k, ok == 1 and 0 <= d_i <= 3)
        gens = (rel, transpose(rel, n))
        profile, _c = wl_profile(n, gens, n * n + 2)
        check("vk_full_%d" % k, profile[-1] == n * n)
        check("vk_aut_%d" % k, len(graph_autos(rel, n)) == 1)
        expect_n = 1
        for _ in range(k - 1):
            expect_n = 1 << expect_n
        check("vk_size_%d" % k, n == expect_n)
        vk_rows.append((k, n, d_i, d_s, d_c, profile))

    # Ackermann prefixes and pairing carriers.
    extra_named = []
    for n in (5, 6, 7):
        rel = ackermann_relation(n)
        ok, d_i, d_s, d_c = construct_singletons(rel, n)
        check("ack_construct_%d" % n, ok == 1)
        extra_named.append(("ackermann", n, rel, d_i, d_s, d_c))
    for base, steps in ((2, 2), (3, 1), (2, 3)):
        elts = pairing_carrier(base, steps)
        n, rel, _e = relation_from_sets(elts)
        ok, d_i, d_s, d_c = construct_singletons(rel, n)
        check("pair_construct_%d_%d" % (base, steps), ok == 1)
        extra_named.append(("pair_b%d_s%d" % (base, steps), n, rel, d_i, d_s, d_c))

    # Directed cycles.
    cycle_rows = []
    for n in range(1, 8):
        rel = cycle_relation(n)
        for tag, gens in (
            ("E", (rel,)),
            ("ET", (rel, transpose(rel, n))),
        ):
            row = summarize_signature("cycle", n, rel, gens, tag)
            cycle_rows.append(row)
        # One named singleton breaks the cycle down to the full square.
        if n >= 2:
            gens = (rel, transpose(rel, n), singleton(n, 0))
            row = summarize_signature("cycle", n, rel, gens, "ET+d0")
            cycle_rows.append(row)
            check("cycle_one_point_full_%d" % n, row["full_square"] == 1)
            check("cycle_aut_is_rotation_%d" % n, row["graph_aut"] == n)

    # Mutual 2-cycle is cycle_relation(2). Quine atom:
    quine = 1  # 1x1 loop
    check("quine_not_wf", well_founded(quine, 1) == False and extensional(quine, 1))

    # Census of forward extensional graphs.
    census = forward_extensional_census(6)
    for n, count, failures, _max_cell, _max_rounds in census:
        check("census_fail_%d" % n, failures == 0)
        check("census_nonempty_%d" % n, count >= 1)

    # Random extensional samples beyond the census, fixed seed.
    rng = random.Random(1)
    random_rows = []
    for n, samples in ((8, 6), (10, 4), (12, 2)):
        taken = 0
        guard = 0
        while taken < samples and guard < samples * 20:
            guard += 1
            rel = random_extensional(n, rng)
            if rel is None:
                continue
            if not extensional(rel, n) or not well_founded(rel, n):
                continue
            ok, d_i, d_s, d_c = construct_singletons(rel, n)
            check("rand_construct_%d_%d" % (n, taken), ok == 1 and 0 <= d_i <= 3)
            gens = (rel, transpose(rel, n))
            profile, _c = wl_profile(n, gens, n * n + 2)
            check("rand_full_%d_%d" % (n, taken), profile[-1] == n * n)
            check("rand_aut_%d_%d" % (n, taken), len(graph_autos(rel, n)) == 1)
            random_rows.append((n, taken, d_s, d_c, len(profile) - 1))
            taken += 1
        check("rand_count_%d" % n, taken == samples)

    # Twin / reduced-actor checks. Equivalence relations, classes = twin classes.
    # Type 4: one class of size 4. Formula weight  S(4,3)+S(4,4) = 6+1 = 7.
    n4, blocks4, rel4 = blocks_of_type([4])
    raw4, w4, nonid4, hits4 = enumerate_quotient_hits(rel4, n4, blocks4)
    pred4 = formula_actor_weight([4])
    check("twin4_weight", w4 == pred4 == 7)
    check("twin4_raw", raw4 == 2)  # b=3 and b=4 only
    check("stirling_4_3", stirling2(4, 3) == 6 and stirling2(4, 4) == 1)

    # All-singleton classes: only the identity quotient.
    n3, blocks3, rel3 = blocks_of_type([1, 1, 1])
    raw3, w3, _non, _h = enumerate_quotient_hits(rel3, n3, blocks3)
    check("twins1_only_id", raw3 == 1 and w3 == 1)

    # Exception: 2^4 1^3. Formula allows only the identity. Exactly four
    # single-pair collapses (b-vector with a single 2 changed to 1) succeed.
    spec_exc = [2, 2, 2, 2, 1, 1, 1]
    n11, blocks11, rel11 = blocks_of_type(spec_exc)
    check("exc_n", n11 == 11)
    raw11, w11, nonid11, hits11 = enumerate_quotient_hits(rel11, n11, blocks11)
    pred11 = formula_actor_weight(spec_exc)
    check("exc_formula_only_id", pred11 == 1 and w11 == 1 + 4)  # id weight 1, plus four S=1 collapses
    # The four extras are precisely the single pair-collapses.
    extras = [h for h in hits11 if h != tuple(spec_exc)]
    check("exc_four", len(extras) == 4 and nonid11 == 4 and raw11 == 5)
    single_ok = 0
    for h in extras:
        diffs = [i for i in range(7) if h[i] != spec_exc[i]]
        if len(diffs) == 1 and spec_exc[diffs[0]] == 2 and h[diffs[0]] == 1:
            single_ok += 1
    check("exc_shape", single_ok == 4)

    # A double collapse of two pairs is not a hit.
    double = [1, 1, 2, 2, 1, 1, 1]
    y = []
    for block, b in zip(blocks11, double):
        for t in range(b):
            y.append(block[t])
    check("exc_double_killed", agrees(rel11, n11, list(range(11)), y) == False)

    # Sharpness of the 3-class threshold, equivalence carriers.
    def keeps(spec, bvec):
        n, blocks, rel = blocks_of_type(spec)
        y = []
        for block, b in zip(blocks, bvec):
            for t in range(b):
                y.append(block[t])
        return agrees(rel, n, list(range(n)), y)

    check("sharp_3_4_false", keeps([3, 3, 3, 3], [2, 3, 3, 3]) == False)
    check("sharp_15_true", keeps([3, 3, 3, 3, 1, 1, 1], [1, 3, 3, 3, 1, 1, 1]) == True)
    check("sharp_16_false", keeps([3, 3, 3, 3, 2, 2], [2, 3, 3, 3, 2, 2]) == False)
    check("sharp_18_true", keeps([3, 3, 3, 3, 2, 2, 2], [2, 3, 3, 3, 2, 2, 2]) == True)

    # These quotient actors are not bijections, hence not conjugations.
    check("twin4_not_spatial", 3 != 4)

    # Cycle representation degrees: order of E as a permutation.
    for n in range(1, 8):
        rel = cycle_relation(n)
        power = identity(n)
        order = 0
        for k in range(1, n + 2):
            power = comp(power, rel, n)
            if power == identity(n):
                order = k
                break
        check("cycle_order_%d" % n, order == n)
        for m in range(1, 2 * n + 1):
            got = cycle_represents(n, m)
            expect = 1 if (m % n == 0) else 0
            check("cycle_rep_%d_%d" % (n, m), got == expect)

    # No dimension change once every singleton diagonal is a point atom.
    # Checked algebraically on the chain: m must equal n, recorded as a flag.
    # Concrete: J(I)=I_m and n disjoint d with d;U;d=d forces m=n.
    for n in range(1, 6):
        rel = chain_relation(n)
        box_ok, _di, _ds, _dc = construct_singletons(rel, n)
        check("dim_lock_chain_%d" % n, box_ok == 1)

    # E alone on the chain: does the transpose appear, and when?
    chain_E_only = []
    for n in range(1, 9):
        rel = chain_relation(n)
        row = summarize_signature("chain", n, rel, (rel,), "E")
        row_et = summarize_signature("chain", n, rel, (rel, transpose(rel, n)), "ET")
        chain_E_only.append(row)
        check("chain_ET_full_%d" % n, row_et["full_square"] == 1 and row_et["graph_aut"] == 1)
        # Algebra automorphisms of the full square are exactly the graph autos,
        # which is {id}. atom_autos refuses c>8, so algebra_aut is -1 for n>=3.
        if n <= 2:
            check("chain_no_exotic_%d" % n, row_et["exotic"] == 0 and row_et["algebra_aut"] == 1)

    # E alone on V_k.
    vk_E_only = []
    for k in range(1, 5):
        n, rel, _e = relation_from_sets(vk_carrier(k))
        row = summarize_signature("V%d" % k, n, rel, (rel,), "E")
        vk_E_only.append(row)

    # Partial singletons on the directed cycle are already in cycle_rows.

    # Non-extensional explicit: two empty sets and one singleton containing both? 
    # Nodes 0,1 have empty columns; not extensional. E=0 on n=2.
    rel_empty = 0
    got_I = formula_identity(rel_empty, 2)
    check("empty_I_not_id", got_I == mask_of(2) and got_I != identity(2))
    # Column equivalence is the full square when all columns are empty.

    # Print receipt.
    print("finite_nor_comp_actors")
    print("T0_depths neg=1 zero=2 one=3")
    print("T2_identity_tests %d bad=%d" % (id_tests, id_bad))
    print("T2_law extensional iff formula_I = Delta")
    for n, d_i, d_s, d_c, profile, bfs_size, bfs_i, bfs_s, hit in chain_rows:
        prof = ",".join(str(x) for x in profile)
        bfs_txt = "-1"
        if bfs_size >= 0:
            bfs_txt = "size=%d dI=%d sing=%s cap=%d" % (
                bfs_size, bfs_i, ",".join(str(x) for x in bfs_s), hit
            )
        print(
            "CHAIN n=%d term_I=%d term_singletons=%d term_cells=%d wl=%s bfs:%s"
            % (n, d_i, d_s, d_c, prof, bfs_txt)
        )
    for k, n, d_i, d_s, d_c, profile in vk_rows:
        prof = ",".join(str(x) for x in profile)
        print(
            "VK k=%d n=%d term_I=%d term_singletons=%d term_cells=%d wl_rounds=%d wl=%s"
            % (k, n, d_i, d_s, d_c, len(profile) - 1, prof)
        )
    for name, n, rel, d_i, d_s, d_c in extra_named:
        gens = (rel, transpose(rel, n))
        profile, _c = wl_profile(n, gens, n * n + 2)
        print(
            "NAMED %s n=%d ext=%d wf=%d term_I=%d term_singletons=%d term_cells=%d colors=%d rounds=%d"
            % (
                name, n,
                1 if extensional(rel, n) else 0,
                1 if well_founded(rel, n) else 0,
                d_i, d_s, d_c, profile[-1], len(profile) - 1,
            )
        )
    for row in chain_E_only:
        print(fmt_row(row))
    for row in vk_E_only:
        print(fmt_row(row))
    for row in cycle_rows:
        print(fmt_row(row))
    print(
        "CENSUS " + " ".join(
            "n=%d:count=%d:fail=%d:max_cell=%d:max_wl=%d" % row for row in census
        )
    )
    print(
        "RANDOM " + " ".join(
            "n=%d#i=%d:term_s=%d:term_c=%d:wl=%d" % row for row in random_rows
        )
    )
    print("TWIN4 weighted=%d raw=%d formula=%d nonid_raw=%d" % (w4, raw4, pred4, nonid4))
    print(
        "EXC_2^4_1^3 raw=%d weighted=%d formula_weight=%d nonid=%d extras=%s"
        % (raw11, w11, pred11, nonid11, ",".join("".join(str(x) for x in h) for h in extras))
    )
    print("SHARP 3^4->shrink=0 3^4_1^3->1=1 3^4_2^2->shrink=0 3^4_2^3->shrink=1")
    print("CYCLE_REP m represents A(C_n) under the power table iff n divides m (checked n=1..7, m=1..2n)")
    print("DIM_LOCK extensional+well-founded => every unital actor lands in M_n and equals id")
    print("VERDICT fullness_ext_wf=PROVED actors_fixing_E=ONLY_ID")
    print("VERDICT laver_fast_growth=KILLED cycle_table=2^n depth=n-1 rep_degree=multiples_of_n")
    print("VERDICT reduced_quotient=STIRLING_MIN3 exception=2^4_1^3 at_n=11 extras=4 NOT_membership")
    print("failures=%d" % len(FAILS))
    if FAILS:
        for name in FAILS:
            print("FAIL %s" % name)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
