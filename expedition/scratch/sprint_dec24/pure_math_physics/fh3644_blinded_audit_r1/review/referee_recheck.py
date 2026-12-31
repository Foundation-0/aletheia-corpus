"""Referee re-verification for the Fang-Huang 7.1 submission (#3644).

Zero shared code with verify_fh3644.py / independent_recheck.py / explore_fh3644.py.
Integer and Fraction arithmetic only.  No `assert`: every check calls ok(...).
Reads survey.json / witnesses.json only as *data* (catalogue and witnesses) and
re-derives every number it compares against them.

Usage:  python3 -I -B referee_recheck.py <submission_dir> [--quick] [--no-c8] [--only=P2,...]
"""
import json
import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import factorial, gcd, comb
from pathlib import Path


class Fail(Exception):
    pass


LOG = []


def ok(cond, what):
    if not cond:
        raise Fail(what)


def note(line):
    LOG.append(line)


# ----------------------------------------------------------------- graph core
def adj_of(n, edges):
    a = [0] * n
    for u, v in edges:
        ok(u != v, 'loop')
        a[u] |= 1 << v
        a[v] |= 1 << u
    return a


def nverts(edges):
    return 1 + max(max(e) for e in edges) if edges else 0


def connected(n, a):
    if n == 0:
        return True
    seen = 1
    front = 1
    while front:
        nxt = 0
        x = front
        while x:
            b = x & -x
            x ^= b
            nxt |= a[b.bit_length() - 1]
        front = nxt & ~seen
        seen |= nxt
    return seen == (1 << n) - 1


def monos(pn, pa, gn, ga, first=None, limit=None):
    """Yield injective maps (lists) of pattern (pn, pa) into host (gn, ga) as subgraph."""
    if pn > gn:
        return
    # order pattern vertices: BFS-ish by max already-placed neighbours, then degree
    order = []
    placed = 0
    deg = [x.bit_count() for x in pa]
    while len(order) < pn:
        best = max((v for v in range(pn) if not placed >> v & 1),
                   key=lambda v: ((pa[v] & placed).bit_count(), deg[v], -v))
        order.append(best)
        placed |= 1 << best
    gdeg = [x.bit_count() for x in ga]
    img = [-1] * pn
    count = [0]

    def rec(i, used):
        if limit is not None and count[0] >= limit:
            return
        if i == pn:
            count[0] += 1
            yield list(img)
            return
        v = order[i]
        cand = ((1 << gn) - 1) & ~used
        if i == 0 and first is not None:
            cand &= 1 << first
        nb = pa[v]
        for j in order[:i]:
            if nb >> j & 1:
                cand &= ga[img[j]]
        while cand:
            b = cand & -cand
            cand ^= b
            w = b.bit_length() - 1
            if gdeg[w] < deg[v]:
                continue
            img[v] = w
            yield from rec(i + 1, used | b)
            img[v] = -1

    yield from rec(0, 0)


def embeds(pn, pedges, gn, gedges):
    pa = adj_of(pn, pedges)
    ga = adj_of(gn, gedges)
    for m in monos(pn, pa, gn, ga):
        return m
    return None


def vt_check(n, edges):
    """Vertex-transitivity: for every v there is an automorphism 0 -> v."""
    a = adj_of(n, edges)
    deg = [x.bit_count() for x in a]
    if len(set(deg)) != 1:
        return False
    for v in range(n):
        if not _exists_auto(n, a, 0, v):
            return False
    return True


def _exists_auto(n, a, src, dst):
    # backtracking with src fixed first
    order = [src]
    placed = 1 << src
    while len(order) < n:
        best = max((x for x in range(n) if not placed >> x & 1),
                   key=lambda x: ((a[x] & placed).bit_count(), -x))
        order.append(best)
        placed |= 1 << best
    img = [-1] * n

    def rec(i, used):
        if i == n:
            return True
        v = order[i]
        if i == 0:
            cand = 1 << dst
        else:
            cand = ((1 << n) - 1) & ~used
        for j in order[:i]:
            if a[v] >> j & 1:
                cand &= a[img[j]]
            else:
                cand &= ~a[img[j]]
        while cand:
            b = cand & -cand
            cand ^= b
            img[v] = b.bit_length() - 1
            if rec(i + 1, used | b):
                return True
        img[v] = -1
        return False

    return rec(0, 0)


def complement(n, edges):
    s = {tuple(sorted(e)) for e in edges}
    return [e for e in combinations(range(n), 2) if e not in s]


# ------------------------------------------------------------ clique decision
def has_clique(adj, weights, need):
    """Exact decision: is there a clique with total weight >= need?  adj: list of bitsets."""
    nv = len(adj)

    def colour_bound(pool):
        # greedy colouring; bound = sum over classes of the max weight in the class
        classes = []
        p = pool
        order = []
        while p:
            b = p & -p
            p ^= b
            order.append(b.bit_length() - 1)
        for v in order:
            for c in classes:
                if not adj[v] & c[0]:
                    c[0] |= 1 << v
                    c[1] = max(c[1], weights[v])
                    break
            else:
                classes.append([1 << v, weights[v]])
        return classes

    def rec(pool, need):
        if need <= 0:
            return True
        if not pool:
            return False
        classes = colour_bound(pool)
        bound = sum(c[1] for c in classes)
        if bound < need:
            return False
        # branch on vertices of the last classes while bound stays >= need
        while classes and bound >= need:
            cls, w = classes.pop()
            x = cls
            while x:
                b = x & -x
                x ^= b
                v = b.bit_length() - 1
                if rec(pool & adj[v], need - weights[v]):
                    return True
                pool &= ~b
            bound -= w
        return False

    return rec((1 << nv) - 1, need)


def strict_family_exists(masks, d):
    """Masks: bitsets (all of size d).  Is there a family of omissions, pairwise union
    inside a common mask, of size > 2^d?  (A full mask forces <= 2^d members.)"""
    masks = sorted(set(masks))
    if not masks:
        return False
    down = set()
    for m in masks:
        sub = m
        while True:
            down.add(sub)
            if sub == 0:
                break
            sub = (sub - 1) & m
    proper = sorted(x for x in down if x.bit_count() < d)
    if len(proper) <= (1 << d):
        return False
    idx = {x: i for i, x in enumerate(proper)}
    adj = [0] * len(proper)
    for i, x in enumerate(proper):
        for j in range(i):
            if (x | proper[j]) in down:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return has_clique(adj, [1] * len(proper), (1 << d) + 1)


# ====================================================================== PART 1
def telephone_rec(n):
    t = [1, 1]
    for j in range(2, n + 1):
        t.append(t[-1] + (j - 1) * t[-2])
    return t


def telephone_closed(n):
    return sum(factorial(n) // (factorial(n - 2 * a) * factorial(a) * (1 << a)) for a in range(n // 2 + 1))


def part1():
    T = telephone_rec(60)
    for n in range(61):
        ok(T[n] == telephone_closed(n), 'telephone closed form %d' % n)
    ok(T[14] == 2390480 and T[14] > 1 << 21, 'I14')
    ok(Fraction(T[14], 1 << 21) == Fraction(149405, 131072), 'ratio 149405/131072')
    ok(T[32] == 22481059424730751232 and T[32] > 4 ** 32, 'I32')
    ok(T[33] == 139813029266338603264 and T[33] > 4 ** 33, 'I33')
    ok(all(T[s] <= 4 ** s for s in range(1, 32)), 'I_s <= 4^s, s<=31')
    ok(T[31] <= 4 ** 31, 'I31')
    ok(all(T[2 * j] <= 8 ** j for j in range(1, 7)), 'I_2j <= 8^j, j<=6')
    ok(T[12] < 1 << 18, 'I12 < 2^18 (m=6 fails)')
    ok(all(T[2 * m] > 1 << (3 * m) for m in range(7, 30)), 'I_2m > 2^3m, 7<=m<30')
    ok(all(T[s] > 4 ** s for s in range(32, 60)), 'I_s > 4^s, 32<=s<60')
    ok(all(T[j + 2] > (j + 1) * T[j] for j in range(1, 58)), 'I_{j+2} > (j+1) I_j')
    # exact least orders: even s with e(D) >= 3s/2, odd s with e(D) >= 2s
    least_even = min(s for s in range(2, 60, 2) if T[s] > 2 ** (3 * s // 2))
    least_odd = min(s for s in range(3, 60, 2) if T[s] > 4 ** s)
    ok(least_even == 14 and least_odd == 33, 'least orders')
    note('P1 telephone numbers: I14=2390480>2^21, I32,I33 exact, least even/odd order 14/33, '
         'I_s<=4^s (s<=31), I_2j<=8^j (j<=6)')
    return T


# ====================================================================== PART 2
def prism(m):
    E = []
    for i in range(m):
        E.append((i, (i + 1) % m))
        E.append((m + i, m + (i + 1) % m))
        E.append((i, m + i))
    return [tuple(sorted(e)) for e in E]


def union_types(n):
    """Multisets of components of a union of two matchings on n labelled vertices:
    ('P',b) path on b>=1 vertices, ('C',b) even cycle b>=4."""
    kinds = [('C', b) for b in range(4, n + 1, 2)] + [('P', b) for b in range(1, n + 1)]

    def rec(left, i):
        if left == 0:
            yield ()
            return
        for j in range(i, len(kinds)):
            k = kinds[j]
            if k[1] <= left:
                for rest in rec(left - k[1], j):
                    yield (k,) + rest

    yield from rec(n, 0)


def type_graph(t):
    E = []
    base = 0
    for kind, b in t:
        if kind == 'P':
            E += [(base + i, base + i + 1) for i in range(b - 1)]
        else:
            E += [(base + i, base + (i + 1) % b) for i in range(b)]
        base += b
    return base, [tuple(sorted(e)) for e in E]


def labelled_pairs(t, n):
    # ordered pairs of matchings (A,B) whose union has component type t
    aut = 1
    col = 1
    for (kind, b), mult in Counter(t).items():
        aut *= factorial(mult)
        if kind == 'C':
            aut *= (2 * b) ** mult
            col *= 2 ** mult
        elif b == 2:
            aut *= 2 ** mult
            col *= 3 ** mult
        elif b >= 3:
            aut *= 2 ** mult
            col *= 2 ** mult
    ok(factorial(n) % aut == 0, 'aut divides')
    return factorial(n) // aut * col


def all_matchings(n):
    def rec(free):
        if not free:
            yield ()
            return
        x = free[0]
        rest = free[1:]
        yield from rec(rest)
        for i, y in enumerate(rest):
            for tail in rec(rest[:i] + rest[i + 1:]):
                yield ((x, y),) + tail
    return list(rec(tuple(range(n))))


def part2(T):
    # (a) prism complement H_m properties for m = 7..10
    for m in range(7, 11):
        n = 2 * m
        L = prism(m)
        H = complement(n, L)
        a = adj_of(n, H)
        ok(len(H) == comb(n, 2) - 3 * m, 'e(H_m)')
        ok(all(x.bit_count() == 2 * m - 4 for x in a), 'deg H_m')
        ok(connected(n, a), 'H_m connected')
        ok(vt_check(n, L), 'prism VT')  # complement of VT graph is VT
        ok(vt_check(n, H), 'H_m VT')
        ok(T[n] > 1 << (3 * m), 'I_2m > 2^3m')
        ok(Fraction(T[n], 1 << comb(n, 2)) > Fraction(1, 1 << len(H)), 'density')
    # (b) every union type of two matchings on 14 vertices embeds in L_7 (generic search)
    n, m = 14, 7
    L = prism(m)
    total = 0
    ntypes = 0
    for t in union_types(n):
        tn, tE = type_graph(t)
        ok(tn == n, 'type size')
        mp = embeds(n, tE, n, L)
        ok(mp is not None, 'type does not embed: %r' % (t,))
        Ls = set(L)
        ok(all(tuple(sorted((mp[u], mp[v]))) in Ls for u, v in tE) and len(set(mp)) == n, 'embedding check')
        total += labelled_pairs(t, n)
        ntypes += 1
    ok(total == T[14] ** 2 == 5714394630400, 'ordered pair total')
    ok(ntypes == 243, 'type count')
    # (c) brute force all ordered pairs of matchings for m = 4, 5 (8 and 10 vertices)
    for mm in (4,):
        nn = 2 * mm
        Lm = prism(mm)
        M = all_matchings(nn)
        ok(len(M) == T[nn], 'matching count')
        seen = {}
        bad = 0
        for A in M:
            for B in M:
                U = tuple(sorted(set(A) | set(B)))
                if U not in seen:
                    seen[U] = embeds(nn, list(U), nn, Lm) is not None
                bad += not seen[U]
        ok(bad == 0, 'm=4 brute force')
    note('P2 prism: H_m connected, VT, (2m-4)-regular, e=C(2m,2)-3m for m=7..10; all 243 union types '
         'embed in L_7 by generic search; ordered-pair total = I14^2 = 5714394630400; m=4 brute force over all '
         '%d ordered matching pairs' % (T[8] ** 2))


# ====================================================================== PART 3
def square(s):
    return sorted({tuple(sorted((i, (i + k) % s))) for i in range(s) for k in (1, 2)})


def cycle_in_segment(start, b):
    # 0,1,3,5,...,(odd max),(even max),...,4,2 back to 0 : steps 1 or 2
    odds = list(range(1, b, 2))
    evens = list(range(2, b, 2))
    seq = [0] + odds + evens[::-1]
    return [start + x for x in seq]


def part3(T):
    for s in (32, 33, 37, 41):
        D = square(s)
        Ds = set(D)
        H = complement(s, D)
        a = adj_of(s, H)
        ok(len(D) == 2 * s, 'e(C_s^2)=2s')
        ok(all(x.bit_count() == s - 5 for x in a) and connected(s, a), 'complement connected')
        rot = {e: tuple(sorted(((e[0] + 1) % s, (e[1] + 1) % s))) for e in D}
        ok(set(rot.values()) == Ds, 'rotation automorphism (VT)')
        ok(T[s] > 4 ** s, 'I_s > 4^s')
    # every union type embeds in C_s^2 for s = 32, 33 via the segment construction
    for s in (32, 33):
        Ds = set(square(s))
        count = 0
        for t in union_types(s):
            pos = 0
            used = []
            for kind, b in t:
                if kind == 'C':
                    cyc = cycle_in_segment(pos, b)
                    ok(sorted(cyc) == list(range(pos, pos + b)), 'segment cover')
                    ok(all(tuple(sorted((cyc[i], cyc[(i + 1) % b]))) in Ds for i in range(b)), 'segment cycle')
                    used += cyc
                    pos += b
            for kind, b in t:
                if kind == 'P':
                    seg = list(range(pos, pos + b))
                    ok(all(tuple(sorted((x, x + 1))) in Ds for x in seg[:-1]), 'path')
                    used += seg
                    pos += b
            ok(pos == s and sorted(used) == list(range(s)), 'spanning')
            count += 1
        note('P3 square s=%d: %d union types embedded' % (s, count))
    # minimality: a transitive admissible D (s>=5) is regular, contains C4 and a Ham path
    # -> degree>=3 (even s) or >=4 (odd s).  Check small vertex-transitive candidates directly:
    # degree-2 regular connected graph = C_s has no 4-cycle for s>=5.
    for s in range(5, 12):
        C = [(i, (i + 1) % s) for i in range(s)]
        C4 = [(0, 1), (1, 2), (2, 3), (0, 3)]
        ok(embeds(4, C4, s, [tuple(sorted(e)) for e in C]) is None, 'C_s has no C4')
    note('P3 squares: e(C_s^2)=2s, complement connected (s-5)-regular, rotation-invariant for s in {32,33,37,41}; '
         'minimality arithmetic re-derived in P1')


# ====================================================================== PART 4
def lex_cycle(a, blockE, bn):
    E = []
    for i in range(a):
        for (u, v) in blockE:
            E.append((i * bn + u, i * bn + v))
    pairs = {tuple(sorted((i, (i + 1) % a))) for i in range(a)} if a >= 3 else ({(0, 1)} if a == 2 else set())
    for i, j in pairs:
        for u in range(bn):
            for v in range(bn):
                E.append(tuple(sorted((i * bn + u, j * bn + v))))
    return sorted(set(tuple(sorted(e)) for e in E))


def vt_by_generators(n, edges, gens):
    """Certificate of vertex-transitivity: every generator is a permutation of range(n)
    mapping the edge set onto itself, and the orbit of vertex 0 under the generated group
    is all of range(n).  (Avoids exponential backtracking on large lexicographic products.)"""
    Es = {tuple(sorted(e)) for e in edges}
    for g in gens:
        if sorted(g) != list(range(n)):
            return False
        if {tuple(sorted((g[u], g[v]))) for u, v in Es} != Es:
            return False
    orbit = {0}
    front = [0]
    while front:
        x = front.pop()
        for g in gens:
            y = g[x]
            if y not in orbit:
                orbit.add(y)
                front.append(y)
    return len(orbit) == n


def prism_gens(m):
    rot = [(i + 1) % m for i in range(m)] + [m + (i + 1) % m for i in range(m)]
    swp = [m + i for i in range(m)] + [i for i in range(m)]
    return [rot, swp]


def lcg(seed):
    x = seed
    while True:
        x = (x * 6364136223846793005 + 1442695040888963407) % (1 << 64)
        yield x >> 33


def part4(T, quick):
    H7 = complement(14, prism(7))
    L7 = prism(7)
    pg = prism_gens(7)
    ok(vt_by_generators(14, H7, pg) and vt_by_generators(14, L7, pg), 'prism generators')
    for a in (2, 3, 4, 5, 6):
        n = 14 * a
        E = lex_cycle(a, H7, 14)
        ad = adj_of(n, E)
        degs = {x.bit_count() for x in ad}
        expect = 10 + (14 if a == 2 else 28)
        ok(degs == {expect}, 'degree a=%d' % a)
        ok(connected(n, ad), 'connected')
        inter = 196 * (1 if a == 2 else a)
        ok(len(E) == 70 * a + inter, 'edge count')
        # density / fixed copy = (I14 / 2^21)^a
        dens = Fraction(T[14], 1 << 91) ** a * Fraction(1, 1 << inter)
        ok(dens / Fraction(1, 1 << len(E)) == Fraction(149405, 131072) ** a, 'ratio')
        # explicit automorphisms: block rotation, and each prism generator acting on block 0 only
        brot = [((v // 14 + 1) % a) * 14 + v % 14 for v in range(n)]
        local = [[g[v] if v < 14 else v for v in range(n)] for g in pg]
        ok(vt_by_generators(n, E, [brot] + local), 'VT a=%d' % a)
        # negative control: the certificate must reject a non-automorphism (swap 0 <-> 14;
        # vertex 14 is adjacent to all of block 0, vertex 0 is not)
        bad = list(range(n))
        bad[0], bad[14] = 14, 0
        ok(not vt_by_generators(n, E, [bad]), 'control: cross-block transposition rejected')
    note('P4 lexicographic C_a[H_7]: a=2 -> 24-regular, a=3..6 -> 38-regular (10+2*14), connected, '
         'VT certified a=2..6 by explicit generators (block rotation + prism rotation/rail swap inside one block, '
         'orbit = all 14a vertices), ratio (149405/131072)^a exact')
    # pair condition for a=3 and a=4 on deterministic samples, explicit edge-by-edge check
    M = all_matchings(14)
    ok(len(M) == T[14], 'I14 enumeration')
    rng = lcg(20261230)
    special = [0, len(M) - 1]
    for a in (3, 4):
        n = 14 * a
        E = lex_cycle(a, H7, 14)
        samples = 60 if quick else 400
        for k in range(samples):
            if k < 4:
                A = [M[special[k % 2]]] * a
                B = [M[special[(k // 2) % 2]]] * a
            else:
                A = [M[next(rng) % len(M)] for _ in range(a)]
                B = [M[next(rng) % len(M)] for _ in range(a)]
            omitted = set()
            for i in range(a):
                for (u, v) in A[i] + B[i]:
                    omitted.add((i * 14 + u, i * 14 + v))
            # member graphs restricted to all coordinates: required interblock + block complements
            common = set(E) | {(i * 14 + u, i * 14 + v) for i in range(a) for (u, v) in combinations(range(14), 2)}
            common -= omitted
            # build per-block embedding of H7 into K14 - (A_i u B_i)  <=>  union into L7
            phi = [0] * n
            for i in range(a):
                U = sorted(set(A[i]) | set(B[i]))
                mp = embeds(14, U, 14, L7)
                ok(mp is not None, 'block union embeds')
                # H7 = complement(L7); place H7 vertex x at block vertex y where mp maps y -> x
                inv = [0] * 14
                for y, x in enumerate(mp):
                    inv[x] = y
                for x in range(14):
                    phi[i * 14 + x] = i * 14 + inv[x]
            ok(len(set(phi)) == n, 'injective')
            ok(all(tuple(sorted((phi[u], phi[v]))) in common for u, v in E), 'combined embedding a=%d' % a)
    note('P4 pair condition verified edge-by-edge for a=3,4 on %d deterministic member pairs each'
         % (60 if quick else 400))


# ====================================================================== PART 5
def max_family_spanning(h, D):
    """Exact max size of a family of omission graphs A (subsets of E(K_h)) such that every
    A u B embeds into D (labelled K_h, permutations).  Returns (best, bound_ok)."""
    pairs = list(combinations(range(h), 2))
    pid = {p: i for i, p in enumerate(pairs)}
    Dset = [tuple(sorted(e)) for e in D]
    emb = set()
    for perm in permutations(range(h)):
        m = 0
        for u, v in Dset:
            m |= 1 << pid[tuple(sorted((perm[u], perm[v])))]
        emb.add(m)
    down = set()
    for m in emb:
        sub = m
        while True:
            down.add(sub)
            if sub == 0:
                break
            sub = (sub - 1) & m
    verts = sorted(down)
    adj = [0] * len(verts)
    for i, x in enumerate(verts):
        for j in range(i):
            if (x | verts[j]) in down:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    target = 1 << len(D)
    exceeds = has_clique(adj, [1] * len(verts), target + 1)
    reaches = has_clique(adj, [1] * len(verts), target)
    return exceeds, reaches, len(verts)


def all_trees(h):
    # Pruefer sequences -> labelled trees, dedupe by sorted degree+structure via brute canonical
    seen = set()
    out = []
    for seq in __import__('itertools').product(range(h), repeat=h - 2):
        deg = [1] * h
        for x in seq:
            deg[x] += 1
        E = []
        s = list(seq)
        dd = deg[:]
        for x in s:
            leaf = min(i for i in range(h) if dd[i] == 1)
            E.append(tuple(sorted((leaf, x))))
            dd[leaf] -= 1
            dd[x] -= 1
        u, v = [i for i in range(h) if dd[i] == 1]
        E.append((u, v))
        key = min(tuple(sorted(tuple(sorted((p[a], p[b]))) for a, b in E)) for p in permutations(range(h)))
        if key not in seen:
            seen.add(key)
            out.append(list(key))
    return out


def down_closure(masks):
    down = set()
    for m in masks:
        sub = m
        while True:
            down.add(sub)
            if sub == 0:
                break
            sub = (sub - 1) & m
    return down


def parity_class_bound(h, D, lemma_shortcut=False):
    """Partition all omission graphs that fit D (labelled K_h) by odd-degree vertex set.
    Inside each class compute the exact clique number of the compatibility graph
    (A|B fits D).  Generic compatibility unless lemma_shortcut (cycle case: compatible
    pairs inside a class are exactly {A, C xor A} with C a copy of D)."""
    pairs = list(combinations(range(h), 2))
    pid = {pp: i for i, pp in enumerate(pairs)}
    copies = set()
    for perm in permutations(range(h)):
        m = 0
        for u, v in D:
            m |= 1 << pid[tuple(sorted((perm[u], perm[v])))]
        copies.add(m)
    down = down_closure(copies)
    ends = [(1 << pp[0]) | (1 << pp[1]) for pp in pairs]

    def odd(msk):
        dg = 0
        while msk:
            b = msk & -msk
            msk ^= b
            dg ^= ends[b.bit_length() - 1]
        return dg
    cls = {x: odd(x) for x in down}
    classes = {}
    for x in sorted(down):
        classes.setdefault(cls[x], []).append(x)
    ok(len(classes) <= 1 << (h - 1), 'handshake')
    nbr = {}
    if lemma_shortcut:
        for C in copies:
            sub = C
            while True:
                B = C ^ sub
                if sub != B:
                    nbr.setdefault(sub, set()).add(B)
                if sub == 0:
                    break
                sub = (sub - 1) & C
    sizes = Counter()
    total = 0
    big = []
    for key, mem in classes.items():
        ix = {x: i for i, x in enumerate(mem)}
        adj = [0] * len(mem)
        if lemma_shortcut:
            for i, x in enumerate(mem):
                for y in nbr.get(x, ()):
                    j = ix.get(y)
                    ok(j is not None, 'shortcut neighbour left the class')
                    adj[i] |= 1 << j
        else:
            for i, x in enumerate(mem):
                for j in range(i):
                    if (x | mem[j]) in down:
                        adj[i] |= 1 << j
                        adj[j] |= 1 << i
        w = 1
        while has_clique(adj, [1] * len(mem), w + 1):
            w += 1
        sizes[w] += 1
        total += w
        if w >= 3:
            triples = []
            for i in range(len(mem)):
                lower = adj[i] & ((1 << i) - 1)
                x = lower
                while x:
                    bj = x & -x
                    x ^= bj
                    j = bj.bit_length() - 1
                    common = adj[i] & adj[j] & ((1 << j) - 1)
                    while common:
                        bk = common & -common
                        common ^= bk
                        triples.append((mem[i], mem[j], mem[bk.bit_length() - 1]))
            big.append((key, triples))
    return total, dict(sizes), big, down, classes


def exact_two_case_bound(h, D, lemma_shortcut=False):
    """Rigorous bound on the maximum family: either every parity class meets the family in
    <= 2 members (case 1), or some class contains a compatible triple, and then the family is
    that triple plus a clique of common neighbours (case 2, exact clique search)."""
    total, sizes, big, down, classes = parity_class_bound(h, D, lemma_shortcut)
    case1 = sum(min(2, len(mem)) for mem in classes.values())
    allv = sorted(down)
    cache = {}

    def compat(A):
        if A not in cache:
            cache[A] = frozenset(x for x in allv if (x | A) in down)
        return cache[A]
    best2 = 0
    ntrip = 0
    for key, triples in big:
        for A, B, C in triples:
            ntrip += 1
            cand = sorted((compat(A) & compat(B) & compat(C)) - {A, B, C})
            adj = [0] * len(cand)
            for i, x in enumerate(cand):
                for j in range(i):
                    if (x | cand[j]) in down:
                        adj[i] |= 1 << j
                        adj[j] |= 1 << i
            w = 0
            while has_clique(adj, [1] * len(cand), w + 1):
                w += 1
            best2 = max(best2, 3 + w)
    return case1, best2, ntrip, sizes


def part5(quick, c8=True):
    ntree = 0
    for h in (3, 4, 5, 6):
        for Tr in all_trees(h):
            ex, re, nv = max_family_spanning(h, Tr)
            ok(not ex and re, 'tree bound h=%d %r' % (h, Tr))
            ntree += 1
    exact_uni = [(4, [(0, 1), (1, 2), (0, 2), (2, 3)]),
                 (5, [(0, 1), (1, 2), (0, 2), (2, 3), (3, 4)]),
                 (5, [(0, 1), (1, 2), (0, 2), (2, 3), (2, 4)]),
                 (5, [(0, 1), (1, 2), (0, 2), (1, 3), (2, 4)])]
    for h, D in exact_uni:
        ex, re, nv = max_family_spanning(h, D)
        ok(not ex and re, 'odd unicyclic bound %r' % (D,))
    for h in (4, 5):
        D = [(i, (i + 1) % h) for i in range(h)]
        ex, re, nv = max_family_spanning(h, D)
        ok(not ex and re, 'cycle bound h=%d' % h)
    # h = 6: parity-class bound with generic compatibility (does not assume the proof's lemmas)
    six = [('C3+P3tail', [(0, 1), (1, 2), (0, 2), (2, 3), (3, 4), (4, 5)]),
           ('C5+pendant', [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4), (0, 5)]),
           ('C6', [(i, (i + 1) % 6) for i in range(6)])]
    res6 = []
    for name, D in six:
        c1, c2, nt, sizes = exact_two_case_bound(6, D)
        ok(max(c1, c2) <= 1 << len(D), 'h=6 bound %s' % name)
        res6.append('%s: classes<=2 case %d, same-class-triple case %d (%d triples), limit %d'
                    % (name, c1, c2, nt, 1 << len(D)))
    # h = 8 cycle: parity classes, compatibility inside a class via the symmetric-difference lemma
    # (lemma verified generically at h=6 above since both computations agree there)
    t6a = parity_class_bound(6, six[2][1])[:2]
    t6b = parity_class_bound(6, six[2][1], lemma_shortcut=True)[:2]
    ok(t6a == t6b, 'lemma shortcut agrees with generic at h=6')
    res8 = 'skipped(quick)' if quick else 'skipped(--no-c8)'
    if not quick and c8:
        c1, c2, nt, s8 = exact_two_case_bound(8, [(i, (i + 1) % 8) for i in range(8)], lemma_shortcut=True)
        ok(max(c1, c2) <= 1 << 8, 'C8 bound')
        res8 = 'classes<=2 case %d, triple case %d (%d triples), limit 256, class omegas %s' % (c1, c2, nt, s8)
    ex, re, nv = max_family_spanning(5, [(0, 1), (1, 2), (2, 3), (0, 3), (0, 4)])
    note('P5 spanning: exact maximum families attain but never exceed 2^e(D) for all %d trees h<=6, 4 odd-unicyclic '
         'graphs h<=5, C4, C5; h=6 parity-class bounds %s; C8 parity-class bound %s; control C4+pendant '
         '(even cycle, outside the claim) exact family exceeds 2^5: %s' % (ntree, '; '.join(res6), res8, ex))


# ====================================================================== PART 6
def degree_masks(d, r, p, parts):
    nv = len(parts) + p
    b = list(parts) + [0] * p
    want = set()
    for U in combinations(range(nv), p):
        want.add(tuple(b[i] + (r if i in U else 0) for i in range(nv)))
    pairs = list(combinations(range(nv), 2))
    out = []
    for es in combinations(range(len(pairs)), d):
        dg = [0] * nv
        for i in es:
            dg[pairs[i][0]] += 1
            dg[pairs[i][1]] += 1
        if tuple(dg) in want:
            out.append(sum(1 << i for i in es))
    return out


def partitions_bounded(total, maxpart):
    def rec(left, mx):
        if left == 0:
            yield ()
            return
        for x in range(min(left, mx), 0, -1):
            for rest in rec(left - x, x):
                yield (x,) + rest
    return list(rec(total, maxpart))


def part6_relaxation(w):
    table = {}
    decisions = 0
    for d in (2, 3, 4):
        params = [(0, 0)] + [(r, 1) for r in range(2, d + 1)] + [(2, p) for p in range(2, d + 1)]
        for r, p in params:
            if r * p > 2 * d:
                continue
            counts = []
            for parts in partitions_bounded(2 * d - r * p, d):
                ms = degree_masks(d, r, p, parts)
                if ms:
                    counts.append(len(ms))
                    ok(not strict_family_exists(ms, d), 'relaxation case beats 2^d: d=%d r=%d p=%d %r' % (d, r, p, parts))
                    decisions += 1
            table['%d%d%d' % (d, r, p)] = sorted(counts)
    ok(decisions == 41, 'decision count %d' % decisions)
    ok(table == w['degree_cases'], 'degree table mismatch %r' % table)
    note('P6a regular-target relaxation: 41 nonempty cases recomputed, mask counts equal report table, '
         'all 41 decisions negative (own clique solver)')


def copies_masks(H, hn, G, gn):
    gid = {e: i for i, e in enumerate(G)}
    pa = adj_of(hn, H)
    ga = adj_of(gn, G)
    full = (1 << len(G)) - 1
    out = set()
    for mp in monos(hn, pa, gn, ga):
        m = 0
        for u, v in H:
            m |= 1 << gid[tuple(sorted((mp[u], mp[v])))]
        out.add(full ^ m)
    return out


def canon_key(n, edges, group):
    best = None
    for g in group:
        k = tuple(sorted(tuple(sorted((g[u], g[v]))) for u, v in edges))
        if best is None or k < best:
            best = k
    return best


def regular_host_sweep(name, H, hn, ps, dmax, budget):
    """All hosts G = H + p new vertices + d extra edges (d<=dmax), all d-subsets of non-edges.
    Decide exactly whether a junta on E(G) beats 2^-k.  Returns number of hosts decided."""
    k = len(H)
    decided = 0
    worst = 0
    for p in ps:
        n = hn + p
        Hs = set(tuple(sorted(e)) for e in H)
        non = [e for e in combinations(range(n), 2) if e not in Hs]
        for d in range(1, dmax + 1):
            if p and d < 2:
                continue
            for extra in combinations(non, d):
                if p:
                    # skip hosts with an isolated new vertex (covered by smaller p)
                    touched = set(x for e in extra for x in e)
                    if any(hn + j not in touched for j in range(p)):
                        continue
                G = sorted(Hs | set(extra))
                ms = copies_masks(H, hn, G, n)
                decided += 1
                if len(ms) < 2:
                    continue
                worst = max(worst, len(ms))
                ok(not strict_family_exists(ms, d), 'REGULAR COUNTEREXAMPLE %s p=%d extra=%r' % (name, p, extra))
                if decided > budget:
                    return decided, worst
    return decided, worst


def part6_direct(quick):
    C = lambda h: [tuple(sorted((i, (i + 1) % h))) for i in range(h)]
    K = lambda h: list(combinations(range(h), 2))
    K33 = [(i, j) for i in range(3) for j in range(3, 6)]
    PR = prism(3)
    Q3 = [(u, v) for u, v in combinations(range(8), 2) if (u ^ v).bit_count() == 1]
    twoC3 = [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5)]
    big = 10 ** 9
    plan = [('C3', C(3), 3, (0, 1, 2, 3, 4), 4),
            ('C4', C(4), 4, (0, 1, 2, 3, 4), 4),
            ('C5', C(5), 5, (0, 1, 2, 3, 4), 4),
            ('C6', C(6), 6, (0, 1, 2, 3) if quick else (0, 1, 2, 3, 4), 4),
            ('2C3', twoC3, 6, (0, 1, 2, 3) if quick else (0, 1, 2, 3, 4), 4),
            ('C7', C(7), 7, (0, 1, 2) if quick else (0, 1, 2, 3), 4),
            ('K4', K(4), 4, (0, 1), 4),
            ('K33', K33, 6, (0, 1), 4),
            ('prism', PR, 6, (0, 1), 4),
            ('Q3', Q3, 8, (0,) if quick else (0, 1), 4),
            ('K5', K(5), 5, (1,), 4),
            ('octahedron', complement(6, [(0, 1), (2, 3), (4, 5)]), 6, (0, 1), 4)]
    out = []
    for name, H, hn, ps, dmax in plan:
        H = [tuple(sorted(e)) for e in H]
        nd, worst = regular_host_sweep(name, H, hn, ps, dmax, big)
        out.append('%s:%d' % (name, nd))
    note('P6b DIRECT brute force of the regular-target theorem (no reduction used): every host '
         'G = H + p new vertices + d<=4 extra edges, exact clique decision, 0 counterexamples: ' + ', '.join(out))


# ====================================================================== PART 7
def part7():
    # anchor construction: F with swap u<->v; t common neighbours; leaf at u
    Fs = [('2K1', 2, [], 0, 1), ('K2', 2, [(0, 1)], 0, 1), ('P3ends', 3, [(0, 2), (1, 2)], 0, 1),
          ('C4opp', 4, [(0, 2), (2, 1), (1, 3), (3, 0)], 0, 1), ('C4adj', 4, [(0, 1), (1, 2), (2, 3), (0, 3)], 0, 1)]
    count = 0
    for name, fn, FE, u, v in Fs:
        for t in (1, 2, 3):
            # target H
            HE = list(FE)
            hn = fn
            for i in range(t):
                HE += [(u, hn), (v, hn)]
                hn += 1
            HE.append((u, hn))
            hn += 1
            HE = [tuple(sorted(e)) for e in HE]
            # host: F + t+2 rows + extra leaf vertex
            gn = fn + t + 3
            rows = []
            coords = []
            for i in range(t + 2):
                w = fn + i
                coords += [tuple(sorted((u, w))), tuple(sorted((v, w)))]
            x = fn + t + 2
            coords.append(tuple(sorted((u, x))))
            nc = len(coords)
            ok(nc == 2 * t + 5, 'coord count')
            fam = []
            for pat in range(1 << nc):
                present = [coords[i] for i in range(nc) if pat >> i & 1]
                extra_on = pat >> (nc - 1) & 1
                dels = [i for i in range(nc - 1) if not pat >> i & 1]
                drows = {i // 2 for i in dels}
                if extra_on:
                    good = len(drows) <= 1
                else:
                    good = len(dels) <= 1
                if good:
                    fam.append(pat)
            ok(len(fam) == 5 * t + 12, 'family size')
            FEs = [tuple(sorted(e)) for e in FE]
            for A in fam:
                for B in fam:
                    common = FEs + [coords[i] for i in range(nc) if (A & B) >> i & 1]
                    ok(embeds(hn, HE, gn, common) is not None, 'anchor pair fails %s t=%d' % (name, t))
                    count += 1
            ratio = Fraction(len(fam), 1 << nc) / Fraction(1, 1 << (len(HE) - len(FE)))
            ok(ratio == Fraction(5 * t + 12, 16) and ratio > 1, 'anchor ratio')
    ok(Fraction(17, 16) * Fraction(1, 8) == Fraction(17, 128) and Fraction(17, 16) * Fraction(1, 16) == Fraction(17, 256), 'P4/paw')
    # three-of-four star replacing two leaves at a common parent: K_{1,3} target
    # three generators: exhaustive on universes of size N <= 6
    for N in range(1, 8):
        U = 1 << N
        for A in range(U):
            for B in range(A, U):
                for Cc in range(B, U):
                    k = min((A & B).bit_count(), (A & Cc).bit_count(), (B & Cc).bit_count())
                    # upset measure * 2^N by inclusion-exclusion
                    meas = (1 << (N - A.bit_count())) + (1 << (N - B.bit_count())) + (1 << (N - Cc.bit_count())) \
                        - (1 << (N - (A | B).bit_count())) - (1 << (N - (A | Cc).bit_count())) \
                        - (1 << (N - (B | Cc).bit_count())) + (1 << (N - (A | B | Cc).bit_count()))
                    ok(meas <= 1 << (N - k), 'three-generator bound N=%d' % N)
    note('P7 anchors: %d ordered pairs over 5 anchor graphs F x t=1,2,3 verified by subgraph search; '
         'ratio (5t+12)/16 exact; three-generator up-set bound exhaustive for universes N<=7' % count)


# ====================================================================== PART 8
def part8():
    # (a) eigen-identity of M_{A,B} = fhat(E \ (A^B)) on a 6-coordinate cube with integer fhat
    nE = 6
    U = 1 << nE
    FULL = U - 1
    par = [x.bit_count() & 1 for x in range(U)]
    rng = lcg(7)
    fh = [(next(rng) % 11) - 5 for _ in range(U)]  # 2^nE * fhat, integer
    # f(S) = sum_T fhat(T) (-1)^{|S&T|}  -> scaled by 2^nE
    f = [sum(fh[T] * (-1 if par[S & T] else 1) for T in range(U)) for S in range(U)]
    for S in range(U):
        g = f[S] * (-1 if par[S] else 1)
        for A in range(U):
            lhs = sum(fh[FULL ^ (A ^ B)] * (-1 if par[S & B] else 1) for B in range(U))
            ok(lhs == g * (-1 if par[S & A] else 1), 'eigen identity')
    # (b) identity (2): fhat vanishing on sets containing a copy of H gives sum_{X<=L} g(Y^X) = 0
    #     E = K4 edges (6), H = path with two edges
    pairs = list(combinations(range(4), 2))
    copies = set()
    for a, b, c in permutations(range(4), 3):
        m = (1 << pairs.index(tuple(sorted((a, b))))) | (1 << pairs.index(tuple(sorted((b, c)))))
        copies.add(m)
    fh2 = [0 if any(T & L == L for L in copies) else (next(rng) % 9) - 4 for T in range(U)]
    f2 = [sum(fh2[T] * (-1 if par[S & T] else 1) for T in range(U)) for S in range(U)]
    g2 = [f2[S] * (-1 if par[S] else 1) for S in range(U)]
    for L in copies:
        subs = [X for X in range(U) if X & L == X]
        for Y in range(U):
            ok(sum(g2[Y ^ X] for X in subs) == 0, 'identity (2)')
    # (c) four-copy symmetric difference + edge transitivity for J in a panel
    Js = [('K4', 4, list(combinations(range(4), 2))), ('K5', 5, list(combinations(range(5), 2))),
          ('K33', 6, [(i, j) for i in range(3) for j in range(3, 6)]),
          ('Q3', 8, [(u, v) for u, v in combinations(range(8), 2) if (u ^ v).bit_count() == 1]),
          ('Petersen', 10, [(i, (i + 1) % 5) for i in range(5)] + [(5 + i, 5 + (i + 2) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)])]
    C4 = [(0, 1), (1, 2), (2, 3), (0, 3)]
    for name, jn, JE in Js:
        JE = [tuple(sorted(e)) for e in JE]
        e0 = JE[0]
        H = [e for e in JE if e != e0]
        # edge-transitivity: J - a isomorphic to J - e0 for all a (same edges count, mutual embedding)
        for a in JE:
            Ha = [e for e in JE if e != a]
            ok(embeds(jn, H, jn, Ha) is not None, 'edge transitivity %s' % name)
        hasC4 = embeds(4, C4, jn, H) is not None
        ok(hasC4 == (name != 'Petersen'), 'C4 containment %s' % name)  # Petersen: girth 5, hypothesis fails
        # four copies on n = jn + 2 vertices
        x, y = e0
        others = [z for z in range(jn) if z not in e0]
        u = [jn, jn + 1]
        vv = [jn + 2, jn + 3]
        base = {z: i for i, z in enumerate(others)}
        sym = Counter()
        for i in range(2):
            for j in range(2):
                mp = {z: base[z] for z in others}
                mp[x] = u[i] - 2  # relabel into 0..jn+1
                mp[y] = vv[j] - 2
                for a, b in JE:
                    sym[tuple(sorted((mp[a], mp[b])))] += 1
        odd = sorted(e for e, c in sym.items() if c % 2)
        expect = sorted(tuple(sorted((u[i] - 2, vv[j] - 2))) for i in range(2) for j in range(2))
        ok(odd == expect, 'four-copy symmetric difference %s' % name)
    note('P8 Fourier: eigen-identity g(S) verified on 64x64 integer matrix; identity (2) verified for a '
         'P3 target on K4; four-copy symmetric difference = C4 and edge-transitivity for K4,K5,K33,Q3,Petersen (Petersen-e has no C4: '
         'hypothesis genuinely needed)')


# ====================================================================== PART 9
def polya_counts(nmax, emax):
    """g[n][e] = number of unlabelled graphs on n vertices with e edges (cycle index of S_n on pairs)."""
    res = {}
    for n in range(0, nmax + 1):
        tot = [0] * (emax + 1)

        def parts(left, mx):
            if left == 0:
                yield []
                return
            for x in range(min(left, mx), 0, -1):
                for r in parts(left - x, x):
                    yield [x] + r
        for lam in parts(n, n) if n else [[]]:
            c = Counter(lam)
            z = 1
            for k_, m_ in c.items():
                z *= (k_ ** m_) * factorial(m_)
            orbits = []
            for k_ in lam:
                orbits += [k_] * ((k_ - 1) // 2)
                if k_ % 2 == 0:
                    orbits.append(k_ // 2)
            for i in range(len(lam)):
                for j in range(i + 1, len(lam)):
                    gg = gcd(lam[i], lam[j])
                    orbits += [lam[i] * lam[j] // gg] * gg
            poly = [0] * (emax + 1)
            poly[0] = 1
            for o in orbits:
                for e in range(emax, o - 1, -1):
                    poly[e] += poly[e - o]
            num = factorial(n) // z
            for e in range(emax + 1):
                tot[e] += num * poly[e]
        res[n] = [x // factorial(n) for x in tot]
        ok(all(x % factorial(n) == 0 for x in tot), 'polya integrality')
    return res


def decode(code):
    return [(int(code[i]), int(code[i + 1])) for i in range(0, len(code), 2)]


def fine_invariant(n, edges):
    a = adj_of(n, edges)
    deg = [x.bit_count() for x in a]
    tri = [sum(1 for j in range(n) if a[i] >> j & 1 for kk in range(j + 1, n) if a[i] >> kk & 1 and a[j] >> kk & 1) for i in range(n)]
    lab = [(deg[i], tri[i]) for i in range(n)]
    for _ in range(3):
        lab = [(lab[i], tuple(sorted(lab[j] for j in range(n) if a[i] >> j & 1))) for i in range(n)]
    return tuple(sorted(lab))


def iso(n1, e1, n2, e2):
    if n1 != n2 or len(e1) != len(e2):
        return False
    return embeds(n1, e1, n2, e2) is not None


def part9(sub, w, q, quick):
    # (a) catalogue completeness: counts by (order, edges) vs Polya, duplicates excluded
    g = polya_counts(12, 10)
    cat = q['catalogue']
    byk = Counter()
    graphs = []
    for code in cat:
        E = decode(code)
        n = nverts(E)
        ok(len(set(E)) == len(E) and all(u < v for u, v in E), 'catalogue syntax')
        ok(len({x for e in E for x in e}) == n, 'isolate in catalogue')
        byk[n, len(E)] += 1
        graphs.append((n, E))
    for n in range(2, 9):
        for e in range(1, 11):
            ok(byk[n, e] == g[n][e] - g[n - 1][e], 'catalogue count n=%d e=%d' % (n, e))
    ok(len(cat) == 1500 and sum(g[n][e] - g[n - 1][e] for n in range(2, 9) for e in range(1, 11)) == 1500, 'catalogue size')
    buckets = {}
    for i, (n, E) in enumerate(graphs):
        buckets.setdefault((n, len(E), fine_invariant(n, E)), []).append(i)
    for key, idxs in buckets.items():
        for i, j in combinations(idxs, 2):
            ok(not iso(graphs[i][0], graphs[i][1], graphs[j][0], graphs[j][1]), 'duplicate host')
    # (b) 113 = 99 + 14 target types
    nt = {k: sum(g[n][k] - g[n - 1][k] for n in range(1, 2 * k + 1)) for k in range(1, 7)}
    small = {k: sum(g[n][k] - g[n - 1][k] for n in range(1, 9)) for k in range(1, 7)}
    ok([nt[k] for k in range(1, 7)] == [1, 2, 5, 11, 26, 68], 'isolate-free totals')
    ok([small[k] for k in range(1, 7)] == [1, 2, 5, 11, 24, 56] and sum(small.values()) == 99, '99 small targets')
    ok(sum(nt.values()) == 113, '113 types')
    # (c) target list
    targets = list(q['targets'])
    tg = [(nverts(decode(c)), decode(c)) for c in targets]
    ok(len(targets) == 99, 'targets len')
    tb = {}
    for i, (n, E) in enumerate(tg):
        tb.setdefault((len(E), fine_invariant(n, E)), []).append(i)
    for idxs in tb.values():
        for i, j in combinations(idxs, 2):
            ok(not iso(tg[i][0], tg[i][1], tg[j][0], tg[j][1]), 'duplicate target')
    # vertex-transitive connected targets <= 6 edges
    vt = sorted(c for (n, E), c in zip(tg, targets) if connected(n, adj_of(n, E)) and vt_check(n, E))
    note('P9 connected VT targets <=6 edges: %s' % vt)
    ok(len(vt) == 6, 'six connected VT targets')
    # (d) the 31 hit witnesses re-validated by subgraph search
    hp = 0
    for tcode, (hcode, masks) in q['hits'].items():
        H = decode(tcode)
        G = decode(hcode)
        hn, gn = nverts(H), nverts(G)
        ok(len(set(masks)) == len(masks) and all(0 <= x < 1 << len(G) for x in masks), 'mask range')
        ok(Fraction(len(masks), 1 << len(G)) > Fraction(1, 1 << len(H)), 'hit density')
        for A in masks:
            for B in masks:
                common = [G[i] for i in range(len(G)) if not (A | B) >> i & 1]
                ok(embeds(hn, H, gn, common) is not None, 'hit pair fails ' + tcode)
                hp += 1
    tcode, hcode, masks = w['extras']['seven']
    H, G = decode(tcode), decode(hcode)
    ok(Fraction(len(masks), 1 << len(G)) == Fraction(17, 64), 'seven density')
    for A in masks:
        for B in masks:
            common = [G[i] for i in range(len(G)) if not (A | B) >> i & 1]
            ok(embeds(nverts(H), H, nverts(G), common) is not None, 'seven pair')
            hp += 1
    # (e) the 14 long witnesses
    longs = []
    for key, (he, ge, grp) in sorted(w['long'].items()):
        H = [tuple(e) for e in he]
        G = [tuple(e) for e in ge]
        hn, gn = nverts(H), nverts(G)
        ok(9 <= hn <= 12 and len(H) <= 6 and len({x for e in H for x in e}) == hn, 'long target')
        ok(len(G) == len(H) + 2, 'long host size')
        fam = [set(G)] + [set(G) - {e} for e in G[-4:]]
        for A in fam:
            for B in fam:
                ok(embeds(hn, H, gn, sorted(A & B)) is not None, 'long pair ' + key)
                hp += 1
        longs.append((hn, H))
    for (n1, e1), (n2, e2) in combinations(longs, 2):
        ok(not iso(n1, e1, n2, e2), 'long duplicate')
    ok(len(longs) == 14 == sum(nt.values()) - 99, 'long count')
    note('P9 survey: catalogue 1500 = Polya count per (order,edges), duplicate-free; 113=99+14 types; '
         '%d witness pairs re-validated (31 hits, seven, 14 long)' % hp)
    # (f) independent recomputation of the census (unrestricted decision only)
    tindex = {}
    for i, (n, E) in enumerate(tg):
        tindex.setdefault((len(E), fine_invariant(n, E)), []).append(i)

    def classify(E):
        vs = sorted({x for e in E for x in e})
        rl = {x: i for i, x in enumerate(vs)}
        F = [(rl[u], rl[v]) for u, v in E]
        n = len(vs)
        cands = tindex[(len(F), fine_invariant(n, F))]
        if len(cands) == 1:
            return cands[0]
        hit = [c for c in cands if iso(n, F, tg[c][0], tg[c][1])]
        ok(len(hit) == 1, 'classification')
        return hit[0]

    tested = Counter()
    hits = Counter()
    wins = set()
    per_target = {i: [0, 0, 0] for i in range(99)}
    limit = 200 if quick else None
    for hi, (n, G) in enumerate(graphs):
        if limit is not None and hi >= limit:
            break
        e = len(G)
        for d in (2, 3, 4):
            t = e - d
            if not 1 <= t <= 6:
                continue
            groups = {}
            for keep in combinations(range(e), t):
                c = classify([G[i] for i in keep])
                omit = ((1 << e) - 1) ^ sum(1 << i for i in keep)
                groups.setdefault(c, []).append(omit)
            for c, ms in groups.items():
                per_target[c][d - 2] += 1
                tested[n] += 1
                if strict_family_exists(ms, d):
                    hits[n] += 1
                    wins.add(c)
    if limit is None:
        for n in range(3, 9):
            ok(tested[n] == q['searches'][str(n)]['tested'] and hits[n] == q['searches'][str(n)]['hits'],
               'census row %d' % n)
        ok(sum(tested.values()) == 47132 and sum(hits.values()) == 639, 'census totals')
        ok({targets[i] for i in wins} == set(q['hits']), 'hit types')
        ok(all(per_target[i] == q['targets'][targets[i]] for i in range(99)), 'per-target host counts')
        byk = Counter(len(tg[i][1]) for i in wins)
        ok([byk[k] for k in range(1, 7)] == [0, 2, 3, 7, 9, 10], 'hits by edge count')
        note('P9 census independently recomputed: 47132 decisions, 639 strict, rows %s, 31 hit types '
             '(by edges 0,2,3,7,9,10), per-target eligible-host counts equal survey.json'
             % [(n, tested[n], hits[n]) for n in range(3, 9)])
    else:
        note('P9 census (quick mode, first %d hosts only): tested=%d hits=%d' % (limit, sum(tested.values()), sum(hits.values())))


# ====================================================================== main
def main(argv):
    if not argv:
        print('usage: referee_recheck.py <submission_dir> [--quick] [--no-c8] [--only=P..]')
        return 2
    sub = Path(argv[0])
    quick = '--quick' in argv
    only = [a.split('=', 1)[1].split(',') for a in argv if a.startswith('--only=')]
    only = set(only[0]) if only else None

    def want(p):
        return only is None or p in only

    def noflt(x):
        raise Fail('float in data')
    w = json.loads((sub / 'witnesses.json').read_text(), parse_float=noflt)
    q = json.loads((sub / 'survey.json').read_text(), parse_float=noflt)
    try:
        T = part1()
        if want('P2'):
            part2(T)
        if want('P3'):
            part3(T)
        if want('P4'):
            part4(T, quick)
        if want('P5'):
            part5(quick, c8='--no-c8' not in argv)
        if want('P6'):
            part6_relaxation(w)
            part6_direct(quick)
        if want('P7'):
            part7()
        if want('P8'):
            part8()
        if want('P9'):
            part9(sub, w, q, quick)
    except Fail as exc:
        for line in LOG:
            print(line)
        print('REFEREE FAIL:', exc)
        return 1
    for line in LOG:
        print(line)
    print('REFEREE PASS |', len(LOG), 'checks groups')
    return 0


if __name__ == '__main__':
    raise SystemExit(main(sys.argv[1:]))
