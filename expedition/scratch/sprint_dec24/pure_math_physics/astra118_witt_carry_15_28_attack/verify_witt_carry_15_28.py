#!/usr/bin/env python3
"""Integer certificates for the ASTRA118 Witt carry report, extending the OPUS113 verifier. Python 3.10+."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations_with_replacement, islice, permutations, product


def need(ok, what):
    if not ok:
        raise ValueError(what)


def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b


def units(n):
    return tuple(1 << i for i in range(n))


def span(v):
    w = [0]
    for x in v:
        w.extend([x ^ u for u in w])
    return tuple(w)


@cache
def subs(n, k):
    if k == 0:
        return ((),)
    if k > n:
        return ()
    return subs(n - 1, k) + tuple(
        b + (i,)
        for b in subs(n - 1, k - 1)
        for i in range(1 << (n - 1), 1 << n)
        if all(not i & (1 << (x.bit_length() - 1)) for x in b)
    )


@cache
def iso(n):
    if n == 5:
        return (tuple(range(32)),)  # trivial subgroup suffices
    if n == 0:
        return ((0,),)
    # Automorphisms of the newly added directions.
    return tuple(
        span(v)
        for v in permutations(range(1, 1 << n), n)
        if len(set(span(v))) == 1 << n
    )


@cache
def flags(d, st, k):
    # representative subspaces under the automorphisms of preceding tuple
    if k == 0:
        return (((), st),)
    if len(st) == 1:
        return tuple((b, st) for b in subs(d, k))
    todo = {sum(1 << x for x in span(b)): b for b in subs(d, k)}
    out = []
    while todo:
        key, b = todo.popitem()
        fix = []
        for g in st:
            image = sum(1 << g[x] for x in span(b))
            if image == key:
                fix.append(g)
            else:
                todo.pop(image, None)
        out.append((b, tuple(fix)))
    return tuple(out)


@cache
def extend(st, b, t):
    if not t:
        return st
    d = len(st[0]).bit_length() - 1
    return tuple(
        span(tuple(g[i] for i in units(d)) + tuple((v << d) ^ w for v, w in zip(hv, k)))
        for h in iso(t)
        for hv in [tuple(h[i] for i in units(t))]
        for k in product(span(b), repeat=t)
        for g in st
    )


def lefts(n, r, orbits):
    seen = set()
    for extra in combinations_with_replacement(range(1, 1 << n), r - n):
        if extra in seen:
            continue
        todo = [extra]
        seen.add(extra)
        while todo:
            v = todo.pop()
            orbits[v] = tuple(sorted(units(n) + extra))
            for p in units(n):
                q = p * 2 if p * 2 < 1 << n else 1
                w = tuple(
                    sorted(y ^ (p ^ q if bool(y & p) != bool(y & q) else 0) for y in v)
                )
                if w not in seen:
                    todo.append(w)
                    seen.add(w)
                for x in set(v):
                    if x & p and x != p:
                        z = list(v)
                        z.remove(x)
                        w = tuple(
                            sorted([x] + [y ^ (x ^ p if y & p else 0) for y in z])
                        )
                        if w not in seen:
                            todo.append(w)
                            seen.add(w)
        yield sorted(units(n) + extra)


def partition(a, n, r, orbits):
    ls = defaultdict(list)
    for y in lefts(a, r, orbits):
        c = Counter(y)
        p = tuple(sorted(c.values(), reverse=True))
        if p[0] < n:
            ls[p].append(tuple(sorted(y, key=lambda x: (-c[x], x))))
    return ls


def wh_table(r, n, R):
    # Each translated byte contains one bit. Merge eight lanes into one byte.
    all_bits = (1 << len(R)) - 1
    planes = []
    for column in zip(*R):
        raw = bytes(column)
        row = []
        for j in range(n):
            b = raw.translate(bytes((x >> j) & 1 for x in range(256)))
            row.append(sum(int.from_bytes(b[k::8], "little") << k for k in range(8)))
        planes.append(row)

    # Traverse masks recursively, with the highest index fixed first.
    def fill(i, row):
        if i < 0:
            mask = all_bits
            for x in row:
                mask &= ~x
            w.append(mask)
            return
        fill(i - 1, row)
        fill(i - 1, [x ^ y for x, y in zip(row, planes[i])])

    w = []
    fill(r - 1, [0] * n)
    return w


def filter_masks(a, y, wh, threshold, bad):
    r = len(y)
    Y = [sum(1 << i for i, x in enumerate(y) if x & p) for p in units(a)]
    ok = wh[0]
    sums = []
    for s in range(1, 1 << r):
        if not s & (s - 1):
            continue
        V = [s & t for t in Y]
        nonzero = [x for x in dict.fromkeys(V) if x]
        dep = ok
        for x in nonzero:
            dep &= wh[x]
        ok ^= dep
        pure = 0
        for i, x in enumerate(nonzero):
            m = ok
            for b in nonzero[:i]:
                m &= wh[b]
            for b in nonzero[i + 1 :]:
                m &= wh[b] | wh[b ^ x]
            pure |= m
        if not pure:
            continue
        todo = [(pure, 0)]
        for i, row in enumerate(V):
            if not row:
                continue
            nxt = []
            for mask, x in todo:
                z = mask & wh[row]
                if z:
                    nxt.append((z, x))
                if mask != z:
                    nxt.append((mask ^ z, x | (1 << i)))
            todo = nxt
        for mask, x in todo:
            if bad[x] & s:
                ok ^= mask
                pure ^= mask
        if pure:
            sums.append((s, pure))
    at = [ok] + [0] * threshold
    for s, m in sums:
        for j in range(threshold, 0, -1):
            at[j] |= at[j - 1] & m
    ok &= at[-1]
    live = [ok] + [0] * (r - 1)
    edges = [(list(bits(s)), p & ok) for s, p in sums if p & ok]
    for k in range(r - 1):
        old = live[:]
        for ix, m in edges:
            z = 0
            for i in ix:
                z |= live[i]
            z &= m
            for i in ix:
                live[i] |= z
        if old == live:
            break
    for x in live:
        ok &= x
    return ok, edges


def indices(v):
    for i, x in enumerate(v.to_bytes((v.bit_length() + 7) // 8, "little")):
        if x:
            for j in bits(x):
                yield i * 8 + j


def pair(x, y, n):
    return sum(y << (i * n) for i in bits(x))


def red(v, B):
    while v and v.bit_length() in B:
        v ^= B[v.bit_length()]
    return v


def basis(vs):
    B = {}
    for v in vs:
        t = red(v, B)
        if t:
            B[t.bit_length()] = t
    return B


@cache
def tangents(a, n):
    return {
        pair(x, z, n): [pair(x, t, n) for t in units(n)]
        + [pair(t, z, n) for t in units(a)]
        for x in range(1, 1 << a)
        for z in range(1, 1 << n)
    }


def lift(a, n, y, z, supports):
    T = tangents(a, n)
    L = [pair(x, w, n) for x, w in zip(y, z)]
    need(len(basis(L)) == len(L), "independence")
    counts = [Counter(y), Counter(z)]
    checks = []
    cap = sorted(Counter(y).values(), reverse=True)
    limits = [(1 << v) - 1 for v in cap[:2]]
    for s in supports:
        k = w = 0
        for i in bits(s):
            k ^= w & L[i]
            w ^= L[i]
        need(w in T, "purity")
        checks.append((s, k, w))
    if a == n:
        for s, k, w in checks:
            z0 = (w >> (((w & -w).bit_length() - 1) // n * n)) & ((1 << n) - 1)
            x0 = sum(1 << j for j in range(a) if w >> (j * n) & ((1 << n) - 1))
            counts[0][x0] += 1
            counts[1][z0] += 1
        for c in counts:
            v = sorted(c.values(), reverse=True)
            if v[0] > limits[0] or (v[0] == limits[0] and v[1] > limits[1]):
                return -1
    fail = False
    systems = []
    for s, k, w in checks:
        B = basis(L + T[w])
        if len(B) == a * n:
            continue
        if not fail and k and red(k, B):
            fail = True
        systems.append((s, k, B))
    if not fail:
        return 0
    checks = systems
    eq = {}
    for s, k, B in checks:
        rows = [0] * (a * n)

        def put(v, bit, B=B, rows=rows):
            # full quotient projection
            for j in sorted(B, reverse=True):
                if v >> (j - 1) & 1:
                    v ^= B[j]
            for j in bits(v):
                rows[j] |= bit

        put(k, 1)
        for h in bits(s):
            for j, v in enumerate(T[L[h]]):
                put(v, 2 << ((a + n) * h + j))
        for v in rows:
            t = red(v, eq)
            if t:
                eq[t.bit_length()] = t
    need(1 not in eq, ("inconsistent", a, n, y, z))
    return 1


def forbid(a, y, orbits):
    ref = tuple(sorted(y))

    def better(i, v):
        w = list(y)
        w[i] = v
        b = [0]
        extras = []
        for x in w:
            if x in b:
                extras.append(b.index(x))
            else:
                b.extend([x ^ t for t in b])
        return len(b) == 1 << a and orbits[tuple(sorted(extras))] < ref

    return [
        sum(1 << i for i, x in enumerate(y) if better(i, v)) if v else (1 << len(y)) - 1
        for v in range(1 << a)
    ]


import multiprocessing as mp
import os


def data(a, n, r):
    orbits = {}
    groups = partition(a, n, r, orbits)
    for p, g in groups.items():
        yield (a, n, r, p, [(y, forbid(a, y, orbits)) for y in g])


def chunks(a, n, r, p, rules):
    # Split the enumeration just before the suffix of at most 4 singletons
    k = len(p)
    while k > 1 and p[k - 1] == 1 and len(p) - k < 4:
        k -= 1
    limit = p[0] - 1 if a == n and p[1] == 1 and p[0] <= 2 else None

    def visit(i, d, st, v):
        if i == k:
            yield (d, st, v)
            return
        m = p[i]
        for t in range(max(0, n - d - sum(p[i + 1 :]), m - d), min(n - d, m) + 1):
            for b, fix in flags(d, st, m - t):
                new = v + b + units(d + t)[d:]
                if limit is not None and len(new) - len(set(new)) > limit:
                    continue
                yield from visit(
                    i + 1, d + t, extend(fix, b, t) if i + 1 < len(p) else (), new
                )

    def rest(d, st, v):
        if len(v) == r:
            yield v
            return
        if len(st) == 1 and d == n:
            if limit is None:
                for u in product(range(1, 1 << n), repeat=r - len(v)):
                    yield v + u
            else:
                t = limit - len(v) + len(set(v))
                if not t:
                    for u in permutations(
                        sorted(set(range(1, 1 << n)) - set(v)), r - len(v)
                    ):
                        yield v + u
                else:
                    for x in range(1, 1 << n):
                        yield from rest(d, st, v + (x,))
            return
        for t in range(max(0, n - d - r + len(v) + 1), min(n - d, 1) + 1):
            for b, fix in flags(d, st, 1 - t):
                new = v + (b if b else (1 << d,))
                if limit is not None and len(new) - len(set(new)) > limit:
                    continue
                yield from rest(d + t, extend(fix, b, t), new)

    for item in visit(0, 0, ((0,),), ()):
        yield item, rest(*item)


def task(args):
    (a, n, r, p, rules), i, j = args

    def rows():
        for idx, (prefix, seq) in enumerate(chunks(a, n, r, p, rules)):
            if idx % j == i:
                yield from seq

    it = rows()
    pairs = removed = fixed = adjusted = 0
    while R := list(islice(it, 32768)):
        wh = wh_table(r, n, R)
        pairs += len(R) * len(rules)
        for y, bad in rules:
            threshold = 5 if (a, n, r) in ((4, 4, 11), (4, 5, 10), (5, 5, 10)) else 4
            ok, edges = filter_masks(a, y, wh, threshold, bad)
            if not ok:
                continue
            lookup = {h: [] for h in indices(ok)}
            for ix, m in edges:
                if m & ok:
                    support = sum(1 << i for i in ix)
                    for h in indices(m & ok):
                        lookup[h].append(support)
            for h, S in lookup.items():
                need(len(S) >= threshold, "mask count")
                value = lift(a, n, y, R[h], S)
                if value < 0:
                    removed += 1
                elif value:
                    adjusted += 1
                else:
                    fixed += 1
    return a, n, r, p, pairs, removed, fixed, adjusted


# Four-cube detector search. The matrices use row-major bits.


def matrix_rank(w):
    return len(basis((w >> i) & 15 for i in (0, 4, 8, 12)))


ranks = bytes(map(matrix_rank, range(65536)))


def elementary(i, j):
    return tuple(x ^ ((x >> i & 1) << j) for x in range(16))


I = tuple(range(16))


def generators(t):
    for i in range(4):
        for j in range(4):
            if i == j:
                continue
            if i < t and j < t:
                yield elementary(i, j), elementary(j, i)
            if i >= t:
                yield elementary(i, j), I
                yield I, elementary(i, j)


def compose(g, h):
    return tuple(tuple(a[x] for x in b) for a, b in zip(g, h))


def inv(g):
    return tuple(tuple(a.index(x) for x in I) for a in g)


def action(g):
    a, b = g
    v = [pair(a[i], b[j], 4) for i in units(4) for j in units(4)]
    return span(v[:8]), span(v[8:])


def pencils(t):
    A = sum(1 << (i * 5) for i in range(t))
    gens = list(generators(t))
    acts = list(map(action, gens))
    seen = {}
    for B in range(1, 65536):
        if (
            B in seen
            or (B >= B ^ A and ranks[B] == ranks[B ^ A])
            or not t <= ranks[B] <= ranks[B ^ A]
        ):
            continue
        seen[B] = (I, I)
        todo = [B]
        st = set()
        while todo:
            x = todo.pop()
            h = seen[x]
            for g, (lo, hi) in zip(gens, acts):
                y = lo[x & 255] ^ hi[x >> 8]
                if ranks[y] > ranks[y ^ A] or (ranks[y] == ranks[y ^ A] and y > y ^ A):
                    y ^= A
                if y not in seen:
                    seen[y] = compose(g, h)
                    todo.append(y)
                elif len(st) < 16:
                    f = compose(inv(seen[y]), compose(g, h))
                    if f != (I, I):
                        st.add(f)
        for g in st:
            lo, hi = action(g)
            need(
                lo[A & 255] ^ hi[A >> 8] == A
                and lo[B & 255] ^ hi[B >> 8] in (B, A ^ B),
                "pencil stabilizer",
            )
        yield A, B, sorted(st)


def nets(A, B, st):
    seen = bytearray(65536)
    paths = {}
    acts = [action(g) for g in st]
    P = (0, A, B, A ^ B)
    for x in P:
        seen[x] = 1
    for C in range(1, 65536):
        if seen[C]:
            continue
        todo = [C]
        fix = set()
        for p in P:
            paths[C ^ p] = I, I
        for p in P:
            seen[C ^ p] = 1
        while todo:
            x = todo.pop()
            for g, (lo, hi) in zip(st, acts):
                y = lo[x & 255] ^ hi[x >> 8]
                if not seen[y]:
                    todo.append(y)
                    h = compose(g, paths[x])
                    for p in P:
                        seen[y ^ p] = 1
                        paths[y ^ p] = h
                elif len(fix) < 10:
                    h = compose(inv(paths[y]), compose(g, paths[x]))
                    if h != (I, I):
                        fix.add(h)
        h = sorted(ranks[C ^ p] for p in P)
        if h[0] < ranks[A]:
            continue
        if min(sorted((ranks[C ^ p], ranks[C ^ p ^ A])) for p in (0, B)) < [
            ranks[B],
            ranks[A ^ B],
        ]:
            continue
        yield C, sorted(fix)


Ts = tangents(4, 4)


def character(v):
    return sum(1 << i for i in range(8192) if not (v & i).bit_count() % 2)


@cache
def base_character(i):
    return character(1 << i)


@cache
def zero_mask(v):
    z = (1 << 8192) - 1
    for i in bits(v):
        z ^= ~base_character(i) & ((1 << 8192) - 1)
    return z


def orthogonal(P, E):
    b = {}
    null = []
    for p in Ts[P]:
        x = sum(((p & e).bit_count() % 2) << j for j, e in enumerate(E))
        while x.bit_length() in b:
            u, v = b[x.bit_length()]
            x ^= u
            p ^= v
        if x:
            b[x.bit_length()] = x, p
        else:
            null.append(p)
    return [P] if len(b) < 3 else basis(null).values()


def extensions(E, fix):
    piv = basis(E)
    F = tuple(1 << j for j in range(16) if j + 1 not in piv)
    v = [0] * 16
    for i, x in enumerate(F):
        v[x.bit_length() - 1] = 1 << i
    lo, hi = span(v[:8]), span(v[8:])
    at = [(1 << 8192) - 2] + [0] * 15
    for p in Ts:
        if any((p & e).bit_count() % 2 for e in E):
            continue
        z = at[0]
        for x in orthogonal(p, E):
            z &= zero_mask(lo[x & 255] ^ hi[x >> 8])
        for j in range(15, 0, -1):
            at[j] |= at[j - 1] & z
    if not at[-1]:
        return
    low, high = span(F[:7]), span(F[7:])
    A, B, C = E
    order = sorted((ranks[B], ranks[A ^ B]))
    P = span(E[:2])
    third = sorted(ranks[C ^ x] for x in P)
    path = span(E)
    # The pairs annihilated by the entire three-space
    given = full
    for x in E:
        given &= zero[x]
    Fmaps = []
    for g in fix:
        l, h = action(g)
        need(all((l[x & 255] ^ h[x >> 8]) in path for x in E), "net stabilizer")
        top = []
        for p in F:
            v = l[p & 255] ^ h[p >> 8]
            for j in sorted(piv, reverse=True):
                if v >> (j - 1) & 1:
                    v ^= piv[j]
            top.append(lo[v & 255] ^ hi[v >> 8])
        Fmaps.append((span(top[:7]), span(top[7:])))
    seen = bytearray(8192)
    for i in indices(at[-1]):
        if seen[i]:
            continue
        seen[i] = 1
        todo = [i]
        while todo:
            x = todo.pop()
            for l, h in Fmaps:
                y = l[x & 127] ^ h[x >> 7]
                if not seen[y]:
                    seen[y] = 1
                    todo.append(y)
        D = low[i & 127] ^ high[i >> 7]
        other = [D ^ x for x in path]
        if min(ranks[x] for x in other) < ranks[A]:
            continue
        if any(
            sorted([ranks[other[x]], ranks[other[x + 1]]]) < order for x in (0, 2, 4, 6)
        ):
            continue
        if any(sorted(ranks[x] for x in other[j : j + 4]) < third for j in (0, 4)):
            continue
        yield path + tuple(other), given & zero[D]


points = list(Ts)
full = (1 << 225) - 1


@cache
def tables():
    global zero, sing
    zero = [full]
    for x in units(16):
        s = sum(1 << i for i, p in enumerate(points) if p & x)
        zero.extend([v ^ s for v in zero])
    sing = []
    for M in range(65536):
        if ranks[M] == 4:
            sing.append(0)
            continue
        g = full
        for j in range(4):
            h = (M >> (4 * j)) & 15
            for j2 in range(4):
                g &= zero[h << (j2 * 4)]
            w = (M >> j) & 0x1111
            for j2 in range(4):
                g &= zero[w << j2]
        sing.append(g)


def check_all(path, live):
    slices = [sing[x] & live for x in path]
    support = 0
    for m in slices[1:]:
        support |= m
    need(support.bit_count() >= 15, "point mask")
    if len(basis(points[i] for i in bits(support))) < 11:
        return 0
    piv = {}
    for x, s in enumerate(slices):
        if not x or not s:
            continue
        k = w = 0
        for j in bits(x):
            t = path[1 << j]
            k ^= w & t
            w ^= t
        offset = 16 * (x.bit_length() - 1) + 1
        while s:
            b = s & -s
            s ^= b
            p = points[b.bit_length() - 1]
            v = p << (offset)
            for j in bits(x ^ (1 << (x.bit_length() - 1))):
                v |= p << (1 + 16 * j)
            v |= (((w & p).bit_count() >> 1) ^ (k & p).bit_count()) & 1
            while v and v.bit_length() in piv:
                v ^= piv[v.bit_length()]
            if v:
                piv[v.bit_length()] = v
            need(v != 1, ("detected", path))
    return 1


def cube(t):
    tables()
    ct = Counter()
    for A, B, st in pencils(t):
        ct["pencils"] += 1
        for C, fix in nets(A, B, st):
            if t == 3 and any(ranks[x] == 4 for x in span((A, B, C))):
                continue
            ct["nets"] += 1
            for path, live in extensions((A, B, C), fix):
                ct[check_all(path, live)] += 1
    return ct["pencils"], ct["nets"], ct[0], ct[1]


def reduce_xor(v):
    w = 0
    for x in v:
        w ^= x
    return w


def thin():
    pts = range(1, 8)
    lines = [tuple(j for j in pts if (x & j).bit_count() % 2 == 0) for x in pts]
    kernel = {s for s in range(128) if reduce_xor(i + 1 for i in bits(s)) == 0}
    functions = {
        sum(((a + (b & x).bit_count()) % 2) << (x - 1) for x in pts)
        for a in (0, 1)
        for b in range(8)
    }
    need(kernel == functions and len(functions) == 16, "affine functions")
    need(
        [
            s
            for s in range(128)
            if all(
                not reduce_xor(j for j in line if s >> (j - 1) & 1) for line in lines
            )
        ]
        == [0, 127],
        "propagation",
    )
    need(
        sum((j & x).bit_count() // 2 for x, line in zip(pts, lines) for j in line) == 9,
        "half dots",
    )
    # If each of three pairs has dependent product support and odd dot,
    # all three left columns must be 111.
    for line in lines:
        need(
            [
                m
                for m in pts
                if m.bit_count() % 2 and not reduce_xor(line[j] for j in bits(m))
            ]
            == [7],
            "three terms",
        )
    U = []
    for x, line in zip(pts, lines):
        e = [1 << (j - 1) for j in line]
        m = sum(e)
        U.append((x, m, m))
        U.extend((x, t, m ^ t) for t in e)
    phi = sum(1 << (49 * i + 8 * (j - 1)) for j in pts for i in bits(j))

    def tensor(x, y, z):
        return pair(x, pair(y, z, 7), 49)

    cols = [tensor(*v) for v in U]
    entries = [sum((c >> i) & 1 for c in cols) for i in range(147)]
    need(len(cols) == 28 and not any(v % 2 for v in entries), "Fano cancellation")
    k = sum((v // 2 % 2) << i for i, v in enumerate(entries))
    need(
        k == reduce_xor(x & y for j, x in enumerate(cols) for y in cols[:j]),
        "pair formula",
    )
    T = basis(
        tensor(*(v[:i] + (e,) + v[i + 1 :]))
        for v in U
        for i, d in enumerate((3, 7, 7))
        for e in units(d)
    )
    need(
        len(T) == 146
        and red(k, T)
        and (phi & k).bit_count() % 2 == 1
        and all((phi & t).bit_count() % 2 == 0 for t in T.values()),
        "Fano certificate",
    )
    print("Fano: length 28, tangent rank 146 / 147, pairing 1", flush=True)


# Projective pair bases over F3
def times(v, c):
    return tuple(a * c % 3 for a in v)


def normal(v):
    return times(v, next((a for a in v if a), 1))


def plus(v, w, c=1):
    return tuple((a + c * b) % 3 for a, b in zip(v, w))


@cache
def unit3(n):
    return tuple(tuple(int(j == i) for j in range(n)) for i in range(n))


@cache
def points3(n):
    return tuple(
        sorted(
            (v for v in product(range(3), repeat=n) if any(v) and normal(v) == v),
            key=lambda v: v[::-1],
        )
    )


def left3(n, r):
    pts = points3(n)
    ids = {v: i for i, v in enumerate(pts)}
    U = unit3(n)
    ui = tuple(ids[u] for u in U)
    group = []
    for i in range(n):
        j = (i + 1) % n
        group.append(
            tuple(ids[normal(v[:i] + (2 * v[i] % 3,) + v[i + 1 :])] for v in pts)
        )
        group.append(
            tuple(
                ids[
                    normal(
                        tuple(
                            v[j] if a == i else v[i] if a == j else v[a]
                            for a in range(n)
                        )
                    )
                ]
                for v in pts
            )
        )
    exch = defaultdict(list)
    for x, v in enumerate(pts):
        for i, c in enumerate(v):
            if c and v not in U:
                # put v into position i and express the old unit and others in that basis
                w = plus(U[i], v, -1)
                g = tuple(ids[normal(plus(y, w, c * y[i]))] for y in pts)
                need(g[x] == ui[i] and len(set(g)) == len(pts), "exchange")
                exch[x].append((g, ui[i]))
    lookup = {}
    for q in combinations_with_replacement(range(len(pts)), r - n):
        if q in lookup:
            continue
        ref = tuple(sorted(q + ui))
        todo = [q]
        lookup[q] = ref
        while todo:
            h = todo.pop()

            def mark(s):
                key = tuple(sorted(s))
                if key not in lookup:
                    lookup[key] = ref
                    todo.append(key)

            for g in group:
                mark(g[t] for t in h)
            for x in set(h):
                for g, i in exch[x]:
                    tmp = list(h)
                    tmp.remove(x)
                    mark([g[i]] + [g[t] for t in tmp])
        yield ref, lookup


def right3(n, r):
    def rec(d, lab, V, free):
        if len(V) == r:
            yield V, free
            return
        if d < n:
            yield from rec(d + 1, lab + (d,), V + (unit3(n)[d],), free)
        if n - d >= r - len(V):
            return
        for x in points3(d):
            used = {}
            for t, c in zip(lab, x):
                if c:
                    used.setdefault(t, c)
            if 2 in used.values():
                continue
            l = next(iter(used))
            yield from rec(
                d,
                tuple(l if t in used else t for t in lab),
                V + (x + (0,) * (n - d),),
                free + (len(V),),
            )

    yield from rec(0, (), (), ())


def powers3(n):
    v = 1
    for i in range(n):
        yield v
        v *= 3


def righttab(n, r):
    rows = list(right3(n, r))
    tab = [bytearray((len(rows) + 7) // 8) for _ in range(3 * list(powers3(r))[-1])]
    for j, (V, free) in enumerate(rows):
        piv = [i for i in range(r) if i not in free]
        for vec in points3(len(free)):
            c = [0] * r
            for i, t in zip(free, vec):
                c[i] = t
                for k, x in zip(piv, V[i]):
                    c[k] -= t * x
            idx = sum((x % 3) * p for p, x in zip(powers3(r), c))
            tab[idx][j // 8] |= 1 << (j % 8)
            idx = sum((-x % 3) * p for p, x in zip(powers3(r), c))
            tab[idx][j // 8] |= 1 << (j % 8)
    wh = [int.from_bytes(t, "little") for t in tab]
    wh[0] = (1 << len(rows)) - 1
    return [v for v, f in rows], wh


def better3(n, y, lookup):
    pts = points3(n)
    ids = {v: i for i, v in enumerate(pts)}
    ref = tuple(sorted(y))
    masks = []
    for x in range(len(pts)):
        mask = 0
        for i in range(len(y)):
            if x == y[i]:
                continue
            b = {(0,) * n: (0,) * n}
            extra = []
            d = 0
            for j, h in enumerate(y):
                v = pts[x if i == j else h]
                if v in b:
                    extra.append(ids[normal(b[v])])
                else:
                    e = unit3(n)[d]
                    d += 1
                    b.update(
                        {
                            plus(u, v, c): plus(w, e, c)
                            for c in (1, 2)
                            for u, w in b.items()
                        }
                    )
            if d == n and lookup[tuple(sorted(extra))] < ref:
                mask |= 1 << i
        masks.append(mask)
    return masks


def masks3(a, y, wh, bad, threshold):
    r = len(y)
    ok = wh[0]
    P = points3(a)
    A = list(zip(*(P[i] for i in y)))
    powers = list(powers3(r))
    events = []
    for s in points3(r):
        use = sum(1 << i for i, t in enumerate(s) if t)
        if use.bit_count() < 2:
            continue
        rows = [[v * w % 3 for v, w in zip(s, col)] for col in A]
        pos = [sum(v * p for v, p in zip(row, powers)) for row in rows]
        z = ok
        for p in pos:
            z &= wh[p]
        ok ^= z
        # ratio from first nonzero row
        live = ok
        for i, t in enumerate(pos):
            m = live & ~wh[t]
            live ^= m
            if not m:
                continue
            todo = [(m, (0,) * i + (1,))]
            for j in range(i + 1, a):
                q = [wh[pos[j]]]
                for c in (-1, 1):
                    q.append(
                        wh[
                            sum(
                                (u + c * v) % 3 * p
                                for u, v, p in zip(rows[j], rows[i], powers)
                            )
                        ]
                    )
                todo = [
                    (u & h, b + (k,)) for u, b in todo for k, h in enumerate(q) if u & h
                ]
                if not todo:
                    break
            for m, x in todo:
                if bad[P.index(x)] & use:
                    ok ^= m
                else:
                    events.append((s, x, m))
    at = [ok] + [0] * threshold
    for s, x, m in events:
        for j in range(threshold, 0, -1):
            at[j] |= at[j - 1] & m
    ok = at[-1]
    reached = [ok] + [0] * (r - 1)
    for _ in range(r - 1):
        for s, x, m in events:
            h = 0
            for j, t in enumerate(s):
                if t:
                    h |= reached[j]
            for j, t in enumerate(s):
                if t:
                    reached[j] |= h & m
    for h in reached:
        ok &= h
    return ok, events


def cases3(a, n, r):
    full = list(left3(a, r))
    R, wh = righttab(n, r)
    for y, lookup in full:
        if max(Counter(y).values()) >= n:
            continue
        bad = better3(a, y, lookup)
        ok, events = masks3(a, y, wh, bad, 3)
        yield tuple(points3(a)[i] for i in y), R, ok, events


def packed(v):
    pos = neg = 0
    for i, x in enumerate(v):
        if x % 3 == 1:
            pos |= 1 << i
        if x % 3 == 2:
            neg |= 1 << i
    return pos, neg


def insert3(B, h):
    p, m = h
    while p | m:
        i = (p | m).bit_length() - 1
        if m >> i:
            p, m = m, p
        if i not in B:
            B[i] = p, m
            return
        b, a = B[i]
        z = ~(p | m)
        t = ~(a | b)
        p, m = (p & t) | (a & z) | (m & b), (m & t) | (b & z) | (p & a)


def ann3(B, N):
    for i in range(N):
        if i in B:
            continue
        p, m = 1 << i, 0
        for j in sorted(B):
            if j < i:
                continue
            a, b = B[j]
            c = (
                (a & m).bit_count()
                + (b & p).bit_count()
                - (p & a).bit_count()
                - (m & b).bit_count()
            ) % 3
            if c == 1:
                p |= 1 << j
            if c == 2:
                m |= 1 << j
        yield p, m


@cache
def outer3(y, z):
    return tuple(i * j for i in y for j in z)


@cache
def tangent3(y, z):
    return tuple(packed(outer3(e, z)) for e in unit3(len(y))) + tuple(
        packed(outer3(y, e)) for e in unit3(len(z))
    )


def dot3(v, w):
    a, b = v
    p, m = w
    return (
        (p & a).bit_count()
        + (m & b).bit_count()
        - (a & m).bit_count()
        - (b & p).bit_count()
    ) % 3


def solve3(Y, Z, events):
    a, n = len(Y[0]), len(Z[0])
    L = [outer3(y, z) for y, z in zip(Y, Z)]
    T = [tangent3(y, z) for y, z in zip(Y, Z)]
    W = {}
    for v in L:
        insert3(W, packed(v))
    need(len(W) == len(L), "ternary independence")
    equations = []
    fail = False
    for s, x in events:
        v = [0] * (a * n)
        for j, t in enumerate(s):
            if t:
                for i, h in enumerate(L[j]):
                    v[i] += t * h
        i = x.index(1)
        z = tuple(h % 3 for h in v[n * i : n * (i + 1)])
        P = outer3(x, z)
        need(any(z) and all((u - h) % 3 == 0 for u, h in zip(v, P)), "ternary purity")
        B = W.copy()
        for g in tangent3(x, z):
            insert3(B, g)
        if len(B) == a * n:
            continue
        k = packed((u - h) // 3 for u, h in zip(v, P))
        for f in ann3(B, a * n):
            c = dot3(k, f)
            if c:
                fail = True
            equations.append((s, f, c))
    if not fail:
        return 0
    E = {}
    for s, f, c in equations:
        row = [c]
        for t, G in zip(s, T):
            if t:
                row.extend(t * dot3(g, f) for g in G)
            else:
                row.extend([0] * (a + n))
        insert3(E, packed(row))
    need(0 not in E, ("ternary obstruction", Y, Z))
    return 1


def count3(a, n, r):
    size = total = adjust = 0
    for Y, R, ok, events in cases3(a, n, r):
        size += 1
        S = {}
        while ok:
            b = ok & -ok
            S[b.bit_length() - 1] = []
            ok ^= b
        live = sum(1 << i for i in S)
        for s, x, m in events:
            z = m & live
            while z:
                b = z & -z
                S[b.bit_length() - 1].append((s, x))
                z ^= b
        for i, H in S.items():
            need(len(H) >= 3, "ternary count")
            total += 1
            adjust += solve3(Y, R[i], H)
    return size, len(R), total - adjust, adjust


from itertools import combinations


def dot(v, w):
    return sum(a * b for a, b in zip(v, w))


def plane3():
    P = points3(3)
    systems = []
    for x in P:
        line = [j for j, t in enumerate(P) if dot(x, t) % 3 == 0]
        need(len(line) == 4, "plane order")
        vals = []
        for v in points3(4):
            if any(sum(P[j][i] * c for j, c in zip(line, v)) % 3 for i in range(3)):
                continue
            col = [sum(c * dot(x, P[j]) // 3 for j, c in zip(line, v))] + [0] * 39
            for j, c in zip(line, v):
                col[1 + 3 * j : 4 + 3 * j] = [c * t for t in x]
            vals.append(packed(col))
        need(len(vals) == 4, "local projective rows")
        systems.append(vals[:2])
    ct = 0
    for selection in combinations(systems, 7):
        B = {}
        for G in selection:
            for u in G:
                insert3(B, u)
        need(0 not in B, "short ternary stress")
        ct += 1
    return ct


def witness3():
    normals = (
        [(1, 0, -i) for i in range(3)]
        + [(1, -1, -i) for i in range(3)]
        + [(0, 1, -t) for t in range(2)]
    )
    rows = []
    for i in range(3):
        rows.append(((i, 0, 1), {i: 1, 3 + i: -1, 6: -1}))
        rows.append(((i, 1, 1), {i: -1, 3 + (i - 1) % 3: 1, 7: 1}))
    rows.extend(
        [
            ((0, 1, 0), {i: 1 for i in range(3)}),
            ((1, 1, 0), {i + 3: -1 for i in range(3)}),
        ]
    )
    triples = []
    for x, r in rows:
        a = tuple(r.get(i, 0) for i in range(8))
        y = tuple(int(i in r) for i in range(8))
        triples.append((x, y, a))
        for j in r:
            triples.append(
                (x, unit3(8)[j], tuple(-t if i != j else 0 for i, t in enumerate(a)))
            )
    phi = tuple(
        normals[j][i] if j == k else 0
        for i, j, k in product(range(3), range(8), range(8))
    )

    def tensor(x, y, z):
        return outer3(x, outer3(y, z))

    cols = [tensor(*v) for v in triples]
    sums = list(map(sum, zip(*cols)))
    need(len(cols) == 32 and all(s % 3 == 0 for s in sums), "ternary cancellation")
    K = tuple(s // 3 % 3 for s in sums)
    for t, k in zip(zip(*cols), K):
        e = -sum(x * x * y for i, x in enumerate(t) for j, y in enumerate(t) if i != j)
        e += sum(x * y * z for x, y, z in combinations(t, 3))
        need((e - sum(x * x * x for x in t) // 3) % 3 == 0, "ternary carry formula")
    B = {}
    for v in triples:
        for i, d in enumerate((3, 8, 8)):
            for e in unit3(d):
                t = tensor(*(v[:i] + (e,) + v[i + 1 :]))
                need(dot(phi, t) % 3 == 0, "ternary derivative")
                insert3(B, packed(t))
    need(len(B) == 191 and dot(phi, K) % 3 == 2, "ternary detector")
    insert3(B, packed(K))
    need(len(B) == 192, "ternary nonmembership")
    return len(cols), len(B) - 1, dot(phi, K) % 3


def cmul(u, v):
    w = 0
    while v:
        if v & 1:
            w ^= u
        v >>= 1
        u <<= 1
        if u & 16:
            u ^= 19
    return w


def trace4(u):
    t = 0
    for _ in range(4):
        t ^= u
        u = cmul(u, u)
    need(t in (0, 1), "trace")
    return t


def c5forms():
    # pair xy, yz, zx at weights 1,4. triple x^8 y z, x y^8 z, x y z^8
    # 8 + 1 + 1 = 10
    weights = [(1, 4, 0), (0, 1, 4), (4, 0, 1), (8, 1, 1), (1, 8, 1), (1, 1, 8)]
    exp = [1]
    for i in range(14):
        exp.append(cmul(exp[-1], 2))
    need(sorted(exp) == list(range(1, 16)) and cmul(exp[-1], 2) == 1, "primitive")
    tabs = []
    for w in weights:
        v = []
        for i, j, k in product(range(5), repeat=3):
            if all(bool(t) == (b < 4) for t, b in zip(w, (i, j, k))):
                v.append(sum(t * b for t, b in zip(w, (i, j, k))) % 15)
            else:
                v.append(None)
        tabs.append(
            [
                sum(
                    1 << b
                    for b, e in enumerate(v)
                    if e is not None and trace4(exp[(e + l) % 15])
                )
                for l in range(15)
            ]
        )
    actions = [
        tuple(sum(t * b for t, b in zip(w, s)) % 15 for w in weights)
        for s in product(range(15), repeat=3)
    ]
    for mask in range(64):
        free = list(actions)
        choices = []
        for i in bits(mask):
            vals = {s[i] for s in free}
            step = 15 // len(vals)
            need(vals == set(range(0, 15, step)), "cyclic subgroup")
            choices.append(range(step))
            free = [s for s in free if not s[i]]
        for coeff in product(*choices):
            M = 0
            for i, c in zip(bits(mask), coeff):
                M ^= tabs[i][c]
            yield M
            yield M ^ (1 << 124)


def sing5(phi):
    D = [phi >> (25 * i) & 33554431 for i in range(5)]
    for x, M in enumerate(span(D)):
        if not x:
            continue
        rows = [M >> (5 * i) & 31 for i in range(5)]
        Y = [y for y, u in enumerate(span(rows)) if y and not u]
        if not Y:
            continue
        Z = [z for z in range(1, 32) if not any((z & r).bit_count() % 2 for r in rows)]
        for y in Y:
            for z in Z:
                p = sum(z << (5 * i) for i in bits(y))
                if any((p & d).bit_count() % 2 for d in D):
                    continue
                u = sum(p << (25 * i) for i in bits(x))
                yield (u << 1) | (((phi & u).bit_count() // 2) % 2)


# F4 arithmetic and coefficient transformations
g4 = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
G4 = [
    (a, b, c, d) for a, b, c, d in product(range(4), repeat=4) if g4[a][d] != g4[b][c]
]


def change(M, A, B):
    out = [0] * 4
    for i, j, k, l in product(range(2), repeat=4):
        t = B[2 * l + j]
        out[2 * i + j] ^= g4[A[2 * k + i]][g4[M[2 * k + l]][g4[t][t]]]
    return tuple(out)


def gov(A, B, C):
    v = []
    for i, j, k in product(range(2), repeat=3):
        for h in (1, 2):
            r = 0
            for u, w, t in product(range(2), repeat=3):
                c = g4[h][g4[A[2 * i + u]][g4[B[2 * j + w]][C[2 * k + t]]]]
                r |= c << (8 * u + 4 * w + 2 * t)
            v.append(r)
    return span(v[:8]), span(v[8:])


def forms3():
    pr = (1, 0, 0, 0)
    qr = (0, 0, 0, 1)
    ii = (1, 0, 0, 1)
    tb = []
    for v in range(16):
        h = 0
        for i, j, k in product(range(4), repeat=3):
            if 8 * (i // 2) + 4 * (j // 2) + 2 * (k // 2) != v & 14:
                continue
            t = g4[1 << (v % 2)][g4[1 << (i % 2)][g4[1 << (j % 2)][1 << (k % 2)]]]
            h |= (t >> 1) << (25 * i + 5 * j + k)
        tb.append(h)
    pure = span(tb)
    for case, (M, N) in enumerate([(ii, ii), (pr, ii), (pr, pr), (pr, qr)]):
        base = 0
        for i, j in product(range(4), repeat=2):
            for H, b in ((M, 25 * i + 5 * j + 4), (N, 25 * i + 20 + j)):
                t = g4[H[2 * (i // 2) + j // 2]][
                    g4[1 << (i % 2)][g4[1 << (j % 2)][1 << (j % 2)]]
                ]
                base |= (t >> 1) << b
        gens = []
        for A in G4:
            Y = [B for B in G4 if change(M, A, B) == M]
            Z = [B for B in G4 if change(N, A, B) == N]
            if Y and Z:
                gens.append(gov(A, Y[0], Z[0]))
                if A == ii:
                    gens.extend(gov(A, B, ii) for B in Y)
                    gens.extend(gov(A, ii, C) for C in Z)
        seen = bytearray(65536)
        for r in range(65536):
            if seen[r]:
                continue
            seen[r] = 1
            todo = [r]
            while todo:
                x = todo.pop()
                for lo, hi in gens:
                    u = lo[x & 255] ^ hi[x >> 8]
                    if not seen[u]:
                        seen[u] = 1
                        todo.append(u)
            yield case, base | pure[r]


def relations(phi):
    U = list(sing5(phi))
    B = {}
    rel = []
    for i, u in enumerate(U):
        w = 1 << i
        while u and u.bit_length() in B:
            a, b = B[u.bit_length()]
            u ^= a
            w ^= b
        if u > 1:
            B[u.bit_length()] = u, w
        else:
            rel.append((u, w))
    return U, rel


def cyclic5():
    count = terms = nullity = 0
    hits = []
    for phi in c5forms():
        U, rel = relations(phi)
        count += 1
        terms += len(U)
        nullity += len(rel)
        if any(v for v, w in rel):
            need(len(U) == 36 and rel == [(1, (1 << 36) - 1)], "C5 relation")
            check36(phi, U)
            hits.append(phi)
    need((count, terms, nullity, len(hits)) == (49804, 620652, 324222, 4), "C5 counts")
    return count, terms, nullity, tuple(hits)


def check36(phi, U):
    triples = []
    for u in U:
        u >>= 1
        start = (u & -u).bit_length() - 1
        z = (u >> (start // 5 * 5)) & 31
        p = (u >> (start // 25 * 25)) & 33554431
        y = sum(1 << j for j in range(5) if p >> (5 * j) & 31)
        x = sum(1 << j for j in range(5) if u >> (25 * j) & 33554431)
        triples.append((x, y, z))
        need(pair(x, pair(y, z, 5), 25) == u, "decode")
    need(
        all(
            len(basis(pair(v[i], v[j], 5) for v in triples)) == 20
            for i, j in combinations(range(3), 2)
        ),
        "C5 pair ranks",
    )
    totals = [sum((u >> (j + 1)) & 1 for u in U) for j in range(125)]
    need(all(t % 2 == 0 for t in totals), "C5 cancellation")
    carry = sum((t // 2 % 2) << j for j, t in enumerate(totals))
    T = {}
    for v in triples:
        for i in range(3):
            for e in units(5):
                x, y, z = v[:i] + (e,) + v[i + 1 :]
                t = pair(x, pair(y, z, 5), 25)
                need((phi & t).bit_count() % 2 == 0, "C5 derivative")
                q = red(t, T)
                if q:
                    T[q.bit_length()] = q
    need(
        len(T) == 124 and red(carry, T) and (phi & carry).bit_count() % 2 == 1,
        "C5 detection",
    )


def cyclic3():
    ct = [0] * 4
    for case, phi in forms3():
        ct[case] += 1
        U, rel = relations(phi)
        need(not any(v for v, w in rel), "C3")
    need(ct == [1168, 518, 88, 206], "C3 counts")
    return tuple(ct)


BINARY = [(4, 4, r) for r in range(7, 12)] + [
    (4, 5, 8),
    (4, 5, 9),
    (4, 5, 10),
    (5, 5, 9),
    (5, 5, 10),
    (4, 6, 9),
]
TERNARY = {
    (3, 3, 5): (7, 105, 82, 0),
    (3, 3, 6): (14, 1085, 1943, 21),
    (3, 4, 6): (18, 620, 808, 0),
    (3, 4, 7): (34, 17710, 61510, 2677),
    (3, 5, 7): (38, 3297, 5367, 24),
    (4, 4, 7): (49, 17710, 8813, 123),
}


def other(key):
    if key == "C5":
        return cyclic5()
    if key == "C3":
        return cyclic3()
    if isinstance(key, int):
        return cube(key)
    ans = count3(*key)
    need(ans == TERNARY[key], (key, ans))
    return ans


def main():
    thin()
    print("Ternary length, tangent rank, pairing", *witness3())
    print("Seven-row ternary stresses tested", plane3())
    jobs = []
    lists = Counter()
    for key in BINARY:
        for args in data(*key):
            p = args[3]
            if key == (4, 4, 11) and p[0] == 1:
                continue
            lists[key] += len(args[4])
            k = 1
            if key in ((4, 5, 10), (5, 5, 10), (4, 4, 11)):
                k = {10: 24, 9: 14, 8: 6, 7: 3}.get(len(p), 1)
            for i in range(k):
                jobs.append((args, i, k))
    jobs.sort(key=lambda x: -len(x[0][3]))
    results = {key: [0] * 4 for key in BINARY}
    with mp.get_context(
        "fork" if "fork" in mp.get_all_start_methods() else "spawn"
    ).Pool(min(11, os.cpu_count() or 1)) as pool:
        extras = {key: pool.apply_async(other, (key,)) for key in ["C5", (3, 4, 7), 2]}
        it = pool.imap_unordered(task, jobs)
        for key in ["C3", 1, 3, *TERNARY]:
            if key not in extras:
                extras[key] = pool.apply_async(other, (key,))
        for a, n, r, p, *counts in it:
            row = results[a, n, r]
            for i, x in enumerate(counts):
                row[i] += x
        for key in BINARY:
            print(
                "F2 pair",
                *key,
                "lists pairs removed fixed adjusted",
                lists[key],
                *results[key],
                flush=True,
            )
        for t, expected in enumerate(
            [(12, 618, 38447, 5754), (25, 6809, 175362, 895), (16, 2035, 482, 0)], 1
        ):
            ans = extras[t].get()
            need(ans == expected, ("cube", t, ans))
            print("F2 cube flag", t, *ans)
        for key in TERNARY:
            print("F3 pair", *key, "left right fixed adjusted", *extras[key].get())
        print("C3 representatives", *extras["C3"].get())
        print("C5 representatives, columns, nullity, hits", *extras["C5"].get())
    print("PASS 16 <= L2 <= 28, 12 <= L3 <= 32")


if __name__ == "__main__":
    main()
