#!/usr/bin/env python3
"""Integer certificates for the Opus113 binary Witt carry report. Python 3.10+."""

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


def rights(n, part, square):
    limit = part[0] - 1 if square and part[1] == 1 and part[0] <= 2 else None

    def visit(i, d, st, v):
        if i == len(part):
            if d == n:
                yield v
            return
        m = part[i]
        for t in range(max(0, n - d - sum(part[i + 1 :]), m - d), min(n - d, m) + 1):
            for b, fix in flags(d, st, m - t):
                new = v + b + units(d + t)[d:]
                if limit is not None and len(new) - len(set(new)) > limit:
                    continue
                if i + 1 == len(part):
                    yield new
                else:
                    yield from visit(i + 1, d + t, extend(fix, b, t), new)

    yield from visit(0, 0, ((0,),), ())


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
    return ok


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


def lift(a, n, y, z):
    T = tangents(a, n)
    L = [pair(x, w, n) for x, w in zip(y, z)]
    need(len(basis(L)) == len(L), "basis test")
    sums = [(0, 0)]
    checks = []
    fail = False
    for i, u in enumerate(L):
        for s in range(1 << i):
            w, k = sums[s]
            k ^= w & u
            w ^= u
            sums.append((w, k))
            if not s or w not in T:
                continue
            B = basis(L + T[w])
            if len(B) == a * n:
                continue
            if not fail and k and red(k, B):
                fail = True
            checks.append((s | 1 << i, k, B))
    need(sum(w in T for w, k in sums) >= len(L) + 4, "point count")
    if not fail:
        return 0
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


def census(a, n, r):
    orbits = {}
    groups = partition(a, n, r, orbits)
    pairs = fixed = adjusted = 0
    for p, g in groups.items():
        it = rights(n, p, a == n)
        rules = [(y, forbid(a, y, orbits)) for y in g]
        while R := list(islice(it, 65536)):
            wh = wh_table(r, n, R)
            pairs += len(g) * len(R)
            for y, bad in rules:
                ok = filter_masks(a, y, wh, 4, bad)
                for j in indices(ok):
                    if lift(a, n, y, R[j]):
                        adjusted += 1
                    else:
                        fixed += 1
    return sum(map(len, groups.values())), pairs, fixed, adjusted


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


# The diagonal order-seven search.


def rotate(x):
    return (x & 8) ^ ((x & 3) << 1) ^ (3 if x & 4 else 0)


def labels(x):
    return tuple(j for j in range(1, 16) if not (x & j).bit_count() % 2)


def diag():
    dual = {
        j: next(
            h
            for h in range(1, 16)
            if all(
                ((rotate(x) & h).bit_count() ^ (x & j).bit_count()) % 2 == 0
                for x in units(4)
            )
        )
        for j in range(1, 16)
    }
    seen = set()
    pool = set()
    for start in (1, 9):
        seq = []
        x = start
        line = labels(x)
        for _ in range(7):
            seen.add(x)
            rows = span(tuple(1 << (j - 1) for j in line))
            score = span(
                tuple(((x & j).bit_count() // 2 % 2) << i for i, j in enumerate(line))
            )
            seq.append((x, rows, score))
            x = rotate(x)
            line = tuple(dual[j] for j in line)
        need(x == start and line == labels(start), "order seven")
        for u in range(1, 128):
            for v in range(1, 128):
                if reduce_xor(labels(start)[i] for i in bits(u & v)):
                    continue
                w = q = 0
                for x, rows, score in seq:
                    w ^= pair(x, pair(rows[u], rows[v], 15), 225)
                    q ^= score[u & v].bit_count() % 2
                pool.add((w, q))
    # allow unrestricted filler at x=8 on labels 1..7
    mask = pair(8, pair(127, 127, 15), 225)
    keys = {((w & ~mask) << 1) | q for w, q in pool}
    need(seen == set(range(1, 16)) - {8}, "orbit cover")
    need((len(pool), len(keys)) == (5220, 5204), "diagonal keys")
    need(1 not in keys, "one orbit")
    need(not any(x ^ 1 in keys for x in keys), "two orbits")
    keylist = sorted(keys)
    for i, x in enumerate(keylist):
        need(not any((x ^ y ^ 1) in keys for y in keylist[:i]), "three orbits")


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


def main():
    thin()
    for a, n, r, expected in [
        (4, 4, 7, (26, 20657, 58, 0)),
        (4, 4, 8, (56, 284466, 938, 143)),
        (4, 4, 9, (109, 3505642, 7931, 1694)),
        (4, 4, 10, (200, 41432616, 64968, 15872)),
        (4, 5, 8, (62, 722327, 202, 6)),
        (4, 5, 9, (127, 21860961, 4545, 665)),
        (5, 5, 9, (162, 41860717, 1465, 163)),
        (4, 6, 9, (133, 9238078, 32219, 30)),
    ]:
        result = census(a, n, r)
        need(result == expected, (a, n, r, result))
        print("pair", a, n, r, "lists / pairs / fixed / adjusted", *result, flush=True)
    for t, expected in enumerate(
        [(12, 618, 38447, 5754), (25, 6809, 175362, 895), (16, 2035, 482, 0)], 1
    ):
        result = cube(t)
        need(result == expected, (t, result))
        print("cube", t, "pencils / nets / low span / solved", *result, flush=True)
    diag()
    print(
        "C7 diagonal: 5220 signatures, 5204 projected, no detection with <=3 moving orbits"
    )
    print("PASS: 15 <= L_2^* <= 28; no carry in 4 x 4 x 4 at any length")


if __name__ == "__main__":
    main()
