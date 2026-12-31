#!/usr/bin/env python3
"""Independent integer and rational certificates for ASTRA96_FULL_PROOFS.md."""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, pairwise, product
from math import gcd, lcm


def need(ok, tag):
    if not ok:
        raise ValueError(tag)


def bits(x):
    while x:
        a = x & -x
        yield a.bit_length() - 1
        x ^= a


def cols(x):
    return [1 << i for i in range(x)]


def first(r):
    # normalized leading basis. traverse equivalent normalized forms
    seen = set()
    for other in combinations_with_replacement(range(1, 16), r - 4):
        if other in seen:
            continue
        todo = [other]
        seen.add(other)
        while todo:
            w = todo.pop()
            for i in range(4):
                p = 1 << i
                q = 1 << ((i + 1) % 4)
                for a in [p ^ q] + [x ^ p for x in w if x & p and x != p]:
                    v = tuple(
                        sorted(
                            y
                            ^ (
                                a
                                if (bool(y & p) ^ bool(y & q) if a == p ^ q else y & p)
                                else 0
                            )
                            for y in w
                        )
                    )
                    if a != p ^ q:
                        vs = list(v)
                        vs.remove(p)
                        vs.append(a ^ p)
                        v = tuple(sorted(vs))
                    if v not in seen:
                        todo.append(v)
                        seen.add(v)
        yield cols(4) + list(other)


def echelon(r):
    def rec(v, d):
        if len(v) == r:
            if d == 4:
                yield v
            return
        if d < 4:
            yield from rec(v + [1 << d], d + 1)
        if r - len(v) > 4 - d:
            for i in range(1, 1 << d):
                yield from rec(v + [i], d)

    yield from rec([], 0)


def masks(Y):
    return [sum(1 << i for i, y in enumerate(Y) if y & p) for p in cols(4)]


def candidates(r):
    # wh[s] is the bitset of right-factor lists whose sum on s is zero.
    # Every list is indexed once, in order of its first independent columns.
    Z = list(echelon(r))
    wh = [bytearray((len(Z) + 7) // 8) for i in range(1 << r)]
    for j, z in enumerate(Z):
        K = [0]
        D = {}
        for i, v in enumerate(z):
            u = 1 << i
            while v and v.bit_length() in D:
                t, b = D[v.bit_length()]
                v ^= t
                u ^= b
            if v:
                D[v.bit_length()] = v, u
            else:
                K += [x ^ u for x in K]
        for s in K:
            wh[s][j // 8] |= 1 << (j % 8)
    wh = [int.from_bytes(a, "little") for a in wh]
    left = list(first(r))
    need((len(left), len(Z)) == {7: (27, 7870), 8: (63, 122861)}[r], "factor lists")
    print("bases", r, len(Z), len(left), flush=True)
    for y in left:
        Y = masks(y)
        ok = wh[0]
        subsets = []
        for s in range(1, 1 << r):
            if not s & (s - 1):
                continue
            V = [s & t for t in Y]
            dep = wh[0]
            for u in V:
                dep &= wh[u]
            ok &= ~dep
            pure = 0
            for i, u in enumerate(V):
                if u:
                    a = wh[0]
                    for j, v in enumerate(V):
                        if j < i:
                            a &= wh[v]
                        if j > i:
                            a &= wh[v] | wh[v ^ u]
                    pure |= a
            # A smaller first factor would improve the chosen basis.
            top = max(y[i] for i in bits(s))
            smaller = 0
            equal = wh[0]
            for i in range(3, -1, -1):
                zeros = wh[V[i]]
                if top >> i & 1:
                    smaller |= equal & zeros
                    equal &= ~zeros
                else:
                    equal &= zeros
            ok &= ~(pure & smaller)
            subsets.append((s, pure ^ dep))
        # Connectivity by simultaneous propagation for all right-factor lists.
        live = [ok] + [0] * (r - 1)
        for _ in range(r - 1):
            old = live[:]
            for s, pure in subsets:
                ix = list(bits(s))
                z = 0
                for i in ix:
                    z |= live[i]
                z &= pure
                if z:
                    for i in ix:
                        live[i] |= z
            if old == live:
                break
        for x in live:
            ok &= x
        ties = [(i, j) for i, j in combinations(range(r), 2) if y[i] == y[j]]
        for j in bits(ok):
            z = Z[j]
            if all(
                a < b and a < (a ^ b) and b < (a ^ b)
                for i, h in ties
                for a, b in [(z[i], z[h])]
            ):
                yield y, z


def reduce2(x, B):
    while x and x.bit_length() in B:
        x ^= B[x.bit_length()]
    return x


def basis(L):
    b = {}
    for w in L:
        w = reduce2(w, b)
        if w:
            b[w.bit_length()] = w
    return b


def mul(x, y):
    return sum(y << (4 * i) for i in bits(x))


pure = {mul(x, y): (x, y) for x, y in product(range(1, 16), repeat=2)}
tang = {
    w: [mul(x, t) for t in cols(4)] + [mul(t, y) for t in cols(4)]
    for w, (x, y) in pure.items()
}


def lift(y, z):
    # k is bit one of the entrywise integer sum, w is bit zero.
    # First try zero basis correction. Retain every nonvacuous constraint.
    L = [mul(i, j) for i, j in zip(y, z)]
    sums = [(0, 0)]
    checks = []
    failed = False
    for i, t in enumerate(L):
        for s in range(1 << i):
            w, k = sums[s]
            k ^= w & t
            w ^= t
            sums.append((w, k))
            if not s or w not in pure:
                continue
            B = basis(L + tang[w])
            if len(B) == 16:
                continue
            if not failed and k and reduce2(k, B):
                failed = True
            checks.append((s | (1 << i), B, k))
    if not failed:
        return 0
    eq = {}
    for s, B, k in checks:
        # reduce linear combinations into complement
        vec = [1 << j for j in range(16)]
        for j in sorted(B):
            vec[j - 1] = xor(vec[i] for i in bits(B[j] ^ (1 << (j - 1))))
        rows = [0] * 16

        def put(t, m, vec=vec, rows=rows):
            for h in bits(xor(vec[j] for j in bits(t))):
                rows[h] |= m

        put(k, 1)
        for h in bits(s):
            for j, u in enumerate(tang[L[h]]):
                put(u, 2 << (8 * h + j))
        for a in rows:
            a = reduce2(a, eq)
            if a:
                eq[a.bit_length()] = a
    need(1 not in eq, (y, z))
    return 1


def xor(A):
    t = 0
    for x in A:
        t ^= x
    return t


def low():
    for r, counts in [(7, (1073, 17)), (8, (35752, 1971))]:
        ct = Counter(lift(y, z) for y, z in candidates(r))
        need((ct[0], ct[1]) == counts, "lift census")
        print("4x4 rank", r, "connected", sum(counts), "fixed basis / adjusted", counts)
    # Reed-Muller description of a coefficient of M(x)
    pts = range(1, 8)
    kernel = {s for s in range(128) if xor(j for j in pts if s >> (j - 1) & 1) == 0}
    affine = {
        sum((((x & b).bit_count() + a) % 2) << (x - 1) for x in pts)
        for b in range(8)
        for a in range(2)
    }
    need(kernel == affine and len(kernel) == 16, "affine functions")
    inc = [[j for j in pts if (x & j).bit_count() % 2 == 0] for x in pts]
    good = [
        s
        for s in range(128)
        if all(not xor(j for j in line if s >> (j - 1) & 1) for line in inc)
    ]
    need(good == [0, 127], "trace propagation")
    need(
        sum((x & j).bit_count() // 2 for x, line in zip(pts, inc) for j in line) == 9,
        "incidence sum",
    )
    dualbases = 0
    for Y in product(pts, repeat=3):
        if len(basis(Y)) < 3:
            continue
        Z = [
            next(
                z
                for z in pts
                if all((y & z).bit_count() % 2 == (i == k) for k, y in enumerate(Y))
            )
            for i in range(3)
        ]
        need(
            any(
                xor(j for i, j in enumerate(inc[0]) if (y & z) >> i & 1)
                for y, z in zip(Y, Z)
            ),
            "three summands",
        )
        dualbases += 1
    need(dualbases == 168, "dual bases")
    print(
        "thin-mode checks",
        len(affine),
        "affine patterns, trace masks",
        good,
        "dual bases",
        dualbases,
    )
    print("binary lower bound 13, minimum with a three-dimensional factor 28")


def pair(a, b, n):
    return sum(b << (i * n) for i in bits(a))


def triple(v, shape):
    x, y, z = v
    return pair(x, pair(y, z, shape[2]), shape[1] * shape[2])


def replace(v, i, t):
    return v[:i] + (t,) + v[i + 1 :]


def dependencies(L):
    D = {}
    for i, v in enumerate(L):
        s = 1 << i
        while v and v.bit_length() in D:
            w, u = D[v.bit_length()]
            v ^= w
            s ^= u
        if v:
            D[v.bit_length()] = v, s
        else:
            yield s


def fano():
    pts = range(1, 8)
    U = []
    for x in pts:
        line = [1 << (j - 1) for j in pts if not (x & j).bit_count() % 2]
        m = sum(line)
        U.extend([(x, m, m)] + [(x, j, m ^ j) for j in line])
    need(len(U) == 28, "Fano length")
    size = len(U)

    def dual(d):
        return sum(1 << ((i * d + z - 1) * 7 + z - 1) for z in pts for i in bits(z))

    def verify(U, shape):
        w = k = 0
        for v in U:
            t = triple(v, shape)
            k ^= w & t
            w ^= t
        lam = dual(shape[1])
        need(w == 0 and (lam & k).bit_count() % 2 == 1, "carry")
        B = basis(
            triple(replace(v, i, e), shape)
            for v in U
            for i, d in enumerate(shape)
            for e in cols(d)
        )
        need(
            all((lam & t).bit_count() % 2 == 0 for t in B.values()) and reduce2(k, B),
            "annihilator",
        )
        return k, len(B)

    k, r = verify(U, (3, 7, 7))
    need((r, k.bit_count()) == (146, 90), "small fiber")
    print("Fano 3x7x7 rank", r, "pairing 1, CP ceiling 21, unions full")
    # Extend the seven Y rows inside ker(XZ), retaining their order.
    rows = [sum(1 << j for j, (_, y, _) in enumerate(U) if e & y) for e in cols(7)]
    for w in dependencies(pair(x, z, 7) for x, y, z in U):
        if reduce2(w, basis(rows)):
            rows.append(w)
    U = [
        (x, sum(1 << j for j, u in enumerate(rows) if (u >> i) & 1), z)
        for i, (x, y, z) in enumerate(U)
    ]
    dims = (3, 14, 7)
    need(
        len(rows) == 14 and tuple(len(basis(v)) for v in zip(*U)) == dims, "saturation"
    )
    k, r = verify(U, dims)
    need((r, k.bit_count()) == (293, 145), "extended core")
    print("extended Fano", dims, "core tangent rank", r, "carry weight", k.bit_count())
    W = []
    for i, d in enumerate(dims):
        j, h = [j for j in range(3) if j != i]
        B = basis(pair(v[j], v[h], dims[h]) for v in U)
        need(len(B) == size - d, "pair rank")
        W.append(list(B.values()))
    # Every cancelling tuple with this triple of pair spaces is forced.
    for i, j, expected in ((0, 2, 6), (2, 0, 2)):
        smallest = min(
            len(basis(v[j] for v in U if (v[i] & q).bit_count() % 2))
            for q in range(1, 1 << dims[i])
        )
        need(smallest == expected, "minimum contraction dimension")
    # Enumerate the possible Y factors for each nonzero Z by linear intersection.
    feasible = set()
    pairs = 0
    for z in range(1, 128):
        columns = [pair(y, z, 7) for y in cols(14)]
        choices = [0]
        for w in dependencies(columns + W[0]):
            u = w & ((1 << 14) - 1)
            need(u != 0, "pair basis")
            choices += [t ^ u for t in choices]
        for y in choices[1:]:
            pairs += 1
            for x in pts:
                if not reduce2(pair(x, z, 7), basis(W[1])) and not reduce2(
                    pair(x, y, 14), basis(W[2])
                ):
                    feasible.add((x, y, z))
    need(pairs == 29 and feasible == set(U) and len(feasible) == 28, "pair recovery")
    print("rank-one YZ products", pairs, "compatible nonzero triples", len(feasible))
    # E is represented by a bit per coordinate. Marker slices use the pivot rows.
    big = (size,) * 3
    E = xor(
        triple(tuple(1 << a for a in (p // 98, p // 7 % 14, p % 7)), big)
        for p in bits(k)
    )
    for i, B in enumerate(W):
        j, h = [j for j in range(3) if j != i]
        for a, w in enumerate(B, dims[i]):
            for p in bits(w):
                v = [0] * 3
                v[i] = 1 << a
                v[j] = 1 << (p // dims[h])
                v[h] = 1 << (p % dims[h])
                E ^= triple(v, big)
    # Recover all three slice spaces by flattening the constructed tensor.
    S = [[0] * size for _ in big]
    for p in bits(E):
        v = (p // (size * size), p // size % size, p % size)
        for i in range(3):
            a, b = v[:i] + v[i + 1 :]
            S[i][v[i]] ^= 1 << (a * size + b)
    for i, L in enumerate(S):
        d = dims[i]
        j, h = [j for j in range(3) if j != i]
        need(len(basis(L)) == size, "full flattening")
        for a, b in [(True, False), (False, True)]:
            mask = sum(
                1 << (u * size + v)
                for u, v in product(range(size), repeat=2)
                if (u >= dims[j]) == a and (v >= dims[h]) == b
            )
            need(
                len(basis(w & mask for w in L[:d])) == d
                and all(not w & mask for w in L[d:]),
                "cross-block injection",
            )
        mask = sum(
            1 << (u * size + v)
            for u in range(dims[j], size)
            for v in range(dims[h], size)
        )
        need(not any(w & mask for w in L), "marker corner")
        need(
            L[d:]
            == [
                sum(1 << ((p // dims[h]) * size + p % dims[h]) for p in bits(w))
                for w in W[i]
            ],
            "marker basis",
        )
    # Verify membership by explicit integer lifts and the full separating hyperplane.
    total = carry = 0
    for v in U:
        t = triple(v, big)
        carry ^= total & t
        total ^= t
    need(total == 0, "lift cancellation")
    for i in range(3):
        j, h = [j for j in range(3) if j != i]
        D = {}
        for v in U:
            t = pair(v[j], v[h], dims[h])
            w = triple(replace(v, i, 1), big)
            while t and t.bit_length() in D:
                f, g = D[t.bit_length()]
                t ^= f
                w ^= g
            if t:
                D[t.bit_length()] = t, w
        for a, (t, w) in enumerate(D.values(), dims[i]):
            carry ^= w << (a * size ** (2 - i))
    need(carry == E and E.bit_count() == 541, "Witt target")
    lam = sum(1 << ((i * size + z - 1) * size + z - 1) for z in pts for i in bits(z))
    need(
        (lam & E).bit_count() % 2
        and all(
            (lam & triple(replace(v, i, e), big)).bit_count() % 2 == 0
            for v in U
            for i in range(3)
            for e in cols(size)
        ),
        "global separator",
    )
    marker = E ^ xor(
        triple(tuple(1 << a for a in (p // 98, p // 7 % 14, p % 7)), big)
        for p in bits(k)
    )
    need(
        (marker & lam).bit_count() % 2 == 0 and marker.bit_count() == 396, "degree only"
    )
    print(
        "global 28^3 ranks 28 28 28, marker dimensions",
        *[len(b) for b in W],
        "Witt-only / degree-only weights",
        E.bit_count(),
        marker.bit_count(),
    )


M = {
    ("", 0): 1,
    ("222", 1): F(273, 5402),
    ("2222", 0): F(-1061, 97236),
    ("22222", 0): F(-5873, 3068336),
    ("22224", 2): F(80701, 27615024),
    ("222222", 2): F(817891, 322175280),
    ("222222", 0): F(41189, 241631460),
    ("22244", 3): F(-19, 10000),
    ("44444", 10): 0,
    ("222244", 0): F(11, 25000),
    ("222224", 1): F(-100019053, 201359550000),
    ("222244", 2): F(-11222387, 604078650000),
    ("222444", 4): F(27, 100000),
    ("224444", 6): F(-1, 8000),
    ("244444", 7): 0,
    ("444444", 8): 0,
}


def fw(a):
    w = 1
    while w < len(a):
        for i in range(0, len(a), 2 * w):
            for j in range(i, i + w):
                a[j], a[j + w] = a[j] + a[j + w], a[j] - a[j + w]
        w *= 2
    return a


def graph(n, mask):
    adj = [0] * n
    for j, (i, k) in enumerate(combinations(range(1, n), 2)):
        if mask >> j & 1:
            adj[i] |= 1 << k
            adj[k] |= 1 << i
    for i in range(1, n):
        if adj[i].bit_count() % 2:
            adj[i] |= 1
            adj[0] |= 1 << i
    return adj


def key(adj):
    return (
        "".join(sorted(str(x.bit_count()) for x in adj if x)),
        sum(
            (a & b).bit_count()
            for i, a in enumerate(adj)
            for j, b in enumerate(adj)
            if a >> j & 1
        )
        // 6,
    )


def walk(a, *p):
    b = a + [0] * (max(p) + 1 - len(a))
    for i, j in pairwise(p):
        if i == j:
            return None
        b[i] ^= 1 << j
        b[j] ^= 1 << i
    return b


def cubic():
    out = {}
    for m in range(64):
        for j in range(5):
            a = walk(graph(5, m), 0, j) if j else graph(5, m)
            c = Counter()
            for k in range(6):
                for l in range(6 + (k == 5)):
                    if k == 5 and l == 5:
                        continue
                    b = walk(a, 0, k, l, j)
                    if b:
                        c[key(b)] += (70 if k == 5 or l == 5 else 1) * (
                            69 if l == 6 else 1
                        )
                b = walk(a, 0, k, j)
                if b:
                    c[key(b)] -= 14 * (70 if k == 5 else 1)
            if j:
                c[key(walk(a, 0, j))] -= 38
            else:
                c[key(a)] += 763
            d = sum(M.get(r, 0) * t for r, t in c.items())
            unknown = [r for r in c if r not in M]
            if unknown:
                need(len(unknown) == 1 and c[unknown[0]] == 4830, "unique new moment")
                (r,) = unknown
                out.setdefault(r, set()).add(F(-d, c[r]))
            else:
                need(not d, "old cubic")
    return out


def law(n, marked):
    coeff = []
    for i in range(1 << ((n - 1) * (n - 2) // 2)):
        a = graph(n, i)
        u = key(a)
        v = M.get(u, 0)
        if marked and u == ("444444", 8) and all(a[:6]):
            v += F(1, 10**6)
        coeff.append(v)
    d = lcm(*(x.denominator for x in coeff))
    w = fw([int(d * x) for x in coeff])
    need(min(w) > 0 and sum(w) == len(w) * d, "law positivity")
    return [F(x, d * len(w)) for x in w]


@lru_cache(None)
def matrices(n):
    out = []
    for mask in range(1 << ((n - 1) * (n - 2) // 2)):
        H = [[int(i != j) for i in range(n)] for j in range(n)]
        for p, (i, j) in enumerate(combinations(range(1, n), 2)):
            if mask >> p & 1:
                H[i][j] = H[j][i] = -1
        out.append(tuple(map(tuple, H)))
    return out


def add(H, u):
    return tuple(r + (v,) for r, v in zip(H, u)) + (u + (0,),)


@lru_cache(None)
def types(n):
    return [(1,) + x for x in product((1, -1), repeat=n - 1)]


@lru_cache(None)
def index(H):
    return sum(
        1 << j
        for j, (i, k) in enumerate(combinations(range(1, len(H)), 2))
        if H[i][k] < 0
    )


P = {}


def prob(H, m=False):
    return P[len(H), m and len(H) >= 6][index(H)]


def moment(H, i, j, m=False):
    n = len(H)
    w = prob(H, m)
    t = w * sum(x * y for x, y in zip(H[i], H[j])) + (75 - n) * sum(
        prob(add(H, u), m) * u[i] * u[j] for u in types(n)
    )
    return (w * (i == j), w * H[i][j], t)


def block(n, m, f):
    return [[f(i, j) for j in range(m)] for i in range(n)]


def psd(A):
    # Gaussian elimination with positive row scalings of each Schur complement.
    need(A == [list(r) for r in zip(*A)], "symmetric")
    d = lcm(*(x.denominator for r in A for x in r))
    A = [[int(d * x) for x in r] for r in A]
    rank = 0
    for k in range(len(A)):
        p = A[k][k]
        if p == 0:
            need(not any(A[k][k:]), "null row")
            continue
        need(p > 0, ("negative pivot", len(A), k))
        rank += 1
        for i in range(k + 1, len(A)):
            q = A[i][k]
            row = [p * x - q * y for x, y in zip(A[i][k + 1 :], A[k][k + 1 :])]
            g = gcd(*row) or 1
            A[i][k + 1 :] = [x // g for x in row]
    return rank


def verify_blocks(W):
    n = len(W)
    P = block(
        n, n, lambda i, j: F(W[i][j][2] - 21 * W[i][j][1] + 109 * W[i][j][0], 305)
    )
    A = block(n, n, lambda i, j: W[i][j][0] - P[i][j])
    B = block(n, n, lambda i, j: 2 * W[i][j][1] - 21 * W[i][j][0] + 35 * P[i][j])
    return psd(P), psd(
        [a + b for a, b in zip(A, B)] + [b + [5 * x for x in a] for a, b in zip(A, B)]
    )


def scale(t, w):
    return tuple(t * x for x in w)


def plus(*args):
    return tuple(map(sum, zip(*args)))


def proj4(H):
    T = types(4)
    J = block(4, 4, lambda i, j: moment(H, i, j))
    K = block(4, 8, lambda i, j: moment(add(H, T[j]), i, 4))
    U = block(8, 8, lambda i, j: moment(add(H, T[i]), 4, 4) if i == j else (0, 0, 0))

    def outside(m):
        return block(
            8,
            8,
            lambda i, j: plus(
                *(moment(add(add(H, T[i]), T[j] + (s,)), 4, 5, m) for s in (1, -1))
            ),
        )

    V = outside(False)
    C = outside(True)
    for R in (J, U, V, C):
        need(R == list(map(list, zip(*R))), "symmetric moment")
    need(V != C, "mark visible")

    def contrast(B):
        return verify_blocks(
            block(8, 8, lambda i, j: plus(U[i][j], scale(-1, B[i][j])))
        )

    def constant(groups):
        labels = [(g, t) for g in range(len(groups)) for t in range(8)]

        def entry(i, j):
            if i > j:
                return entry(j, i)
            if j < 4:
                return J[i][j]
            b, v = labels[j - 4]
            nb = groups[b]
            if i < 4:
                return scale(nb, K[i][v])
            a, u = labels[i - 4]
            na = groups[a]
            if a != b:
                return scale(na * nb, V[u][v])
            W = C if na == 2 else V
            return scale(na, plus(U[u][v], scale(na - 1, W[u][v])))

        n = 4 + len(labels)
        return verify_blocks(block(n, n, entry))

    return contrast(V), constant([71]), contrast(C), constant([2, 69])


def anchor():
    D = cubic()
    need(len(D) == 15 and all(len(s) == 1 for s in D.values()), "cubic compatibility")
    M.update({k: min(s) for k, s in D.items()})
    print("five-anchor cubic new moments", len(D))
    M["6666666", 35] = F(-1, 1000)
    for m in (False, True):
        for n in range(4 + 2 * m, 8):
            P[n, m] = law(n, m)
            if n >= 5:
                for H in matrices(n - 1):
                    need(
                        sum(prob(add(H, u), m) for u in types(n - 1)) == prob(H, m),
                        "marginal",
                    )
        print("marked" if m else "ordinary", "seven-label min", min(P[7, m]))
    ranks = Counter(proj4(H) for H in matrices(4))
    need(ranks == {((8, 16), (8, 16), (8, 16), (16, 32)): 8}, "projector ranks")
    print("projector ranks", dict(ranks))
    tr = 75 * 74 * 73 * M["222", 1]
    need(tr == 20475 and tr % 4 != 405150 % 4, "formal trace")
    print("formal cubic trace", tr, "residue", tr % 4, "Seidel residue", 405150 % 4)


if __name__ == "__main__":
    anchor()
    fano()
    low()
    print("PASS")
