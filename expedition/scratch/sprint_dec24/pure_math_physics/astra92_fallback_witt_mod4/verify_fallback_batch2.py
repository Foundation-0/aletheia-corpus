#!/usr/bin/env python3
"""Independent exact checks for the batch 2 report. Standard library only."""

import json
import re
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, prod
from pathlib import Path


def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def words(counts, size):
    if not size:
        yield ()
        return
    for i, c in enumerate(counts):
        if c:
            counts[i] -= 1
            for t in words(counts, size - 1):
                yield (i,) + t
            counts[i] += 1


def butson(moduli):
    # Signed base 1024 in the integral basis 1,z,z^2,z^3. All comparisons
    # have coefficient differences <1024. No multiplication of packed values.
    n = prod(moduli)
    N = 2 * n + 1
    z = [1024**i for i in range(4)]
    for i in range(4, 12):
        z.append(z[i - 2] - z[i - 4])
    diff = [[z[a - b] for b in range(12)] for a in range(12)]
    G = list(product(*(range(q) for q in moduli)))
    I = range(n)
    plus = [
        [G.index(tuple((a + b) % q for a, b, q in zip(x, y, moduli))) for y in G]
        for x in G
    ]
    neg = [r.index(0) for r in plus]
    sub = [[r[k] for k in neg] for r in plus]
    shifts = [plus[i] for i in I if 0 < i <= neg[i]]
    # A homomorphism is specified by its values on cyclic generators.
    autos = []
    for images in product(I, repeat=len(moduli)):

        def evaluate(v):
            s = 0
            for a, j in zip(v, images):
                for _ in range(a):
                    s = plus[s][j]
            return s

        if any(
            evaluate([q * int(j == k) for k in range(len(moduli))])
            for j, q in enumerate(moduli)
        ):
            continue
        alpha = tuple(map(evaluate, G))
        if all(alpha[alpha[i]] == i for i in I):
            autos.append(alpha)
    # Within-K equations and sum. Translate EACH half to put one occurrence
    # of its rarest symbol at index 0. There is no need to break further ties.
    table = defaultdict(list)
    total = pairs = hits = 0
    for mult in combinations_with_replacement(range(12), n):
        s = sum(z[i] for i in mult)
        if (
            4 * sum(diff[a][b] for a in mult for b in mult)
            + 2 * (s + sum(z[-i] for i in mult))
            + 1
            != N
        ):
            continue
        c = [mult.count(i) for i in range(12)]
        total += factorial(n) // prod(factorial(m) for m in c)
        i = min(mult, key=c.__getitem__)
        c[i] -= 1
        for rem in words(c, n - 1):
            e = (i,) + rem
            D = [diff[a] for a in e]
            key = (s,) + tuple(sum(row[e[k]] for row, k in zip(D, r)) for r in shifts)
            for o in table.get(tuple(-1 - v for v in key), ()):
                pairs += 1
                # e+o*g. C C* has cross half R + (R*g)* stripped of g,
                # R=o*alpha(e^star) (convolution). Test every possible g^2.
                for alpha in autos:
                    R = [sum(diff[o[plus[j][alpha[k]]]][e[k]] for k in I) for j in I]
                    Rc = [sum(diff[e[k]][o[plus[j][alpha[k]]]] for k in I) for j in I]
                    for h in I:
                        if alpha[h] == h and all(
                            R[j] + Rc[sub[neg[alpha[j]]][h]] == -1 for j in I
                        ):
                            hits += 1
            table[key].append(e)
    print(
        "Butson",
        N,
        moduli,
        "pool",
        total,
        "involutions incl id",
        len(autos),
        "normalized pairs",
        pairs,
        "hits",
        hits,
        flush=True,
    )
    require(
        (len(autos), pairs, hits)
        == {
            (3,): (2, 4, 4),
            (7,): (2, 0, 0),
            (8,): (4, 624, 0),
            (4, 2): (6, 832, 0),
            (2, 2, 2): (22, 2688, 0),
        }[moduli],
        "normalized counts",
    )
    require(
        total == {7: 78, 15: 282240, 17: 2657032}[N] and (hits > 0) == (N == 7),
        "group cores",
    )


def cores():
    for moduli in [(3,), (7,), (8,), (4, 2), (2, 2, 2)]:
        butson(moduli)


ROOT = Path(__file__).resolve().parents[2]


def run_dir(v):
    (d,) = ROOT.glob(f"opus56_v{v}_*")
    return d


def reduce2(x, b):
    while x and x.bit_length() in b:
        x ^= b[x.bit_length()]
    return x


def basis2(rows):
    b = {}
    for x in rows:
        x = reduce2(x, b)
        if x:
            b[x.bit_length()] = x
    return b


def pmul(a, b):
    z = 0
    while b:
        if b & 1:
            z ^= a
        b >>= 1
        a <<= 1
    return z


def pdiv(a, b):
    require(b, "zero polynomial divisor")
    q = 0
    while a.bit_length() >= b.bit_length():
        e = a.bit_length() - b.bit_length()
        q ^= 1 << e
        a ^= b << e
    return q, a


def bezout(a, b):
    u, v = 1, 0
    while b:
        q, r = pdiv(a, b)
        a, b, u, v = b, r, v, u ^ pmul(q, v)
    return a, u


def short_inputs(p):
    # Minimum circular gap tuple up to rotation.
    for w in range(1, 5):
        count = 0
        for s in combinations(range(1, p), w - 1):
            t = (0,) + s + (p,)
            g = tuple(b - a for a, b in zip(t, t[1:]))
            if all(g < g[j:] + g[:j] for j in range(1, w)):
                count += 1
                yield (w, w, *(s + (p,) * (4 - w)))
        require(count * p == comb(p, w), "cyclic orbits")


def five_blocks(p, bound):
    path = run_dir(25).joinpath("deliverable", "results")
    data = json.loads(path.joinpath("witness_codes.json").read_text())[str(p)]
    A = list(map(dict, data["A"]))
    h = data["h"]
    require(len(h) == 10 and all(h[j] == h[j ^ 1] for j in range(10)), "pair offsets")
    X = [
        sum(1 << (j * p + (r + t) % p) for j, t in a.items())
        for a in A
        for r in range(p)
    ]
    Z = [
        sum(1 << ((j ^ 1) * p + (h[j] - t - r) % p) for j, t in a.items())
        for a in A
        for r in range(p)
    ]
    B = basis2(Z)
    require(
        len(B) == len(basis2(X)) == 4 * p
        and all(not ((x & z).bit_count() & 1) for x in X for z in Z),
        "CSS checks",
    )
    for f, w in [("full", 19), ("s5", 24)] if p == 61 else [("s5", 36)]:
        (line,) = [
            s
            for s in path.joinpath(f"isd_P{p}_Z_{f}.txt").read_text().splitlines()
            if s.startswith("WITNESS ")
        ]
        a = list(map(int, line.split()[1:]))
        v = sum(1 << j for j in a)
        require(
            len(a) == v.bit_count() == w
            and v.bit_length() <= 10 * p
            and len({j // p for j in a}) == (10 if f == "full" else 5)
            and all((v & x).bit_count() % 2 == 0 for x in X)
            and reduce2(v, B),
            "logical",
        )
    phi = (1 << p) - 1
    minors = {}
    hist = Counter()
    for cols in combinations(range(10), 4):
        m = 0
        for s in permutations(cols):
            if all(j in a for j, a in zip(s, A)):
                m ^= 1 << (-sum(a[j] for j, a in zip(s, A)) % p)
        d = bezout(m, phi)[0]
        q = pdiv(phi, d)[0]
        require(pmul(q, d) == phi, "factor")
        one, u = bezout(m, q)
        require(one == 1, "inverse")
        kernel = [pmul(q, i) for i in range(1 << (d.bit_length() - 1))]
        require(
            all(min(x.bit_count(), p - x.bit_count()) > bound for x in kernel[1:]),
            "4 blocks",
        )
        hist[d.bit_length() - 1] += 1
        minors[cols] = (m, d, q, u, kernel)
    require(hist == ({0: 210} if p == 61 else {0: 179, 7: 31}), "minor histogram")
    require(5 * 5 > bound and 2 * bound < p, "pivot and complement bounds")
    inputs = list(short_inputs(p))
    by_d = {}
    for _, d, _, _, _ in minors.values():
        if d not in by_d:
            rem = [pdiv(1 << i, d)[1] for i in range(p)] + [0]
            by_d[d] = [
                row
                for row in inputs
                if rem[0] ^ rem[row[2]] ^ rem[row[3]] ^ rem[row[4]] == 0
            ]
    tested = 0
    for cols in combinations(range(10), 5):
        M = [minors[tuple(j for j in cols if j != i)] for i in cols]
        for t, (m, d, q, u, kernel) in enumerate(M):
            others = sorted(
                (r[0] for j, r in enumerate(M) if j != t), key=lambda a: bezout(a, d)[0]
            )
            require(bezout(others[0], d)[0] == 1, "coprime sibling")
            # Cramer gives m*y=a*x mod phi. Relax correlations between
            # the possible completions of the other four blocks.
            candidates = by_d[d]
            tested += len(candidates)
            for j, a in enumerate(others):
                R = pdiv(pmul(u, a), q)[1]
                sh = [((R << i) & phi) ^ (R >> (p - i)) for i in range(p)] + [0]
                keep = []
                for cost, w, b, c, e in candidates:
                    y = R ^ sh[b] ^ sh[c] ^ sh[e]
                    if d == 1:
                        k = y.bit_count()
                        best = min(k, p - k)
                    else:
                        best = p
                        for z in kernel:
                            k = (y ^ z).bit_count()
                            if min(k, p - k) >= w:
                                best = min(best, k, p - k)
                    if w <= best and cost + best + (3 - j) * w <= bound:
                        keep.append((cost + best, w, b, c, e))
                candidates = keep
                if not candidates:
                    break
            require(not candidates, ("shortening unresolved", cols, t, candidates[:3]))
    print(
        "CSS",
        p,
        "degrees",
        sorted(hist.items()),
        "pivot orbits after divisibility",
        tested,
        "no nonzero word on <=5 blocks through",
        bound,
        flush=True,
    )


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def outer(a, b, c):
    return [i * j * k for i in a for j in b for k in c]


def carry(p):
    if p == 2:
        normals = [x for x in product(range(2), repeat=3) if any(x)]
        rows = [(x, [int(dot(x, l) % 2 == 0) for l in normals]) for x in normals]
    else:
        normals = (
            [(1, 0, -i) for i in range(p)]
            + [(1, -1, -i) for i in range(p)]
            + [(0, 1, 0), (0, 1, -1)]
        )
        rows = []
        for i in range(p):
            a, b = [0] * len(normals), [0] * len(normals)
            a[i], a[p + i], a[-2] = 1, -1, -1
            b[i], b[p + (i - 1) % p], b[-1] = -1, 1, 1
            rows.extend([((i, 0, 1), a), ((i, 1, 1), b)])
        rows.extend(
            [
                ((0, 1, 0), [1] * p + [0] * (p + 2)),
                ((1, 1, 0), [0] * p + [-1] * p + [0, 0]),
            ]
        )
    m = len(normals)
    I = range(m)
    lam = [normals[j][i] * int(j == k) for i, j, k in product(range(3), I, I)]
    terms = []
    for x, a in rows:
        y = [int(t != 0) for t in a]
        terms.append((x, y, a))
        for j in I:
            if y[j]:
                terms.append(
                    (
                        x,
                        [int(k == j) for k in I],
                        [(-a[k] % p) * int(k != j) for k in I],
                    )
                )
    require(
        len(terms) == (28 if p == 2 else 10 * p + 2) and len(terms) >= 3 * m, "budget"
    )
    total = [0] * len(lam)
    tangent = []
    for x, y, z in terms:
        total = [a + b for a, b in zip(total, outer(x, y, z))]
        for mode, n in enumerate((3, m, m)):
            for k in range(n):
                v = [x, y, z]
                v[mode] = [int(i == k) for i in range(n)]
                u = outer(*v)
                require(dot(lam, u) % p == 0, "dual contraction")
                if p == 2:
                    tangent.append(sum((t & 1) << j for j, t in enumerate(u)))
    require(all(t % p == 0 for t in total), "cancellation")
    K = [t // p % p for t in total]
    require(dot(lam, K) % p == p - 1, "dual does not separate")
    if p == 2:
        b = basis2(tangent)
        require(
            len(b) == 146
            and sum(K) == 90
            and dot(lam, K) == 9
            and reduce2(sum(t << j for j, t in enumerate(K)), b),
            "binary fiber",
        )
    print(
        "carry", p, "shape", (3, m, m), "length", len(terms), "pairing", dot(lam, K) % p
    )


def gl(n, q):
    return prod(q**n - q**j for j in range(n))


def pencil_counts(q):
    # Enumerate EVERY possible partner of the identity, classify rational
    # eigenvalues, and incidence-count invertible directions.
    bad = Counter()
    for a, b, c, d, e, f, g, h, i in product(range(q), repeat=9):
        roots = []
        for r in range(q):
            x, y, z = a - r, e - r, i - r
            if (
                x * (y * z - f * h) - b * (d * z - f * g) + c * (d * h - y * g)
            ) % q == 0:
                roots.append(r)
        if not roots:
            bad["cubic"] += 1
        elif len(roots) == 1:
            (r,) = roots
            x, y, z = a - r, e - r, i - r
            if (x + y + z) % q or (x * y + x * z + y * z - b * d - c * g - f * h) % q:
                bad["quadratic"] += 1
            elif any(
                t % q
                for t in [
                    x * y - b * d,
                    x * f - c * d,
                    b * f - c * y,
                    x * h - b * g,
                    x * z - c * g,
                    b * z - c * h,
                    d * h - y * g,
                    d * z - f * g,
                    y * z - f * h,
                ]
            ):
                bad["chain"] += 1
    G = gl(3, q)
    counts = (
        bad["cubic"] * G,
        bad["quadratic"] * G * (q + 1) // q,
        bad["chain"] * G * (q + 1) // q,
    )
    require(
        counts
        == (
            G**2 * (q**3 - q) // (3 * (q**3 - 1)),
            G**2 * (q + 1) * (q * q - q) // (2 * (q - 1) * (q * q - 1)),
            G**2 * (q + 1) // ((q - 1) * q * q),
        ),
        "pencil formula",
    )
    require(sum(counts) == {2: 57456, 3: 161471232}[q], "pencil census")
    quad = sum(
        all(((a - r) * (d - r) - b * c) % q for r in range(q))
        for a, b, c, d in product(range(q), repeat=4)
    ) * gl(2, q)
    require(
        quad == gl(2, q) ** 2 * (q * q - q) // (2 * (q * q - 1)) == {2: 12, 3: 864}[q],
        "2-core",
    )
    print(
        "pencils",
        q,
        "excluded 222",
        quad,
        "excluded 233",
        counts,
        "reachable",
        q**18 - sum(counts),
    )


def span2(rows):
    S = [0]
    for v in basis2(rows).values():
        S += [x ^ v for x in S]
    return S


def binary_pencils():
    # Build all v31 branches directly, including zero and degenerate terms.
    dims = (2, 3, 3)

    def pure(v):
        a, b, c = v
        return sum(
            ((a >> i) & (b >> j) & (c >> k) & 1) << (9 * i + 3 * j + k)
            for i, j, k in product(range(2), range(3), range(3))
        )

    E = [[1 << i for i in range(n)] for n in dims]
    V = [range(1, 1 << n) for n in dims]
    R = {0}
    T = set()
    C = set()
    for v in product(*V):
        R.add(pure(v))
        T.update(span2(pure(v[:j] + (a,) + v[j + 1 :]) for j in range(3) for a in E[j]))
    for j in range(3):
        k, l = [i for i in range(3) if i != j]

        def place(a, b, c):
            v = [0] * 3
            v[j], v[k], v[l] = a, b, c
            return pure(v)

        for b, c in product(V[k], V[l]):
            for r, s in combinations(V[j], 2):
                if r ^ s < s:
                    continue
                C.update(
                    span2(
                        [place(a, b, c) for a in E[j]]
                        + [place(a, u, c) for a in (r, s) for u in E[k]]
                        + [place(a, b, u) for a in (r, s) for u in E[l]]
                    )
                )
    two = {a ^ b for a in R for b in R}
    reached = {a ^ b for a in two | T for b in R}
    require(len(C - reached) == 7056, "branch C")
    reached |= C
    ranks = [len(basis2([(x >> i) & 7 for i in (0, 3, 6)])) for x in range(512)]
    for v in range(1 << 18):
        A, B = v & 511, v >> 9
        a, b, c = [ranks[x] for x in (A, B, A ^ B)]
        # det(X A + Y B) packed coefficient parity, bit j for Y-degree j
        f = 0
        for perm in permutations(range(3)):
            t = 1
            for i, k in enumerate(perm):
                s = 3 * i + k
                t = (t if A >> s & 1 else 0) ^ (t << 1 if B >> s & 1 else 0)
            f ^= t
        ok = (
            f in (0, 2, 4, 3, 6, 12, 5, 10)
            or (f == 1 and b <= 1)
            or (f == 8 and a <= 1)
            or (f == 15 and c <= 1)
        )
        require(ok == (v in reached), ("pencil mismatch", v, f))
    require(len(reached) == 204688, "binary census")
    print("binary 233 exact set equality", len(reached), "of", 1 << 18)


def fmm():
    base = run_dir(28).joinpath("deliverable")
    old = run_dir(26).joinpath("deliverable", "results", "witnesses")
    groups = defaultdict(list)
    for f in sorted(old.glob("*.txt")) + sorted(
        base.joinpath("results").glob("*_mode*witness*.txt")
    ):
        groups[f.name.split("_")[0]].append(f)
    cells = set()
    t = 0
    for name, files in groups.items():
        A = list(
            map(int, base.joinpath("data", "seeds", name + ".fac").read_text().split())
        )
        m, k, n, sym, _, r, _ = A[:7]
        dims = m * k, k * n, m * n
        require(sym == 0 and len(A) == 7 + sum(dims) * r, "factor shape")
        U = iter(A[7:])

        def bitouter(v):
            x = 1
            for u, d in zip(v, dims):
                x = sum(u << (i * d) for i in range(x.bit_length()) if x >> i & 1)
            return x

        J = []
        lo = hi = 0
        for _ in range(r):
            v = [sum((next(U) & 1) << j for j in range(d)) for d in dims]
            x = bitouter(v)
            hi ^= lo & x
            lo ^= x
            for j, d in enumerate(dims):
                J.extend(bitouter(v[:j] + [1 << i] + v[j + 1 :]) for i in range(d))
        target = sum(
            1 << (((i * k + j) * k * n + j * n + l) * m * n + i * n + l)
            for i, j, l in product(range(m), range(k), range(n))
        )
        B = basis2(J)
        require(
            lo == target
            and len(B) == (3158 if name == "optf445" else 2117)
            and reduce2(hi, B),
            "defect",
        )
        for f in files:
            (line,) = [
                s.split()
                for s in f.read_text().splitlines()
                if s.strip().startswith("E_hex")
            ]
            j, x = int(line[1]) - 1, int(line[3], 16)
            require(x.bit_length() <= prod(dims) and not reduce2(x ^ hi, B), "coset")
            step = prod(dims[j + 1 :])
            F = span2(
                sum(
                    ((x >> (a * step * dims[j] + b * step + c)) & 1) << b
                    for b in range(dims[j])
                )
                for a in range(prod(dims[:j]))
                for c in range(step)
            )
            require(len(F) == 4, "fiber rank")
            weights = sorted(y.bit_count() for y in F if y)
            if name == "c3" and j == 0:
                require(weights in ([5, 5, 10], [6, 6, 10]), "c3 weight")
                print("c3 mode 1", weights)
            if name == "f444" and j == 0:
                require(16 in F, "coordinate witness")
            cells.add((name, j))
            t += 1
    require(len(cells) == 16 and t == 19 and ("optf445", 0) in cells, "FMM cells")
    print("FMM rank-two representatives", t, "cells", len(cells))


def landau():
    (path,) = ROOT.joinpath("codex_ultra_blitz_dec29").glob(
        "opus_strike05_*/scratch/K10.lean"
    )
    lines = [(1, 0, 1)]
    for line in path.read_text().splitlines():
        if re.match(r"def line[0-9] :", line):
            d, C, *v = map(int, re.findall(r"-?[0-9]+", line.split("⟨")[1]))
            require(len(v) % 2 == 0 and d in (40, 160, 540) and C > 0, "Landau data")
            M = [0] * (d + 1)
            for X, w in zip(v[::2], v[1::2]):
                require(abs(X) <= 1 << 50 and w >= 0, "measure")
                u, t = 1, X
                for i in range(d + 1):
                    M[i] += w * u
                    u, t = t, 2 * X * t - (u << 100)
            z = [((j + 1) * (d + 1 - j)) ** 2 for j in range(d + 1)]
            h = [dot(z, z[i:]) for i in range(d + 1)]
            for i in range(2, d + 1):
                require(h[i] * M[i] <= (C * h[0]) << (50 * i), "moment cap")
            D = C * h[0] << 50
            lines.append((D - h[1] * M[1], -(M[0] * h[0] << 50), D))
        if line.startswith("def knots :"):
            data = list(map(int, re.findall(r"[0-9]+", line)))
            knots = [Fraction(x, y) for x, y in zip(data[::2], data[1::2])]
    require(
        len(lines) == 9 and len(knots) == 10 and knots[0] == 1 and knots[-1] ** 2 >= 2,
        "knots",
    )
    Q = Fraction(34488122110440701212, 10**18)
    for (a, b, d), x, y in zip(lines, knots, knots[1:]):
        require(
            x < y
            and a < d * Q
            and all(a * t * t + b >= Q * d * (t - 1) ** 2 for t in (x, y)),
            "segments",
        )
    x = knots[6]
    require(
        1 < x
        and x * x <= 2
        and all(
            a * x * x + b < (Q + Fraction(1, 10**18)) * d * (x - 1) ** 2
            for a, b, d in lines
        ),
        "envelope upper",
    )
    print("K10 conditional envelope floor at scale 10^18", 34488122110440701212)


def group_words():
    # Quotient equalities in the free group: left multipliers on rows s,t
    # propagate along the three edges to the SAME symbol, here 3.
    def cancel(w):
        z = []
        for i in w:
            if z and z[-1] == -i:
                z.pop()
            else:
                z.append(i)
        return z

    edges = [(0, 1), (0, 3), (2, 3)]
    S = {0}
    for _ in range(4):
        S.update(i for e in edges if S.intersection(e) for i in e)
    require(
        S == set(range(4)) and cancel([-1, -3, 3, 2]) == [-1, 2], "triangle transport"
    )
    # Noncommutative check on S3 for all possible labels of one matched pair.
    P = list(permutations(range(3)))

    def ratio(a, b):
        return tuple(a.index(i) for i in b)

    for x, y, z, v, u in product(P, repeat=5):
        # x=i_s, y=j_t, z=k_t, v=j_s, u=i_s'.
        yp, zp, vp = [tuple(u[x.index(i)] for i in t) for t in (y, z, v)]
        require(
            ratio(x, y) == ratio(u, yp)
            and ratio(x, z) == ratio(u, zp)
            and ratio(v, z) == ratio(vp, zp)
            and ratio(v, y) == ratio(vp, yp),
            "group ratios",
        )
    middle = [
        (0, 2),
        (1, 0),
        (2, 2),
        (2, 3),
        (2, 4),
        (2, 5),
        (2, 6),
        (4, 1),
        (4, 3),
        (4, 4),
        (4, 5),
        (4, 6),
        (4, 9),
        (5, 2),
        (5, 4),
        (5, 6),
        (5, 8),
        (6, 3),
        (6, 5),
        (6, 6),
        (6, 8),
        (7, 4),
        (7, 6),
        (7, 8),
        (7, 10),
        (8, 3),
        (8, 5),
        (8, 8),
        (9, 8),
        (10, 6),
    ]
    caps = [(5, 5), (7, 5), (5, 7), (3, 3)]
    for d in (2, 3):
        pts = [(x, y, 0) for x, y in middle]
        if d == 3:
            pts.extend((x, y, z) for x, y in caps for z in (-1, 1))
        require(len(set(pts)) == 8 * d + 14, "seed")
        for a, b in combinations(pts, 2):
            u = [x - y for x, y in zip(a, b)]
            j = next(i for i, k in enumerate(u) if k)
            fibers = {tuple(x * u[j] - p[j] * k for x, k in zip(p, u)) for p in pts}
            require(len(fibers) % 2 == 0, "line parity")
    print("CLOUD17 common multiplier identity OK")


def parity():
    for n in range(3, 7):
        edge = list(combinations(range(n), 2))
        for signs in product((-1, 1), repeat=len(edge)):
            A = [[0] * n for _ in range(n)]
            for (i, j), s in zip(edge, signs):
                A[i][j] = A[j][i] = s
            diag = [sum(row[j] * dot(row, A[j]) for j in range(n)) for row in A]
            tr = sum(diag)
            require((tr - n * (n - 1) * (n - 2)) % 12 == 0, "Seidel trace")
            if n % 2:
                require(all((v - n * tr) % 8 == 0 for v in diag), "diagonal congruence")
    require(
        15 * (21**3 - 3 * 21 * 109) - 45 * 343 == 20475 and 20475 % 4 != 2, "spectrum"
    )
    a, b = 1, 0
    for m in range(17):
        require(a + b == 4**m and a - b == (-2) ** m, "Hermitian formula")
        if m >= 2:
            require(8 * a <= 5 * 4**m and 16 * b <= 9 * 4**m, "parity cap")
        a, b = a + 3 * b, b + 3 * a
    print("Seidel exhaustive orders 3..6 and Hermitian rank recurrence through 16")


def d4():
    # Expand the Zorn trace using cyclic scalar-vector terms and determinants.
    slots = (
        0,
        19,
        12,
        13,
        14,
        18,
        26,
        1,
        4,
        5,
        6,
        3,
        2,
        7,
        8,
        9,
        10,
        15,
        16,
        17,
        11,
        22,
        21,
        23,
        20,
        24,
        25,
    )
    C = {}

    def term(t, sign):
        key = tuple(sorted(slots.index(i) for i in t))
        require(key not in C, "duplicate term")
        C[key] = sign

    term((0, 1, 2), 1)
    S = [3, 11, 19]
    for j, x in enumerate(S):
        y, z = S[(j + 1) % 3], S[(j + 2) % 3]
        term((j, x, x + 7), -1)
        for r in (1, 2, 3):
            term((j, x + r, x + 3 + r), 1)
            term((x, y + r, z + 3 + r), 1)
            term((x + 7, y + 3 + r, z + r), 1)
    for a in (0, 7):
        term([x + a for x in S], 1)
    for p in permutations((1, 2, 3)):
        sign = (-1) ** sum(a > b for a, b in combinations(p, 2))
        term([x + k for x, k in zip(S, p)], sign)
        term([x + k + 3 for x, k in zip(S, p)], -sign)
    require(len(C) == 45, "cubic")

    def add(x, y, k):
        return tuple(a + k * b for a, b in zip(x, y))

    def meet(x, y):
        return 2 * x[0] * y[0] - dot(x, y)

    H = (1, 0, 0, 0, 0, 0, 0)
    E = [tuple(int(i == j) for i in range(7)) for j in range(1, 7)]
    lines = (
        E
        + [tuple([2] + [k - 1 for k in v[1:]]) for v in E]
        + [add(add(H, x, -1), y, -1) for x, y in combinations(E, 2)]
    )
    roots = [add(x, y, -1) for x, y in zip(E, E[1:])] + [(1, -1, -1, -1, 0, 0, 0)]
    gens = [[lines.index(add(x, r, meet(x, r))) for x in lines] for r in roots]
    D = (1, 2, 3, 5)
    rows = {}
    for i in D:
        for t, c in C.items():
            cp = C[tuple(sorted(gens[i][x] for x in t))]
            rows[i, t] = (sum(1 << (27 * i + x) for x in t), ((c - cp) // 2) % 2)
        for j in D:
            if j > i:
                continue
            word = [i, i] if i == j else [i, j] * (2 + meet(roots[i], roots[j]))
            for start in range(27):
                x, t = start, 0
                for k in word:
                    t ^= 1 << (27 * k + x)
                    x = gens[k][x]
                require(x == start, "relator")
                rows[i, j, start] = (t, 0)
    keys = [
        (1, (0, 8, 13)),
        (1, (1, 8, 17)),
        (2, (2, 6, 13)),
        (2, (3, 6, 14)),
        (5, (0, 8, 13)),
        (5, (1, 6, 12)),
        (5, (1, 8, 17)),
        (5, (3, 6, 14)),
        (2, 1, 1),
        (2, 1, 4),
        (3, 1, 3),
        (5, 1, 0),
        (5, 1, 1),
        (5, 2, 1),
        (5, 2, 4),
        (5, 3, 3),
    ]
    t = 0
    for label in keys:
        a, b = rows[label]
        t ^= (a << 1) | b
    require(
        t == 1
        and len(basis2(a for a, b in rows.values())) == 102
        and len(basis2((a << 1) | b for a, b in rows.values())) == 103,
        "D4 syndrome",
    )
    print("D4 ranks 102/103, 16-row XOR (0,1)")


def binary_dual():
    # Rank-preserving pencil lifts. First matrix normalized by row/column operations.
    V = list(product(range(2), repeat=3))[1:]
    N = 0
    for r in range(4):
        A = [int(i == j and i < r) for i in range(3) for j in range(3)]
        for B in product(range(2), repeat=9):
            equations = []
            for x in ((1, 0), (0, 1), (1, 1)):
                M = [x[0] * a + x[1] * b for a, b in zip(A, B)]
                L = [v for v in V if all(dot(v, M[i::3]) % 2 == 0 for i in range(3))]
                R = [
                    v
                    for v in V
                    if all(dot(v, M[i : i + 3]) % 2 == 0 for i in (0, 3, 6))
                ]
                for y, z in product(L, R):
                    u = outer(x, y, z)
                    b = dot(A + list(B), u)
                    require(b % 2 == 0, "null pair")
                    equations.append(
                        (b // 2 % 2) + sum(v << (i + 1) for i, v in enumerate(u))
                    )
            require(1 not in basis2(equations), "rank-preserving correction")
            N += 1
    print("binary dual pencils normalized", N, "all simultaneous lifts consistent")


def short_supports():
    # Each side, of rank at least three, has at most one dependence.
    cases = 0
    for r in (3, 4):
        masks = [v for v in range(1 << r) if v.bit_count() >= 2]
        for a, b in product(([0] + masks if r == 4 else [0]), repeat=2):
            if a == b and a.bit_count() == 2:
                continue
            allowed = [
                v
                for v in masks
                if v.bit_count()
                <= 1 + sum(1 for dep in (a, b) if dep and dep & v == dep)
            ]
            component = 1
            for _ in range(r):
                for v in allowed:
                    if component & v:
                        component |= v
            require(component.bit_count() < r, "connected support graph")
            cases += 1
    print("short relation support patterns", cases, "all disconnected")


if __name__ == "__main__":
    short_supports()
    group_words()
    fmm()
    for p in (2, 3, 5, 7):
        carry(p)
    binary_dual()
    for q in (2, 3):
        pencil_counts(q)
    binary_pencils()
    landau()
    parity()
    d4()
    cores()
    five_blocks(61, 23)
    five_blocks(127, 24)
    print("PASS")
