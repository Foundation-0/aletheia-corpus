"""Rational local moments on 75 labels. See PROOFS.md for the precise relaxation."""

from fractions import Fraction as F
from itertools import product, combinations
from math import prod, comb


def check(b, tag):
    if not b:
        raise ValueError(tag)


# Sign Fourier coefficients indexed by sorted positive degrees and triangle count.
# Odd degree has coefficient zero. The six marked labels have one extra term.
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


def graphkey(E):
    v = sorted(set(x for e in E for x in e))
    D = tuple(sorted(sum(i in e for e in E) for i in v))
    t = sum(all(e in E for e in combinations(T, 2)) for T in combinations(v, 3))
    return "".join(map(str, D)), t


def graphs(n):
    for bits in product((0, 1), repeat=(n - 1) * (n - 2) // 2):
        e = [k for k, b in zip(combinations(range(1, n), 2), bits) if b]
        e += [(0, i) for i in range(1, n) if sum(i in k for k in e) % 2]
        yield tuple(sorted(e))


def trace(lengths, share=False):
    out = {}

    def rec(L, n):
        if len(L) == sum(lengths):
            E = set()
            for k in lengths:
                V, L = L[:k], L[k:]
                for i, j in zip(V, V[1:] + V[:1]):
                    if i == j:
                        return
                    E.symmetric_difference_update([tuple(sorted((i, j)))])
            key = graphkey(E)
            out[key] = out.get(key, 0) + prod(range(75 - n + 1, 76))
            return
        for a in range(n + 1) if not (share and len(L) == 3) else (0,):
            rec(L + [a], max(n, a + 1))

    rec([], 0)
    return out


def spectral():
    # Power sums of two conjugates with sum 21 and product 109.
    u = [2, 21]
    for k in range(2, 7):
        u.append(21 * u[-1] - 109 * u[-2])
    t = [45 * (-7) ** k + 15 * u[k] for k in range(7)]
    for lengths, share, y in [([k], False, t[k]) for k in range(2, 7)] + [
        ([3, 3], True, 75 * 273**2),
        ([3, 3], False, t[3] ** 2),
    ]:
        terms = trace(lengths, share)
        check(sum(M[key] * w for key, w in terms.items()) == y, "closed walks")
    check(t[:4] == [75, 0, 5550, 20475] and t[3] % 4 != 405150 % 4, "trace")
    check(
        sum(c * t[k] for k, c in enumerate([109, -21, 1])) == 45 * 305,
        "kernel projector",
    )
    print("traces", t, "negative triangles per label", F(5402 - 273, 4))


def law(n, marked=False):
    # Switch all edges from the first label positive. Transform the free edge bits.
    E = list(combinations(range(1, n), 2))
    l = []
    for e in graphs(n):
        key = graphkey(e)
        l.append(M[key] + (F(1, 10**6) if marked and key == ("444444", 8) else 0))
    h = 1
    while h < len(l):
        for j in range(len(l)):
            if j & h:
                continue
            l[j], l[j + h] = l[j] + l[j + h], l[j] - l[j + h]
        h *= 2
    return dict(zip(product((1, -1), repeat=len(E)), (F(x, h) for x in l)))


P = {n: law(n) for n in range(1, 7)}


def prob(H):
    return P[len(H)][tuple(H[i][j] for i, j in combinations(range(1, len(H)), 2))]


def add(H, u):
    return [r + [v] for r, v in zip(H, u)] + [u + [7]]


def det(H):
    if not H:
        return 1
    return sum(
        (-1) ** i * x * det([r[:i] + r[i + 1 :] for r in H[1:]])
        for i, x in enumerate(H[0])
    )


def proj(H, u, v, s):
    return F(det([r + [x] for r, x in zip(H, u)] + [v + [s]]), det(H))


special = law(6, True)


def marked_prob(H):
    return special[tuple(H[i][j] for i, j in combinations(range(1, 6), 2))]


def matrices(n):
    for bits in P[n]:
        H = [[7 if i == j else 1 for j in range(n)] for i in range(n)]
        for (i, j), s in zip(combinations(range(1, n), 2), bits):
            H[i][j] = H[j][i] = s
        yield H


def distributions():
    check(special != P[6], "marked")
    for L in [*P.values(), special]:
        check(sum(L.values()) == 1 and min(L.values()) > 0, "local law")
    for h in range(1, 6):
        for H in matrices(h):
            for fn in [prob, marked_prob] if h == 5 else [prob]:
                check(
                    sum(
                        fn(add(H, [1] + list(u)))
                        for u in product((1, -1), repeat=h - 1)
                    )
                    == prob(H),
                    "marginal",
                )
    print("six-label minimum", min(P[6].values()), min(special.values()))


def ldl(A, strict=True):
    check(A == list(map(list, zip(*A))), "symmetry")
    while A:
        a = A[0][0]
        if not a:
            check(not strict and not any(A[0]), "zero pivot")
            A = [r[1:] for r in A[1:]]
        else:
            check(a > 0, ("pivot", a))
            A = [
                [x - r[0] * z * F(1, a) for x, z in zip(r[1:], A[0][1:])] for r in A[1:]
            ]


def blocks(H):
    h = len(H)
    n = 75 - h
    D = 30 - h
    U = [[1] + list(u) for u in product((1, -1), repeat=h - 1)]
    p = [prob(add(H, u)) * F(1, prob(H)) for u in U]
    l = [proj(H, u, u, 7) for u in U]
    check(min(l) > 0, "residual norm")
    # Same label, different labels, and different labels completing the marked set.
    A, B, C = [[[[0 for u in U] for u in U] for k in range(6)] for j in range(3)]
    for i, u in enumerate(U):
        for j, v in enumerate(U):
            for s in (1, -1, 7):
                if s == 7 and i != j:
                    continue
                x = proj(H, u, v, s)
                if s != 7:
                    check(9 * x * x <= l[i] * l[j], "tail domain")
                poly = [1, x]
                for k in range(2, 6):
                    poly.append(
                        F(
                            (2 * k + D - 4) * x * poly[-1]
                            - (k - 1) * l[i] * l[j] * poly[-2],
                            k + D - 3,
                        )
                    )
                if s == 7:
                    for T, y in zip(A, poly):
                        T[i][j] = p[i] * y
                else:
                    W = add(add(H, u), v + [s])
                    for L, fn in [(B, prob), (C, marked_prob if h == 4 else prob)]:
                        w = F(fn(W), prob(H))
                        for T, y in zip(L, poly):
                            T[i][j] += w * y

    def combine(a, b, c=1):
        return [[x + c * y for x, y in zip(r, t)] for r, t in zip(a, b)]

    for k, (a, b, c) in enumerate(zip(A, B, C)):
        ldl(combine(a, b, n - 1))
        ldl(combine(a, b, -1), k != 0)
        if h == 4:
            ldl(combine(a, c, -1), k != 0)
            # Equal weights on two marked labels, equal weights on all others.
            blocks2 = [[combine(a, c), b], [b, combine(a, b, n - 3)]]
            sizes = [2, n - 2]
            T = [
                [
                    x * (sizes[i] if i == j else prod(sizes))
                    for j in range(2)
                    for x in blocks2[i][j][r]
                ]
                for i in range(2)
                for r in range(len(U))
            ]
            ldl(T, k != 0)


def projectors(H):
    h = len(H)
    n = 75 - h
    U = [[1] + list(u) for u in product((1, -1), repeat=h - 1)]
    p = [F(prob(add(H, u)), prob(H)) for u in U]
    S = [[x - 7 * (i == j) for j, x in enumerate(r)] for i, r in enumerate(H)]
    I = [[int(i == j) for j in range(h)] for i in range(h)]
    P0 = [
        [
            F(
                sum(x * y for x, y in zip(r, s))
                + n * sum(w * u[i] * u[j] for w, u in zip(p, U))
                - 21 * S[i][j]
                + 109 * I[i][j],
                305,
            )
            for j, s in enumerate(S)
        ]
        for i, r in enumerate(S)
    ]
    ldl(P0)
    A = [[I[i][j] - P0[i][j] for j in range(h)] for i in range(h)]
    B = [
        [2 * S[i][j] - 21 * I[i][j] + 35 * P0[i][j] for j in range(h)] for i in range(h)
    ]
    ldl([r + s for r, s in zip(A, B)] + [s + [5 * x for x in r] for r, s in zip(A, B)])


def tail():
    # Third moment of the squared modulus in the zonal integral.
    for h in range(5):
        m = 29 - h
        bound = sum(
            comb(3, j)
            * 8**j
            * F(prod(range(1, 2 * j, 2)), prod(range(m, m + 2 * j, 2)))
            for j in range(4)
        ) * F(1, 729)
        check((74 - h) * bound < 1, "tail")
    # No anchors, antipodal pairing cancels odd degrees.
    y = [1, F(1, 7)]
    for k in range(2, 6):
        y.append(F((2 * k + 26) * y[-1] * F(1, 7) - (k - 1) * y[-2], k + 27))
        if k % 2 == 0:
            check(1 + 74 * y[-1] > 0 and y[-1] < 1, "unanchored")


def rel(H):
    h = len(H)
    n = 75 - h
    U = [[1] + list(u) for u in product((1, -1), repeat=h - 1)]
    S = [[0 if i == j else v for j, v in enumerate(r)] for i, r in enumerate(H)]

    def mul(A, B):
        return [[sum(x * y for x, y in zip(r, c)) for c in zip(*B)] for r in A]

    A = mul(S, S)
    B = mul(A, S)
    p = [prob(add(H, u)) for u in U]
    q = [
        [sum(s * prob(add(add(H, u), v + [s])) for s in (1, -1)) for v in U] for u in U
    ]
    T = list(zip(*U))
    R = mul(T, [[m * v for v in u] for m, u in zip(p, U)])
    C = mul(S, R)
    J = mul(mul(T, q), U)
    for i in range(h):
        for j in range(i, h):
            yield prob(H) * (
                B[i][j] - 14 * A[i][j] - 38 * S[i][j] + 763 * (i == j)
            ) + n * (C[i][j] + C[j][i] - 14 * R[i][j] + (n - 1) * J[i][j])


def johnson(values, n):
    k = len(values) - 1
    coeff = [
        sum((-1) ** (i - j) * comb(i, j) * values[j] for j in range(i + 1))
        for i in range(k + 1)
    ]
    return [
        sum(
            coeff[i] * comb(k - r, i - r) * comb(n - i - r, k - i)
            for i in range(r, k + 1)
        )
        for r in range(k + 1)
    ]


def global_blocks():
    t = M["222", 1]
    v = M["2222", 0]
    tri = johnson([x - t * t for x in [M["222222", 2], M["22224", 2], v, 1]], 75)
    check(tri[:2] == [0, 0] and min(tri[2:]) > 0, "triangle covariance")
    check(1 - v > 0 and 1 + 72 * v - 73 * t * t > 0, "edge and path")
    # Primitive projection on pairs. Repeated labels use repeated Gram rows.
    vals = []
    for h in (4, 3, 2):
        z = 0
        for H in matrices(h):
            L = [0, 1, h - 2, h - 1]
            G = [[F(H[i][j], 7) for j in L] for i in L]
            w = F(48, 49)

            def dual(i):
                return [[1, -G[i][i + 1]], [-G[i][i + 1], 1]]

            a, b = dual(0), dual(2)
            overlap = sum(
                a[i][j] * G[j][k + 2] * b[k][m] * G[m + 2][i]
                for i, j, k, m in product(range(2), repeat=4)
            )
            z += prob(H) * (det(G) - F(27, 28) * (F(30, 29) * w * w - overlap))
        vals.append(z)
    eig = johnson(vals, 75)
    print("triangle covariance", tri, "primitive", eig)
    check(min(eig) > 0, "primitive")


spectral()
distributions()
global_blocks()
tail()
for h in range(1, 6):
    for H in matrices(h):
        projectors(H)
        if h <= 4:
            check(not any(rel(H)), "conditional cubic")
            blocks(H)
    print("passed", h, len(P[h]))
