"""Independent three-anchor projector test by direct Fourier summation.
Use the same moment table. Only its ordinary part contributes here.
"""

from itertools import product, combinations
from fractions import Fraction as F
from math import lcm
from functools import lru_cache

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


def check(b, msg):
    if not b:
        raise ValueError(msg)


def ldl(A, strict):
    # Integer-scaled symmetric elimination with zero-row checks.
    d = lcm(*(x.denominator for r in A for x in r))
    A = [[int(d * x) for x in r] for r in A]
    check(A == list(map(list, zip(*A))), "symmetric")
    div = 1
    while A:
        a = A[0][0]
        if a == 0:
            check(not strict and not any(A[0]), "singular")
            A = [r[1:] for r in A[1:]]
            continue
        check(a > 0, "negative")
        B = [[a * x - r[0] * y for x, y in zip(r[1:], A[0][1:])] for r in A[1:]]
        check(all(x % div == 0 for r in B for x in r), "division")
        A = [[x // div for x in r] for r in B]
        div = a


@lru_cache(None)
def terms(n):
    E = list(combinations(range(1, n), 2))
    den = lcm(*(x.denominator for x in M.values()))
    result = []
    for mask in range(1 << len(E)):
        edges = {e for j, e in enumerate(E) if mask >> j & 1}
        for i in range(1, n):
            if sum(i in e for e in edges) % 2:
                edges.add((0, i))
        deg = sorted(sum(i in e for e in edges) for i in range(n))
        tri = sum(set(combinations(t, 2)) <= edges for t in combinations(range(n), 3))
        key = ("".join(str(x) for x in deg if x), tri)
        result.append((mask, int(den * M[key])))
    return result, den << len(E)


@lru_cache(None)
def mass(n, bits):
    T, d = terms(n)
    x = sum((-v if (m & bits).bit_count() % 2 else v) for m, v in T)
    check(x > 0, "positive mass")
    return F(x, d)


def prob(H):
    n = len(H)
    return mass(
        n,
        sum(
            1 << j
            for j, (i, k) in enumerate(combinations(range(1, n), 2))
            if H[i][k] < 0
        ),
    )


def matrices(n):
    for bits in product((-1, 1), repeat=(n - 1) * (n - 2) // 2):
        H = [[7 if i == j else 1 for j in range(n)] for i in range(n)]
        for (i, j), s in zip(combinations(range(1, n), 2), bits):
            H[i][j] = H[j][i] = s
        yield H


def add(H, u):
    return [r + [v] for r, v in zip(H, u)] + [u + [7]]


def moment(G, i, j):
    h = len(G)
    s = G[i][j] - 7 * (i == j)
    y = sum(
        (x - 7 * (i == k)) * (z - 7 * (j == k))
        for k, (x, z) in enumerate(zip(G[i], G[j]))
    )
    w = prob(G)
    e = (75 - h) * sum(
        prob(add(G, list(u))) * u[i] * u[j]
        for u in product((1, -1), repeat=h)
        if u[0] == 1
    )
    return (w * (i == j), w * s, w * y + e)


def verify(W):
    I, S, T = ([[e[k] for e in r] for r in W] for k in range(3))
    P = [
        [F(t - 21 * s + 109 * i, 305) for t, s, i in zip(*rows)]
        for rows in zip(T, S, I)
    ]
    A = [[i - p for i, p in zip(*rows)] for rows in zip(I, P)]
    B = [[2 * s - 21 * i + 35 * p for s, i, p in zip(*rows)] for rows in zip(S, I, P)]
    ldl(P, False)
    ldl(
        [r + s for r, s in zip(A, B)] + [s + [5 * x for x in r] for r, s in zip(A, B)],
        False,
    )


def test(H):
    h = len(H)
    n = 75 - h
    U = [[1] + list(u) for u in product((1, -1), repeat=h - 1)]
    J = [[moment(H, i, j) for j in range(h)] for i in range(h)]
    K = [[moment(add(H, u), i, h) for u in U] for i in range(h)]
    A = [[moment(add(H, u), h, h) if u == v else (0, 0, 0) for v in U] for u in U]
    B = [
        [
            tuple(
                map(
                    sum,
                    zip(*(moment(add(add(H, u), v + [s]), h, h + 1) for s in (1, -1))),
                )
            )
            for v in U
        ]
        for u in U
    ]

    def mat(t):
        return [
            [tuple(x + t * y for x, y in zip(a, b)) for a, b in zip(*rs)]
            for rs in zip(A, B)
        ]

    def scale(r):
        return [tuple(n * x for x in a) for a in r]

    verify(mat(-1))
    verify(
        [r + scale(s) for r, s in zip(J, K)]
        + [scale(list(r) + s) for r, s in zip(zip(*K), mat(n - 1))]
    )


for h in (1, 2, 3):
    for G in matrices(h):
        print("spectral", G)
        test(G)
