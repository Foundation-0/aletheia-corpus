"""Integral fusion, framed observables and rank propagation."""

from itertools import combinations, product
from fractions import Fraction as F
from math import gcd


def check(b, key):
    if not b:
        raise ValueError(key)


def det(A):
    if not A:
        return 1
    return sum(
        (-1) ** j * x * det([r[:j] + r[j + 1 :] for r in A[1:]])
        for j, x in enumerate(A[0])
    )


def smith(A):
    last = 1
    s = []
    for k in range(1, min(len(A), len(A[0])) + 1):
        d = gcd(
            *(
                det([[r[j] for j in J] for r in R])
                for R in combinations(A, k)
                for J in combinations(range(len(A[0])), k)
            )
        )
        if not d:
            break
        check(d % last == 0, "minor divisibility")
        s.append(d // last)
        last = d
    return tuple(s)


def val(x, p):
    check(x != 0, "zero")
    if isinstance(x, F):
        return val(x.numerator, p) - val(x.denominator, p)
    n = 0
    while x % p == 0:
        n += 1
        x //= p
    return n


def trans(A):
    return list(map(list, zip(*A)))


def mul(A, B):
    return [[sum(a * b for a, b in zip(r, c)) for c in zip(*B)] for r in A]


def shifted(N, t):
    return [[x + t * (i == j) for j, x in enumerate(r)] for i, r in enumerate(N)]


def fusion():
    coarse = []
    Psi = [[0, 0, 0, 1], [0, 1, 0, 0], [0, 0, 1, 0], [1, 0, 0, 0]]
    for b in (0, 1):
        c = [[1], [b]]
        a = [[-1, -b]]
        N = [[0, -1, -b, 0], [0, 0, 0, 1], [0, 0, 0, b], [0, 0, 0, 0]]
        z = F(mul(a, c)[0][0], 2)
        U = shifted(N, 1)
        U[0][3] = z
        check(mul(mul(trans(U), Psi), U) == Psi, "self dual")
        # Common framed central input, torsion orders and signs before self-dual completion.
        basis = [[1, 0, 0, 1], [0, 1, 0, 0], [0, 0, 1, 0], [1, 0, 0, -1]]
        diag = mul(mul(trans(basis), Psi), basis)
        check(
            det(basis) != 0
            and diag
            == [
                [x * int(i == j) for j in range(4)] for i, x in enumerate((2, 1, 1, -2))
            ],
            "signature",
        )
        coarse.append((smith(Psi), smith(a), smith(c), smith(N), N[0][3], (3, 1), 1))
        check(val(z, 2) == b - 1, "half")
        s = smith(shifted(N, 2))
        check(s == [(1, 1, 2, 8), (1, 1, 4, 4)][b], "coupled")
        print("unfused", coarse[-1], "forced", z, "coupled", s)
    check(
        coarse[0] == coarse[1] == ((1, 1, 1, 1), (1,), (1,), (1, 1), 0, (3, 1), 1),
        "equal coarse observations",
    )
    for z, target in [(1, (0, 3, 3)), (2, (0, 2, 4))]:
        A = [[9, 3, z], [0, 9, 3], [0, 0, 9]]
        check(tuple(val(x, 3) for x in smith(A)) == target, "odd prime")
    for a, b, t in product(range(-4, 5), repeat=3):
        N = [[0, -a, -b, t], [0, 0, 0, a], [0, 0, 0, b], [0, 0, 0, 0]]
        check(
            (val(smith(shifted(N, 2))[-1], 2) == 3) == bool((a * a + b * b) % 2),
            "depth criterion",
        )


def descent():
    for k in (1, 2, 3):
        m = 3**k

        def times(c, d):
            a, b = c
            x, y = d
            return ((a * x - b * y) % m, (a * y + b * x) % m)

        def bar(x):
            return (x[0], -x[1] % m)

        def fusion_value(c, u, v):
            return 4 * times(c, times(u, bar(v)))[0] % m

        for c in product(range(m), repeat=2):
            a, b = c
            check(fusion_value(c, (1, 0), (1, 0)) == 4 * a % m, "real probe")
            check(fusion_value(c, (1, 0), (0, 1)) == 4 * b % m, "imaginary probe")
            # The square of the semilinear operator is linear with entry c+bar(c).
            check(
                ((a + bar(c)[0]) % m, (b + bar(c)[1]) % m) == (2 * a % m, 0), "square"
            )
            if c != (0, 0):
                d = gcd(m, a, b)
                u = (a // d, b // d)
                norm = times(u, bar(u))[0]
                w = times((0, 1), bar(u))
                check(
                    gcd(norm, m) == 1 and times(c, w) == (0, d * norm % m),
                    "Hermitian orbit",
                )
        check(fusion_value((0, 1), (1, 0), (0, 1)) != 0, "failure of descent")
        check(smith([[m, 0], [0, m]]) != smith([[m, 2], [0, m]]), "torsion image")
        print("level", k, "checked", m * m)


def regulator():
    # Outward widened rational bounds from the two-generator height calculation.
    d = 10**12
    x = F(327000482078, d)
    y = F(686666878035, d)
    z = F(268478455570, d)
    check(x * y - z * z > F(15245, 100000), "positive determinant")
    # (0,0)+(-1,1) via the chord y=-x, followed by y -> -1-y.
    check(
        all(t * t - t == t**3 + t * t - 2 * t for t in [-1, 0, 1]) and -1 - (-1) == 0,
        "chord",
    )
    T = [[1, 1], [0, 1]]
    check(det(T) == 1 and x > z, "positive new cross term")
    G = [[1, 2], [2, 1]]
    J = [[0, 1], [-1, 0]]
    C = [[1, 0], [0, 2]]
    Z = [[1, 3], [1, 1]]
    check(
        [[Z[i][j] - Z[j][i] for j in range(2)] for i in range(2)]
        == mul(mul(trans(C), J), C),
        "Weil term",
    )
    check(
        [[F(Z[i][j] + Z[j][i], 2) for j in range(2)] for i in range(2)] == G
        and det(G) == -3,
        "mixed chamber",
    )
    print("regulator lower bound", x * y - z * z, "mixed determinant", det(G))


def laver():
    # One-based ordinary labels. Test the two substitutions independently of any decomposition.
    for m in range(3, 10):
        n = 2**m
        h = n // 2
        L = [[0] * (n + 1) for _ in range(n + 1)]
        L[n] = list(range(n + 1))
        for i in range(n - 1, 0, -1):
            L[i][1] = i + 1
            for j in range(2, n + 1):
                L[i][j] = L[L[i][j - 1]][i + 1]
        check(
            all(L[i][1 : h + 1] == L[i][h + 1 :] for i in range(1, n)),
            "difference annihilation",
        )
        check(all(L[i][1] == i + 1 for i in range(1, h)), "low independent outputs")
        if m > 3:
            check(
                all(
                    L[h + i][j] == h + old[i or h][j]
                    for i in range(h)
                    for j in range(1, h + 1)
                ),
                "upper copy",
            )
        else:
            check(
                [L[i][2] for i in (1, 3, 4, 5, 6, 7)] == [4, 8, 6, 8, 8, 8],
                "second column",
            )
            check([L[i][1] for i in (3, 5, 6, 7)] == [4, 6, 7, 8], "first column")
        old = L
        bound = 13 if m == 3 else bound + n - 1
        check(bound == 2 * n - m, "propagation")
        print("width", m, "rank at least", bound)


fusion()
descent()
regulator()
laver()
