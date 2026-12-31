# verify_cloud3_hodge_motives.py

from itertools import combinations, combinations_with_replacement as cwr, product
from math import comb, factorial, gcd
from fractions import Fraction as Q
from time import perf_counter_ns


def units(d):
    return [t for t in range(1, d) if gcd(t, d) == 1]


def orbit(d, p):
    assert gcd(d, p) == 1
    t = 1
    while True:
        yield t
        t = t * p % d
        if t == 1:
            return


def slope(d, A, p):
    H = list(orbit(d, p))
    return len(A) - 1 - Q(
        sum(t * a % d for a in A for t in H),
        d * len(H),
    )


def signbits(d):
    # Exact binary transition parity.
    assert d % 2
    H = list(orbit(d, 2))
    return [
        sum(d <= 4 * (t * a % d) < 2 * d for t in H) % 2
        for a in range(d)
    ]


def unit2(d, A, p):
    # Divided return on a balanced packet.
    # The return length is ord_d(p).
    if p == 2:
        v = signbits(d)
        return (-1) ** (sum(v[x] for x in A) % 2) % 4

    f = len(list(orbit(d, p)))
    u = (-1) ** (f * (len(A) // 2))

    for x in A:
        r = (p**f - 1) * (d - x) // d
        while r:
            r, b = divmod(r, p)
            u = u * factorial(b) % p

    return pow(pow(u, -1, p), p, p * p)


def balanced(d, k, W):
    # Enumerate all sorted balanced tuples of length 2k.
    # Match equal centered signatures of reflected halves.
    bank = {}
    get = W.__getitem__

    for a in range(1, d):
        for P in cwr(range(1, a + 1), k - 1):
            v = sum(map(get, P), W[a])

            if 2 * a <= d:
                B = bank.setdefault(v, [])
                B.append(P + (a,))
            else:
                B = bank.get(v)
                if not B:
                    continue

            A = P + (a,)

            for Z in B:
                if Z[-1] + a > d:
                    break

                yield A + tuple(d - x for x in reversed(Z))

                if Z != A:
                    yield Z + tuple(d - x for x in reversed(A))


def erase(A, S):
    L = list(A)
    for x in S:
        L.remove(x)
    return tuple(L)


def census(d):
    U = units(d)

    # Signed base-1024 encoding.
    # All compared coefficient differences have magnitude < 1024.
    W = [
        sum(
            (2 * (t * x % d) - d) << (10 * j)
            for j, t in enumerate(U[:len(U) // 2])
        )
        for x in range(d)
    ]

    B4 = set(balanced(d, 2, W))

    # A balanced triple has a unique possible closing entry.
    # Store the opposite of that closing entry.
    close = {
        A[:i] + A[i + 1:]: d - A[i]
        for A in B4
        for i in range(4)
    }

    # Six-entry tuples outside the recursive closure.
    bad = set()

    def classify(A):
        n = len(A)

        # L
        if all(A[j] + A[~j] == d for j in range(n // 2)):
            return 0

        # S
        if n == 4:
            return 1

        split = False

        # P1 of type 2+(n-2).
        for i, x in enumerate(A):
            if 2 * x > d:
                break

            if d - x in A[i + 1:]:
                if n == 6 or erase(A, (x, d - x)) not in bad:
                    return 2
                split = True

        # P1 of type 4+4.
        # One block can always be chosen to contain A[0].
        if n == 8 and any(
            A[:1] + S in B4 for S in combinations(A[1:], 3)
        ):
            return 2

        # P2 of type 3+3 or 3+5.
        join = False

        for S in combinations(A, 3):
            z = close.get(S)

            if z:
                if (
                    n == 6
                    or tuple(sorted(erase(A, S) + (z,))) not in bad
                ):
                    return 2 if split else 3

                join = True

        if n == 6:
            bad.add(A)

        # D*, J*, R
        return 4 if split else (5 if join else 6)

    bits = signbits(d) if d % 2 else None

    for k in (2, 3, 4):
        counts = [0] * 7
        weights = [0] * 7
        minus = [0] * 7

        for A in (B4 if k == 2 else balanced(d, k, W)):
            j = classify(A)
            counts[j] += 1

            w = factorial(2 * k)

            for x in set(A):
                w //= factorial(A.count(x))

            weights[j] += w

            if bits and sum(map(bits.__getitem__, A)) % 2:
                minus[j] += 1

        # Independent closed formula for the linear multiset count.
        assert counts[0] == comb(d // 2 + k - 1, k)

        yield counts, weights, minus


def fermat():
    totals = [[0] * 7 for _ in range(6)]
    minus = {}

    ds = [
        d for d in range(4, 61)
        if any(d % a == 0 for a in range(2, d))
    ]

    print("d, m, sorted counts, ordered counts, negative returns")
    print("Column order: L S D J D* J* R")

    for d in ds:
        for i, (C, T, M) in enumerate(census(d)):
            print(d, i + 1, C, T, M if d % 2 else "-")

            for r, V in ((2 * i, C), (2 * i + 1, T)):
                for j, x in enumerate(V):
                    totals[r][j] += x

            if sum(M):
                minus[d, i + 1] = sum(M)

            if (d, i) == (35, 2):
                assert C == [4845, 0, 0, 0, 102, 0, 28]
                assert M == [0, 0, 0, 0, 0, 0, 24]

    assert len(ds) == 42

    assert totals == [
        [7362, 1934, 0, 0, 0, 0, 0],
        [158939, 45456, 0, 0, 0, 0, 0],
        [60440, 0, 41914, 17776, 0, 0, 858],
        [34260729, 0, 26363040, 11073300, 0, 0, 617760],
        [407981, 0, 1065022, 110274, 17842, 5698, 1870],
        [
            10807676699, 0, 32385550624, 3307528000,
            610982400, 214381440, 72898560,
        ],
    ]

    assert minus == {
        (15, 1): 8,
        (15, 2): 56,
        (15, 3): 240,
        (21, 1): 12,
        (21, 2): 124,
        (21, 3): 736,
        (35, 3): 24,
        (45, 1): 8,
        (45, 2): 200,
        (45, 3): 2744,
    }

    print("Sorted and ordered census totals", totals)
    print("Negative binary returns", minus)


def checks():
    A = (1, 3, 8, 10, 26, 28, 31, 33)
    B = (1, 6, 11, 16, 21, 26, 28, 31)
    C = (1, 6, 11, 16, 20, 21)

    # Direct checks, independent of packed signatures.
    for d, V in ((35, A), (35, B), (25, C)):
        k = len(V) // 2

        def bal(U):
            return all(
                2 * sum(t * x % d for x in U) == d * len(U)
                for t in units(d)
            )

        assert bal(V)

        # Every unit residue class, including nonprime representatives.
        assert all(slope(d, V, p) == k - 1 for p in units(d))

        # Every possible proper P1 and P2 side up to reflection.
        for n in range(2, k + 1):
            for S in combinations(V, n):
                z = (-sum(S)) % d

                if n % 2:
                    assert z == 0 or not bal(S + (z,))
                else:
                    assert not bal(S)

    assert [unit2(35, V, 2) for V in (A, B)] == [3, 1]

    assert [unit2(25, C, p) for p in (101, 251)] == [4943, 1]

    assert [
        unit2(6, (1, 3, 4, 4), p)
        for p in (7, 31)
    ] == [19, 960]

    # Independent direct Jacobi convolution for split primes.
    # Teichmuller lift modulo p^(m+2).
    for d, V, p in (
        (25, C, 101),
        (25, C, 251),
        (6, (1, 3, 4, 4), 7),
        (6, (1, 3, 4, 4), 31),
    ):
        m = len(V) // 2 - 1
        N = p ** (m + 2)
        R = [1] + [0] * (p - 1)

        for a in V:
            W = [
                pow(x, a * ((p - 1) // d) * p ** (m + 1), N)
                for x in range(p)
            ]

            R = [
                sum(
                    R[(j - x) % p] * W[x]
                    for x in range(1, p)
                ) % N
                for j in range(p)
            ]

        assert (-R[1]) % N == p**m * unit2(d, V, p)

    # Independent Gauss-product certificate.
    # F_4096 constructed using x^12+x^6+x^4+x+1.
    q = 4096
    P = [1]

    for _ in range(q - 2):
        a = P[-1] << 1
        P.append(a ^ 0x1053 if a >= q else a)

    assert len(set(P)) == q - 1
    assert P[-1] == 0x1053 >> 1

    T = [0] * 35

    for j in range(q - 1):
        t = 0

        for s in range(12):
            t ^= P[(j << s) % (q - 1)]

        assert t in (0, 1)
        T[j % 35] += 1 - 2 * t

    assert T == [
        -27, -11, -11, 5, -11, 5, 5, 5, -11, -11,
        5, -11, 5, 5, 5, 21, -11, 5, -11, 5,
        5, 5, -11, -11, 5, 21, 5, 5, 5, -11,
        21, 5, -11, 5, 5,
    ]

    for V, sign in ((A, -1), (B, 1)):
        G = [1] + [0] * 34

        for a in V:
            G = [
                sum(
                    c * G[(i - j * a) % 35]
                    for j, c in enumerate(T)
                )
                for i in range(35)
            ]

        G[0] -= sign * q**4

        # Multiply by (1-X^5)(1-X^7).
        # The imprimitive components disappear.
        assert all(
            G[i] - G[i - 5] - G[i - 7] + G[i - 12] == 0
            for i in range(35)
        )

    # Fixed vectors of -1 mod 4 all reduce to zero mod 2.
    assert [x for x in range(4) if (-x - x) % 4 == 0] == [0, 2]

    print("Fermat slope, induction and Witt certificates passed")


def weil():
    # Real and imaginary coefficient lists of the two quartics,
    # in ascending degree order.
    quartics = (
        ([25, 5, 1, 1, 1], [0, -5, 0, 1, 0]),
        ([15, 3, -2, 1, 1], [20, 4, -1, 0, 0]),
    )

    expected = (
        [625, 250, 100, 60, 51, 12, 4, 2, 1],
        [625, 250, -75, 10, 41, 2, -3, 2, 1],
    )

    for j, (A, B) in enumerate(quartics):
        P = [
            sum(
                A[r] * A[s] + B[r] * B[s]
                for r, s in product(range(5), repeat=2)
                if r + s == n
            )
            for n in range(9)
        ]

        assert P == expected[j]
        assert P[4] % 5 != 0

        print("Weil polynomial ascending", P)

        # Factorization certificates over Q(i).
        for ell, i in ((17, 4), (37, 6)):
            assert (i * i + 1) % ell == 0

            a, b, c, d, _ = [
                (x + i * y) % ell
                for x, y in zip(A, B)
            ]

            roots = [
                x for x in range(ell)
                if (
                    a + x * (b + x * (c + x * (d + x)))
                ) % ell == 0
            ]

            assert roots == (
                [[1], [8]][j] if ell == 17 else []
            )

            # Exclude every monic quadratic divisor.
            # (X^2+vX+u)(X^2+(d-v)X+w).
            for u, v in product(range(ell), repeat=2):
                w = c - u - v * (d - v)
                assert (
                    (a - u * w) % ell
                    or (b - u * (d - v) - v * w) % ell
                )

        # Enumerate all 256 eigenvalue-slot subsets.
        R = [0] * 5
        D = [0] * 5

        for e in product(range(2), repeat=8):
            if sum(e) % 2:
                continue

            z = [e[i] - e[i + 4] for i in range(4)]
            k = sum(e) // 2

            D[k] += int(not any(z))

            R[k] += int(all(
                2 * sum(S) == sum(z)
                for S in combinations(z, 2 + j)
            ))

        assert D == [1, 4, 6, 4, 1]
        assert R == [1, 4, 8 - 2 * j, 4, 1]

        print("Tate ranks", R, "divisor ranks", D)

    # Explicit elliptic curve point counts.
    for a, b in ((3, 2), (0, 1)):
        def f(x):
            return (x**3 + a * x + b) % 5

        points = 1 + sum(
            y * y % 5 == f(x)
            for x, y in product(range(5), repeat=2)
        )

        roots = sum(f(x) == 0 for x in range(5))

        assert (points, roots) == (
            (5, 0) if a == 3 else (6, 1)
        )

        print("Elliptic points and roots", points, roots)

    # Ordinary, almost-ordinary and supersingular families.
    for g in (2, 3, 4):
        for b in (0, 1, g):
            a = g - b
            R = [0] * (g + 1)
            D = R.copy()
            H = R.copy()

            for i, r, s in product(
                range(a + 1), range(b + 1), range(b + 1)
            ):
                if (r + s) % 2:
                    continue

                w = (
                    comb(a, i) ** 2
                    * comb(b, r)
                    * comb(b, s)
                )

                k = i + (r + s) // 2

                H[k] += w

                if (r - s) % 4 == 0:
                    R[k] += w

                if r == s:
                    D[k] += w

            print(
                "O,S,Tate,divisor,geometric",
                a, b, R, D, H
            )

            if g < 4:
                assert R == D

            if g == 4 and b == 4:
                assert R == [1, 16, 38, 16, 1]
                assert D == [1, 16, 36, 16, 1]
                assert H == [1, 28, 70, 28, 1]

    # Kummer rank calculation.
    ranks = []

    for L, M, t, h in (
        ([1, 3], [1, 3], 4, 4),
        ([1, 3], [1, 1, 2], 2, 2),
        ([1, 1, 2], [1, 1, 2], 4, 6),
    ):
        n = sum(gcd(x, y) for x in L for y in M)
        ranks.append((t + n, h + 16))

    assert ranks == [(10, 20), (8, 18), (14, 22)]

    print("Kummer arithmetic/geometric ranks", ranks)


def flags():
    # Exhaustive rank-two Smith-coordinate test at p=3.
    # Phi = [[a,3*b],[c,3*d]].
    for a, b, c, d in product(range(3), repeat=4):
        if (a * d - b * c) % 3 == 0:
            continue

        e = int(a % 3 == 0)
        v = Q(1, 2) if (a + 3 * d) % 3 == 0 else Q(0)

        assert 2 * v == e

    # Intersection of Re1 and R(e1+5e2) over Z/25.
    assert [
        a for a in range(25) if a * 5 % 25 == 0
    ] == [0, 5, 10, 15, 20]

    def cart(S, g):
        return [
            [
                int(3 * i - j in S)
                for j in range(1, g + 1)
            ]
            for i in range(1, g + 1)
        ]

    assert cart({3, 2, 0}, 1) == [[1]]
    assert cart({3, 1}, 1) == [[0]]
    assert cart({5, 0}, 2) == [[0, 0], [1, 0]]

    # Exterior square of the common H^1 position.
    pos = [[0] * 3 for _ in range(3)]
    pos[1][1] = 16

    for (i, j), (u, v) in combinations(
        product(range(2), repeat=2), 2
    ):
        pos[i + u][j + v] += 1

    assert pos == [
        [0, 1, 0],
        [1, 18, 1],
        [0, 1, 0],
    ]

    print("Common Kummer H^2 position", pos)

    # Finite projective plane over F_5.
    pts = [
        v for v in product(range(5), repeat=3)
        if next((x for x in v if x), 0) == 1
    ]

    assert len(pts) == 31

    lines = [
        {
            P for P in pts
            if sum(
                x * y for x, y in zip(P, L)
            ) % 5 == 0
        }
        for L in pts
    ]

    assert all(len(L) == 6 for L in lines)

    assert all(
        len(L & M) == 1
        for L, M in combinations(lines, 2)
    )

    # Exhaust the affine-coordinate lifts normalized by x0=0,x1=1.
    for a, b, c in product(range(5), repeat=3):
        x = [0, 1, 2 + 5 * a, 3 + 5 * b, 4 + 5 * c, 0]

        assert any(
            (s + 1 - t) % 25
            for s, t in zip(x, x[1:])
        )

    print("Filtration and finite-incidence certificates passed")


if __name__ == "__main__":
    start = perf_counter_ns()

    checks()
    weil()
    flags()
    fermat()

    print("Verified, elapsed nanoseconds", perf_counter_ns() - start)
