from fractions import Fraction as F
from itertools import permutations, product
from math import prod, comb


def rank(A):
    B = [list(map(F, row)) for row in A]
    i = 0
    for j in range(len(B[0])):
        h = next(
            (t for t in range(i, len(B)) if B[t][j]),
            None
        )
        if h is None:
            continue
        B[i], B[h] = B[h], B[i]
        a = B[i][j]
        B[i] = [x/a for x in B[i]]
        for t in range(i+1, len(B)):
            a = B[t][j]
            if a:
                B[t] = [
                    x-a*y for x, y in zip(B[t], B[i])
                ]
        i += 1
    return i


def mul(x, y):
    return tuple(x[i] for i in y)


def inv(x):
    return tuple(x.index(i) for i in range(len(x)))


def comm(x, y):
    return mul(mul(x, y), inv(mul(y, x)))


def word(w, e):
    for x in w:
        e = mul(e, x)
    return e


def derived(P, e):
    D = {comm(x, y) for x in P for y in P} | {e}
    while True:
        T = D | {mul(x, y) for x in D for y in D}
        if T == D:
            return T
        D = T


def groups():
    for n in (4, 5):
        e = tuple(range(n))
        P = {
            p for p in permutations(e)
            if n == 4 or
            sum(
                x > y
                for i, x in enumerate(p)
                for y in p[i+1:]
            ) % 2 == 0
        }

        D = derived(P, e)

        if n == 4:
            V = derived(D, e)
            assert [
                len(P),
                len(D),
                len(V),
                len(derived(V, e))
            ] == [24, 12, 4, 1]

            # The C2 coordinate accumulates independently by XOR.
            for bits in product(range(2), repeat=6):
                z = 0
                for b in bits:
                    z ^= b
                assert z == sum(bits) % 2

        else:
            assert D == P and len(P) == 60

            # The nonidentity elements whose fifth power is
            # the identity are exactly the five-cycles.
            C = {
                x for x in P
                if x != e and word([x]*5, e) == e
            }

            assert len(C) == 24
            assert C <= {
                comm(x, y) for x in C for y in C
            }

        # Find an explicit nonidentity involutory commutator.
        a, b, c = next(
            (x, y, z)
            for x in sorted(P)
            for y in sorted(P)
            for z in [comm(x, y)]
            if z != e and mul(z, z) == e
        )

        A = []
        for x in range(32):
            row = []
            for y in range(32):
                w = []
                for i in range(5):
                    u = a if x >> i & 1 else e
                    v = b if y >> i & 1 else e
                    w.extend([u, v, inv(u), inv(v)])

                t = (x & y).bit_count() % 2
                assert word(w, e) == (c if t else e)
                row.append(1-t)

            A.append(row)

        assert rank(A) == 32
        print(n, a, b, c, "rank", rank(A))


def pointers():
    n = 4
    rows = set()

    for f in product(range(n), repeat=n):
        rows.add(tuple(f[j] for j in range(n)))

    assert len(rows) == n**n

    # Exhaustive four-hop pointer evaluation.
    for f in rows:
        for g in rows:
            v = 0
            for h in (f, g, f, g):
                v = h[v]
            assert v == g[f[g[f[0]]]]

    # Exact inequalities in the deficiency proof.
    assert F(3, 2)**8 < 2**5

    for b in range(1, 65):
        assert sum(
            comb(b, i)*2**i for i in range(b+1)
        ) == 3**b

    n, k = 1024, 5
    print(
        "pointer bits at least",
        n//8-(k-1)*(10+2)
    )

    # Exact disjointness communication rank.
    A = [
        [int((x & y) == 0) for y in range(32)]
        for x in range(32)
    ]
    assert rank(A) == 32


def exp_bounds(x, m):
    # Exact strict lower and upper rational enclosures for exp(x).
    x = F(x)
    term = s = F(1)

    for j in range(1, m+1):
        term *= x/j
        s += term

    assert 0 < x < m+2

    return (
        s,
        s + term*x/(m+1)/(1-x/(m+2))
    )


def mixing():
    eps = F(1, 100)
    R = 99*(1-eps)/eps

    assert exp_bounds(9, 40)[1] < R
    assert R < exp_bounds(10, 40)[0]

    # Exact parity reconstruction from a uniform average.
    for L in range(1, 65):
        for s in range(L+1):
            a = F(s, L)
            y = L*a + 2*sum(
                (-1)**j * max(0, L*a-j)
                for j in range(1, L)
            )
            assert y == s % 2

    # Full rank does not preclude exponential attenuation.
    P = [
        [F(3, 4), F(1, 4)],
        [F(1, 4), F(3, 4)]
    ]

    assert rank(P) == 2

    v = [1, -1]
    for k in range(1, 21):
        v = [
            sum(a*b for a, b in zip(row, v))
            for row in P
        ]
        assert v == [F(1, 2**k), -F(1, 2**k)]

    print("exp threshold between 9 and 10")


def gate():
    # Exhaustive margin inequalities on denominator-eight
    # probability simplices.
    for m in range(2, 6):
        for c in product(range(9), repeat=m):
            if sum(c) != 8:
                continue

            if list(c) != sorted(c, reverse=True):
                continue

            q = [F(x, 8) for x in c]
            d = q[0]-q[1]

            assert (
                (1+(m-1)*d)/m
                <= q[0]
                <= (1+d)/2
            )

    # Exact four-hop path enumeration.
    q = [F(3, 4), F(1, 4)]
    paths = list(product(range(2), repeat=4))

    mass = {
        p: prod(q[i] for i in p)
        for p in paths
    }

    assert sum(mass.values()) == 1
    assert mass[(0,)*4] == F(81, 256)

    # Even numbers of parity errors can cancel.
    assert sum(
        w for p, w in mass.items()
        if sum(p) % 2 == 0
    ) == F(17, 32)

    print("path success", mass[(0,)*4])


def energy(A):
    return max(
        sum(
            x*x for j, x in enumerate(row)
            if i != j
        )
        for i, row in enumerate(A)
    )


def memory():
    for m in range(2, 13):
        for s in range(1, m+1):
            # Balanced unresolved bucket-sharing matrix.
            H = [
                [
                    int(i % s == j % s)
                    for j in range(m)
                ]
                for i in range(m)
            ]

            assert rank(H) == s
            assert energy(H) == (m-1)//s
            assert energy(H) >= F(m-s, s)

        # Rational regular-simplex Gram matrix.
        A = [
            [
                1 if i == j else -F(1, m-1)
                for j in range(m)
            ]
            for i in range(m)
        ]

        assert rank(A) == m-1
        assert energy(A) == F(1, m-1)

    # Exact hash occupancy calculation.
    m, B = 4, 5

    assert sum(
        len(set(h)) == m
        for h in product(range(B), repeat=m)
    ) == 120

    assert F(120, B**m) == prod(
        1-F(i, B) for i in range(m)
    )

    # Rank-two balanced memory, dimension-three simplex,
    # and injective graph addressing.
    W = [F(1), F(1, 3), F(0)]

    for k in (1, 2, 3, 4):
        print(
            "k", k, "robust",
            [k*w*F(3, 4)**2 < 1 for w in W]
        )


def graph():
    # Exhaustive Boolean reachability for every directed
    # graph on three vertices, including self-loops.
    for edges in range(1 << 9):
        E = [
            (i, j)
            for i in range(3)
            for j in range(3)
            if edges >> (3*i+j) & 1
        ]

        S = {0}

        for t in range(3):
            brute = {0}

            for h in range(1, t+1):
                for path in product(range(3), repeat=h):
                    if all(
                        e in E
                        for e in zip((0,)+path, path)
                    ):
                        brute.add(path[-1])

            assert S == brute

            S |= {
                j for i, j in E if i in S
            }

    # Hard edge selection versus aggregated answer mass.
    q = [F(2, 5), F(7, 20), F(1, 4)]

    assert q[0] > q[1]
    assert q[1]+q[2] > q[0]

    # Exact verified-branching cost thresholds.
    assert sum(q[:2])-q[0] > F(1, 5)
    assert sum(q[:2])-q[0] < F(2, 5)

    # Two independent fair bits.
    # Either component sees only one bit.
    # Their composition sees the ordered pair.
    pairs = list(product(range(2), repeat=2))

    assert all(
        sum(a == i for a, b in pairs) == 2
        for i in range(2)
    )

    assert len(set(pairs)) == 4


if __name__ == "__main__":
    groups()
    pointers()
    mixing()
    gate()
    memory()
    graph()
    print("OK")
