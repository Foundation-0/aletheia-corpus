"""Exact checks for the N2 mathematics report. Standard library only.
Run with python3 -I -B astra_n2_math_check.py. Logs are descriptive.
"""

import json
from fractions import Fraction as Q
from itertools import combinations, pairwise
from math import comb, factorial, isqrt, lcm, log2


def submasks(mask):
    s = mask
    while s:
        yield s
        s = (s - 1) & mask
    yield 0


def prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p) + 1))


def band_test(a):
    # Work in the group ring of commuting involutions. From input A to output B
    # before F, every path has tag R_(A xor B), so just store its coefficient.
    full = (1 << a) - 1
    band = [i for i in range(full + 1) if (2 * i.bit_count() - a) ** 2 <= 4 * a]
    u = max(i.bit_count() for i in band)
    assert u == min(a, (a + isqrt(4 * a)) // 2)
    assert 4 * len(band) >= 3 * (full + 1)
    for src in band:
        x = [0] * (full + 1)
        for mid in band:
            if src & mid == src:
                for bot in submasks(mid):
                    x[bot] += (-1) ** ((mid ^ src).bit_count())
        for out in band:
            c = sum((-1) ** j.bit_count() * x[j] for j in submasks(out ^ full))
            assert c == (src == out), (a, src, out, c, x)
    # Raw ladder recursion, counting paths to each vertex.
    layer = {(1 << u) - 1: 1}
    for k in range(u + 1):
        assert len(layer) == comb(u, k)
        assert set(layer.values()) == {factorial(k)}
        if prime(k):
            assert all(
                v % k == 0 and (v // factorial(k)) % k == 1 for v in layer.values()
            )
        new = {}
        for s, v in layer.items():
            for i in range(a):
                if s & (1 << i):
                    j = s ^ (1 << i)
                    new[j] = new.get(j, 0) + v
        layer = new
    return {
        "a": a,
        "u": u,
        "retained": len(band),
        "basis_pairs": len(band) ** 2,
        "factorial_primes": [p for p in range(2, u + 1) if prime(p)],
    }


def band_taylor_trial(a, m, u, mask):
    size = 1 << a
    weight = [i.bit_count() for i in range(size)]
    coeff = [pow(factorial(k), -1, m) for k in range(u + 1)]

    def project(v):
        return [x if a - u <= w <= u else 0 for x, w in zip(v, weight)]

    signs = [(-1) ** ((mask >> j) & 1) for j in range(a)]

    def rise(v, sign):
        y = [0] * size
        for k in reversed(range(u + 1)):
            y = [
                (
                    v[i] * coeff[k]
                    + sign
                    * sum(signs[j] * y[i ^ (1 << j)] for j in range(a) if i & (1 << j))
                )
                % m
                if weight[i] <= u - k
                else 0
                for i in range(size)
            ]
        return project(y)

    v = project([(i * i + 7 * i + mask + 1) % m for i in range(size)])
    part = rise(v, -1)
    total = part.copy()
    for k in range(1, u + 1):
        part = [
            sum(signs[j] * part[i | (1 << j)] for j in range(a) if not i & (1 << j)) % m
            if weight[i] <= u - k
            else 0
            for i in range(size)
        ]
        total = [(x + coeff[k] * y) % m for x, y in zip(total, part)]
    z = [x * (-1) ** w for x, w in zip(total, weight)]
    assert rise(z, 1)[::-1] == [x * (-1) ** mask.bit_count() % m for x in v]


def taylors():
    """Test the band-restricted recurrence on vectors, with independent sign labels."""
    count = 0
    for a in range(1, 9):
        size = 1 << a
        u = min(a, (a + isqrt(4 * a)) // 2)
        for m in (3, 5, 7, 11, 25, 49, 251):
            if any(m % q == 0 for q in range(2, u + 1) if prime(q)):
                try:
                    pow(factorial(u), -1, m)
                except ValueError:
                    continue
                raise AssertionError("nonunit factorial admitted")
            for mask in (0, 1, size // 2, size - 1, 0b10101010 & (size - 1)):
                band_taylor_trial(a, m, u, mask)
                count += 1
    return count


def walsh():
    counts = {}
    for n in range(1, 7):
        N = 1 << n
        for m in (2, 3, 5, 7, 9, 25, 251, 256, 257):
            for j in range(N):
                d = [(-1) ** (i & j).bit_count() % m for i in range(N)]
                v = [int(i == j) for i in range(N)]
                for k in range(n):
                    b = 1 << k
                    for i in range(N):
                        if not (i & b):
                            x, y = v[i], v[i + b]
                            v[i], v[i + b] = (x + y) % m, (x - y) % m
                z = [
                    sum((-2) ** s.bit_count() for s in submasks(i & j)) % m
                    for i in range(N)
                ]
                assert v == d == z
                assert sum(t * t for t in v) % m == N % m
                if m % 2 == 0:
                    assert all(t * (m // 2) % m == m // 2 for t in v)
                counts[m] = counts.get(m, 0) + N
    return counts


def cyclic():
    checks = []
    for m, N, w in [(17, 8, 2), (25, 4, 7), (9, 2, 8), (257, 16, 2)]:
        assert pow(w, N, m) == 1
        assert all(
            sum(pow(w, j * k, m) for k in range(N)) % m == 0 for j in range(1, N)
        )
        for i in range(N):
            v = [pow(w, i * j, m) for j in range(N)]
            for h in range(N):
                z = sum(x * pow(w, -h * j, m) for j, x in enumerate(v)) * pow(N, -1, m)
                assert z % m == (i == h)
        checks.append([m, N, w])
    assert pow(4, 3, 9) == 1 and (1 + 4 + 4**2) % 9 == 3
    return checks


def mm(a, b):
    return [[sum(x * y for x, y in zip(r, c)) for c in zip(*b)] for r in a]


def diag(a, b):
    return [[a, 0], [0, b]]


def denominator_checks():
    h = [[1, 1], [1, -1]]
    t = mm(h, mm(diag(3, 1), mm(h, mm(diag(1, 2), h))))
    assert t == [[8, 0], [10, -6]]
    assert mm(diag(Q(1, 8), Q(1, 10)), mm(t, diag(1, Q(-5, 3)))) == [[1, 0], [1, 1]]
    d = 2**1 * 2**8 - 2**2 * 2**4
    assert d == 448 and d % 7 == 0
    # Signed-shift example: invert X^9-X^6 mod X^256+1 via 1-X^3.
    p, m = 3, 256
    assert m > (1 << 4) * p**2

    def shift(v, k):
        z = [0] * m
        for i, t in enumerate(v):
            a, j = divmod(i + k, m)
            z[j] = (-1) ** a * t % p
        return z

    v = [1] + [0] * (m - 1)  # the polynomial 1
    inv = [0] * m
    for j in range(m):
        inv = [(x - y * pow(2, -1, p)) % p for x, y in zip(inv, shift(v, 3 * j - 6))]
    assert [(x - y) % p for x, y in zip(shift(inv, 9), shift(inv, 6))] == v
    rows = [[1, 0], [0, 1], [1, 1], [1, 8]]
    dets = [a * d - b * c for (a, b), (c, d) in combinations(rows, 2)]
    assert all(dets) and [
        q for q in [2, 3, 5, 7, 11] if any(d % q == 0 for d in dets)
    ] == [2, 7]
    primes = [q for q in range(2, 257) if prime(q)]
    l = lcm(*range(1, 257))
    assert l.bit_length() == 363 and max(primes) == 251 and factorial(256) % l == 0
    first = next(a for a in range(1000) if (a + isqrt(4 * a)) // 2 >= 251)
    assert first == 460 and 2 * lcm(*range(1, 256)) == l
    return {
        "shear": t,
        "first_251": first,
        "lcm_log2": log2(l),
        "byte_primes": len(primes),
        "signed_shift_test": [p, m],
        "mds_minors": dets,
    }


def shift_witness(N, k, d, m):
    # In coordinates x_j=sqrt(P_j)c_j, P_j=prod_{r<j}(9r+8)/(9r),
    # the shift is unweighted. Store P_j with a common integer denominator.
    weights = [9 ** (N - 1) * factorial(N - 1)]
    q0 = 1
    for j in range(1, N):
        assert weights[-1] % (9 * j) == 0
        weights.append(weights[-1] // (9 * j) * (9 * j + 8))
        if j < m:
            q0 *= 9 * j + 8
    x = [q0 * weights[0] // w if j < m else 0 for j, w in enumerate(weights)]
    assert all(x[j] * weights[j] == q0 * weights[0] for j in range(m))
    old = sum(w * y * y for w, y in zip(weights, x))
    # Each step solves y_j=(x_j+d*y_(j-1))/(1+d).
    # After k steps store the value at j (zero based) times (1+d)^(k+j).
    a = [v * (d + 1) ** j for j, v in enumerate(x)]
    for _ in range(k):
        for j in range(1, N):
            a[j] += d * a[j - 1]
    new = sum(
        w * (z * (d + 1) ** (N - 1 - j)) ** 2
        for j, (w, z) in enumerate(zip(weights, a))
    )
    den = old * (d + 1) ** (2 * (N - 1 + k))
    assert 9 * new > 25 * den
    lo = isqrt(new * 10**12 // den)
    assert lo**2 * den <= new * 10**12 < (lo + 1) ** 2 * den
    return {"N": N, "k": k, "s": "1/" + str(d), "support": m, "lower_millionths": lo}


def kreiss_checks():
    # Coefficients in the averaged constrained Hessian and variance identity.
    out = []
    for u, v in [(1, 10), (1, 3), (1, 2), (3, 4)]:
        r = Q(u, v)
        K = (1 + r * r) / (1 - r * r)
        D = (1 + r) / (1 - r)
        d = 2 * r / (1 + r * r)
        b = 1 - D**-2
        p = 2 / (1 + b)
        g = lambda z, b=b: ((z - 1) * (1 + b) ** 2 + (1 - b) ** 2) / 2
        assert g(p) == 1 - b and g(2) - g(p) == b * (1 + b)
        assert p * (1 + b) == 2
        A = K * K * d * (1 - d) / 2
        assert K * K - 1 == K * K * d * d == A * (D * D - 1)
        assert K * K * d == A * (D * D + 1)
        C = 8 * (1 + (2 / d - 1) * K) ** 2 * K * K * d * (1 - d)
        gap = min(b / 2, 1 / (2 * D * D * (4 / b**2 + C * D**2)))
        assert 0 < gap < b and gap * (1 / (b - gap) ** 2 + C * D**2) < 1 / D**2
        out.append(
            {
                "K": str(K),
                "b": str(b),
                "gap": str(gap),
                "time_log_exponent": 2 * log2(K),
            }
        )
    # Gram kernel for both components of a complex vector.
    grid = [Q(i, 20) for i in [0, 1, 4, 8, 15, 20]]
    for v in [[1, -5, 9, 1, 2, -3], [-1, 2, -3, 1, 4, -3]]:
        eng = sum(
            x * y * (1 - abs(s - t)) for x, s in zip(v, grid) for y, t in zip(v, grid)
        )
        assert (
            eng
            == sum(
                (b - a) * (sum(v[:i]) ** 2 + sum(v[i:]) ** 2)
                for i, (a, b) in enumerate(pairwise(grid), 1)
            )
            >= 0
        )
    return out


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to keep checks enabled.")
    result = {
        "bands": [band_test(a) for a in range(1, 9)],
        "walsh_entries": walsh(),
        "modular_taylor_trials": taylors(),
        "cyclic_checks": cyclic(),
        "denominators": denominator_checks(),
        "kreiss": kreiss_checks(),
        "shift_witnesses": [
            shift_witness(*args)
            for args in [
                (128, 10, 7, 64),
                (512, 10, 26, 200),
                (512, 40, 8, 128),
                (512, 120, 3, 100),
            ]
        ],
    }
    print(json.dumps(result, indent=2))
