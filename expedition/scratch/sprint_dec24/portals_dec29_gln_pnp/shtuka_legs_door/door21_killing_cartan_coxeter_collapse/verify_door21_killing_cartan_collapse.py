"""Door 21. Exact Cartan-constituent arithmetic. See the accompanying proof.
The oracle uses no imported root, dimension, Weyl or mixed-content tables.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, product
from math import factorial, gcd, prod, comb
from os import environ


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def exact(a, b):
    q, r = divmod(a, b)
    check(not r, ("divisibility", a, b))
    return q


def val(x, p):
    check(x and p > 1, ("valuation domain", x, p))
    if p == 2:
        return (x & -x).bit_length() - 1
    s = 0
    while x % p == 0:
        x //= p
        s += 1
    return s


def leg(n, p):
    s = 0
    while n:
        n //= p
        s += n
    return s


def fact(t):
    return prod(map(factorial, t))


def multi(t):
    return fact(Counter(t).values())


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def transpose(A):
    return tuple(zip(*A))


def mv(A, x):
    return tuple(dot(a, x) for a in A)


def basis(n):
    return tuple(tuple(int(i == j) for i in range(n)) for j in range(n))


def primes(n):
    return tuple(
        p for p in range(2, n + 1) if all(p % i for i in range(2, p) if i * i <= p)
    )


EX = {
    "G2": (1, 5),
    "F4": (1, 5, 7, 11),
    "E6": (1, 4, 5, 7, 8, 11),
    "E7": (1, 5, 7, 9, 11, 13, 17),
    "E8": (1, 7, 11, 13, 17, 19, 23, 29),
}


def data(t, n):
    if t == "A":
        e = tuple(range(1, n + 1))
        hv = n + 1
        idx = n + 1
    elif t in "BC":
        e = tuple(range(1, 2 * n, 2))
        hv = 2 * n - 1 if t == "B" else n + 1
        idx = 2
    elif t == "D":
        e = tuple(sorted((*range(1, 2 * n - 2, 2), n - 1)))
        hv = 2 * n - 2
        idx = 4
    else:
        e = EX[t + str(n)]
        hv = {"G": 4, "F": 9}.get(t, 1 + max(e))
        idx = 9 - n if t == "E" else 1
    return e, hv, idx


def cartan(t, n):
    A = [[2 * x for x in e] for e in basis(n)]
    edges = [(i, i + 1) for i in range(n - 1)]
    if t == "D":
        edges[-1] = (n - 3, n - 1)
    if t == "E":
        edges = [(0, 2), (1, 3)] + edges[2:]
    for i, j in edges:
        A[i][j] = A[j][i] = -1
    if t == "B":
        A[-1][-2] = -2
    if t == "C":
        A[-2][-1] = -2
    if t == "G":
        A[0][1] = -3
    if t == "F":
        A[2][1] = -2
    return tuple(map(tuple, A))


def det(A):
    # Fraction-free elimination, including row exchanges
    B = list(map(list, A))
    sign = last = 1
    for i in range(len(A) - 1):
        k = next(k for k in range(i, len(A)) if B[k][i])
        if k != i:
            B[k], B[i] = B[i], B[k]
            sign = -sign
        a = B[i][i]
        for j in range(i + 1, len(A)):
            b = B[j][i]
            for k in range(i + 1, len(A)):
                B[j][k] = exact(a * B[j][k] - b * B[i][k], last)
        last = a
    return sign * B[-1][-1]


def positive(A):
    todo = list(basis(len(A)))
    found = set(todo)
    while todo:
        a = todo.pop()
        for i, r in enumerate(A):
            b = a[:i] + (a[i] - dot(r, a),) + a[i + 1 :]
            if b not in found:
                found.add(b)
                todo.append(b)
                check(len(found) <= 240, "root count")
    P = sorted((a for a in found if min(a) >= 0), key=lambda b: (sum(b), b))
    check(found == set(P) | {tuple(-x for x in a) for a in P}, "signs")
    check(all(all(x <= y for x, y in zip(a, P[-1])) for a in P), "highest")
    return P


def weyl(A):
    # Orbit of the final fundamental coweight in each prefix parabolic.
    order = 1
    for k in range(1, len(A) + 1):
        todo = [(0,) * (k - 1) + (1,)]
        seen = set(todo)
        while todo:
            x = todo.pop()
            for i, v in enumerate(x):
                if v:
                    y = tuple(x[j] - v * A[i][j] for j in range(k))
                    if y not in seen:
                        seen.add(y)
                        todo.append(y)
        order *= len(seen)
    return order


def analyze(t, n):
    e, hv, index = data(t, n)
    A = cartan(t, n)
    R = positive(A)
    S = positive(transpose(A))
    h = 1 + sum(R[-1])
    m = len(R) * 2
    check(
        m == n * h == 2 * sum(e) == 2 * len(S) and h == 1 + max(e) == 1 + sum(S[-1]),
        "degrees",
    )
    for P in (R, S):
        check(
            Counter(map(sum, P)) == Counter(j for x in e for j in range(1, x + 1)),
            "heights",
        )
    scales = [1] * n
    if t == "B":
        scales[-1] = 2
    if t == "C":
        scales[:-1] = [2] * (n - 1)
    if t == "G":
        scales[0] = 3
    if t == "F":
        scales[2:] = [2, 2]
    check(
        all(
            A[i][j] * scales[j] == A[j][i] * scales[i]
            for i in range(n)
            for j in range(n)
        ),
        "length ratios",
    )
    theta_dual = tuple(exact(x, b) for x, b in zip(R[-1], scales))
    check(theta_dual in S and hv == 1 + sum(theta_dual), "coroot of highest root")
    twice = tuple(map(sum, transpose(S)))
    check(mv(transpose(A), twice) == (2,) * n and det(A) == index, "rho and index")
    W = weyl(A)
    check(W == prod(x + 1 for x in e), "Weyl order")
    H = prod(map(sum, R))
    check(H == fact(e), "height product")
    E = factorial(m) * 2**m * H**2
    signed = factorial(m) * prod(-(dot(mv(A, x), twice) ** 2) for x in R)
    check(
        signed == (-1) ** len(R) * E and Fraction(1, signed).denominator == E, "scalar"
    )
    check(
        factorial(m) == sum((-1) ** i * comb(m, i) * i**m for i in range(m + 1)),
        "full projection",
    )
    print("m h hv index W", m, h, hv, index, W)
    print("theta, coroot(theta), theta(dual)", R[-1], theta_dual, S[-1])
    print("twice rho coroot coordinates", twice, "exponents", e)
    print("signed E", signed)
    print("signed E sha256", sha256(str(signed).encode("ascii")).hexdigest())
    return A, R, e, h, E, H, twice


def repeated(t, n, R, H, twice):
    # The target class of the dual highest weight is -rho^vee.
    if all(x % 2 == 0 for x in twice):
        return 1
    if t == "A":
        d = n + 1
        k = d // 2
        s = 2 ** val(k, 2)

        # Orbit of (k // s) times the s-th fundamental weight.
        check(d % 2 == 0 and val(comb(d, s), 2) == 1, "A central class")
        return 2
    if t in "BD":
        check((n * (n + (1 if t == "B" else -1)) // 2) % 2 == 1, "odd class")
        return 2 ** val(2 * n, 2)
    if t == "C":
        return 2**n
    check(t == "E" and n == 7, "remaining central class")
    dims = [exact(prod(sum(x) + x[i] for x in R), H) for i in (1, 4, 6)]
    check(dims == [912, 27664, 56] and gcd(*dims) == 8, "odd dimensions")
    return 8


def change_lattice(T, p, k, d):
    """Polar substitution last = d*z - sum(previous), modulo p**k.
    States store the sorted completed axes, unprocessed axes, residual degree.
    """
    mod = p**k
    B = {
        ((), a[:i] + a[i + 1 :], j): x % mod
        for a, x in T.items()
        if x % mod
        for i, j in enumerate(a)
    }
    rank = len(next(iter(T)))
    for _ in range(rank - 1):
        V = {}
        for (done, t, z), c in B.items():
            for i, j in enumerate(t):
                if i and j == t[i - 1]:
                    continue
                rest = t[:i] + t[i + 1 :]
                for h in range(max(0, done[-1] - j) if done else 0, z + 1):
                    if rest and j + h > rest[0] + z - h:
                        break
                    if not rest and pow(d, z - h, mod) == 0:
                        continue
                    x = c * comb(j + h, h) * (-1) ** h % mod
                    if not x:
                        continue
                    slot = (done + (j + h,), rest, z - h)
                    V[slot] = (V.get(slot, 0) + x) % mod
        B = {t: x for t, x in V.items() if x}
    return {
        done + (z,): x * d**z % mod for (done, _, z), x in B.items() if x * d**z % mod
    }


def classical_prime(t, n, p):
    """Expand the two alternants together, grouped by their relative permutation.
    An omitted orbit has polar valuation strictly above the current trial value.
    """
    e = {
        "A": range(1, n + 1),
        "B": range(1, 2 * n, 2),
        "C": range(1, 2 * n, 2),
        "D": range(0, 2 * n, 2),
    }[t]
    d = {"A": n + 1, "B": 2, "C": 1, "D": 2}[t]
    f = [leg(i, p) for i in range(4 * n + 1)]
    base = 2 * sum(f[i] for i in e)
    pref = 2 * n if t == "C" and p == 2 else 0
    coeffs = [[f[x + r] - f[x] - f[r] for r in e] for x in e]
    for level in range(leg(n * (1 + max(e)) * 2, p) + 1):
        order = sorted(range(n), key=lambda l: sum(c <= level for c in coeffs[l]))
        sign = (-1) ** sum(x > y for l, y in enumerate(order) for x in order[:l])
        choices = [
            [
                (k, r + e[l], coeffs[l][k])
                for k, r in enumerate(e)
                if coeffs[l][k] <= level
            ]
            for l in order
        ]

        @lru_cache(None)
        def lower(mask):
            l = mask.bit_count()
            if l == n:
                return 0
            return min(
                (
                    c + lower(mask | 1 << k)
                    for k, u, c in choices[l]
                    if not mask >> k & 1
                ),
                default=level + 1,
            )

        if lower(0) > level:
            continue
        total = Counter()

        def go(l, mask, a, rem, s):
            if l == n:
                total[tuple(sorted(a))] += s
                return
            if lower(mask) > rem:
                return
            for k, u, c in choices[l]:
                if mask >> k & 1 or c > rem:
                    continue
                m = a.count(u)
                cc = c + f[m + 1] - f[m]
                if cc <= rem:
                    go(
                        l + 1,
                        mask | 1 << k,
                        a + [u],
                        rem - cc,
                        -s if (mask >> k).bit_count() % 2 else s,
                    )

        go(0, 0, [], level, sign)
        T = {a: exact(c * fact(a) * multi(a), p**base) for a, c in total.items() if c}
        if not T:
            continue
        if d % p == 0:
            W = change_lattice(T, p, level + 1, d)
        else:
            W = {a: c for a, c in T.items() if c % (p ** (level + 1))}
        if W:
            a = min(W)
            check(
                val(W[a], p) == level and sum(a) == 2 * sum(e), "first nonzero residue"
            )
            return base + level + pref, a, ("kernel" if d % p == 0 else "axes")
    raise ArithmeticError("finite source bound")


def classical_case(t, n, h):
    # Coordinates are differences from the last entry in A. Otherwise ordinary
    # Euclidean coordinates. Clear the lattice index before shifting to dominance.
    scale = {"A": n + 1, "B": 2, "C": 1, "D": 2}[t]
    e = {
        "A": range(1, n + 1),
        "B": range(1, 2 * n, 2),
        "C": range(1, 2 * n, 2),
        "D": range(0, 2 * n, 2),
    }[t]
    check(all(a + b == h for a, b in zip(e, reversed(e))), "complement permutation")
    # Balanced diagonal entries are positive after taking absolute values.
    balanced = (
        factorial(n) * factorial(h) ** n * scale ** (n * h) * (4**n if t == "C" else 1)
    )
    labels = []
    for i in range(n):
        y = [scale * j for j in basis(n)[i]]
        if t == "A":
            check(sum(y) % (n + 1) == 0, "A kernel")
        if t in "BD":
            check(sum(y) % 2 == 0, "even lattice")
        last = {
            "A": y[-1],
            "B": y[-1],
            "C": 2 * y[-1],
            "D": y[-2] + y[-1] if n > 1 else 0,
        }[t]
        labels.append(tuple(a - b for a, b in zip(y, y[1:])) + (last,))
    res = {}
    for p in primes(h):
        v, a, frame = classical_prime(t, n, p)
        check(v > 0, "factorial lower")
        res[p] = v
        print("minimum", p, v, frame, a)
    return res, [(balanced, (h,) * n, labels)]


def full_small(t, R):
    """Full expansion in fundamental coweights, det Cartan = 1."""
    n = len(R[0])
    D = {(0,) * n: 1}
    for root in R * 2:
        out = Counter()
        for i, x in enumerate(root):
            if x:
                for a, v in D.items():
                    out[a[:i] + (a[i] + 1,) + a[i + 1 :]] += v * x
        D = out
    check(sum(D.values()) == prod(map(sum, R)) ** 2, "all coefficients")
    entries = {a: c * fact(a) for a, c in D.items()}
    M = gcd(*entries.values())
    check(M == {"G": 345600, "F": 1342818994461121865318400000000}[t], "Door 17 mixed")
    print("full expansion", len(D))
    return M, [(x, a, basis(n)) for a, x in sorted(entries.items())]


def parts(s, k, lo=0, hi=120, step=1):
    if k == 1:
        if lo <= s <= hi and (s - lo) % step == 0:
            yield (s,)
        return
    for i in range(lo, min(hi, (s - step * k * (k - 1) // 2) // k) + 1, step):
        for p in parts(s - i, k - 1, i + step, hi, step):
            yield (i,) + p


def axes(n):
    return (
        [tuple(2 * int(i == j) - 2 * int(j == 5) for j in range(8)) for i in range(5)]
        + [(1, 1, 1, 1, 1, -5, 1, -1)]
        if n == 6
        else [tuple(2 * int(i == j) - 1 for j in range(7)) + (5,) for i in range(7)]
        if n == 7
        else [tuple(4 * int(i == j) for j in range(8)) for i in range(8)]
    )


def roots(n):
    R = []
    for i, j in combinations(range(8), 2):
        for b in (-2, 2) if n == 8 else (-2,):
            if n != 6 or (i < 6) == (j < 6):
                R.append(tuple(2 * int(l == i) + b * int(l == j) for l in range(8)))
    for v in product((1, -1), repeat=8):
        if v[0] > 0 and (
            n == 8
            and prod(v) == -1
            or n < 8
            and sum(v) == 0
            and (n == 7 or sum(v[:6]) == 0)
        ):
            R.append(v)
    return R


def orbit(n):
    # Enumerate regular Weyl orbit modulo S5, S7, W(D8), respectively.
    # The state is 4*w(rho). The root list and evaluation axes are doubled.
    R = roots(n)
    axis = axes(n)
    d = 5 if n == 6 else n
    rho = tuple(map(sum, zip(*R)))
    print("root", n, len(R), rho, flush=True)

    def canon(w):
        a = tuple(map(abs, w)) if n == 8 else w[:d]
        sign = (-1) ** sum(x > y for i, y in enumerate(a) for x in a[:i])
        b = sorted(a)
        if n == 8 and prod(w) < 0:
            b[0] = -b[0]
        return tuple(b) + w[d:], sign

    root, sg = canon(rho)
    seen = {root: sg}
    stack = [root]
    while stack:
        v = stack.pop()
        for s in R:
            j = dot(v, s)
            if j % 4:
                raise ArithmeticError
            b, sg = canon(tuple(x - y * (j // 4) for x, y in zip(v, s)))
            c = -seen[v] * sg
            if b in seen:
                if seen[b] != c:
                    raise ValueError(b, v, s)
            else:
                stack.append(b)
                seen[b] = c
    check(len(seen) == {6: 432, 7: 576, 8: 135}[n], "W cosets")
    cs = Counter()
    for w, c in seen.items():
        v = tuple(dot(e, w) // 8 for e in axis)
        if any(dot(e, w) % 8 for e in axis):
            raise ArithmeticError
        if n == 7 and v[0] + v[-1] > 0:
            v = tuple(-x for x in reversed(v))
        cs[v] += c
    return cs


def calc(n):
    # Weyl denominator at its first nonzero homogeneous degree.
    # Ordered exponents select one entry per alternating orbit.
    # Dynamic Laplace expansion reuses every shared exponent prefix.
    cs = orbit(n)
    print("cosets", len(cs), flush=True)
    d = 5 if n == 6 else n
    rr = range(d)
    A = {}
    tables = []
    for k in range(1, d + 1):
        old = list(combinations(rr, k - 1))
        tables.append(
            [
                [
                    (old.index(cols[:i] + cols[i + 1 :]), j, (-1) ** (k - 1 - i))
                    for i, j in enumerate(cols)
                ]
                for cols in combinations(rr, k)
            ]
        )
    for p in range(2 if n == 8 else 1):
        N = len(roots(n))
        tt = [
            t + ((N - j,) if n == 6 else ())
            for j in (range(N + 1) if n == 6 else (N,))
            for t in parts(j, d, p, 78, 2 if n == 8 else 1)
        ]
        dd = dict.fromkeys(tt, 0)
        check(max(map(max, tt)) <= 78, "exponent bound")
        for v, c in cs.items():
            if p and not v[0]:
                continue
            powers = [[x**a for x in v] for a in range(79)]
            cache = {(): [1]}

            def wedge(t):
                if t in cache:
                    return cache[t]
                w = wedge(t[:-1])
                h = powers[t[-1]]
                a = [sum(w[i] * h[j] * z for i, j, z in l) for l in tables[len(t) - 1]]
                cache[t] = a
                return a

            for t in tt:
                dd[t] += c * wedge(t[:d])[0] * (powers[t[-1]][-1] if n == 6 else 1)
        for t, v in dd.items():
            if v:
                b = prod(factorial(x) for x in t)
                v *= 128 if n == 8 else 1
                if v % b:
                    raise ValueError(t, v)
                A[t] = v // b
        print("alternating expansion, cumulative orbit count", len(A), flush=True)
    return A


def change7(A):
    layers = [A]
    for k in range(1, 43):
        u = Counter()
        for t, v in layers[-1].items():
            for i, x in enumerate(t):
                if x and (not i or x > t[i - 1] + 1):
                    u[t[:i] + (x - 1,) + t[i + 1 :]] += x * v
        layers.append({t: exact(c, k) for t, c in u.items() if c})
    cur = layers.pop()
    while layers:
        saved = layers.pop()
        u = Counter({t: v * 5 ** (42 - len(layers)) for t, v in saved.items()})
        for t, v in cur.items():
            for i, x in enumerate(t):
                if i == 6 or x + 1 < t[i + 1]:
                    u[t[:i] + (x + 1,) + t[i + 1 :]] -= v
        cur = u
    if any(v % 5**42 for v in cur.values()):
        raise ValueError
    return {t: v // 5**42 for t, v in cur.items() if v}


def target(A, t, d):
    t = tuple(sorted(t[:d], key=lambda x: t[:d].count(x))) + t[d:]
    last = t.index(t[d - 1])

    def rec(i, uu, bb, sign):
        if i == last:
            if uu[-1] > t[i]:
                return 0
            b = bb + [t[i] - x for x in uu]
            v = A.get(tuple(sorted(b)) + ex, 0)
            if v:
                return (
                    sign
                    * v
                    * (-1) ** sum(x > y for i, y in enumerate(b) for x in b[:i])
                )
            return 0
        s = 0
        for k, x in enumerate(uu):
            if x > t[i]:
                continue
            if i and t[i] == t[i - 1] and x < t[i] - bb[-1]:
                continue
            if t[i] - x in bb:
                continue
            s += rec(i + 1, uu[:k] + uu[k + 1 :], bb + [t[i] - x], sign * (-1) ** k)
        return s

    tot = 0
    for a, v in A.items():
        ex = tuple(x - y for x, y in zip(t[d:], a[d:]))
        if any(x < 0 for x in ex) or any(x > y for x, y in zip(a[:d], sorted(t[:d]))):
            continue
        tot += v * rec(0, a[:d], [], 1)
    return tot * prod(map(factorial, t)) * prod(map(factorial, Counter(t[:d]).values()))


def frame(n, mode):
    # Recover simple root pairings and check the entire embedded root system
    # against the Cartan generator. Signs and scaling are fixed by doubled vectors.
    R = roots(n)
    U = set(R)
    simple = [
        x for x in R if not any(tuple(a - b for a, b in zip(x, y)) in U for y in R)
    ]
    check(len(simple) == n, "indecomposable roots")
    A = tuple(tuple(exact(dot(x, y), 4) for y in simple) for x in simple)
    P = positive(A)
    check(len(P) == len(R) and det(A) == 9 - n, "embedded type")
    check({mv(transpose(simple), x) for x in P} == U, "embedded roots")
    Y = axes(n)
    if mode == "A7":
        Y = [tuple(2 * int(j == i) for j in range(7)) + (-2,) for i in range(7)]
    if mode == "spin8":
        Y = [tuple(2 * int(j == i) - 1 for j in range(8)) for i in range(8)]
    B = [tuple(exact(dot(x, y), 4) for x in simple) for y in Y]
    idx = exact(abs(det(B)), 9 - n)
    check(
        idx == {"A7": 2, "spin8": 3}.get(mode, {6: 1, 7: 5, 8: 256}[n]), "frame index"
    )
    # Each vector expressed in the coroot basis by Cramer's rule.
    for b in B:
        for i in range(n):
            check(
                det(A[:i] + (b,) + A[i + 1 :]) % (9 - n) == 0, "root lattice membership"
            )
    if mode == "spin8" or (n == 7 and mode == "main"):
        # Recover the mod-2 reflection directions used in the binary elimination.
        for k in [1, 5] if n == 8 else [3]:
            J = range(k)
            check(
                any(
                    tuple(u % 2 for u in mv(B, x))
                    == tuple(int(i not in J) for i in range(n))
                    and all(
                        exact(det(B[:i] + [mv(A, x)] + B[i + 1 :]), 9 - n) % 2
                        == int(i in J)
                        for i in range(n)
                    )
                    for x in P
                ),
                "reflection",
            )
    print("frame", mode, "index", idx, "simple pairings in embedded order", B)
    return B


def tr(A):
    # Rank-one Taylor shift. Seven bits per strictly increasing exponent.
    bits = tuple(1 << i for i in range(0, 56, 7))
    cur = {sum(i * b for i, b in zip(t, bits)): x >> 56 for t, x in A.items()}
    if any(x % (1 << 56) for x in A.values()):
        raise ValueError
    layers = [cur]
    for i in range(1, 93):
        new = {}
        get = new.get
        for a, x in cur.items():
            e = a
            prev = -1
            for b in bits:
                y = e & 127
                if y > prev + 1:
                    new[a - b] = get(a - b, 0) + x * y
                prev = y
                e >>= 7
        cur = {k: exact(v, i) for k, v in new.items() if v}
        layers.append(cur)
    for i in range(91, -1, -1):
        new = {a: x << (92 - i) for a, x in layers[i].items()}
        layers[i] = None
        get = new.get
        for a, x in cur.items():
            e = a
            for b in bits:
                y = e & 127
                e >>= 7
                if (e & 127) != y + 1:
                    new[a + b] = get(a + b, 0) - x
        cur = new
    return cur


def binary_groups(A, n, limit):
    # c is the ordinary coefficient. Keep exact minima of c * a!.
    G = defaultdict(dict)
    floor = 121
    for a, x in A.items():
        if n == 8:
            if not x:
                continue
            x = exact(x, 1 << 156)
            a = tuple((a >> i) & 127 for i in range(0, 56, 7))
        l = val(x, 2)
        check(a[-1] < 64 and sum(a) == (120 if n == 8 else 63), "binary degree")
        v = sum(a) + l - sum(i.bit_count() for i in a)
        floor = min(floor, v)
        if v <= limit:
            h = tuple(sum(x >> i & 1 for x in a) for i in range(7))
            G[v, l, h][a] = x
    print(
        "binary orbit count, D minimum, retained",
        len(A),
        floor,
        sum(map(len, G.values())),
        flush=True,
    )
    return floor, G


def binary_candidates(G, n, cap):
    # Each binary column has at most n ones. c counts incoming carries,
    # b is the remaining budget for all outgoing carries.
    def carry(h, c, b, pre=()):
        if not h:
            if c <= n:
                yield pre + (c,)
            return
        for a in range(max(0, (h[0] + c - n + 1) // 2), min(b, (h[0] + c) // 2) + 1):
            yield from carry(h[1:], a, b - a, pre + (h[0] + c - 2 * a,))

    least = min(g[0] for g in G)
    groups = sorted({(v, h[:6]) for v, l, h in G if v <= cap - least})
    keep = {}
    for i, (v, h) in enumerate(groups):
        for w, j in groups[i:]:
            if v + w > cap:
                break
            for t in carry(tuple(x + y for x, y in zip(h, j)), 0, cap - v - w):
                keep[t] = min(keep.get(t, cap + 1), v + w + sum(h) + sum(j) - sum(t))

    # Fill rows in nondecreasing order by splitting each block of equal
    # prefixes into a zero block and a one block, most significant bit first.
    def gen(t, b, gr):
        if not t:
            if sum(j - j.bit_count() for i, j in gr) <= b:
                yield gr
            return

        def rec(s, gs, pre):
            if not gs:
                if not s:
                    yield from gen(t[:-1], b, pre)
                return
            (i, j), *rest = gs
            for z in range(max(0, s - sum(j for i, j in rest)), min(j, s) + 1):
                yield from rec(
                    s - z,
                    rest,
                    pre
                    + (((2 * i, j - z),) if j > z else ())
                    + (((2 * i + 1, z),) if z else ()),
                )

        yield from rec(t[-1], gr, ())

    out = defaultdict(list)
    for t, z in keep.items():
        for gr in gen(t, cap - z, ((0, n),)):
            l = z + sum(j - j.bit_count() for i, j in gr)
            if any(i % 2 and j % 2 for i, j in gr):
                l += 1
            if l <= cap:
                out[t].append(tuple(i for i, j in gr for _ in range(j)))
    return out


def pivot_order(t):
    d = Counter(t)
    l = sum(x - x.bit_count() for x in d.values()) + int(
        any(i % 2 and x % 2 for i, x in d.items())
    )
    return -l, -max(d.values()), -multi(t), -sum(x.bit_count() for x in t)


def free_coordinates(g, n):
    """Row reduction over F2 on the minimal binary degree of a hypothetical
    nonzero rescaled tensor. Each kept equation is a reflection identity.
    Dropping equations is safe. Nonpivots are checked by direct convolution.
    """
    R = {}
    C = {t: 1 << i for i, t in enumerate(g)}

    def add(z):
        while z:
            i = z.bit_length() - 1
            if i not in R:
                R[i] = z
                return
            z ^= R[i]

    def row(u, e):
        def rec(x, b):
            if b == 0:
                return C.get(tuple(sorted(x + [e0 - sum(x)])), 0)
            r = b & -b
            y = rec(x, b - r)
            for i, j in enumerate(x):
                if j & r:
                    x[i] -= r
                    y ^= rec(x, b - r)
                    x[i] += r
            return y

        e0 = sum(u) + e
        return rec(list(u), mask ^ e) ^ C.get(tuple(sorted(u + (e,))), 0)

    if n == 8:
        mask = 0
        for x in g[0]:
            mask |= x
        # Reflections supported on one axis. The trial row need not itself
        # belong to the allowed support.
        for a in g:
            for i, e in enumerate(a):
                u = a[:i] + a[i + 1 :]
                if (mask ^ e).bit_count() <= 2:
                    add(row(u, e))
                if (mask ^ e).bit_count() <= 1:
                    b = e
                    while b:
                        r = b & -b
                        for j, x in enumerate(u):
                            if not x & r:
                                add(row(u[:j] + (x + r,) + u[j + 1 :], e - r))
                        b -= r
    k = 5 if n == 8 else 3
    # Each occupied donor bit can move once to a vacant recipient.
    # Two or more moves of the same bit cancel in pairs.
    for a in g:
        if len(R) == len(g):
            break
        for I in combinations(range(n), k):
            x = [a[i] for i in I] + [a[i] for i in range(n) if i not in I]
            moves = []
            size = 1
            for r in (1, 2, 4, 8, 16, 32, 64):
                m = [
                    (i, j, r)
                    for i in range(k, n)
                    if x[i] & r
                    for j in range(k)
                    if not x[j] & r
                ]
                if m:
                    moves.append(m)
                    size *= 1 + len(m)
            if size > (800 if n == 8 else 600):
                continue

            def nxt(b):
                if b == len(moves):
                    return C.get(tuple(sorted(x)), 0)
                z = nxt(b + 1)
                for i, j, r in moves[b]:
                    x[i] -= r
                    x[j] += r
                    z ^= nxt(b + 1)
                    x[i] += r
                    x[j] -= r
                return z

            add(nxt(0) ^ C[a])
    return [g[i] for i in range(len(C)) if i not in R]


def binary_entry(t, cap, G, floor):
    """Polar coefficient, up to its odd factorial units, modulo 2**(cap+1)."""
    mult = sum(j - j.bit_count() for j in Counter(t).values())
    cost = sum(t) - sum(j.bit_count() for j in t) + mult
    lim = cap - cost
    sym = int(any(y % 2 and c % 2 for y, c in Counter(t).items()))
    T = tuple(sum(x >> i & 1 for x in t) for i in range(7))
    # group in unordered pairs with minimal budget
    gs = [g for g in G if g[0] <= cap - mult - sym - floor and g[1] <= lim - sym]
    pairs = defaultdict(list)
    for id1, (v, l, h) in enumerate(gs):
        for w, k, j in gs[id1:]:
            if l + k + sym > lim or v + w + sym + mult > cap:
                continue
            c = 0
            for x, y, z in zip(h, j, T):
                c = (x + y + c - z) // 2
                if c < 0:
                    break
            else:
                a = (v, l, h)
                b = (w, k, j)
                if len(G[a]) > len(G[b]):
                    a, b = b, a
                pairs[a].append(b)
    tot = 0
    num = 0
    n = Counter(t).most_common()[0][0]
    t = tuple(sorted((x for x in t if x != n), key=lambda x: (x.bit_count(), x))) + (
        n,
    ) * t.count(n)
    last = t.index(n)
    srt = tuple(sorted(t))
    masks = [1 << i for i in range(128)]
    cost_table = [
        [x.bit_count() + (y - x).bit_count() - y.bit_count() for x in range(y + 1)]
        for y in t
    ]
    for g1, bb in pairs.items():
        D = {
            sum(masks[x] for x in b): (c * (1 + int(g1 != g2)))
            for g2 in bb
            for b, c in G[g2].items()
            if all(x <= y for x, y in zip(b, srt))
        }
        if not D:
            continue
        limit = cap - mult - sym - g1[0] - min(g[0] for g in bb)
        for a, d in G[g1].items():
            if any(y > x for y, x in zip(a, srt)):
                continue

            def rec(i, uu, seen, sgn, slack, prev):
                nonlocal tot, num
                if i == last:
                    if uu[-1] > n:
                        return
                    for x in uu:
                        y = n - x
                        p = masks[y]
                        if seen & p:
                            return
                        if (seen >> y).bit_count() & 1:
                            sgn = -sgn
                        seen |= p
                    z = D.get(seen)
                    if z:
                        num += 1
                        tot += sgn * d * z
                    return
                for k, x in enumerate(uu):
                    if x > t[i]:
                        break
                    if i and t[i] == t[i - 1] and x < prev:
                        continue
                    rem = slack - cost_table[i][x]
                    if rem < 0:
                        continue
                    y = t[i] - x
                    p = masks[y]
                    if seen & p:
                        continue
                    rec(
                        i + 1,
                        uu[:k] + uu[k + 1 :],
                        seen | p,
                        -sgn if (k + (seen >> y).bit_count()) & 1 else sgn,
                        rem,
                        x,
                    )

            rec(0, a, 0, 1, limit, 0)
    return tot << cost


def binary_bound(n, A, cap, probe=False):
    minimum = 103 if n == 8 else 50
    floor, G = binary_groups(A, n, cap - minimum)
    check(floor == minimum, "D binary minimum")
    del A
    D = binary_candidates(G, n, cap)
    count = sum(map(len, D.values()))
    print("candidate entries, digit patterns", count, len(D), flush=True)
    free = []
    for shape, g in sorted(D.items(), key=lambda a: (sum(a[0]), a[0])):
        g.sort(key=pivot_order)
        free.extend(free_coordinates(g, n))
    print("binary equations: rank, nonpivots", count - len(free), len(free), flush=True)
    mod = 1 << (cap + 1)
    for t in free:
        x = binary_entry(t, cap, G, floor)
        if probe and x % mod:
            print("sharp binary witness", t, val(x, 2), flush=True)
            return val(x, 2)
        check(x % mod == 0, ("nonzero binary residue", t, val(x, 2) if x else 0))
    print(
        "direct nonpivot checks", len(free), "all vanish modulo 2^", cap + 1, flush=True
    )
    return cap + 1


def orbit_lower(A, d, p, cap):
    f = [val(factorial(i), p) for i in range(241)]
    # The last coordinate is fixed under S5 in E6.
    M = defaultdict(list)
    for t, x in A.items():
        sh = tuple(sum(j // p**l % p for j in t[:d]) for l in range(7))
        M[(val(x, p) + sum(f[j] for j in t), sh, t[d:])].append((t[:d], x))
    lo = min(z[0] for z in M)
    print("lo", lo, "groups", len(M), flush=True)
    R = Counter()
    tot = 0
    hits = 0
    for i, (a, h, e) in enumerate(M):
        if a + lo > cap:
            continue
        for b, g, q in list(M)[i:]:
            if a + b > cap:
                continue
            same = (a, h, e) == (b, g, q)
            z = tuple(x + y for x, y in zip(e, q))
            lim = (
                cap
                - a
                - b
                - sum(f[i] for i in z)
                + sum(f[i] for i in e + q)
                - int(p == 2 and not same)
            )
            if lim < 0:
                continue
            c = 0
            rem = lim
            for x, y in zip(h, g):
                c = max(0, (x + y + c - d * (p - 1) + p - 1) // p)
                rem -= c
            if rem < 0:
                continue
            L = M[(a, h, e)]
            B = M[(b, g, q)]
            tot += len(L) * len(B)
            for j, (u, w) in enumerate(L):
                for t, x in B[j if same else 0 :]:
                    ss = same and u == t
                    bound = lim - int(p == 2 and same and not ss)
                    if bound < 0:
                        continue
                    opts = [
                        [
                            (k, r + y, f[r + y] - f[r] - f[y])
                            for k, y in enumerate(t)
                            if f[r + y] - f[r] - f[y] <= bound
                        ]
                        for r in u
                    ]
                    opts0 = sorted(range(d), key=lambda j: len(opts[j]))
                    if not opts[opts0[0]]:
                        continue
                    sg = (-1) ** sum(
                        x > y for i, y in enumerate(opts0) for x in opts0[:i]
                    )

                    def visit(l, mask, vals, r, s):
                        nonlocal hits
                        if l == d:
                            hits += 1
                            R[tuple(sorted(vals)) + z] += s
                            return
                        for k, y, cost in opts[opts0[l]]:
                            if mask >> k & 1 or cost > r:
                                continue
                            n = vals.count(y)
                            c = cost + f[n + 1] - f[n]
                            if c <= r:
                                visit(
                                    l + 1,
                                    mask | 1 << k,
                                    vals + [y],
                                    r - c,
                                    -s if (mask >> k).bit_count() & 1 else s,
                                )

                    visit(0, 0, [], bound, sg * w * x * (1 + int(not ss)))
    print("attempts", tot, hits, len(R), flush=True)
    for t, c in R.items():
        check(c * fact(t) * multi(t[:d]) % (p ** (cap + 1)) == 0, ("lower fails", p, t))
    print("certified lower", p, cap + 1)


def exceptional(n):
    A = calc(n)
    d = 5 if n == 6 else n
    Y = frame(n, "main")
    L = gcd(*(x * fact(t) for t, x in A.items()))
    lower = {p: 2 * val(L, p) for p in primes({6: 12, 7: 18, 8: 30}[n])}
    print("D factorial content (frame)", L)
    entries = []

    def add(ts, B=A, axes_used=Y):
        for t in ts:
            x = abs(target(B, t, d))
            check(x and sum(t) == 2 * len(roots(n)), "target degree and nonzero")
            print("polar entry", t, x, flush=True)
            entries.append((x, t, axes_used))

    if n == 6:
        orbit_lower(A, 5, 2, 55)
        orbit_lower(A, 5, 3, 26)
        lower.update({2: 56, 3: 27})
        add(
            [
                (11, 12, 14, 15, 15, 5),
                (18, 8, 8, 8, 8, 22),
                (12, 14, 14, 14, 14, 4),
                (12,) * 6,
                (8,) * 5 + (32,),
                (14,) * 5 + (2,),
            ]
        )
    if n == 7:
        B = change7(A)
        lower[5] = 2 * min(val(x * fact(t), 5) for t, x in B.items())
        add([(2, 19, 19, 19, 19, 24, 24)], B, frame(7, "A7"))
        add(
            [
                (1, 7, 15, 15, 26, 31, 31),
                (7, 7, 17, 17, 26, 26, 26),
                (13, 13, 20, 20, 20, 20, 20),
                (0,) + (21,) * 6,
                (33, 33) + (12,) * 5,
                (30,) + (16,) * 6,
                (18,) * 7,
            ]
        )
        orbit_lower(A, 7, 3, 46)
        lower[3] = 47
        lower[2] = binary_bound(n, A, 108)
    if n == 8:
        add(
            [
                (8, 24, 26, 26, 26, 26, 52, 52),
                (24,) * 6 + (48, 48),
                (18, 18) + (34,) * 6,
                (12, 12) + (36,) * 6,
                (22,) * 4 + (38,) * 4,
                (28,) * 6 + (36, 36),
                (30,) * 8,
            ]
        )
        orbit_lower(A, 8, 3, 98)
        orbit_lower(A, 8, 5, 44)
        lower.update({3: 99, 5: 45})
        spin = frame(8, "spin8")
        D = tr(A)
        check(len(D) == 930912, "all strict partitions")
        B = {
            tuple((a >> i) & 127 for i in range(0, 56, 7)): exact(x, 1 << 156)
            for a, x in D.items()
            if x
        }
        add([(23,) + (31,) * 7], B, spin)
        del B
        lower[2] = binary_bound(n, D, 210)
        if environ.get("DOOR21_REFINE") == "1":
            for trial in (211, 212):
                lower[2] = binary_bound(n, D, trial, True)
                if lower[2] == trial:
                    print("resolved minimum", trial)
                    break
    return lower, entries


ANCHORS = {
    "F4": "082f87dbfff22ab4ff45c0b4d1047f0f8c47d5b00605fee8ad4807571980ef3c",
    "E6": "0760f40f4fb9c2c42ba19561c679fa0639d4ec6b849b45bc43a500a7698107d1",
    "E7": "d23a1e6a3dffb1e4d451c7141909d294cc8bd8eb24c3891072f3293831429225",
    "E8": "2fe1328ec84abc98fe6e995eb2b47d69906f4f42fd6034946b9696a3cc77620f",
}


def verify_case(t, n):
    name = t + str(n)
    print("\n==", name, "==", flush=True)
    A, R, e, h, E, H, twice = analyze(t, n)
    m = n * h
    if name in ANCHORS:
        check(
            sha256(str((-1) ** len(R) * E).encode("ascii")).hexdigest()
            == ANCHORS[name],
            "Door 17 fixed",
        )
    if name == "G2":
        check(E == 28252663971840000, "G2 fixed")
    f = repeated(t, n, R, H, twice)
    rep = factorial(m) * (f * H) ** 2
    check(E % rep == 0, "repeated divides fixed")
    print("H, class factor, R", H, f, rep)
    ps = primes(m)
    small = primes(h)
    gone = tuple(p for p in ps if p > h)
    if t in "ABCD":
        lo, cert = classical_case(t, n, h)
        hi = lo.copy()
    elif t in "FG":
        M, cert = full_small(t, R)
        lo = {p: val(M, p) for p in small}
        hi = lo.copy()
        dual = positive(transpose(A))
        check({tuple(reversed(a)) for a in dual} == set(R), "dual by reversal")
        Mdual, _ = full_small(t, dual)
        check(Mdual == M, "dual mixed")
    else:
        lo, cert = exceptional(n)
        hi = {p: min(val(c, p) for c, a, Y in cert) for p in small}
        if name == "E8" and environ.get("DOOR21_REFINE") == "1":
            hi[2] = lo[2]
        check(
            all(lo[p] == hi[p] for p in small if not (name == "E8" and p == 2)),
            "sharp exponents",
        )
    # All displayed witnesses are compressed as multiplicities and labels.
    # Add E*(2 rho^vee) to EVERY displayed axis for a dominant lift.
    uncovered = set(gone)
    for x, a, Y in cert:
        new = sorted(p for p in uncovered if x % p)
        if not new:
            continue
        check(len(a) == len(Y) == n and min(a) >= 0 and sum(a) == m, "witness size")
        lifted = [tuple(c + 2 * E for c in y) for y in Y]
        check(all(min(y) > 0 for y in lifted), "regularity")
        print(
            "witness multiplicities", a, "simple pairings before common shift", tuple(Y)
        )
        print("removed primes and unsigned residues", [(p, x % p) for p in new])
        uncovered.difference_update(new)
    check(not uncovered, "large prime cover")
    print("above m use 2rho^vee repeated m times")
    L = prod(p ** lo[p] for p in small)
    U = prod(p ** hi[p] for p in small)
    check(rep % U == U % L == 0 and set(lo) == set(small), "ideal inclusions")
    check(
        prod(p ** val(E, p) for p in ps) == E
        and prod(p ** val(rep, p) for p in ps) == rep,
        "supports",
    )
    print("q fixed repeated mixed_lower mixed_upper")
    for p in ps:
        a = leg(m, p) + 2 * sum(leg(k, p) for k in e)
        check(
            val(E, p) == a + m * int(p == 2) and val(rep, p) == a + 2 * val(f, p),
            "valuation checks",
        )
        if p <= h:
            check(
                m > n * (p - 1)
                and lo[p] >= max(leg(h, p), 2 * val(H * f, p) + int(p == 2)),
                "independent lower bounds",
            )
        print(p, val(E, p), val(rep, p), lo.get(p, 0), hi.get(p, 0))
    print(
        "rad fixed and repeated",
        prod(ps),
        "rad mixed",
        prod(small),
        "removed",
        len(gone),
    )
    if L == U:
        print("M", L)
    else:
        print(
            "certified divisibility L | M | U", L, U, "uncertainty factor", exact(U, L)
        )
    print(
        "SUMMARY",
        name,
        m,
        h,
        len(ps),
        len(small),
        len(gone),
        "lower",
        lo,
        "upper",
        hi,
        flush=True,
    )
    return lo, hi, len(gone)


def main():
    check(
        environ.get("CUDA_VISIBLE_DEVICES") == "",
        "set CUDA_VISIBLE_DEVICES to the empty string",
    )
    print("Door 21 | exact integer Cartan scalars | CPU only")
    print("Lift rule for witnesses: add 2*abs(E) to every simple pairing.")
    totals = Counter()
    dual = {}
    count = 0
    for t, a, b in [
        ("A", 1, 12),
        ("B", 2, 10),
        ("C", 2, 10),
        ("D", 4, 10),
        ("G", 2, 2),
        ("F", 4, 4),
        ("E", 6, 8),
    ]:
        for n in range(a, b + 1):
            low, high, gone = verify_case(t, n)
            if t == "B":
                dual[n] = low
            if t == "C":
                check(transpose(cartan("C", n)) == cartan("B", n), "Langlands duality")
                check(
                    dual[n].keys() == low.keys()
                    and all(low[p] == dual[n][p] for p in low if p != 2),
                    "dual support and odd valuations",
                )
                print("dual B/C v2", n, dual[n][2], low[2])
            totals[t] += gone
            count += 1
    check(count == 42 and sum(totals[t] for t in "GFE") == 92, "coverage")
    print("row removals", dict(totals), "total", totals.total())
    print("PASS 42 cases | all supports | no residue characteristic exclusions")


if __name__ == "__main__":
    main()
