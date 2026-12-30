"""Cayley tables in zero-based product order, identity first."""

import itertools as it
import math
from screen import tally


def group(name, elems, mul):
    e = list(elems)
    index = {v: i for i, v in enumerate(e)}
    return name, [[index[mul(a, b)] for b in e] for a in e]


def cyclic_product(*orders):
    return group(
        "x".join("C%d" % o for o in orders),
        it.product(*(range(o) for o in orders)),
        lambda a, b: tuple((x + y) % m for x, y, m in zip(a, b, orders)),
    )


def meta(p, q, u, t=0):
    return group(
        f"M{p}.{q}.{u}.{t}",
        it.product(range(p), range(q)),
        lambda a, b: (
            (a[0] + pow(u, a[1], p) * b[0] + t * ((a[1] + b[1]) // q)) % p,
            (a[1] + b[1]) % q,
        ),
    )


def times(g, m):
    name, a = g
    return group(
        name + "xC" + str(m),
        it.product(range(len(a)), range(m)),
        lambda u, v: (a[u[0]][v[0]], (u[1] + v[1]) % m),
    )


def symmetric(n, even=False):
    perms = it.permutations(range(n))
    if even:
        perms = (p for p in perms if sum(i > j for i, j in it.combinations(p, 2)) % 2 == 0)
    return group(("A" if even else "S") + str(n), perms, lambda a, b: tuple(a[i] for i in b))


def all_groups():
    for n in range(20, 81):
        yield cyclic_product(n)
        for p in range(2, math.isqrt(n) + 1):
            if n % p == 0:
                yield cyclic_product(p, n // p)
            if n % (2 * p) == 0 and 2 * p * p <= n:
                yield cyclic_product(2, p, n // (2 * p))
        for q in range(2, n):
            if n % q:
                continue
            p = n // q
            for u in range(2, p):
                if pow(u, q, p) != 1:
                    continue
                if min(pow(u, i, p) for i in range(1, q) if math.gcd(q, i) == 1) == u:
                    yield meta(p, q, u)
        if n % 4 == 0:
            yield meta(n // 2, 2, n // 2 - 1, n // 4)
    sl = [x for x in it.product(range(3), repeat=4) if (x[0] * x[3] - x[1] * x[2]) % 3 == 1]
    sl.sort(key=lambda v: v != (1, 0, 0, 1))
    special = group(
        "SL23",
        sl,
        lambda a, b: tuple(
            (a[2 * i] * b[j] + a[2 * i + 1] * b[2 + j]) % 3 for i in range(2) for j in range(2)
        ),
    )
    for g in (symmetric(3), symmetric(4, True), symmetric(4), special):
        for m in range(1, 81):
            if 20 <= len(g[1]) * m <= 80:
                yield times(g, m)


if __name__ == "__main__":
    for name, m in all_groups():
        print(name, len(m))
        for r in m:
            print(*r)
        for w in range(5, 9):
            print(*(tally(2, w, d, 2 * len(m)) for d in range(6, 15)))
