"""Full primitive-normal determinant and a framed alternating probe."""

from itertools import product
from math import gcd
from fractions import Fraction as F


def check(b, msg):
    if not b:
        raise ValueError(msg)


lines = ((1, 2, 3), (1, 4, 5), (1, 7, 6), (2, 4, 6), (2, 5, 7), (3, 4, 7), (3, 6, 5))


def units():
    planes = [{1 if i == 0 else 0 if i == 1 else i for i in (0,) + t} for t in lines]
    planes += [set(range(8)) - s for s in planes]
    for i, s in product(range(8), (-2, 2)):
        yield tuple(s * (i == j) for j in range(8))
    for plane in planes:
        for signs in product((-1, 1), repeat=4):
            row = dict(zip(sorted(plane), signs))
            yield tuple(row.get(i, 0) for i in range(8))


def axis(i, n):
    return tuple(int(j == i) for j in range(n))


def rays():
    for i in range(3):
        yield tuple(2 * x for x in axis(i, 27))
    for slot in range(3):
        for u in units():
            yield (
                tuple(2 * (i != slot) for i in range(3))
                + (0,) * (8 * slot)
                + u
                + (0,) * (16 - 8 * slot)
            )


def eliminate(A):
    A = [list(r) for r in A]
    rank = 0
    d = 1
    for j in range(len(A[0])):
        pivot = next((i for i in range(rank, len(A)) if A[i][j]), None)
        if pivot is None:
            continue
        if pivot != rank:
            A[pivot], A[rank] = A[rank], A[pivot]
            d = -d
        v = A[rank]
        d *= v[j]
        for i in range(rank + 1, len(A)):
            if A[i][j]:
                c = F(A[i][j], v[j])
                A[i] = [x - c * y for x, y in zip(A[i], v)]
        rank += 1
    return rank, d


base = (0, 0, 1, 1, 0, 0, 0, 0)


def normal(slot, z, d=1):
    k = (slot + 1) % 3
    row = [d * x for x in axis(k, 3)]
    for i in range(3):
        row.extend(
            z if i == slot else (0,) * 8 if i == k else tuple(d * x for x in base)
        )
    return tuple(row)


def normals():
    for slot in range(3):
        yield normal(slot, base)
        for i in range(8):
            if slot == 0 and i < 2:
                yield normal(slot, ((3, 1), (-1, 3))[i] + (1,) * 6, 3)
            elif i in (2, 3):
                yield normal(slot, tuple(x - 2 * (j == i) for j, x in enumerate(base)))
            else:
                yield normal(slot, tuple(int(j in (2, i)) for j in range(8)))


R = list(rays())
N = list(normals())
check(len(set(R)) == 723 and eliminate(R)[0] == 27, "cone span")
inc = set()
for row in N:
    check(gcd(*row) == 1, "primitive")
    vals = [sum(x * y for x, y in zip(row, v)) for v in R]
    active = [v for v, x in zip(R, vals) if not x]
    check(min(vals) == 0 and eliminate(active)[0] == 26, "support")
    inc.add(len(active))
check(
    len(N) == 27 and eliminate(N)[0] == 27 and abs(eliminate(N)[1]) == 640,
    "determinant",
)
print("normal determinant", eliminate(N)[1], "incidence counts", sorted(inc))


def phi(i, j, k):
    for a, b, c in lines:
        if (i, j, k) in ((a, b, c), (b, c, a), (c, a, b)):
            return 1
        if (i, k, j) in ((a, b, c), (b, c, a), (c, a, b)):
            return -1
    return 0


r = (2, 4, 6)
for i, slope in enumerate((4, 4, -4)):
    d = r[i] + 1
    other = [j for j in r if j != r[i]]
    check(phi(d, *other) == 0 and phi(*r) == 1, "raw")
    check(all(phi(1, d, j) == 0 for j in other), "raw mixed")
    check(-4 * sum(phi(1, d, j) for j in r) == slope, "framed")
check(
    phi(1, 2, 3) == 1 and phi(1, 4, 5) == 1,
    "reflection fixing first line and flipping second",
)
print("framed probe slopes", [-4 * sum(phi(1, d, j) for j in r) for d in (3, 5, 7)])
