"""Compare the two root lengths for the ambient F4 and G2 gradings."""

from sympy import Matrix

if not __debug__:
    raise RuntimeError("Run without -O. The checks use assertions.")


def fold(B, c, m):
    x = Matrix([m - sum(c)] + [1] * len(c))
    while min(x) < 0:
        i = list(x).index(min(x))
        x -= x[i] * B[:, i]
    return list(x)


for t, B, c, ms in [
    (
        "F",
        [
            [2, -1, 0, 0, 0],
            [-1, 2, -1, 0, 0],
            [0, -1, 2, -2, 0],
            [0, 0, -1, 2, -1],
            [0, 0, 0, -1, 2],
        ],
        [2, 3, 4, 2],
        [4, 8],
    ),
    ("G", [[2, 0, -1], [0, 2, -1], [-1, -3, 2]], [3, 2], [3]),
]:
    for m in ms:
        print(t, m, fold(Matrix(B), c, m))
# Verify centralizer dimensions by summing weight zero and weight one.
from itertools import product


def inner(x, y):
    return sum(a * b for a, b in zip(x, y))


def verify(roots, n, v):
    # s is the coroot of v
    from fractions import Fraction

    s = [Fraction(2 * x, inner(v, v)) for x in v]
    heights = [inner(s, x) for x in roots]
    assert all(h == int(h) for h in heights)
    return n + heights.count(0) + heights.count(1)


R = [x for x in product([-2, 0, 2], repeat=4) if inner(x, x) in [4, 8]]
R += list(product([-1, 1], repeat=4))
assert len(R) == 48
# twice the standard F4 coordinates, short root e4.
assert verify(R, 4, (0, 0, 0, 2)) == 30
B2 = [x for x in R if x[:2] == (0, 0)]
assert len(B2) == 8 and verify(B2, 2, (0, 0, 0, 2)) == 4
print("F4 short", 30, "dimension of deformation", 5 * 48 // 8 - 30)
g2 = [(1, 0), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2)]
for s, b in [((2, -3), 6), ((-1, 2), 8)]:
    c = 2 + sum((2 if inner(s, v) == 0 else int(abs(inner(s, v)) == 1)) for v in g2)
    assert c == b
    print("G2", s, b, "dimension of deformation", 2 * 12 // 3 - b)
