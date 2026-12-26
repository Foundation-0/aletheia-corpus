"""Check the two root shells and the nine-coordinate construction directly."""

from itertools import combinations, product
from math import comb


def _roots(n):
    # Doubled coordinates. In dimension four use only the even coset.
    points = [(0,) * n]
    for parity in range(1 if n == 4 else 2):
        for x in product(range(-2 + parity, 3, 2), repeat=n):
            if sum(x) % 4 == 0 and sum(t * t for t in x) == 8:
                points.append(x)
    spectrum = {
        sum((a - b) ** 2 for a, b in zip(x, y))
        for x, y in combinations(points, 2)
    }
    if len(points) != {4: 25, 8: 241}[n] or spectrum != {8, 16, 24, 32}:
        raise AssertionError("Root shell or centre")
    return [len(points), len(spectrum), 0]


def _johnson():
    # Multiply each coordinate by 72 and store a + b sqrt(105) as (a, b).
    # The two scales in the original coordinates are (-5 ± sqrt(105)) / 8.
    points = []
    for support in combinations(range(9), 5):
        points.append([(8 * (9 * (i in support) - 5), 0) for i in range(9)])
    for sign in (-1, 1):
        for i in range(9):
            offsets = [9 * (j == i) - 1 for j in range(9)]
            points.append([(-5 * t, sign * t) for t in offsets])
    n = len(points)
    labels = [[0] * n for _ in points]
    colours = {}
    for i, j in combinations(range(n), 2):
        rational = radical = 0
        for (a, b), (c, d) in zip(points[i], points[j]):
            x, y = a - c, b - d
            rational += x * x + 105 * y * y
            radical += 2 * x * y
        key = rational, radical
        labels[i][j] = colours.setdefault(key, 1 << len(colours))
    if n != 144 or (0, 0) in colours:
        raise AssertionError("Coincident points or incorrect size")

    count = 0
    for a, b, c, d in combinations(range(n), 4):
        seen = (labels[a][b] | labels[a][c] | labels[a][d]
                | labels[b][c] | labels[b][d] | labels[c][d])
        if seen.bit_count() == 6:
            raise AssertionError(("Rainbow", a, b, c, d))
        count += 1
    if count != comb(144, 4):
        raise AssertionError("Missing quadruples")
    return [n, len(colours), count]


def verify_geometry():
    return {"D4": _roots(4), "E8": _roots(8), "J9": _johnson()}


if __name__ == "__main__":
    print(verify_geometry())
