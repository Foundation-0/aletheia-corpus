"""Small exact checks for ARBITRARY-SLOPES.md. Run with Python 3."""

from itertools import combinations
from math import comb


def turn(p, q, r):
    return (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])


def convex(points):
    """Every vertex has a directed supporting edge with the rest strictly left."""
    return all(any(all(turn(p, q, r) > 0 for r in points if r not in (p, q))
                   for q in points if q != p)
               for p in points) if len(points) > 1 else True


def example():
    # Alternate cups and caps. Each local line splits the other three centers.
    centers = [(0, 3), (2, 8), (5, 6), (9, 12)]
    blocks = [[(1000 * x + 10 * j, 1000 * x * x + 10 * slope * j + (-1)**i * j * j)
               for j in range(3)] for i, (x, slope) in enumerate(centers)]
    points = [p for block in blocks for p in block]
    assert convex([block[0] for block in blocks])
    types = {}
    for triple in combinations([(i, p) for i, block in enumerate(blocks) for p in block], 3):
        labels, coords = zip(*triple)
        value = turn(*coords)
        assert value
        assert types.setdefault(labels, value > 0) == (value > 0)

    def side(i, j):
        return turn(*blocks[i][:2], blocks[j][0]) > 0

    for i in range(4):
        assert len({side(i, j) for j in range(4) if i != j}) == 2
    # Check the simultaneous contributions separately for each choice of centers.
    for size in range(2, 5):
        for chosen in combinations(range(4), size):
            expansion = []
            for i in chosen:
                directions = {side(i, j) for j in chosen if j != i}
                weight = 1
                if len(directions) == 1:
                    weight = 3 if directions.pop() == (turn(*blocks[i]) > 0) else 2
                expansion.extend(blocks[i][:weight])
            assert convex(expansion)
    return max(k for k in range(1, len(points) + 1)
               if any(convex(c) for c in combinations(points, k)))


def pairs():
    # Exhaust the possible sums of the two complementary arguments at saturation.
    count = 0
    for s in range(10, 129):
        for w in range(3, s // 2 - 1):
            for x in range(w, s - w + 1):
                y = s - x
                assert comb(w + x - 2, w - 1) + comb(w + y - 2, w - 1) <= comb(s - 1, w - 1)
                count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    largest, count = example(), pairs()
    assert largest == 7 and count == 160190
    print("Largest convex subset of the 12-point example:", largest)
    print("Saturated complementary pairs checked:", count)
