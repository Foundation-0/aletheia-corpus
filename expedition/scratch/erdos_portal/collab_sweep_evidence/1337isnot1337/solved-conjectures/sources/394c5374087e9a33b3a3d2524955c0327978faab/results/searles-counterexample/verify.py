"""Replay the eight-weight Searles counterexample using exact integers."""

from csv import reader
from itertools import pairwise
from pathlib import Path

WEIGHTS = (35, 73, 96, 143, 192, 402, 420, 804)
FULL = (1 << len(WEIGHTS)) - 1


def subset_order(weights):
    assert len(weights) == len(WEIGHTS)
    assert all(weight > 0 for weight in weights)
    sums = [0]
    for weight in weights:
        sums += [value + weight for value in sums]
    assert len(set(sums)) == FULL + 1
    return sorted(range(FULL + 1), key=sums.__getitem__)


def translates(a, b):
    free = FULL ^ (a | b)
    yield a, b
    common = free
    while common:
        yield a | common, b | common
        common = (common - 1) & free


def verify():
    if not __debug__:
        raise RuntimeError("run the certificate with assertions enabled")
    order = subset_order(WEIGHTS)
    rank = {mask: i for i, mask in enumerate(order)}
    flippable = {
        (a, b) for a, b in pairwise(order)
        if a & b == 0 and all(rank[y] == rank[x] + 1 for x, y in translates(a, b))
    }
    assert len(flippable) == 35
    # The data specifies one positive representation for each flipped order.
    with Path(__file__).with_name("witnesses.csv").open(newline="") as stream:
        rows = reader(stream)
        assert next(rows) == ["left_mask", "right_mask", *(f"w{i}" for i in range(1, 9))]
        witnesses = {}
        for row in rows:
            a, b, *weights = map(int, row)
            assert (a, b) not in witnesses
            witnesses[a, b] = weights
    assert witnesses.keys() == flippable

    neighboring_orders = set()
    for (a, b), weights in witnesses.items():
        flipped = order[:]
        occupied = set()
        for left, right in translates(a, b):
            i, j = rank[left], rank[right]
            assert j == i + 1 and i not in occupied and j not in occupied
            occupied.update((i, j))
            flipped[i], flipped[j] = flipped[j], flipped[i]
        assert subset_order(weights) == flipped
        neighboring_orders.add(tuple(flipped))
    assert len(neighboring_orders) == 35
    assert (0, 1) not in flippable
    print("256 distinct subset sums, 35 flippable pairs, 35 distinct representable flips.")
    print("The eight-weight chamber has 35 facets. F_9 = 34.")


if __name__ == "__main__":
    verify()
