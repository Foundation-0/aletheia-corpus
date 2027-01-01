"""Check the list of planes and the finite-plane argument for pair 45."""
from collections import Counter
import csv
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path


def check_table():
    labels, divisible = [], []
    with Path(__file__).with_name("cases.tsv").open(encoding="utf-8") as table:
        for row in csv.DictReader(table, delimiter="\t"):
            indices = []
            for interval in row["pairs"].split(","):
                lo, _, hi = interval.partition("-")
                indices.extend(range(int(lo), int(hi or lo) + 1))
            assert len(indices) == int(row["count"]), row["argument"]
            assert row["divisible"] in ("yes", "no")
            labels.extend(indices)
            if row["divisible"] == "yes":
                divisible.extend(indices)
    assert sorted(labels) == list(range(1, 51))
    assert sorted(divisible) == list(range(1, 42)) + list(range(46, 51))
    print("Conjugate pairs: 50, divisible: 46, remaining: 42-45")


PLANE = frozenset(product(range(3), repeat=2))


def add(p, q):
    return ((p[0] + q[0]) % 3, (p[1] + q[1]) % 3)


def sums(a, b):
    return {add(p, q) for p in a for q in b}


def is_cap(points):
    return all(add(add(p, q), r) != (0, 0) for p, q, r in combinations(points, 3))


def signed_sets():
    # Six points would give 21 distinct unordered sums in a group of order 18.
    group = list(product(sorted(PLANE), (0, 1)))
    for n in range(6):
        for points in combinations(group, n):
            pairs = {(add(p, q), i ^ j)
                     for (p, i), (q, j) in combinations_with_replacement(points, 2)}
            if len(pairs) != n * (n + 1) // 2:
                continue
            d0, d1 = ({p for p, i in points if i == sign} for sign in (0, 1))
            assert not (d0 & d1)
            assert n <= 4 and max(len(d0), len(d1)) <= 3
            assert min(len(d0), len(d1)) <= 1 and is_cap(d0) and is_cap(d1)
            yield d0, d1


def check_plane():
    caps = []
    for size in range(10):
        for t in combinations(sorted(PLANE), size):
            if is_cap(t):
                assert size <= 4
                if size == 4:
                    caps.append(set(t))
            double = sums(t, t)
            if size >= 4:
                assert sums(double, t) == PLANE
                assert len(double) >= 7
            if size >= 5:
                assert double == PLANE
    counts = Counter()
    complete = Counter()
    for d0, d1 in signed_sets():
        counts[len(d0) + len(d1)] += 1
        if len(d0) + len(d1) != 4:
            continue
        for s in caps:
            if s & (d0 | d1):
                continue
            g0, g1 = PLANE - s - d0, PLANE - s - d1
            assert sums(g0, sums(g0, g0) | sums(g1, g1)) == PLANE
            if len(g0) < 4:
                assert (len(d0), len(d1)) == (3, 1)
                assert sums(g0, sums(g1, g1)) == PLANE
            complete[len(d0), len(d1)] += 1
    assert complete[3, 1] > 0 and complete[1, 3] == complete[3, 1]
    print("Signed Sidon sets by size:", dict(sorted(counts.items())))
    print("Four-point caps:", len(caps))
    print("Equality cases by sign counts:", dict(sorted(complete.items())))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    check_table()
    check_plane()
