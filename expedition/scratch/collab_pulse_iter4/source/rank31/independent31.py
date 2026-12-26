#!/usr/bin/env python3
"""Check A.json and B.json from their indexed entries, with Python 3.10+.

All 73 positions are distinct indices. The first four of the 35 spatial
coordinates carry the symplectic form, and the last 31 lie in its radical.
The separate height coordinate uses the multiplication law
    (v,h)(w,k) = (v+w, h+k+2*omega(v,w))   over F_3.
No code from the construction or the other two verifiers is imported.
"""
from collections import Counter
import json
from math import factorial
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def ternary(row, size):
    return (isinstance(row, list) and len(row) == size
            and all(type(x) is int and 0 <= x < 3 for x in row))


def read_witness(path):
    data = json.loads(path.read_text(encoding="utf-8"))
    vectors, heights = data["coordinates"], data["height"]
    require(type(data["r"]) is int and data["r"] == 31, "Wrong rank")
    require(isinstance(vectors, list) and len(vectors) == 73
            and all(ternary(v, 35) for v in vectors), "Invalid spatial data")
    require(ternary(heights, 73), "Invalid heights")
    return vectors, heights


def neutral_selections(vectors):
    # Check each nonzero column at the last index where it can change.
    # An identically zero column needs no check. Both choices of each bit
    # are retained whenever all columns completed so far have sum zero.
    last = [[] for _ in vectors]
    for column in zip(*vectors):
        support = [i for i, x in enumerate(column) if x]
        if support:
            last[support[-1]].append(column)

    def visit(i, chosen):
        if i == len(vectors):
            if chosen:
                yield chosen
            return
        for indices in (chosen, chosen + (i,)):
            if all(sum(col[j] for j in indices) % 3 == 0 for col in last[i]):
                yield from visit(i + 1, indices)

    yield from visit(0, ())


def omega(v, w):
    return v[0]*w[1] - v[1]*w[0] + v[2]*w[3] - v[3]*w[2]


def order_counts(active, base):
    # Start with the sum of ALL individual heights, including central terms.
    # For each subset S, track this base plus its ordering correction. Appending
    # j as last factor adds 2*omega(sum of the preceding vectors, v_j).
    # All orderings of a fixed subset have the same spatial sum.
    m = len(active)
    counts = [[0, 0, 0] for _ in range(1 << m)]
    counts[0][base % 3] = 1
    for mask in range(1, 1 << m):
        indices = [i for i in range(m) if mask & (1 << i)]
        for j in indices:
            before = mask ^ (1 << j)
            # Including j in the sum is harmless since omega(v_j,v_j) = 0.
            shift = 2 * sum(omega(active[i], active[j]) for i in indices)
            for h, n in enumerate(counts[before]):
                counts[mask][(h + shift) % 3] += n
    require(sum(counts[-1]) == factorial(m), "Missing orders")
    return counts[-1]


def verify(label, minimum):
    vectors, heights = read_witness(Path(__file__).with_name(label + ".json"))
    distribution, orders = Counter(), [0, 0, 0]
    shortest = len(vectors)
    for indices in neutral_selections(vectors):
        active = [vectors[j] for j in indices if any(vectors[j][:4])]
        require(len(active) <= 5, "Unexpected number of noncentral positions")
        by_height = order_counts(active, sum(heights[j] for j in indices))
        require(by_height[0] == 0, f"Product one at indices (zero-based) {indices}")
        distribution[len(active)] += 1
        shortest = min(shortest, len(indices))
        orders = [a + b for a, b in zip(orders, by_height)]
    require(shortest == minimum, "Unexpected shortest neutral selection")
    require(distribution == {0: 1, 2: 1, 3: 74, 4: 132, 5: 90},
            "Unexpected distribution")
    require(orders == [0, 7368, 7047], "Unexpected height counts")
    print(f"{label}: {sum(distribution.values())} nonempty neutral selections, "
          f"shortest length {shortest}")
    print(f"  By number of noncentral indices: {dict(sorted(distribution.items()))}")
    print(f"  {sum(orders)} orders by height (0, 1, 2): {tuple(orders)}")
    print("  Verified product-one-free.")


if __name__ == "__main__":
    verify("A", 9)
    verify("B", 12)
