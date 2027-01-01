"""Recompute the diagrams in Table 2 and the root counts in Sections 7 and 8."""

from pathlib import Path
from fractions import Fraction as Q
from collections import Counter
from itertools import product
import csv

if not __debug__:
    raise RuntimeError("Run without the -O flag. The checks use assertions.")


def arm(adjacency, start, previous):
    tail = [start]
    while True:
        nxt = adjacency[tail[-1]] - {previous}
        if not nxt:
            return tail
        previous = tail[-1]
        (nxt,) = nxt
        tail.append(nxt)


def sl2(partition):
    return sorted(
        (size - 1 - 2 * i for size in partition for i in range(size)), reverse=True
    )


def labels(A, nodes, levi):
    """Richardson labels on A and D. With levi=None, use the Bala--Carter entry."""
    nodes = set(nodes)
    adj = {i: {j for j in nodes if A[i][j] == -1} for i in nodes}
    d = {}
    types = []
    while nodes:
        comp = {min(nodes)}
        for _ in range(len(nodes)):
            comp.update(set().union(*(adj[i] for i in comp)))
        nodes -= comp
        junctions = [i for i in comp if len(adj[i]) == 3]
        if not junctions:
            types.append(f"A{len(comp)}")
            path = arm(adj, min(i for i in comp if len(adj[i]) < 2), None)
            assert set(path) == comp
            blocks = [1]
            for i in path:
                if levi is not None and i in levi:
                    blocks[-1] += 1
                else:
                    blocks.append(1)
            partition = [sum(b >= k for b in blocks) for k in range(1, max(blocks) + 1)]
            weights = sl2(partition)
            d.update(
                zip(path, [u - v for u, v in zip(weights, weights[1:])], strict=True)
            )
            continue
        (pivot,) = junctions
        arms = sorted((arm(adj, a, pivot) for a in adj[pivot]), key=len)
        if len(arms[1]) != 1:
            types.append("E6")
            # Section 6 gives 000200 for the E6 factor of the 3/10 row.
            assert comp == set(range(1, 7)) and levi & comp == {1, 2, 3, 5, 6}
            d.update({i: 2 * int(i == 4) for i in comp})
            continue
        n = len(comp)
        types.append(f"D{n}")
        if n == 4 and levi is not None:
            arms.sort(key=lambda a: a[0] in levi, reverse=True)
        path = list(reversed(arms[-1])) + [pivot] + arms[0] + arms[1]
        if levi is None:
            partition = {4: [5, 3], 7: [9, 5]}[n]
        else:
            assert set(path[-2:]) <= levi and pivot not in levi
            blocks = [1]
            for i in path[:-3]:
                if i in levi:
                    blocks[-1] += 1
                else:
                    blocks.append(1)
            assert max(blocks) <= 4
            partition = [1 + 2 * sum(b >= k for b in blocks) for k in range(1, 5)]
        assert sum(partition) == 2 * n
        w = sl2(partition)[:n]
        d.update(
            zip(path, [u - v for u, v in zip(w, w[1:])] + [w[-2] + w[-1]], strict=True)
        )
    return d, Counter(types)


def dominant(A, d):
    """Solve for coroot coordinates on the chosen subdiagram, then reflect."""
    indices = sorted(d)
    rows = [[Q(A[i][j]) for j in indices] + [Q(d[i])] for i in indices]
    for j, row in enumerate(rows):
        p = row[j]
        row[:] = [x / p for x in row]
        for k, r in enumerate(rows):
            if k != j:
                r[:] = [x - r[j] * y for x, y in zip(r, row)]
    h = [sum(row[j] * r[-1] for j, r in zip(indices, rows)) for row in A]
    assert all(h[i] == d[i] for i in indices)
    for _ in range(121):
        if min(h[1:]) >= 0:
            return tuple(h[1:])
        j = h.index(min(h[1:]), 1)
        h = [x - h[j] * row[j] for x, row in zip(h, A)]
    raise AssertionError("Weyl chamber not reached")


def roots(A):
    """Apply simple reflections, starting with positive and negative simple roots."""
    r = len(A) - 1
    todo = [
        tuple(sign * int(i == j) for i in range(r))
        for j in range(r)
        for sign in [1, -1]
    ]
    seen = set(todo)
    while todo:
        v = todo.pop()
        for i, a in enumerate(A[1:]):
            u = list(v)
            u[i] -= sum(x * y for x, y in zip(v, a[1:]))
            u = tuple(u)
            if u not in seen:
                seen.add(u)
                todo.append(u)
    return [a for a in seen if min(a) >= 0]


def diagram_matrix(r):
    edges = [(0, {6: 2, 7: 1, 8: 8}[r]), (1, 3), (2, 4)] + [
        (i, i + 1) for i in range(3, r)
    ]
    return [
        [2 * int(i == j) - int((min(i, j), max(i, j)) in edges) for j in range(r + 1)]
        for i in range(r + 1)
    ]


def components(text):
    result = Counter()
    for factor in text.split():
        base, _, multiplicity = factor.partition("^")
        result[base] += int(multiplicity or 1)
    return result


def check_e_types():
    ranks = Counter()
    seen = set()
    with (
        Path(__file__).with_name("e-types.tsv").open(encoding="utf-8", newline="") as f
    ):
        reader = csv.DictReader(f, delimiter="\t")
        for row in reader:
            group = row["group"]
            frac = row["slope"]
            assert (group, frac) not in seen
            seen.add((group, frac))
            r = int(group[1:])
            assert group == f"E{r}"
            ranks[r] += 1
            A = diagram_matrix(r)
            phi = roots(A)
            assert len(phi) == {6: 36, 7: 63, 8: 120}[r]
            I, J, S = [
                set(map(int, row[z])) if row[z] != "-" else set()
                for z in ("I", "J", "S")
            ]
            assert I <= J and 0 not in I | S
            a, m = map(int, frac.split("/"))
            theta = max(phi, key=sum)
            assert sum(v for i, v in enumerate((1,) + theta) if i not in J) == a
            levi_roots = 2 * sum(
                all(i in I or x == 0 for i, x in enumerate(v, 1)) for v in phi
            )
            assert m * (r + levi_roots) == 2 * len(phi)
            lab, types = labels(A, J, I)
            assert types == components(row["derived_type"]), row
            h = dominant(A, lab)
            other, _ = labels(A, S, None)
            hs = dominant(A, other)
            diagram = row["diagram"]
            assert h == hs == tuple(map(int, diagram)), (frac, h, hs, diagram)
            degrees = Counter(sum(x * y for x, y in zip(v, h)) for v in phi)
            dim = r + 2 * degrees[0] + degrees[1]
            assert dim == int(row["centralizer"]) and dim * m == 2 * len(phi) * a
            print(
                f"09 E{r} {frac:>5}  same dominant labels from J and S {diagram}  centralizer {dim:3d}"
            )
    assert ranks == {6: 3, 7: 4, 8: 7}
    print(
        "PASS: 14 rows, using the Levi data, classical partitions and E6 factor in Section 6."
    )


def degree_counts(vectors, h, scale=1):
    degrees = Counter(
        Q(sum(x * y for x, y in zip(v, h, strict=True)), scale) for v in vectors
    )
    assert all(k.denominator == 1 for k in degrees)
    return degrees[0], degrees[1]


def check_two_lengths():
    """Check formula (12) and the invariant counts and Swan conductors in (13)."""
    # In G2 the six long roots are differences of A2 coordinates.
    g_short = [v for v in product([-1, 0, 1], repeat=3) if sum(x * x for x in v) == 1]
    g_long = [
        v
        for v in product([-1, 0, 1], repeat=3)
        if sum(x * x for x in v) == 2 and sum(v) == 0
    ]
    # F4 uses twice the coordinates from (11) to avoid fractional inputs.
    f_coord = [v for v in product([-2, 0, 2], repeat=4) if sum(x * x for x in v) == 4]
    f_long = [v for v in product([-2, 0, 2], repeat=4) if sum(x * x for x in v) == 8]
    f_half = list(product([-1, 1], repeat=4))
    assert [len(g_long), len(g_short), len(f_long), len(f_coord), len(f_half)] == [
        6,
        6,
        24,
        8,
        16,
    ]
    # Group, slope, h, root counts, centralizer dimension, and columns of (13).
    data = [
        ("G2", 2, 3, (1, -1, 0), [(0, 2), (2, 2)], 8, (5, 4, 1)),
        ("F4", 3, 4, (1, -1, 0, 0), [(6, 8), (4, 2), (8, 4)], 36, (20, 18, 2)),
        ("F4", 3, 8, (2, 0, -2, 2), [(6, 0), (2, 0), (0, 6)], 18, (10, 9, 1)),
        ("F4", 5, 8, (1, -1, 1, -1), [(12, 0), (0, 4), (6, 4)], 30, (16, 15, 1)),
    ]
    for group, a, m, h, expected, centralizer, small in data:
        if group == "G2":
            parts, scale, rank, mult = [g_long, g_short], 1, 2, 1
        else:
            parts, scale, rank, mult = [f_long, f_coord, f_half], 2, 4, 2
        counts = [degree_counts(v, h, scale) for v in parts]
        assert counts == expected
        dim = rank + sum(map(sum, counts))
        assert dim == centralizer and m * dim == a * sum(map(len, parts))
        fixed = mult + sum(map(sum, counts[1:]))
        swan = Q(a, m) * sum(map(len, parts[1:]))
        assert (fixed, swan, fixed - swan) == small
        print(
            f"09 {group} {a}/{m}  centralizer {dim:2d}  invariants {fixed:2d}  Swan {str(swan):>2}  difference {fixed - swan}"
        )
    print("PASS: 4 rows in G2 and F4, using the diagonal triples in Section 7.")


if __name__ == "__main__":
    check_e_types()
    check_two_lengths()
