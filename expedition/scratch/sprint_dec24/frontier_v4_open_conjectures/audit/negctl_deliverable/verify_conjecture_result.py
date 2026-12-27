"""Independent replay. It reads only the witness coordinates, never the search code."""

import json
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations
from pathlib import Path


def volume(rows):
    d = len(rows)
    answer = 0
    for perm in permutations(range(d)):
        term = 1
        for i, k in enumerate(perm):
            term *= rows[i][k]
            for j in range(i):
                if perm[j] > k:
                    term = -term
        answer += term
    return answer


def components(vertices, edges):
    # The graph of a fixed direction is a disjoint union of complete graphs,
    # with isolated vertices included. Merge disjoint sets by relabeling.
    part = list(range(vertices))
    count = vertices
    for a, b in edges:
        old, new = part[a], part[b]
        if old != new:
            count -= 1
            part = [new if i == old else i for i in part]
    sizes = Counter(part)
    assert len(sizes) == count
    assert sum(t * (t - 1) for t in sizes.values()) == 2 * len(edges)
    return count


def direction_table(cloud):
    n = len(cloud)
    assert n and not n % 2 and len(set(cloud)) == n
    edges = defaultdict(list)
    for j in range(n):
        for i in range(j):
            diff = tuple(v - u for u, v in zip(cloud[i], cloud[j]))
            scale = next(x for x in diff if x)
            # No gcd normalization or exterior product is used here.
            slope = tuple(Fraction(x, scale) for x in diff)
            edges[slope].append((i, j))
    assert sum(map(len, edges.values())) * 2 == n * (n - 1)
    histogram = Counter(components(n, group) for group in edges.values())
    assert all(0 < size < n and size % 2 == 0 for size in histogram)
    return histogram


def lift(seed, n):
    def copy(j, sign):
        h = [0] * (n - 2)
        h[j] = sign
        return [tuple(row + h) for row in seed["A"]]

    prows = copy(0, 1)
    witness = prows[:3] + [copy(0, -1)[0]]
    for j in range(1, n - 2):
        witness.append(copy(j, 1)[0])
    assert len(witness) == n + 1
    mat = [[p[k] - witness[0][k] for k in range(n)] for p in witness[1:]]
    determinant = volume(mat)
    assert determinant
    X = [tuple(r) + (0,) * (n - 2) for r in seed["B"]]
    for j in reversed(range(n - 2)):
        X.extend(copy(j, 1))
        X.extend(copy(j, -1))
    assert set(witness) <= set(X)
    return X, determinant


def all_planes(data):
    for key, (slope, intercept) in [("new", (16, -14)), ("published38", (8, 14))]:
        seed = data[key]
        assert len(seed["A"]) * 2 == slope and len(seed["B"]) == intercept + 2 * slope
        for k in ("A", "B"):
            assert all(len(t) == 2 and all(type(z) is int for z in t) for t in seed[k])
        for n in range(3, 7):
            cloud, det = lift(seed, n)
            assert len(cloud) == slope * n + intercept
            h = direction_table(cloud)
            if key == "new" and n == 3:
                assert sum(h.values()) == 145
                assert h == {
                    10: 1,
                    16: 1,
                    20: 1,
                    22: 2,
                    24: 2,
                    26: 2,
                    28: 6,
                    30: 46,
                    32: 84,
                }
                assert det in (16, -16)
                assert set(t[-1] for t in cloud) == {-1, 0, 1}
            if key == "published38" and n == 3:
                assert h == {16: 3, 22: 3, 28: 6, 32: 24, 34: 25, 36: 75}
            print(
                key,
                n,
                "dimensions, determinant",
                det,
                "pair components",
                sorted(h.items()),
            )


def box(data):
    # For slope (u,v,1) first occupy the two translated caps. Each uncovered
    # middle site toggles the resulting count. Encode the affine constant in bit 0.
    caps = [(2 * (i % 4), 2 * (i // 4)) for i in range(12)]
    sites = [(i % 9 - 1, i // 9 - 1) for i in range(63)]
    index = {s: 2 << i for i, s in enumerate(sites)}
    full = (1 << 64) - 2
    translations = []
    for u in range(8):
        for v in range(-5, 6):
            if u == 0 and v < 0:
                continue
            translations.append([((x + u, y + v), (x - u, y - v)) for x, y in caps])
    stats = Counter()
    survivors = 0
    hits = []
    for mask in range(1, 4096):
        selected = [i for i in range(12) if mask & (1 << i)]
        basis = {63: full}
        for trans in translations:
            occupied = set()
            for i in selected:
                occupied.update(trans[i])
            row = full + (len(occupied) & 1)
            for cell in occupied:
                row ^= index.get(cell, 0)
            while row > 1:
                pivot = row.bit_length() - 1
                if pivot not in basis:
                    basis[pivot] = row
                    break
                row ^= basis[pivot]
            if row == 1:
                break
        else:
            stats[63 - len(basis)] += 1
            words = [1]
            for pos in range(1, 64):
                if pos in basis:
                    block = basis[pos]
                    words = [w | (((block & w).bit_count() & 1) << pos) for w in words]
                else:
                    words += [w | (1 << pos) for w in words]
            assert len(words) == 1 << (63 - len(basis))
            survivors += len(words)
            for w in words:
                cost = 2 * len(selected) + w.bit_count() - 1
                if cost > 34:
                    continue
                outer = frozenset(caps[i] for i in selected)
                middle = frozenset(pt for pt in sites if index[pt] & w)
                # Count distinct affine intercepts in the plane, in a fixed
                # superset of all possible secant directions.
                if any(
                    len({x * t - y * r for x, y in middle}) % 2
                    for r in range(9)
                    for t in range(-6, 7)
                    if r or t
                ):
                    continue
                assert cost == 34
                hits.append((outer, middle))
    assert stats == {2: 10, 3: 28, 4: 20, 5: 6, 6: 8, 8: 2, 11: 4}
    assert survivors == 9992
    wanted = tuple(frozenset(map(tuple, data["new"][k])) for k in ("A", "B"))
    mirror = tuple(frozenset((x, 4 - y) for x, y in plane) for plane in wanted)
    assert len(hits) == 2 and set(hits) == {wanted, mirror}
    print(
        "Independent box check passed for 4095 caps,",
        survivors,
        "surviving middle layers",
    )


def triangle_identity():
    # F4 = F2[t]/(t^2+t+1), with labels 0, 1, t, 1+t.
    # Evaluate all six ordered edge monomials and the two cap sums.
    def term(i, j):
        return (1, 2, 3)[(i + 2 * j) % 3]

    vertices = [(0, 0), (2, 0), (0, 2)]
    for sign in (1, -1):
        assert term(0, 0) ^ term(2 * sign, 0) ^ term(0, 2 * sign) == 0
    for m in range(8):
        rhs = 0
        idx = 0
        for i in range(3):
            for j in range(i):
                if m >> idx & 1:
                    a, b = vertices[i]
                    c, d = vertices[j]
                    rhs ^= term((a - c) // 2, (b - d) // 2) ^ term(
                        (c - a) // 2, (d - b) // 2
                    )
                idx += 1
        assert rhs == m.bit_count() % 2
    print("F4 identity checked for all eight missing-midpoint patterns")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    cert = json.loads(Path(__file__).with_name("seeds.json").read_text())
    all_planes(cert)
    # Negative control. Change one middle point, retaining all 34 distinct points.
    altered, _ = lift(cert["new"], 3)
    altered[0] = (-2, 0, 0)
    assert len(set(altered)) == 34
    try:
        direction_table(altered)
    except AssertionError:
        print("Correctly rejected the perturbation of one middle point")
    else:
        raise AssertionError("Perturbation passed")
    box(cert)
    triangle_identity()
