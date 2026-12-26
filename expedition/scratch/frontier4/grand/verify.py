"""Exact finite steps of the degree-sensitive Conway bound and the separate Hanson status check."""

from collections import Counter
from hashlib import sha256
from itertools import combinations, permutations
from math import comb
from pathlib import Path


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def profiles():
    # A sorted degree list suffices since all subsets of old vertices are tried.
    sequences = {()}
    for n in range(7):
        extended = set()
        for d in sequences:
            for mask in range(1 << n):
                old = [x + ((mask >> i) & 1) for i, x in enumerate(d)]
                extended.add(tuple(sorted(old + [mask.bit_count()])))
        sequences = extended
    require(len(sequences) == 342, "degree profile coverage")
    rows = [None] * 22
    count = 0
    equal = []
    for d in sorted(sequences):
        if 5 in d:
            continue
        count += 1
        e = sum(d) // 2
        m = comb(e, 2) - sum(comb(i, 2) for i in d)
        z, l = d.count(0), d.count(1)
        h = max(j for j in range(l // 2 + 1)
                if (0,) * (z + 2*j) + d[z + 2*j:] in sequences)
        s = 2*comb(z, 2) + z*l + comb(l, 2) - h
        x = 2*m + s
        require(x >= 6*e-29, f"degree inequality at {d}")
        if x == 6*e-29:
            equal.append(d)
        if rows[e] is None or rows[e] > x:
            rows[e] = x
    require(count == 181 and len(equal) == 3, "restricted profiles")
    print("degree multisets", len(sequences), "without 5", count)
    print("minimum of 2m+s by number of edges", rows)
    print("equality", equal)


def four_corners():
    # Cycle 0-1-2-3-0. A perfect matching is any bijection to a second square.
    sides = {frozenset((i, (i+1) % 4)) for i in range(4)}
    hist = Counter(sum(frozenset((p[i], p[j])) in sides for i, j in sides)
                   for p in permutations(range(4)))
    require(hist == {2:16, 4:8}, "matched edges")
    # Corners x[i,j] have near neighbours a[i] and b[j] respectively.
    counts = Counter()
    for mask in range(64):
        edges = [(0, i) for i in range(1, 5)] + [(1, 2), (3, 4)]
        for i in range(4):
            edges.extend([(5+i, 1+i//2), (5+i, 3+i%2)])
        selected = [(i, j) for bit, (i, j) in enumerate(combinations(range(4), 2))
                    if mask >> bit & 1]
        edges.extend((5+i, 5+j) for i,j in selected)
        nb = [set() for _ in range(9)]
        for i,j in edges:
            nb[i].add(j)
            nb[j].add(i)
        if any(len(nb[i] & nb[j]) > 2-int(i in nb[j]) for i,j in combinations(range(9), 2)):
            continue
        h = sum((i ^ j) in (1, 2) for i,j in selected)
        counts[h, len(selected)] += 1
        if h == 3:
            short = [i for i in range(9) if len(nb[i]) < 4]
            require(len(short) == 2 and len(nb[short[0]] & nb[short[1]]) == 1,
                    "missing-edge obstruction")
    require({k for k in counts if k[0]>=3} == {(3,3),(4,4)}, "far edge cases")
    print("crossings", sorted(hist.items()), "corner profiles", sorted(counts.items()))


def endpoint():
    # At B, three edge bits govern adjacency of its mates, and another
    # three indicate membership of those mates in cross-fiber triangles.
    patterns = Counter()
    for edges in range(8):
        degree = [0, 0, 0]
        for bit, (i, j) in enumerate(combinations(range(3), 2)):
            if edges >> bit & 1:
                degree[i] += 1
                degree[j] += 1
        for active in range(8):
            h = [1 + d + ((active >> i) & 1) for i, d in enumerate(degree)]
            if h == [2, 2, 2] or h == [4, 4, 4]:
                require(active.bit_count() % 2 == 1, "active-mate parity")
                patterns[edges.bit_count(), active.bit_count()] += 1
    require(patterns == {(0, 3): 1, (1, 1): 3, (3, 3): 1}, "endpoint mate cases")
    print("endpoint patterns by edge count and active mates", sorted(patterns.items()))


def conclude():
    # A grid occupies nine of 2079 squares uniquely.
    lower = [max(2079 - 9*g, (54*g - 29*99 + 1)//2) for g in range(232)]
    require(min(lower) == 1206 and lower.index(1206) == 97, "global bound")
    base = 99*14*12*(2*14**2-21*14+53)//12
    require(base + min(lower) == 210492, "hexagon specialization")
    print("triangle pairs >=", min(lower), "induced hexagons >=", base + min(lower))


def hanson():
    lines = Path(__file__).with_name("H_2396.hex").read_bytes().splitlines()
    require(len(lines) == 2396 and all(len(r) == 599 and not r.strip(b"0123456789abcdef")
                                      for r in lines), "hexadecimal representation")
    binary = "".join(f"{int(r,16):02396b}\n" for r in lines).encode("ascii")
    raw = binary.translate(bytes.maketrans(b"10", b"+-"))
    require(sha256(raw).hexdigest() == "5541488d9d8542767e99d419aa0bb9677a2fe9a1aa647604a506883570bc45b1",
            "matrix digest")
    rows = raw.splitlines()
    require(len(rows) == 2396 and all(len(r) == 2396 and not r.strip(b"+-") for r in rows),
            "matrix alphabet or dimensions")
    digits = bytes.maketrans(b"+-", b"10")
    bits = [r.translate(digits) for r in rows]
    encoded = b"".join(bits).translate(bytes.maketrans(b"10", bytes((1, 0))))
    require(sha256(encoded).hexdigest() == "1641d7cbc89c8ecff2580dfaff763b26ad8d2caa39e20e7e664a54cb1e3c8c24",
            "Hanson primary matrix digest")
    packed = [int(r, 2) for r in bits]
    distances = Counter((r ^ s).bit_count() for r,s in combinations(packed, 2))
    require(distances == {1198: 2869210}, "orthogonality")
    print("Hanson matrix row-distance histogram", dict(distances))


if __name__ == "__main__":
    profiles()
    four_corners()
    endpoint()
    conclude()
    hanson()
