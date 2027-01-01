#!/usr/bin/env python3
"""Differential test for H54DP.glueConnected against an independent union-find
over all 52 * 52 * 2 = 5,408 (p1, p2, targetIsPlus) cases.
"""

def generate_all_partitions():
    all_p = []
    for b in range(2):
        for c in range(3):
            for d in range(4):
                for e in range(5):
                    xs = [0, b, c, d, e]
                    seen = {}
                    norm = []
                    for x in xs:
                        if x not in seen:
                            seen[x] = len(seen)
                        norm.append(seen[x])
                    if norm == xs:
                        all_p.append(xs)
    assert len(all_p) == 52, f"Expected 52 partitions, got {len(all_p)}"
    return all_p


def glue_connected(p1, p2, target_is_plus):
    map2 = [0, 1, 2, 5, 6]

    def step(lbl):
        for i in range(5):
            for j in range(5):
                if p1[i] == p1[j]:
                    li, lj = lbl[i], lbl[j]
                    if li != lj:
                        m = min(li, lj)
                        lbl = [m if (v == li or v == lj) else v for v in lbl]
                if p2[i] == p2[j]:
                    li, lj = lbl[map2[i]], lbl[map2[j]]
                    if li != lj:
                        m = min(li, lj)
                        lbl = [m if (v == li or v == lj) else v for v in lbl]
        return lbl

    lbl = [0, 1, 2, 3, 4, 5, 6]
    for _ in range(7):
        lbl = step(lbl)
    target = 4 if target_is_plus else 6
    return lbl[3] == lbl[target]


def uf_connected(p1, p2, target_is_plus):
    parent = list(range(7))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def union(x, y):
        rx, ry = find(x), find(y)
        if rx != ry:
            parent[rx] = ry

    map2 = [0, 1, 2, 5, 6]
    for i in range(5):
        for j in range(i + 1, 5):
            if p1[i] == p1[j]:
                union(i, j)
            if p2[i] == p2[j]:
                union(map2[i], map2[j])
    target = 4 if target_is_plus else 6
    return find(3) == find(target)


def main():
    all_p = generate_all_partitions()
    mismatches = 0
    for p1 in all_p:
        for p2 in all_p:
            for t in (False, True):
                if glue_connected(p1, p2, t) != uf_connected(p1, p2, t):
                    mismatches += 1
    assert mismatches == 0, f"Found {mismatches} mismatches!"
    print(f"test_glue_connected.py: OK ({len(all_p) * len(all_p) * 2} cases, 0 mismatches).")


if __name__ == "__main__":
    main()
