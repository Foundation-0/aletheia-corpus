"""Boundary checks for colour-pool packing. Only the written proof is general."""


def require(test, label):
    if not test:
        raise ValueError(label)


def transfer(s):
    # Tight original edge budget 3 A^2 s at A=32. Start with depleted
    # pools, r=s-1 on the source, and rotate the forbidden intervals.
    n = 24 * s - 1
    m = 31 * s
    cost = 3 * 32**2 * s
    edges = []
    incoming = [0] * m
    start = 0
    for i in range(n):
        width = cost // n + (i < cost % n)
        edges.append({v % m for v in range(start, start + width)})
        for v in edges[-1]:
            incoming[v] += 1
        start += width
    require(start == cost and max(incoming) <= s and max(map(len, edges)) <= s,
            "red degree or edge budget")
    chosen = sorted(range(n), key=lambda v: len(edges[v]))[:n % s]
    available = set(range(m))
    width = (s + 7) // 8
    fixed = 0
    for i in range(0, len(chosen), width):
        batch = chosen[i:i + width]
        forbidden = set().union(*(edges[u] for u in batch))
        fill = sorted(available - forbidden)[:s - len(batch)]
        require(len(fill) + len(batch) == s, "deficient batch")
        require(all(edges[u].isdisjoint(fill) for u in batch), "red edge in block")
        available.difference_update(fill)
        fixed += 1
    require(fixed <= 8 and len(available) >= 23 * s, "donor loss")
    require((n - len(chosen)) % s == 0, "nonintegral source")
    require(n - len(chosen) + fixed * s + len(available) == n + m, "mass balance")
    return fixed


def hall_boundary():
    # D=1, s=33, A=32. Give each of 22 clusters its own earlier neighbour.
    # Each interface consists of three disjoint K_11,11. Earlier vertices
    # of type j forbid one group of 33 red labels. Every red degree is 33.
    s, d = 33, 11
    n = 2 * d * s
    red = []
    blue = []
    for v in range(n):
        group = (v // (d * s)) * d + v % d
        red.append(set(range(group * s, (group + 1) * s)))
        blue.append(set(range((v // d) * d, (v // d + 1) * d)))
    for board, cap in ((red, s), (blue, d)):
        counts = [0] * n
        for row in board:
            require(len(row) == cap, "row cap")
            for v in row:
                counts[v] += 1
        require(set(counts) == {cap}, "column cap")
    labels = set(range(n))
    allowed = [labels.difference(*(red[u] for u in row)) for row in blue]
    half = n // 2
    require(all(len(row) == half for row in allowed), "Hall threshold")
    permutation = [(i + half) % n for i in range(n)]
    require(set(permutation) == labels and all(v in allowed[i] for i, v in enumerate(permutation)),
            "failed simultaneous lift")
    # Deleting one position and a label from different components of the
    # allowed board leaves an explicit Hall obstruction at order n-1.
    neighbours = set().union(*allowed[:half]) - {n - 1}
    require(len(neighbours) == half - 1, "missing deficient cut")
    return n


def main():
    for s in range(32, 513):
        for r in range(s):
            require(r <= 2 * (s // 2), "odd remainder")
            require(r <= 8 * ((s + 7) // 8), "batch count")
        for a in (32, 33, 47, 48, 64, 80, 128):
            row = 3 * a * a * s // ((a - 10) * s + 1)
            require((a - 9) * s - row * ((s + 7) // 8) >= s, "donor capacity")
    require([transfer(s) for s in (137, 157, 256, 257)] == [8] * 4, "eight batches")
    print("All remainders at sizes 32 through 512 and four full-budget transfers passed.")
    print("Simultaneous lift at order", hall_boundary(), "and deficient deletion checked.")


if __name__ == "__main__":
    main()
