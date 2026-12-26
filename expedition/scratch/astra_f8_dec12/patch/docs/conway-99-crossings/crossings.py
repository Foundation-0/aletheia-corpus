"""Finite inequalities, fiber permutations and arithmetic for CROSSINGS.md."""
from itertools import combinations_with_replacement, permutations, product
from math import comb


def require(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def fibers():
    # Fix identifications of the first two other fibers by matching from the first.
    # Their last matching is fixed-point-free on the inactive subset.
    for size in (1, 2, 3):
        count = 0
        for perm in permutations(range(size)):
            if any(i == x for i, x in enumerate(perm)):
                continue
            count += 1
            require(size > 1, "lone inactive")
            kept = set(perm[:2]) == {0, 1}
            require(kept == (size == 2), "image of the only inactive mate pair")
            if size == 2:
                # Three mate edges, two identity matchings, one swap.
                edges = {(i, 3 + i) for i in range(3)}
                for v in range(2):
                    edges.update(
                        {
                            (3 * v, 1 + 3 * v),
                            (3 * v, 2 + 3 * v),
                            (1 + 3 * v, 2 + 3 * perm[v]),
                        }
                    )
                colors = (0, 1, 1, 1, 0, 0)
                require(
                    len(edges) == 9 and all(colors[x] != colors[y] for x, y in edges),
                    "K3,3 obstruction",
                )
        require(count == (0, 1, 2)[size - 1], "derangement enumeration")
        print("inactive vertices", size, "derangements", count)


def weight(d, k):
    if d == 6:
        return 0
    if d == 1:
        return min(16, 10 * k)
    return (-8, -2, 0)[min(2, k)]


def rows():
    # Type 2 stands for all nonred columns of degree above one.
    count = 0
    for row in combinations_with_replacement(product((1, 2, 6), range(11)), 3):
        marks = sum(d == 1 for d, k in row)
        total = sum(weight(d, k) for d, k in row)
        require(total <= 16 * marks, "unmarked cost")
        if any(d == 6 for d, k in row):
            if any(d == 1 and k for d, k in row):
                continue
            require(total <= 0, "red transverse line")
        else:
            paid = sum((marks - (d == 1)) * (2 * k if k < 4 else k) for d, k in row)
            require(3 * paid >= total, f"red row {row}")
        count += 1
    print("admissible row types checked", count)


def profiles():
    # Adjoin a new vertex with every possible neighborhood. Check all profiles
    # without degree five, recording the sole excluded list separately.
    seq = {()}
    for j in range(7):
        seq = {
            tuple(sorted([u + v for u, v in zip(d, bits)] + [sum(bits)]))
            for d in seq
            for bits in product((0, 1), repeat=j)
        }
    equal = set()
    count = 0
    for d in sorted(seq):
        if 5 in d:
            continue
        count += 1
        z, l, r = (d.count(i) for i in (0, 1, 6))
        e = sum(d) // 2
        m = comb(e, 2) - sum(comb(i, 2) for i in d)
        W = r * sum(weight(x, e - 5 - x) for x in d[:-1]) if r else -8 * l
        A = z * (z - 1) + 2 * (z == 2)
        for h in range(l // 2 + 1):
            if (0,) * (z + 2 * h) + d[z + 2 * h :] not in seq:
                continue
            B = (z + l) * (z + l - 1) - 2 * h + 2 * (z + l == 2 and h == 0)
            slack = 36 * m + 8 * A + 6 * B + W - (120 * e - 600)
            if d == (0, 0, 4, 4, 4, 4, 4):
                require(slack == -4, "exceptional profile in REFINEMENT.md")
                continue
            require(slack >= 0, f"profile {d}, h={h}")
            if not slack:
                equal.add("".join(map(str, d)))
    require(
        count == 181 and equal == {"1111226", "1112236", "1122246", "2222266"},
        "degree list coverage",
    )
    print("profiles", count, "equality", sorted(equal))


def conclusion():
    # 9g <= 99 * 21, hence 0 <= g <= 231.
    lower = {}
    for g in range(232):
        n = max(2079 - 9 * g, (954 * g - 30294 + 49) // 50)
        lower[g] = 3 * ((n + 2) // 3)
    require(
        min(lower.values()) == 1224
        and [i for i, n in lower.items() if n == 1224] == [95],
        "lower bound",
    )
    n = min(lower.values())
    print(
        "n >=",
        n,
        "grids at equality 95, hexagons >=",
        209286 + n,
        "prisms <=",
        (4158 - n) // 3,
    )


if __name__ == "__main__":
    fibers()
    rows()
    profiles()
    conclusion()
