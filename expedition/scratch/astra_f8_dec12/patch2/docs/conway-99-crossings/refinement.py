"""Integer checks for the red-line refinement of the Conway triangle-pair bound."""

from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import comb


def require(condition, message):
    if not condition:
        raise ValueError(message)


def rows():
    # Disjoint edges avoid both ends of the row's local edge, leaving five axes.
    cases = 0
    for k in product(range(comb(5, 2) + 1), repeat=3):
        for marked in product((0, 1), repeat=3):
            lhs = sum(yes * (sum(k) - x) for x, yes in zip(k, marked))
            rhs = sum(yes * min(4, 1 + x) - max(0, 2 - x) for x, yes in zip(k, marked))
            require(lhs >= rhs, f"row inequality failed for {k}, {marked}")
            if 0 in k and not any(marked):
                require(lhs > rhs, "unmarked row with zero must be strict")
            cases += 1
    print("red row cases", cases)


@lru_cache(maxsize=None)
def graphical(d):
    """Try every neighborhood of a maximum-degree vertex."""
    if not d:
        return True
    if not d[0]:
        return graphical(d[1:])
    if d[-1] >= len(d) or sum(d) % 2:
        return False
    for adjacent in combinations(range(len(d) - 1), d[-1]):
        residual = tuple(sorted(x - int(i in adjacent) for i, x in enumerate(d[:-1])))
        if graphical(residual):
            return True
    return False


def degrees():
    equality = []
    excluded = []
    count = 0
    for d in combinations_with_replacement((0, 1, 2, 3, 4, 6), 7):
        if not graphical(d):
            continue
        count += 1
        e = sum(d) // 2
        m = comb(e, 2) - sum(comb(x, 2) for x in d)
        z, l, r = d.count(0), d.count(1), d.count(6)
        h = max(j for j in range(l // 2 + 1) if graphical(d[z + 2 * j :]))
        s = 2 * comb(z, 2) + z * l + comb(l, 2) - h
        penalty = sum(
            max(0, 7 - e + x)
            for i, red in enumerate(d)
            if red == 6
            for j, x in enumerate(d)
            if i != j
        )
        u = 2 * z * (z - 1) - penalty + l * (min(4, e - 5) if r else -2)
        slack = 12 * m + 4 * s + u - (41 * e - 215)
        if d == (0, 0, 4, 4, 4, 4, 4):
            excluded.append(slack)
            continue
        require(slack >= 0, f"profile inequality failed for {d}")
        if slack == 0:
            equality.append((e, d, m, s, u, u - 2 * s))
    require(count == 181 and excluded == [-3], "degree coverage")
    require(sorted(x[0] for x in equality) == [7, 8, 9, 11], "equality list")
    require(
        sorted((a[0], a[1].count(6), a[-1]) for a in equality)
        == [(7, 1, -12), (8, 1, -1), (9, 1, 4), (11, 2, -4)],
        "endpoint data",
    )
    print("degree lists without 5", count, "excluded profile slack", excluded[0])
    print("e, degrees, m, s, u, u-2s")
    for item in sorted(equality):
        print(*item)


def conclude():
    bounds = {g: max(2079 - 9 * g, (369 * g - 215 * 99 + 11) // 12) for g in range(232)}
    require(min(bounds.values()) == 1209, "global bound")
    tight = [g for g, b in bounds.items() if b == 1209]
    require(tight == [97], "minimizing grid count")
    print("before equality exclusion", min(bounds.values()), "minimizing grid counts", tight)
    # ENDPOINT.md excludes e=11 under equality. Test all remaining multiplicities.
    cases = [
        (a, b, 99 - a - b)
        for a in range(100)
        for b in range(100 - a)
        if 7 * a + 8 * b + 9 * (99 - a - b) == 9 * 97
    ]
    require(
        len(cases) == 10 and min(-12 * a - b + 4 * c for a, b, c in cases) == 252,
        "equality exclusion",
    )
    n = min(x for x in range(min(bounds.values()) + 1, 4159) if (4158 - x) % 3 == 0)
    require(n == 1212 and 209286 + n == 210498 and (4158 - n) // 3 == 982, "conclusion")
    print("after equality exclusion", n, "hexagons >=", 209286 + n, "prisms <=", (4158 - n) // 3)


if __name__ == "__main__":
    rows()
    degrees()
    conclude()
