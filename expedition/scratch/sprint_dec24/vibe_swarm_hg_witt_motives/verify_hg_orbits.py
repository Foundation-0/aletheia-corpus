"""Independent finite checks for the orbit, deformation and separation theorems."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial, prod

checks = Counter()


def check(group, value):
    if not value:
        raise ArithmeticError((group, checks[group]))
    checks[group] += 1


def fermat():
    # All degree-13 fourfold multisets. Keep ordered multiplicities separately.
    powers = [pow(7, j, 13) for j in range(12)]
    check("orbits", len(set(powers)) == 12 and powers[6] == 12)
    census, weighted, by_position = Counter(), Counter(), defaultdict(set)
    witnesses = {(1, 1, 1, 2, 3, 5): 2, (1, 1, 1, 3, 3, 4): 1}
    positions = []
    for a in combinations_with_replacement(range(1, 13), 6):
        if sum(a) % 13:
            continue
        steps = [3 - sum(x*t % 13 for x in a)//13 for t in powers]
        check("orbits", steps[6:] == [-x for x in steps[:6]])
        sums = [sum(steps[:j]) for j in range(12)]
        v = [x-min(sums) for x in sums]
        for j, x in enumerate(steps):
            check("orbits", v[(j+1) % 12] == v[j]+x)
        h = min((w for w, x in zip(v, steps) if x < 0), default=None)
        # Independent integral solutions by testing every possible initial valuation.
        candidates = []
        for seed in range(25):
            path = [seed]
            for step in steps:
                path.append(path[-1]+step)
            if path[-1] == seed and min(path) == 0:
                candidates.append(path[:-1])
        check("orbits", candidates == [v])
        for n in (1, 2, 3, 4):
            for r in range(n+1):
                passes = all((7**(w+r)) % (7**n) == 0
                             for w, x in zip(v, steps) if x < 0)
                check("orbits", passes == (h is None or r+h >= n))
        key = h or 0  # 0 denotes infinite threshold
        census[key] += 1
        weighted[key] += factorial(6)//prod(factorial(r) for r in Counter(a).values())
        pos = tuple(sorted(zip(steps, steps[1:]+steps[:1])))
        by_position[pos].add(key)
        if a in witnesses:
            check("orbits", h == witnesses[a])
            positions.append(pos)
            print("d13", a, "steps", steps, "primitive valuations", v, "threshold", h)
    check("orbits", len(positions) == 2 and positions[0] == positions[1])
    check("orbits", sum(weighted.values()) == (12**6+12)//13)
    print("d13 thresholds (0=infinity)", sorted(census.items()), "ordered", sorted(weighted.items()),
          "positions", len(by_position), "mixed", sum(len(s)>1 for s in by_position.values()))


def cubics():
    for m, p in [(2, 5), (5, 17)]:
        counts = Counter()
        k = m+1
        for a in product([1, 2], repeat=2*k):
            if sum(a) % 3:
                continue
            h = k-sum(a)//3
            check("cubics", 3*h == a.count(1)-k)
            counts[h] += 1
        check("cubics", counts == {i: comb(2*k, k+3*i) for i in range(-(k//3), k//3+1)})
        for h in range(1, k//3+1):
            for n in (1, 2, 3):
                survivors = sum(p**h * x % (p**n) == 0 for x in range(p**n))
                check("cubics", survivors**2 == p**(2*min(n, h)))
        print("cubic", 2*m, sorted(counts.items()))


def graphs():
    # Teichmuller representatives are unnecessary. Use Z/25[i], i^2=-2.
    def mul(z, w):
        a, b = z
        c, d = w
        return ((a*c-2*b*d) % 25, (a*d+b*c) % 25)

    def add(z, w):
        return ((z[0]+w[0]) % 25, (z[1]+w[1]) % 25)

    def conj(z):
        return (z[0], -z[1] % 25)

    elements = list(product(range(5), repeat=2))
    hits = Counter()
    for a, b in product(elements, repeat=2):
        passes = 0
        for t in elements:
            pt = mul((5, 0), t)
            top = add(a, mul(mul((-1, 0), conj(b)), pt))
            bottom = add(mul((5, 0), b), mul(conj(a), pt))
            for s in elements:
                same = bottom == mul(mul((5, 0), s), top)
                rhs = add(b, mul(conj(a), t))
                expected = all((u-v) % 5 == 0 for u, v in zip(rhs, mul(a, s)))
                check("graphs", same == expected)
                passes += same
        hits[passes] += 1
    check("graphs", hits == {625: 1, 0: 24, 25: 600})
    print("graph lift choices over F25", sorted(hits.items()))


def weil():
    def remainder(f, g, p):
        f = list(f)
        while len(f) >= len(g):
            c = f[-1]
            for j in range(1, len(g)+1):
                f[-j] = (f[-j]-c*g[-j]) % p
            f.pop()
        return any(f)

    for p, i in [(37, 6), (17, 4)]:
        f = [25, 5*(1-i), 1, 1+i, 1]
        check("weil", (i*i+1) % p == 0)
        check("weil", sum(not remainder(f, [x, 1], p) for x in range(p)) == int(p == 17))
        for x, y in product(range(p), repeat=2):
            check("weil", remainder(f, [x, y, 1], p))
    ranks = Counter()
    for chosen in combinations(range(8), 4):
        z = [int(i in chosen)-int(i+4 in chosen) for i in range(4)]
        tate = all(2*(z[i]+z[j]) == sum(z) for i, j in combinations(range(4), 2))
        check("weil", tate == (len(set(z)) == 1))
        if tate:
            ranks["extra" if any(z) else "paired"] += 1
    check("weil", ranks == {"extra": 2, "paired": 6})
    print("ordinary fourfold H4", sorted(ranks.items()))


def signs():
    # Discrete logarithms to base X in F_2[X]/(X^12+X^6+X^4+X+1).
    def xtimes(x):
        return (x << 1) ^ (0x1053 if x & 2048 else 0)

    def square(x):
        y = 0
        for j in reversed(range(12)):
            y = xtimes(xtimes(y)) ^ (x >> j & 1)
        return y

    seen = set()
    g = [0]*35
    x = 1
    for j in range(4095):
        seen.add(x)
        tr, z = 0, x
        for _ in range(12):
            tr ^= z
            z = square(z)
        check("signs", tr in (0, 1) and z == x)
        g[j % 35] += 1-2*tr
        x = xtimes(x)
    check("signs", x == 1 and seen == set(range(1, 4096)))
    for a, sign in [((1,3,8,10,26,28,31,33), -1), ((1,6,11,16,21,26,28,31), 1)]:
        coeff = [1]+[0]*34
        for t in a:
            coeff = [sum(c*coeff[(i-j*t) % 35] for j, c in enumerate(g)) for i in range(35)]
        coeff[0] -= sign*4096**4
        for i in range(35):
            check("signs", coeff[i]-coeff[i-5]-coeff[i-7]+coeff[i-12] == 0)
        print("d35", a, sign)


def planes():
    # Plane equations x_i = -zeta^e x_j, as edges labelled by exponents of -zeta.
    def pairings(left):
        if not left:
            yield []
            return
        for j in left[1:]:
            for rest in pairings([x for x in left[1:] if x != j]):
                yield [(left[0], j)]+rest

    def meet(a, b):
        # Each connected component gives one parameter iff its phase is consistent.
        edges = [[] for _ in range(6)]
        for i, j, e in a+b:
            edges[i].append((j, e))
            edges[j].append((i, -e))
        labels = {}
        dimension = 0
        for x in range(6):
            if x in labels:
                continue
            labels[x] = 0
            stack = [x]
            good = True
            while stack:
                y = stack.pop()
                for z, e in edges[y]:
                    t = (labels[y]+e) % 6
                    if z not in labels:
                        stack.append(z)
                        labels[z] = t
                    elif labels[z] != t:
                        good = False
            dimension += int(good)
        return (0, 1, -1, 3)[dimension]

    family = [[(i, j, 3+2*e) for (i, j), e in zip(matching, phases)]
              for matching in pairings(list(range(6))) for phases in product(range(3), repeat=3)]
    check("planes", len(family) == 405)
    gram = [[meet(a, b) for b in family] for a in family]
    for j, row in enumerate(gram):
        check("planes", row[j] == 3 and sum(row) == 135)
    # Bareiss congruence on three times the primitive pairing.
    g = [[3*x-1 for x in row] for row in gram]
    prev, pivots = 1, []
    while True:
        j = next((i for i, row in enumerate(g) if row[i]), None)
        if j is None:
            check("planes", all(not any(row) for row in g))
            break
        order = [i for i in range(len(g)) if i != j]
        pivot = g[j][j]
        check("planes", pivot > 0)
        pivots.append(pivot)
        g = [[(pivot*g[r][c]-g[r][j]*g[j][c])//prev for c in order] for r in order]
        prev = pivot
    check("planes", len(pivots) == 20)
    print("planes", len(family), "row", sorted(Counter(gram[0]).items()),
          "3x primitive positive pivots", pivots)


if __name__ == "__main__":
    fermat()
    cubics()
    graphs()
    weil()
    signs()
    planes()
    print("PASS", sorted(checks.items()), "total", sum(checks.values()))
