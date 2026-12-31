"""Finite witnesses for the graph layer report. Pure standard library."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb

counts = Counter()


def check(section, got, expected):
    if got != expected:
        raise ValueError((section, got, expected))
    counts[section] += 1


def product_map(n, word):
    # Apply adjacent swaps on values in written order.
    out = list(range(n))
    for j in word:
        out = [2*j+1-x if x in (j, j+1) else x for x in out]
    return tuple(out)


def observations():
    for n, size in ((3, 3), (4, 12)):
        for repeat in range(1, 5):
            word = tuple(range(n-1))*repeat
            # Enumerate distinct multiset words recursively.
            def walk(prefix, left):
                if len(prefix) == len(word):
                    yield product_map(n, prefix)
                for j, count in enumerate(left):
                    if count:
                        yield from walk(prefix+(j,), left[:j]+(count-1,)+left[j+1:])
            freq = Counter(walk((), (repeat,)*(n-1)))
            if len(freq) == size:
                break
        expected = [1, 1, 4] if n == 3 else [16, 44, 44, 56, 56, 72, 84, 84, 256, 256, 356, 356]
        check("group", (len(freq), sorted(freq.values())), (size, expected))
        print("S", n, "copies per adjacent swap", repeat, "target counts", sorted(freq.values()))
    check("group", product_map(3, (0, 1)), (2, 0, 1))
    check("group", product_map(3, (1, 0)), (1, 2, 0))
    for p in permutations(range(3)):
        ab, ba = (tuple(p[i] for i in product_map(3, w)) for w in [(0, 1), (1, 0)])
        check("group", all(x != y for x, y in zip(ab, ba)), True)
    # Two-step keys. Three hidden binary values and one bit of storage.
    triples = tuple(product(range(2), repeat=3))
    def distance(x, y):
        return sum(a != b for a, b in zip(x, y))
    opt = min(sum(min(distance(x, a), distance(x, b)) for x in triples)
              for a, b in combinations(triples, 2))
    check("keys", F(24-opt, 24), F(3, 4))
    for x in triples:
        ledger = {(i, 0): 3+i for i in range(3)}
        ledger.update({(3+i, 1): 6+v for i, v in enumerate(x)})
        for i in range(3):
            check("keys", ledger[ledger[i, 0], 1]-6, x[i])


def adversary(k, b, d):
    """Minimize mean Hamming weight subject to top b total mass <= d."""
    n = 1 << k
    sizes = [sum(comb(k, j) for j in range(i+1)) for i in range(k)]
    lo, hi = (1-d)/(n-b), d/b
    candidates = {lo, hi} | {(1-d)/(m-b) for m in sizes if m > b}
    cost, h = min((sum(max(0, 1-d+(b-m)*u) for m in sizes), u)
                  for u in candidates if lo <= u <= hi)
    mass = [d-b*h] + [F(0)]*(n-1)
    left = 1-mass[0]
    weights = sorted(x.bit_count() for x in range(n))
    for i in range(n):
        add = min(left, h)
        mass[i] += add
        left -= add
    check("primal", sum(mass), 1)
    check("primal", sum(sorted(mass, reverse=True)[:b]), d)
    check("primal", sum(w*p for w, p in zip(weights, mass)), cost)
    return cost


def policy(k, b, d):
    """Independent dual. Optimize a truncated affine inclusion certificate."""
    lines = [(F(0), 1-d)]
    m = total = 0
    for j in range(k+1):
        m += comb(k, j)
        total += j*comb(k, j)
        lines.append((F(total, m), F(b, m)-d))
    knots = {(c-a)/(s-t) for (a, s), (c, t) in combinations(lines, 2) if s != t}
    cost, u = max((min(a+s*v for a, s in lines), v) for v in knots if v > 0)
    p = [max(0, d+(cost-j)/u) for j in range(k+1)]
    check("dual", 0 < p[0] <= 1, True)
    check("dual", sum(comb(k, j)*pj for j, pj in enumerate(p)) <= b, True)
    return cost, p


def thresholds():
    cases = 0
    for k in range(1, 8):
        n = 1 << k
        for b in range(1, n):
            r = sorted(i.bit_count() for i in range(n))[b]
            for fraction in (F(1, 5), F(1, 2), F(4, 5)):
                d = F(b, n)+(1-F(b, n))*fraction
                cost = adversary(k, b, d)
                dual, _ = policy(k, b, d)
                check("match", cost, dual)
                check("det", r*(1-d) <= cost, True)
                cases += 1
    print("matched primal and dual cases", cases)
    for b, target in ((1, F(1, 6)), (2, F(1, 4)), (3, F(3, 8))):
        cost, p = policy(3, b, F(1, 2))
        check("example", cost/3, target)
        print("k=3 d=1/2 B", b, "eps*", cost/3, "inclusion", *(str(x) for x in p))
    # Brute force fixed lists at every width up to k=4.
    for k in range(1, 5):
        w = [x.bit_count() for x in range(1 << k)]
        for b in range(1, len(w)):
            best = max(min(w[i] for i in omitted)
                       for omitted in combinations(range(len(w)), len(w)-b))
            check("det", best, sorted(w)[b])


def boundary():
    k = 3
    laws = [
        {x: F(3**(k-x.bit_count()), 4**k) for x in range(8)},
        {0: F(3, 4), 7: F(1, 4)},
        {x: F(1, 4) for x in (0, 1, 2, 4)},
    ]
    for law, success in zip(laws, (F(27, 64), F(3, 4), F(1, 4))):
        check("noise", sum(law.values()), 1)
        for i in range(k):
            check("noise", sum(p for x, p in law.items() if x & (1 << i)), F(1, 4))
        check("noise", law[0], success)
        check("noise", law[0]+sum(law.get(i, 0) for i in (1, 2, 4))/3 >= F(1, 2), True)
    # A pair of iid fair choices. Every local list is exhaustive.
    for live in combinations(range(4), 2):
        check("noise", F(sum(i in live for i in range(4)), 4), F(1, 2))
    # Equal-sized calibrated strata with accuracy 9/10 and 1/5.
    q = (F(9, 10), F(1, 5))
    check("gate", sum(max(0, 2*p-1) for p in q)/2, F(2, 5))
    check("gate", sum(2*p-1 for p in q)/2, F(1, 10))


if __name__ == "__main__":
    observations()
    thresholds()
    boundary()
    print(dict(sorted(counts.items())))
    print("PASS", sum(counts.values()))
