"""Integral divisor products and character decompositions on Fermat fourfolds."""
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, accumulate
from math import comb

checks = Counter()


def check(name, condition):
    if not condition:
        raise ArithmeticError(name, checks[name])
    checks[name] += 1


def census(d, residue):
    f = d-1
    powers = tuple(pow(residue, i, d) for i in range(f))
    check("field", set(powers) == set(range(1, d)) and powers[f//2] == d-1)

    @cache
    def trees(a):
        # Any cherry of a valid tree can be contracted. Keep all distinct
        # multisets of vertex triples, since only the vertex walks matter.
        if len(a) == 3:
            check("tree", min(a) > 0 and sum(a) % d == 0)
            return frozenset([(a,)])
        results = set()
        for i, j in combinations(range(len(a)), 2):
            z = (a[i]+a[j]) % d
            if not z:
                continue
            triple = tuple(sorted((a[i], a[j], d-z)))
            rest = tuple(sorted([x for k, x in enumerate(a) if k not in (i, j)]+[z]))
            for t in trees(rest):
                results.add(tuple(sorted((triple,)+t)))
        check("tree", len(results) > 0)
        return frozenset(results)

    def steps(a, middle):
        return tuple(middle-sum(t*x % d for x in a)//d for t in powers)

    @cache
    def high(t):
        h = steps(t, 2)
        check("curve", set(h) == {0, 1} and sum(h)*2 == f)
        return h

    def heights(s):
        path = tuple(accumulate(s, initial=0))
        check("walk", path[-1] == 0)
        base = min(path)
        return tuple(v-base for v in path[:-1])

    @cache
    def pair(a, b):
        s = tuple(x+y-1 for x, y in zip(high(a), high(b)))
        v = heights(s)
        check("pair", max(v) <= f//2 and all(x+y == max(v) for x, y in zip(v, v[f//2:])))
        if any(s):
            check("pair", min(v[i] for i in range(f) if s[i] == -1) == 1)
        return v, int(any(s))

    def costs(t, v):
        for j in (1, 2, 3):
            first, x = pair(t[0], t[j])
            second, y = pair(*(t[k] for k in (1, 2, 3) if k != j))
            sums = tuple(a+b for a, b in zip(first, second))
            delta = min(sums)
            check("matching", delta <= f//2 and all(a-b == delta for a, b in zip(sums, v)))
            yield delta, x+y

    hist, ordered, forms, defects = Counter(), Counter(), Counter(), []
    for a in combinations_with_replacement(range(1, d), 6):
        if sum(a) % d:
            continue
        s = steps(a, 3)
        v = heights(s)
        check("orbit", all(s[i]+s[i+f//2] == 0 for i in range(f//2)))
        check("orbit", any(s) or Counter(a) == Counter(d-x for x in a))
        m = 1
        size = 0
        for count in Counter(a).values():
            size += count
            m *= comb(size, count)
        data = Counter()
        for t in sorted(trees(a)):
            check("tree", tuple(sum(z)-2 for z in zip(*(high(row) for row in t))) == s)
            data.update(costs(t, v))
        gap = min(data)[0]
        if gap:
            defects.append(a)
        dn = tuple(max([0]+[-n*u-w for u, w in zip(s, v)]) for n in range(1, 7))
        check("orbit", dn[0] == 0 and gap <= dn[1] and all(
            gap <= delta+(n-1)*r and dn[n-1] <= delta+(n-1)*r
            for delta, r in data for n in range(1, 7)))
        delay = min((w-2 for u, w in zip(s, v) if u == -2), default=-1)
        forms[delay if any(s) else -2] += m
        for j, e in enumerate(dn):
            check("form", e == (0 if not any(s) else j if delay < 0 else max(j, 2*j-delay)))
        hist[gap, dn[1]] += 1
        for n, e in enumerate(dn, 1):
            ordered[n, e] += m
        if (d, residue) == (13, 7):
            if a == (1, 1, 1, 3, 3, 4):
                t = ((1, 1, 11), (1, 2, 10), (3, 3, 7), (3, 4, 6))
                check("witness", t in trees(a) and list(costs(t, v)) == [(2, 2), (0, 2), (0, 2)])
                check("witness", dn == (0, 1, 3, 5, 7, 9) and {r for _, r in data} == {2})
                print("witness steps", s, "heights", v, "costs", list(costs(t, v)))
            if a == (1, 1, 1, 1, 1, 8):
                check("witness", data == {(1, 2): 9})
    for n in range(1, 7):
        check("count", sum(v for (j, e), v in ordered.items() if j == n) == ((d-1)**6+d-1)//d)
        check("count", all(v % f == 0 for (j, e), v in ordered.items() if j == n))
    if (d, residue) == (13, 7):
        check("count", hist == {(0, 0): 56, (0, 1): 836, (0, 2): 48, (1, 2): 12})
        check("count", set(defects) == {tuple(sorted([x]*5+[-5*x % d])) for x in powers})
        check("count", forms == {-2: 19920, -1: 200700, 0: 2592, 1: 5040, 2: 1440})
        print("d13 ordered", sorted(forms.items()))
    elif d != 13:
        check("count", not defects)
    print("d residue", d, residue, "sorted tuples", sum(hist.values()), "gap,D2", sorted(hist.items()),
          "weighted index exponents", [sum(e*v for (j, e), v in ordered.items() if j == n) for n in range(2, 7)])


if __name__ == "__main__":
    for degree, generator in [(5, 2), (7, 3), (11, 2), (13, 2), (13, 6), (13, 7), (13, 11), (17, 3)]:
        census(degree, generator)
    print("PASS", sorted(checks.items()), "total", sum(checks.values()))
