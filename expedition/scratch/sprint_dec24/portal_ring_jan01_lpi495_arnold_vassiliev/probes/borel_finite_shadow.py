#!/usr/bin/env python3
"""Exact finite shadows for elliotglazer/coin-flips Borel prognostics.

Reproduces the numerical skeleton of the manuscript and two finite obstructions:
the 3-bit unanimous order, and Kraft–Pratt–Seidenberg C4 on five atoms.
"""

from fractions import Fraction
from itertools import product, permutations


def moment4(n, p):
    p = Fraction(p)
    total = Fraction(0)
    for bits in product((0, 1), repeat=n):
        ones = sum(bits)
        prob = (p**ones) * ((1 - p) ** (n - ones))
        dev = ones - n * p
        total += prob * dev**4
    return total


def check_moments():
    for n in range(1, 11):
        cap = n + 3 * n * (n - 1)  # n + 6*C(n,2)
        assert cap == 3 * n * n - 2 * n <= 3 * n * n
        for p in (Fraction(1, 2), Fraction(1, 4), Fraction(3, 4), Fraction(1, 10)):
            assert moment4(n, p) <= cap


def check_expansion():
    assert 3**20 * 256 < 4**20
    u = Fraction(1, 16)
    loose = u + Fraction(1, 256) * (1 - u)
    assert loose == Fraction(271, 4096)
    assert loose < Fraction(17, 256)
    assert u / loose == Fraction(256, 271) > Fraction(15, 16)
    rho = Fraction(3**20, 4**20)
    exact = u / (u + rho * (1 - u))
    assert exact > Fraction(256, 271)


def bern_two(p):
    p = Fraction(p)
    return {
        (0, 0): (1 - p) * (1 - p),
        (0, 1): (1 - p) * p,
        (1, 0): p * (1 - p),
        (1, 1): p * p,
    }


def mix(ps):
    keys = ((0, 0), (0, 1), (1, 0), (1, 1))
    out = {k: Fraction(0) for k in keys}
    for p in ps:
        m = bern_two(p)
        for k in keys:
            out[k] += m[k] / len(ps)
    return out


def mass(m, pred):
    return sum(v for k, v in m.items() if pred(k))


def check_conglomerability():
    mu = mix((Fraction(1, 4), Fraction(3, 4)))
    assert mass(mu, lambda b: b[0] == b[1]) == Fraction(5, 8)
    assert mass(mu, lambda b: b[0] == 1) == Fraction(1, 2)
    for y0 in (0, 1):
        assert mass(mu, lambda b, y0=y0: b[0] == y0) == Fraction(1, 2)
    endpoint = {(0, 0): Fraction(1, 2), (0, 1): 0, (1, 0): 0, (1, 1): Fraction(1, 2)}
    assert mass(endpoint, lambda b: b[0] == b[1]) == 1
    assert mass(endpoint, lambda b: b[0] == 1) == Fraction(1, 2)


def check_finite_algebra(n=3):
    atoms = 1 << n
    events = range(1 << atoms)

    def mass_ev(ev, p):
        s = Fraction(0)
        for a in range(atoms):
            if (ev >> a) & 1:
                ones = a.bit_count()
                s += (p**ones) * ((1 - p) ** (n - ones))
        return s

    def run(biases):
        table = {p: [mass_ev(ev, p) for ev in events] for p in biases}
        nulls = [
            ev
            for ev in events
            if all(table[p][ev] == 0 for p in biases)
        ]
        incomparable = 0
        for i in range(len(events)):
            for j in range(i + 1, len(events)):
                le = all(table[p][i] <= table[p][j] for p in biases)
                ge = all(table[p][j] <= table[p][i] for p in biases)
                if not (le or ge):
                    incomparable += 1
        even = [k for k in range(n) if k % 2 == 0]
        odd = [k for k in range(n) if k % 2 == 1]

        def supported(ev, coords):
            for a, b in product(range(atoms), repeat=2):
                if all(((a >> k) & 1) == ((b >> k) & 1) for k in coords):
                    if ((ev >> a) & 1) != ((ev >> b) & 1):
                        return False
            return True

        wi_fail = 0
        for e in events:
            if not supported(e, even):
                continue
            for f in events:
                if not supported(f, odd):
                    continue
                inter = e & f
                if any(table[p][inter] != 0 for p in biases):
                    continue
                e_null = all(table[p][e] == 0 for p in biases)
                f_null = all(table[p][f] == 0 for p in biases)
                if not (e_null or f_null):
                    wi_fail += 1
        heads = tails = 0
        for a in range(atoms):
            if a & 1:
                heads |= 1 << a
            else:
                tails |= 1 << a
        heads_le = all(table[p][heads] <= table[p][tails] for p in biases)
        tails_le = all(table[p][tails] <= table[p][heads] for p in biases)
        return nulls, incomparable, wi_fail, heads_le, tails_le

    one = run((Fraction(1, 4),))
    two = run((Fraction(1, 4), Fraction(3, 4)))
    assert one[0] == [0] and one[1] == 0 and one[2] == 0 and one[3] and not one[4]
    assert two[0] == [0] and two[1] == 12998 and two[2] == 0
    assert not two[3] and not two[4]
    return one[1], two[1]


def neg(v):
    return tuple(-x for x in v)


def addv(u, v):
    s = tuple(a + b for a, b in zip(u, v))
    if all(x in (-1, 0, 1) for x in s):
        return s
    return None


def close_cone(seeds):
    cone = set(seeds)
    changed = True
    while changed:
        changed = False
        cur = list(cone)
        for i, u in enumerate(cur):
            for v in cur[i:]:
                w = addv(u, v)
                if w is not None and w not in cone:
                    cone.add(w)
                    changed = True
    return cone


def consistent(cone):
    return all(v == (0, 0, 0, 0, 0) or neg(v) not in cone for v in cone)


def extend_linear(seeds):
    cone = close_cone(seeds)
    if not consistent(cone):
        return None
    cube = list(product((-1, 0, 1), repeat=5))

    def undecided(cone):
        seen = set()
        out = []
        for v in cube:
            if v == (0, 0, 0, 0, 0) or v in cone or neg(v) in cone:
                continue
            key = v if v > neg(v) else neg(v)
            if key not in seen:
                seen.add(key)
                out.append(key)
        return out

    def rec(cone):
        xs = undecided(cone)
        if not xs:
            return cone
        v = xs[0]
        for choice in (v, neg(v)):
            trial = close_cone(cone | {choice})
            if consistent(trial):
                ans = rec(trial)
                if ans is not None:
                    return ans
        return None

    return rec(cone)


def check_kps():
    # Kraft–Pratt–Seidenberg 1959, as quoted by Conder–Slinko, Example 4.
    kps = (
        (1, -1, 1, -1, -1),    # {1,3} ≻ {2,4,5}
        (-1, 1, 0, 1, -1),     # {2,4} ≻ {1,5}
        (0, 1, -1, -1, 1),     # {2,5} ≻ {3,4}
        (0, -1, 0, 1, 1),      # {4,5} ≻ {2}
    )
    assert tuple(sum(v[i] for v in kps) for i in range(5)) == (0, 0, 0, 0, 0)
    chain = []
    for i in range(4):
        v = [0, 0, 0, 0, 0]
        v[i], v[i + 1] = 1, -1
        chain.append(tuple(v))
    chain.append((0, 0, 0, 0, 1))
    partial = close_cone(kps + tuple(chain))
    assert consistent(partial)
    full = extend_linear(kps + tuple(chain))
    assert full is not None and len(full) == 121
    # Neon ring weights. Adjacent transposition of ce and abd.
    w = (7, 11, 12, 17, 20)
    sums = {}
    for mask in range(32):
        s = sum(w[i] for i in range(5) if mask & (1 << i))
        assert s not in sums
        sums[s] = mask
    abd = frozenset((0, 1, 3))
    ce = frozenset((2, 4))

    def sm(s):
        return sum(w[i] for i in s)

    def cmp(x, y):
        if x == y:
            return 0
        if x == abd and y == ce:
            return -1
        if x == ce and y == abd:
            return 1
        return (sm(x) > sm(y)) - (sm(x) < sm(y))

    sets = [frozenset(i for i in range(5) if mask & (1 << i)) for mask in range(32)]
    for x in sets:
        for y in sets:
            if cmp(x, y) <= 0:
                continue
            for z in sets:
                assert not (cmp(y, z) > 0 and cmp(x, z) <= 0)
    atoms = set(range(5))
    for e in sets:
        for f in sets:
            for d in sets:
                if d & e or d & f:
                    continue
                assert cmp(e, f) == cmp(d | e, d | f)
    neon = (
        (-1, -1, 1, -1, 1),
        (1, 1, 0, -1, 0),
        (1, -1, -1, 1, 0),
        (-1, 1, 0, 1, -1),
    )
    assert tuple(sum(v[i] for v in neon) for i in range(5)) == (0, 0, 0, 0, 0)
    assert not consistent(close_cone(neon + tuple(chain)))
    # Some relabeling is consistent with a decreasing atom chain.
    ok = False
    for perm in permutations(range(5)):
        rel = [tuple(v[perm[i]] for i in range(5)) for v in neon]
        if consistent(close_cone(rel + chain)):
            ok = True
            break
    assert ok


def first_reversal(p):
    p = Fraction(p)
    h, t, n = p * p, (1 - p), 1
    while h <= t:
        n += 1
        h *= p
        t *= (1 - p)
    return n


def main():
    check_moments()
    check_expansion()
    check_conglomerability()
    single_incomp, two_incomp = check_finite_algebra()
    check_kps()
    n51 = first_reversal(Fraction(51, 100))
    print("PASS")
    print(f"3-bit incomparable pairs: single bias {single_incomp}, {{1/4,3/4}} {two_incomp}")
    print(f"first n with (51/100)^(n+1) > (49/100)^n: {n51}")
    print("KPS cone 121; neon flip cancellation+transitivity hold; four-vector sum is 0")


if __name__ == "__main__":
    main()
