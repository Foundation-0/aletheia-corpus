#!/usr/bin/env python3
"""LPI-302B exact checks for Erdos #616 / #642. Integers and Fractions only.
Checks arithmetic and small finite cases; it does not prove either theorem."""
from fractions import Fraction as Q
from itertools import combinations, permutations


def need(ok, label):
    if not ok:
        raise ValueError(label)


def ours(r):                      # math0#188: 5*tau <= r+4
    return (r + 4) // 5


def upper(r, D):                  # ceil((r+2)/(5+1/D)) = ceil(D(r+2)/(5D+1))
    return -((-D * (r + 2)) // (5 * D + 1))


def crossover(D, first, always):
    """first r with upper<ours; r from which upper<ours for good."""
    # ours=T on r=5T-4+i, 0<=i<=4; upper<=T-1 iff (3+i)D <= T-1.
    f = min(5 * (D * (3 + i) + 1) - 4 + i for i in range(5))
    a = max(5 * (D * (3 + i)) - 4 + i for i in range(5)) + 1
    need(f == first and a == always, "crossover")
    need(upper(f, D) == ours(f) - 1 and upper(f - 1, D) >= ours(f - 1), "crossover edge")
    need(upper(a - 1, D) >= ours(a - 1), "permanence edge")
    need(all(upper(r, D) < ours(r) for r in range(a, a + 50)), "permanence")
    return f, a


def scan(D):                      # brute-force control with small D
    f = next(r for r in range(3, 40 * D + 100) if upper(r, D) < ours(r))
    a = max(r for r in range(3, 60 * D + 100) if upper(r, D) >= ours(r)) + 1
    crossover(D, f, a)


def javilop(scale=100000, eta=1902, split=470, deficit=8550):
    # Units of z=r+2-5t; z>=3 because z=3s+Delta, s>=1.
    need(Q(2 * 230 + 1) / Q(989, 1000) <= split, "completed support")
    need(eta == 4 * split + 22, "eta")
    need(scale - 1 > 2 * 15 * eta, "dichotomy")
    need(2 * (3 + 7 + 3) + 16 == 42 and scale > 42 * eta + 1, "four subsets")
    need(deficit == 2 * (split + 1) + 4 * eta, "core deficit")
    need(11 * deficit + 3 + 1 <= scale, "propagation")
    return 11 * deficit + 4       # least integer scale, using 3<=z


def davis(scale=10**8, eta=350 * 230):
    u = 230
    need(Q(1, 4) - Q(2, 3 * scale) > Q(170 * eta, scale), "Davis split")
    g = 43 * u + 6 * eta
    slack = Q(1, 8) - (Q(5, 3) + 3 * g + 83 * u + 48 * eta + 1) / scale
    need(slack > 0, "Davis final")
    # least integer scales allowed by the two displayed inequalities
    s1 = next(s for s in range(4 * 170 * eta, 4 * 170 * eta + 9)
              if Q(1, 4) - Q(2, 3 * s) > Q(170 * eta, s))
    c2 = 8 * (Q(5, 3) + 3 * g + 83 * u + 48 * eta + 1)
    return s1, c2.__floor__() + 1


def gap(D, share):
    c = Q(D, 5 * D + 1)
    need(Q(3, 16) < c < Q(1, 5), "order")
    need((Q(1, 5) - c) / (Q(1, 5) - Q(3, 16)) == share, "gap share")
    return share


def small_f(expect):
    out = []
    for n in range(len(expect)):
        ed = {e: i for i, e in enumerate(combinations(range(n), 2))}
        cyc = set()
        for k in range(3, n + 1):
            for W in combinations(range(n), k):
                inside = sum(1 << ed[e] for e in combinations(W, 2))
                for p in permutations(W[1:]):
                    c = (W[0],) + p
                    m = sum(1 << ed[tuple(sorted((c[i], c[i - 1])))] for i in range(k))
                    cyc.add((m, inside, k))
        best = 0
        for G in range(1 << len(ed)):
            if G.bit_count() > best and all(
                    G & m != m or (G & s).bit_count() - k < k for m, s, k in cyc):
                best = G.bit_count()
        out.append(best)
    need(out == expect, "small f(n)")
    return out


def sparsity_bridge(tau=Q(3, 4), mult=4):
    # one path covers a cycle: e(W) <= (1+tau)l+C and l>a>=mult*C must give e(W)<2l
    for C in range(1, 80):
        for l in range(mult * C + 1, mult * C + 200):
            need((1 + tau) * l + C < 2 * l, "path-cover bridge")
    for D in range(32, 80):
        for k in range(1, D + 1):
            need(Q(1, 2) + Q(k, 4 * D) <= Q(3, 4) and Q(k, 16 * D) < 1, "tau/eta range")


def density(add=4):
    # k edges per B-vertex, |A|<=|B|/R, R>=2: e/n >= kR/(R+1) >= 2k/3 > C
    for c in range(0, 400):
        k = 2 * c + add
        need(all(Q(k * R, R + 1) > c + 1 for R in range(2, 12)), "density")


def main():
    for D in (1, 2, 3, 7, 20):
        scan(D)
    print("616 r* (eps=1e-5): first %d, permanent from %d" % crossover(10**5, 1500001, 3500001))
    print("616 r* (eps=1e-8): first %d, permanent from %d" % crossover(10**8, 1500000001, 3500000001))
    r = 1500001
    print("616 at r*: ours %d, 1e-5 %d, 1e-8 %d" % (ours(r), upper(r, 10**5), upper(r, 10**8)))
    print("616 gap closed: 1e-5 %s, 1e-8 %s; 3/16 needs eps=%s"
          % (gap(10**5, Q(16, 500001)), gap(10**8, Q(16, 500000001)), Q(16, 3) - 5))
    j = javilop()
    s1, s2 = davis()
    print("616 least scale: Javilop %d; Davis split %d, final %d" % (j, s1, s2))
    print("616 eta ratio %s; usable-scale ratio %s" % (Q(80500, 1902), Q(max(s1, s2), j)))
    print("642 f(0..6) =", small_f([0, 0, 1, 3, 6, 9, 11]))
    sparsity_bridge()
    density()
    print("642 sparsity bridge and density arithmetic: ok")
    tampers = [
        ("crossover", lambda: crossover(10**5, 1500000, 3500001)),
        ("crossover", lambda: crossover(10**8, 1500001, 3500000001)),
        ("eta", lambda: javilop(eta=1901)),
        ("propagation", lambda: javilop(scale=94053)),
        ("completed support", lambda: javilop(split=466, eta=1886)),
        ("Davis split", lambda: davis(scale=10**5)),
        ("gap share", lambda: gap(10**5, Q(16, 500000))),
        ("small f(n)", lambda: small_f([0, 0, 1, 3, 6, 10])),
        ("path-cover bridge", lambda: sparsity_bridge(tau=Q(4, 5))),
        ("density", lambda: density(add=0)),
    ]
    for label, f in tampers:
        try:
            f()
        except ValueError as e:
            need(str(e) == label, "wrong rejection: %s" % e)
        else:
            raise RuntimeError("tamper accepted: " + label)
    print("tampers rejected: %d/%d" % (len(tampers), len(tampers)))
    print("PASS")


if __name__ == "__main__":
    main()
