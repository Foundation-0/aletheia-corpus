"""Finite checks for the simultaneous congruences and the layered example."""

from collections import Counter
from itertools import permutations, product
from math import isqrt, lcm, prod


def primes(n):
    sieve = bytearray([1]) * (n + 1)
    for p in range(2, isqrt(n) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((n - p*p) // p + 1)
    return [i for i in range(2, n + 1) if sieve[i]]


def admissible(values):
    counts = {0: 0}
    for a in values:
        shifted = {s+a: r+1 for s, r in counts.items()}
        if any(s in counts and counts[s] != r for s, r in shifted.items()):
            return False
        counts.update(shifted)
    return True


def simultaneous():
    # Each prime has each valuation on two labels. Exactly one prime is
    # minimal on each label. This checks every threshold, including ties
    # and omitted primes, on the six permuted profiles and their subsets.
    ps = (5, 7, 11)
    rows = list(permutations((0, 1, 2)))
    labels = [prod(p**v for p, v in zip(ps, vs)) for vs in rows]
    used = best = 0
    for thresholds in product(range(-1, 3), repeat=3):
        for mask in range(1, 1 << len(rows)):
            chosen = []
            for j, (p, t) in enumerate(zip(ps, thresholds)):
                bins = {}
                for i, (a, vs) in enumerate(zip(labels, rows)):
                    if not mask >> i & 1 or vs[j] != t:
                        continue
                    if any(v <= u for h, (v, u) in enumerate(zip(vs, thresholds)) if h != j):
                        continue
                    r = (a // p**t) % p
                    bins.setdefault(r, []).append(a)
                if bins:
                    chosen.extend(max(bins.values(), key=len)[:p-1])
            assert len(set(chosen)) == len(chosen) and admissible(chosen)
            used += 1
            best = max(best, len(chosen))
    print(f"{used} threshold and subset choices, largest selection {best}")


def example(k, layers):
    assert 1 <= layers <= k // 8
    n = k*k // 16
    ps = primes(max(n, 2*k*layers))
    large = [p for p in ps if k < p <= 2*k*layers]
    unit = bytearray([1]) * (n + 1)
    for p in ps:
        if k < p <= n:
            unit[p::p] = bytes(n // p)
    us = [u for u in range(1, n + 1) if unit[u]]
    base = lcm(*range(1, k+1))
    multipliers = [base**(4*t) * prod(p**(2*k*t // p) for p in large)
                   for t in range(layers)]
    # The complete sum of all earlier layers is smaller than the
    # smallest entry of the next, so every zero relation splits.
    total = 0
    for m in multipliers:
        assert total < m
        total += m * sum(us)
    if layers <= 3:
        assert multipliers[-1] * n <= k**(2*k)
    cap = base**4
    assert all(cap % a == 0 for a in us)
    for p in ps:
        if p <= k:
            power = p
            while power*p <= k:
                power *= p
            assert power**4 > n and base % power == 0
    # The congruence-class estimate for every possible order s >= k
    # follows from the worst value per prime, s >= max(k,p).
    worst = (n-1) // k + 1
    for p in large:
        multiplicity = max(Counter(2*k*t // p for t in range(layers)).values())
        assert multiplicity <= (p + 2*k-1) // (2*k)
        worst = max(worst, multiplicity * ((n-1) // p + 1))
    worst = max(worst, layers * ((n-1) // (2*k*layers+1) + 1))
    assert worst < k and 6*n < k*k
    p = large[0]
    r, count = Counter(a % p for a in us).most_common(1)[0]
    group = [a for a in us if a % p == r][:p-1]
    assert len(group) == min(count, p-1) and r != 0
    if len(group) <= 20:
        assert admissible(group)
    joined = layers * len(group)
    print(f"k={k}, layers={layers}, size={layers*len(us)}, "
          f"single group <= {worst}, one-layer admissible size <= {isqrt(6*n)}, "
          f"combined selection {joined}, largest bit length {(multipliers[-1]*n).bit_length()}")
    return joined


if __name__ == "__main__":
    simultaneous()
    example(64, 1)
    example(1024, 3)
    assert example(256, 32) > 256
