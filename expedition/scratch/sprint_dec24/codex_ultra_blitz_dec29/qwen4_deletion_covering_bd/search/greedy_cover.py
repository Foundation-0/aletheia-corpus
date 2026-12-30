#!/usr/bin/env python3
"""Greedy cyclic covering walk: build a closed walk in DB(n) greedily choosing
the next bit to maximize newly covered targets, until all 2^{n-1} targets are
covered.  Measures p*n/2^n (exact Fraction).  Empirical (N1) probe of the
asymptotic constant; NOT a proof.  Stdlib, zero floats in the ratio."""
import sys
from fractions import Fraction
from dc_analysis import deletions


def greedy(n, seed=0, close=True):
    T = 1 << (n - 1)
    full = (1 << T) - 1
    D = [0] * (1 << n)
    for x in range(1 << n):
        m = 0
        for y in deletions(x, n):
            m |= 1 << y
        D[x] = m
    # state: current (n-1)-vertex v; walk bits
    v = seed & (T - 1)
    covered = 0
    path = [v]  # vertices visited
    bits = []
    # initial window coverage: we need n bits; start by emitting the seed vertex
    # We'll track the last n-1 bits as v; each new bit b forms window x = (v<<1)|b
    steps = 0
    while covered != full:
        best_b, best_gain = 0, -1
        for b in (0, 1):
            x = (v << 1) | b
            gain = bin(D[x] & ~covered & full).count("1")
            if gain > best_gain:
                best_gain, best_b = gain, b
        b = best_b
        x = (v << 1) | b
        covered |= D[x]
        v = x & (T - 1)
        bits.append(b)
        steps += 1
        if steps > 4 * (1 << n):
            break
    # bits is the sequence of appended bits; the cyclic word = seed bits + bits
    # For a closed walk we need to return to start; greedy open walk length ~ p.
    p = len(bits) + (n - 1)
    return p, covered == full


def main():
    ns = [int(a) for a in sys.argv[1:]] or list(range(4, 15))
    for n in ns:
        p, ok = greedy(n)
        r = Fraction(n * p, 1 << n)
        print(f"n={n} greedy_p={p} covers={ok} ratio={r} (~{r.numerator/r.denominator:.4f})")


if __name__ == "__main__":
    main()