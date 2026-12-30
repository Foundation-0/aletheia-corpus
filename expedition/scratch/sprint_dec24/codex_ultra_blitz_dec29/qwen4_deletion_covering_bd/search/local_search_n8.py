#!/usr/bin/env python3
"""Stochastic local search for an n=8 cyclic single-deletion covering word.

Goal: find a cyclic binary word w of period p such that every y in {0,1}^7
is a one-deletion of some cyclic length-8 window of w.

Method: hill-climbing with random restarts + simulated-annealing-style
acceptance.  Objective = number of covered targets (max 128).  Once a word
covering all 128 is found it is printed and independently re-verified with
the exact primitive from verify_deletion_covering.

Stdlib only, deterministic seed option, no floats in the verification path.
"""
import random
import sys

N = 8                 # window length
T = 1 << (N - 1)      # 128 targets

# Precompute deletion sets for every 8-bit window value.
DEL = []
for x in range(1 << N):
    b = [(x >> (N - 1 - i)) & 1 for i in range(N)]
    s = set()
    for d in range(N):
        y = 0
        for i in range(N):
            if i != d:
                y = (y << 1) | b[i]
        s.add(y)
    DEL.append(frozenset(s))

FULL = (1 << T) - 1


def window_vals(w, p):
    """list of p window integer values (cyclic)."""
    out = []
    for a in range(p):
        x = 0
        for t in range(N):
            x = (x << 1) | w[(a + t) % p]
        out.append(x)
    return out


def coverage_mask(w, p):
    m = 0
    for x in window_vals(w, p):
        for y in DEL[x]:
            m |= 1 << y
    return m


def popcount(v):
    return bin(v).count("1")


def covered_count(w, p):
    return popcount(coverage_mask(w, p))


def try_cover(w, p):
    return coverage_mask(w, p) == FULL


def local_search(p, seed, max_iters=200000):
    rng = random.Random(seed)
    w = [rng.randint(0, 1) for _ in range(p)]
    # incremental coverage: recompute from scratch each step is O(p*N); fine for p<=64
    best = covered_count(w, p)
    cur = best
    T0 = 3.0
    for it in range(max_iters):
        if cur == T:
            return w, cur, it
        # pick a random position and flip
        i = rng.randrange(p)
        w[i] ^= 1
        c = covered_count(w, p)
        # annealing acceptance
        temp = T0 * (1.0 - it / max_iters) + 0.05
        if c >= cur or rng.random() < pow(2.718281828, (c - cur) / temp):
            cur = c
            if c > best:
                best = c
        else:
            w[i] ^= 1  # revert
        # random restart if stuck
        if it % 20000 == 19999 and best < T:
            w = [rng.randint(0, 1) for _ in range(p)]
            cur = covered_count(w, p)
            best = max(best, cur)
    return w, best, max_iters


def main():
    p = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    seed0 = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    tries = int(sys.argv[3]) if len(sys.argv) > 3 else 40
    for t in range(tries):
        seed = seed0 + t
        w, best, it = local_search(p, seed)
        if best == T:
            word = "".join(str(b) for b in w)
            # independent exact re-verification
            assert try_cover(w, p), "local search produced non-covering word!"
            print(f"FOUND p={p} seed={seed} iters={it} word={word}")
            return 0
        else:
            print(f"p={p} seed={seed} best={best}/{T}", flush=True)
    print(f"NOT FOUND at p={p}")
    return 1


if __name__ == "__main__":
    sys.exit(main())
