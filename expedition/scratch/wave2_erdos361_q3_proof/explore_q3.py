#!/usr/bin/env python3
# Exploration: structure of extremal sets for F(N, 2N) — Q3 attack.
# Exhaustive for small N; classify extremal/near-extremal sets by regime.
import sys
from itertools import combinations

def subset_sums_mask(A):
    """Bitmask of subset sums of A (distinct elements)."""
    R = 1
    for a in A:
        R |= R << a
    return R

def avoids(A, t):
    return not (subset_sums_mask(A) >> t) & 1

def mn_mx(A, j):
    """min and max j-subset sums."""
    s = sorted(A)
    mn = sum(s[:j])
    mx = sum(s[-j:])
    return mn, mx

def regime(A, t):
    """Classify: returns (total<t, j0, regime_i_or_ii)."""
    s = sorted(A)
    k = len(s)
    total = sum(s)
    if total < t:
        return ("total<t", None, None)
    # j0 = min j with mx_j >= t
    j0 = None
    for j in range(1, k + 1):
        mn, mx = mn_mx(s, j)
        if mx >= t:
            j0 = j
            break
    if j0 is None:
        return ("?", None, None)
    mn, mx = mn_mx(s, j0)
    if mn > t:
        return ("gap", j0, "i")
    return ("hole", j0, "ii")

def f_exact(N):
    """Exact F(N, 2N) by exhaustive search over subsets (small N)."""
    t = 2 * N
    best = 0
    best_sets = []
    # iterate by size descending
    for r in range(N, 0, -1):
        found = []
        for comb in combinations(range(1, N + 1), r):
            if avoids(list(comb), t):
                found.append(list(comb))
        if found:
            best = r
            best_sets = found
            break
    return best, best_sets

def bound(N):
    return -(-N // 3) + 1  # ceil(N/3)+1

def main():
    print("N  f(N) bound  #extremal  regimes of extremal sets")
    for N in range(2, 21):
        f, sets = f_exact(N)
        b = bound(N)
        regs = {}
        for A in sets:
            r = regime(A, 2 * N)
            key = (r[0], r[1], r[2])
            regs[key] = regs.get(key, 0) + 1
        flag = "" if f <= b else "  <-- EXCEEDS BOUND"
        print("N=%2d f=%2d bound=%2d #ext=%4d %s%s" % (N, f, b, len(sets), regs, flag))
        # show a few extremal sets for small N
        if N <= 12 and len(sets) <= 12:
            for A in sets:
                print("    ext: %s  regime=%s" % (A, regime(A, 2 * N)))
    print()
    print("=== near-extremal analysis: sets of size bound (not nec. maximal) in regime ii ===")
    for N in range(8, 19):
        t = 2 * N
        b = bound(N)
        # enumerate all sets of size b avoiding t, classify
        cnt = {"i": 0, "ii": 0, "total<t": 0}
        examples_ii = []
        for comb in combinations(range(1, N + 1), b):
            A = list(comb)
            if avoids(A, t):
                r = regime(A, t)
                key = r[2] if r[2] else r[0]
                cnt[key] = cnt.get(key, 0) + 1
                if r[2] == "ii" and len(examples_ii) < 4:
                    examples_ii.append((A, r[1]))
        print("N=%2d bound=%2d: regime-i=%d regime-ii=%d total<t=%d  ii-examples=%s"
              % (N, b, cnt.get("i", 0), cnt.get("ii", 0), cnt.get("total<t", 0), examples_ii))

if __name__ == "__main__":
    main()
