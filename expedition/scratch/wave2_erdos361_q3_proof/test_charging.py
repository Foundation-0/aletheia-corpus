#!/usr/bin/env python3
# Test the CHARGING LEMMA: for A ⊆ [1,N] avoiding 2N, with t=floor(2N/3),
# h = N - t = ceil(N/3), r = |A ∩ [1,t]|, q = |A ∩ (t,N]|:
#     q <= h - r + 1   (equivalently |A| <= h+1 = ceil(N/3)+1)
# Exhaustive over all subsets for small N.
import sys
from itertools import combinations

def avoids_mask(A, t):
    R = 1
    for a in A:
        R |= R << a
    return not (R >> t) & 1

def main():
    print("Testing charging lemma q <= h - r + 1 on ALL avoiding sets, small N")
    all_ok = True
    for N in range(2, 23):
        t = (2 * N) // 3
        h = N - t
        target = 2 * N
        worst = None  # max of (q - (h - r + 1))
        n_checked = 0
        # enumerate all subsets via bitmask over [1..N]
        for mask in range(1, 1 << N):
            A = [i + 1 for i in range(N) if (mask >> i) & 1]
            if not avoids_mask(A, target):
                continue
            n_checked += 1
            r = sum(1 for a in A if a <= t)
            q = len(A) - r
            slack = q - (h - r + 1)
            if worst is None or slack > worst[0]:
                worst = (slack, A, r, q)
            if slack > 0:
                all_ok = False
                print("  COUNTEREXAMPLE N=%d A=%s r=%d q=%d h=%d slack=%d" % (N, A, r, q, h, slack))
        print("N=%2d t=%2d h=%2d checked=%7d worst slack=%s %s"
              % (N, t, h, n_checked, worst[0] if worst else None,
                 ("A=%s r=%d q=%d" % (worst[1], worst[2], worst[3])) if worst else ""))
    print("CHARGING LEMMA:", "HOLDS on all tested" if all_ok else "FAILS")

if __name__ == "__main__":
    main()
