#!/usr/bin/env python3
# Test candidate closing inequalities for the reflected model:
#   (A) q <= h - ceil((|T|+|U|)/2)     [combined squeeze on B]
#   (B) |T| + |U| >= 2r - 2            [low-band sum richness]
# If both hold for N >= 16, then q + r <= h + 1 follows => Q3 PROVED.
# Also test weaker variants to find exactly what is true.
import sys
from itertools import combinations

def subset_sums_list(A, cap):
    R = {0}
    for a in A:
        R |= {s + a for s in list(R) if s + a <= cap}
    return R

def main():
    print("N  h  t | (A) viol | (B) viol | (B') |T|+|U|>=2r-3 viol | notes")
    for N in range(8, 23):
        t = (2 * N) // 3
        h = N - t
        target = 2 * N
        violA = []
        violB = []
        violB2 = []
        n_cfg = 0
        for mask in range(1, 1 << N):
            A = [i + 1 for i in range(N) if (mask >> i) & 1]
            R = 1
            for a in A:
                R |= R << a
            if (R >> target) & 1:
                continue
            n_cfg += 1
            A_lo = [a for a in A if a <= t]
            A_hi = [a for a in A if a > t]
            r = len(A_lo)
            q = len(A_hi)
            B = sorted(N + 1 - b for b in A_hi)
            SS = subset_sums_list(A_lo, target)
            T = set(s + 2 for s in SS if 1 <= s <= 2 * h - 3)
            U = set(s - N + 1 for s in SS if N <= s <= N + h - 1)
            # (A) q <= h - ceil((|T|+|U|)/2)
            if q > h - (len(T) + len(U) + 1) // 2:
                violA.append((A, r, q, len(T), len(U)))
            # (B) |T|+|U| >= 2r-2
            if len(T) + len(U) < 2 * r - 2:
                violB.append((A_lo, r, len(T), len(U)))
            # (B') |T|+|U| >= 2r-3
            if len(T) + len(U) < 2 * r - 3:
                violB2.append((A_lo, r, len(T), len(U)))
        print("N=%2d h=%2d t=%2d cfgs=%6d | A-viol=%d B-viol=%d B'-viol=%d"
              % (N, h, t, n_cfg, len(violA), len(violB), len(violB2)))
        if violA:
            print("   A violations (first 3): %s" % violA[:3])
        if violB and N >= 16:
            print("   B violations at N>=16 (first 5): %s" % violB[:5])
        if violB2 and N >= 16:
            print("   B' violations at N>=16 (first 5): %s" % violB2[:5])

if __name__ == "__main__":
    main()
