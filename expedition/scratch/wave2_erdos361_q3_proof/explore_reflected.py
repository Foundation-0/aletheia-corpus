#!/usr/bin/env python3
# Explore the REFLECTED MODEL inequalities.
# Model: N, t=floor(2N/3), h=N-t. A_lo ⊆ [1,t] (r elements), B ⊆ [1,h] (q elements).
#   S_small = Σ(A_lo) ∩ [1, 2h-3]        -> T = S_small + 2 forbidden pair sums of B
#   S_large = Σ(A_lo) ∩ [N, N+h-1]       -> U = S_large - N + 1 forbidden singles of B
#   (P) Pairs(B) ∩ T = ∅, (S) B ∩ U = ∅, A_lo avoids 2N.
# Goal: q + r <= h + 1.
# Check sub-inequalities on all valid configurations.
import sys
from itertools import combinations

def subset_sums(A):
    R = {0}
    for a in A:
        R |= {s + a for s in list(R)}
    return R

def main():
    for N in range(10, 21):
        t = (2 * N) // 3
        h = N - t
        target = 2 * N
        # enumerate A_lo ⊆ [1,t] and B ⊆ [1,h] jointly? Too big.
        # Instead enumerate full A ⊆ [1,N] avoiding 2N, derive A_lo, B.
        stats = {}
        worst_chain = None
        for mask in range(1, 1 << N):
            A = [i + 1 for i in range(N) if (mask >> i) & 1]
            # avoids?
            R = 1
            for a in A:
                R |= R << a
            if (R >> target) & 1:
                continue
            A_lo = [a for a in A if a <= t]
            A_hi = [a for a in A if a > t]
            r = len(A_lo)
            q = len(A_hi)
            B = sorted(N + 1 - b for b in A_hi)
            SS = subset_sums(A_lo)
            S_small = sorted(s for s in SS if 1 <= s <= 2 * h - 3)
            S_large = sorted(s for s in SS if N <= s <= N + h - 1)
            T = set(s + 2 for s in S_small)
            U = set(s - N + 1 for s in S_large)
            # verify model constraints hold
            pairsB = set()
            for i in range(len(B)):
                for j in range(i + 1, len(B)):
                    pairsB.add(B[i] + B[j])
            okP = not (pairsB & T)
            okS = not (set(B) & U)
            if not (okP and okS):
                print("MODEL ERROR N=%d A=%s" % (N, A))
                sys.exit(1)
            # sub-inequality checks
            rS = sum(1 for a in A_lo if a <= 2 * h - 3)
            rL = r - rS
            # (1) pair-count bound: q <= h - ceil(|T|/2)?
            import math
            bound1 = h - (len(T) + 1) // 2
            # (2) |S_small| >= 2*rS - 3?
            ineq2 = len(S_small) - (2 * rS - 3)
            key = (r, q, len(T), len(U), rS, rL)
            stats[key] = stats.get(key, 0) + 1
            slack = q + r - (h + 1)
            if worst_chain is None or slack > worst_chain[0]:
                worst_chain = (slack, A, r, q, len(T), len(U), rS, rL, bound1)
        print("N=%2d h=%2d worst q+r-(h+1)=%d  A=%s r=%d q=%d |T|=%d |U|=%d rS=%d rL=%d bound1=%d"
              % (N, h, worst_chain[0], worst_chain[1], worst_chain[2], worst_chain[3],
                 worst_chain[4], worst_chain[5], worst_chain[6], worst_chain[7], worst_chain[8]))
        # check inequality (1) and (2) over all configs
        bad1 = [(k, v) for k, v in stats.items() if k[1] > h - (k[2] + 1) // 2]
        bad2 = [(k, v) for k, v in stats.items() if k[2] < 2 * k[4] - 3]
        if bad1:
            print("   ineq(1) q<=h-ceil(|T|/2) VIOLATED: %s" % bad1[:5])
        if bad2:
            print("   ineq(2) |S_small|>=2rS-3 VIOLATED: %s" % bad2[:5])

if __name__ == "__main__":
    main()
