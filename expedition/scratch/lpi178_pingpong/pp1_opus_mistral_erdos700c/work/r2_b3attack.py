"""Round 2 (Model B): attack on Round 1's B3 ('almost all random critical n').

Round 1 B3 claims: for n_S = product of a uniformly random subset S of primes
<= y (the critical regime, log n_S ~ y/2), n_S/f(n_S) >= y^2/4 for all but
o(2^pi(y)) sets S, via close pairs p<q with q/p ~ 3/2 and witness k = pq,
each pair succeeding with prob ~ 1/6 independently.

We compute EXACT n_S/f(n_S) for many random subsets (full subset enumeration
with the independent DFS engine) and measure:
  - distribution of log(n/f) / (log log n)^2
  - fraction of subsets with n/f < y^2/4   (B3's threshold)
  - the minimum n/f observed
  - pair co-dominability rate among close pairs (q/p in [1.4, 1.6])
"""
import sys, os, random, math, itertools
from math import prod, log

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from r2_engine import primes_upto, nf_dfs, codominable_mine, factorint

def exact_nf(n, ps):
    b, S, steps = nf_dfs(n, ps)
    return b, S

def main():
    y = int(sys.argv[1]) if len(sys.argv) > 1 else 29
    trials = int(sys.argv[2]) if len(sys.argv) > 2 else 200
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    ps = primes_upto(y)
    rnd = random.Random(seed)
    thr = y * y / 4.0
    ratios = []
    below = 0
    minR = None
    minS = None
    pair_tot = pair_ok = 0
    for _ in range(trials):
        S = [p for p in ps if rnd.random() < 0.5]
        if len(S) < 3:
            continue
        n = prod(S)
        if n < 100:
            continue
        b, Sbest = exact_nf(n, sorted(S))
        L = log(n)
        if L <= 1:
            continue
        r = log(b) / (log(L) ** 2)
        ratios.append(r)
        if b < thr:
            below += 1
        if minR is None or b < minR:
            minR = b
            minS = (n, sorted(S), b)
        # close-pair co-dominability rate
        Ss = sorted(S)
        for i in range(len(Ss)):
            for j in range(i + 1, len(Ss)):
                p, q = Ss[i], Ss[j]
                if 1.4 <= q / p <= 1.6:
                    pair_tot += 1
                    ok, k = codominable_mine(n, (p, q))
                    if ok:
                        pair_ok += 1
    ratios.sort()
    n_ = len(ratios)
    print(f"y={y} trials={n_} threshold y^2/4={thr:.1f}")
    print(f"  n/f < y^2/4 in {below}/{n_} subsets ({100.0*below/max(n_,1):.1f}%)")
    print(f"  min n/f = {minR} at n={minS[0]} primes={minS[1]}" if minS else "  no data")
    if n_:
        print(f"  log(n/f)/(loglog n)^2: min={ratios[0]:.3f} p25={ratios[n_//4]:.3f} "
              f"med={ratios[n_//2]:.3f} p75={ratios[3*n_//4]:.3f} max={ratios[-1]:.3f}")
    if pair_tot:
        print(f"  close pairs (q/p in [1.4,1.6]): co-dominable {pair_ok}/{pair_tot} "
              f"({100.0*pair_ok/pair_tot:.1f}%)  [B3 assumed ~1/6 = 16.7% per pair]")

if __name__ == "__main__":
    main()
