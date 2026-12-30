import random, sys
from math import comb
from fl import dimS
from condR import red_bound
from multiprocessing import Pool
def job(a):
    ns, d, seed = a
    rng = random.Random(seed)
    S = dimS(ns, d, rng)
    R, arg = red_bound(ns, d)
    return ns, d, S, R, arg
if __name__ == "__main__":
    rng = random.Random(int(sys.argv[1])); T = int(sys.argv[2]); dmax = int(sys.argv[3]); mmax = int(sys.argv[4])
    jobs = []
    while len(jobs) < T:
        d = rng.randrange(2, dmax + 1); k = rng.randrange(3, 7)
        ns = sorted([rng.randrange(1, rng.choice([d, 2 * d, 3 * d]) + 1) for _ in range(k)], reverse=True)
        N = sum(ns); m = N - d - 1
        if m < 2 or m > mmax or ns[0] > m: continue
        c = sum(comb(n, 2) for n in ns)
        if comb(m + 1, 2) - c < 0: continue
        if ns[0] + ns[1] < m + 3: continue   # only regime B
        jobs.append((tuple(ns), d, rng.randrange(10**9)))
    bad = 0; flex = 0
    with Pool(15) as pool:
        for ns, d, S, R, arg in pool.imap_unordered(job, jobs):
            if S > R - 0 and S != R: bad += 1; print("UNDER", ns, d, S, R, arg, flush=True)
            elif S < R: bad += 1; print("OVER?!", ns, d, S, R, arg, flush=True)
            if S > comb(sum(ns)-d, 2) - sum(comb(n,2) for n in ns): flex += 1
    print("tested", T, "mismatch", bad, "flexible", flex)
