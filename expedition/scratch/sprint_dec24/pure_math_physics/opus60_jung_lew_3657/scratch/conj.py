import random, sys
from math import comb
from multiprocessing import Pool
from sweep2 import rank_mod, p
def rows_for(ns, m, rng, diag):
    idx = [(a, b) for a in range(m) for b in range(a, m)]
    off, dg = [], []
    for n in ns:
        ks = [[rng.randrange(1, p) for _ in range(m)] for _ in range(n)]
        for u in range(n):
            for v in range(u, n):
                ku, kv = ks[u], ks[v]
                r = [(ku[a] * kv[b] + (ku[b] * kv[a] if a != b else 0)) % p for a, b in idx]
                (dg if u == v else off).append(r)
    return off, dg, len(idx)
def test(args):
    ns, d, seed = args
    rng = random.Random(seed)
    N = sum(ns); m = N - d - 1
    off, dg, nc = rows_for(ns, m, rng, True)
    S = nc - rank_mod(off, nc)
    I = nc - rank_mod(off + dg, nc)
    c = sum(comb(n, 2) for n in ns)
    mx = nc - c
    return ns, d, S, I, mx, S == max(I, mx)
if __name__ == "__main__":
    rng = random.Random(int(sys.argv[1])); T = int(sys.argv[2])
    jobs = []
    while len(jobs) < T:
        d = rng.randrange(2, 13); k = rng.randrange(3, 7)
        ns = sorted([rng.randrange(1, 3 * d) for _ in range(k)], reverse=True)
        N = sum(ns); m = N - d - 1
        if m < 2 or m > 34 or max(ns) > m: continue
        c = sum(comb(n, 2) for n in ns)
        if comb(m + 1, 2) - c < -5: continue
        jobs.append((tuple(ns), d, rng.randrange(10**9)))
    bad = 0; flexI = 0
    with Pool(15) as pool:
        for ns, d, S, I, mx, ok in pool.imap_unordered(test, jobs):
            if not ok:
                bad += 1; print("FAIL", ns, d, S, I, mx, flush=True)
            elif mx >= 0 and I > mx:
                flexI += 1; print("flex-by-I", ns, d, S, I, mx, flush=True)
    print("tested", T, "fails", bad, "flex-by-I", flexI)
