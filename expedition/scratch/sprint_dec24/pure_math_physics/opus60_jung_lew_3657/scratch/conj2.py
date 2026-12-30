import random, sys, itertools
from math import comb
from multiprocessing import Pool
from sweep2 import rank_mod, p
def vecs(ns, m, rng):
    return [[[rng.randrange(1, p) for _ in range(m)] for _ in range(n)] for n in ns]
def sym(ku, kv, idx):
    return [(ku[a] * kv[b] + (ku[b] * kv[a] if a != b else 0)) % p for a, b in idx]
def test(args):
    ns, d, seed = args
    rng = random.Random(seed)
    N = sum(ns); m = N - d - 1; k = len(ns)
    idx = [(a, b) for a in range(m) for b in range(a, m)]; nc = len(idx)
    K = vecs(ns, m, rng)
    off = [[sym(K[i][u], K[i][v], idx) for u in range(ns[i]) for v in range(u + 1, ns[i])] for i in range(k)]
    dg = [[sym(K[i][u], K[i][u], idx) for u in range(ns[i])] for i in range(k)]
    S = nc - rank_mod([r for i in range(k) for r in off[i]], nc)
    best = nc - sum(comb(n, 2) for n in ns); arg = ()
    for t in range(1, k + 1):
        for T in itertools.combinations(range(k), t):
            if any(ns[i] < 2 for i in T): continue
            rows = [r for i in T for r in off[i] + dg[i]]
            I = nc - rank_mod(rows, nc)
            val = I - sum(comb(ns[i], 2) for i in range(k) if i not in T)
            if val > best: best, arg = val, T
    return ns, d, S, best, arg
if __name__ == "__main__":
    rng = random.Random(int(sys.argv[1])); T = int(sys.argv[2]); dmax = int(sys.argv[3]); mmax = int(sys.argv[4])
    jobs = []
    while len(jobs) < T:
        d = rng.randrange(2, dmax + 1); k = rng.randrange(3, 6)
        ns = sorted([rng.randrange(1, 3 * d) for _ in range(k)], reverse=True)
        N = sum(ns); m = N - d - 1
        if m < 2 or m > mmax or max(ns) > m: continue
        c = sum(comb(n, 2) for n in ns)
        if comb(m + 1, 2) - c < -3: continue
        jobs.append((tuple(ns), d, rng.randrange(10**9)))
    bad = 0; interesting = 0
    with Pool(15) as pool:
        for ns, d, S, best, arg in pool.imap_unordered(test, jobs):
            if S != max(best, 0):
                bad += 1; print("FAIL", ns, d, "S", S, "pred", best, arg, flush=True)
            elif arg:
                interesting += 1; print("ok-nontrivialT", ns, d, "S", S, "T", arg, flush=True)
    print("tested", T, "fails", bad, "nontrivial", interesting)
