import random, sys
from math import comb
from fl import dimS, conj
from multiprocessing import Pool
def job(a):
    ns, d, seed = a
    rng = random.Random(seed)
    S = dimS(ns, d, rng); C, arg = conj(ns, d, rng, {})
    return ns, d, S, C, arg
if __name__ == "__main__":
    rng = random.Random(int(sys.argv[1])); T = int(sys.argv[2]); dmax = int(sys.argv[3]); mmax = int(sys.argv[4]); regB = int(sys.argv[5])
    jobs = []
    while len(jobs) < T:
        d = rng.randrange(2, dmax + 1); k = rng.randrange(3, 7)
        ns = sorted([rng.randrange(1, rng.choice([d, 2 * d, 3 * d]) + 1) for _ in range(k)], reverse=True)
        N = sum(ns); m = N - d - 1
        if m < 2 or m > mmax or ns[0] > m: continue
        c = sum(comb(n, 2) for n in ns)
        if comb(m + 1, 2) - c < -2: continue
        if regB and ns[0] + ns[1] < m + 3: continue
        jobs.append((tuple(ns), d, rng.randrange(10**9)))
    bad = 0; flex = 0; nontriv = {}
    with Pool(15) as pool:
        for ns, d, S, C, arg in pool.imap_unordered(job, jobs):
            if S != C: bad += 1; print("FAIL", ns, d, S, C, arg, flush=True)
            s0 = comb(sum(ns)-d, 2) - sum(comb(n,2) for n in ns)
            if S > max(s0, 0): flex += 1
            nontriv[len(arg)] = nontriv.get(len(arg), 0) + 1
    print("tested", T, "fails", bad, "flexible-beyond-maxwell", flex, "argmax |T| histogram", sorted(nontriv.items()))
