import random, sys
from math import comb
from multiprocessing import Pool
p = 1000000007
def rank_mod(rows, ncols):
    rows = [r[:] for r in rows]; rank = 0; m = len(rows)
    for col in range(ncols):
        pr = None
        for i in range(rank, m):
            if rows[i][col]:
                pr = i; break
        if pr is None: continue
        rows[rank], rows[pr] = rows[pr], rows[rank]
        inv = pow(rows[rank][col], p - 2, p)
        rr = [(x * inv) % p for x in rows[rank]]; rows[rank] = rr
        for i in range(rank + 1, m):
            f = rows[i][col]
            if f:
                rows[i] = [(a - f * b) % p for a, b in zip(rows[i], rr)]
        rank += 1
        if rank == m: break
    return rank
def cond_rows(ns, m, rng):
    idx = [(a, b) for a in range(m) for b in range(a, m)]
    rows = []
    for n in ns:
        ks = [[rng.randrange(1, p) for _ in range(m)] for _ in range(n)]
        for u in range(n):
            for v in range(u + 1, n):
                ku, kv = ks[u], ks[v]
                rows.append([(ku[a] * kv[b] + (ku[b] * kv[a] if a != b else 0)) % p for a, b in idx])
    return rows, len(idx)
def defect(ns, m, seed):
    rng = random.Random(seed)
    rows, nc = cond_rows(ns, m, rng)
    return len(rows) - rank_mod(rows, nc)
def partitions(n, maxpart=None):
    if maxpart is None: maxpart = n
    if n == 0:
        yield (); return
    for f in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - f, f):
            yield (f,) + rest
def job(args):
    d, N = args
    m = N - d - 1; out = []
    for ns in partitions(N):
        if len(ns) < 3: continue
        c = sum(comb(n, 2) for n in ns)
        maxwell = comb(m + 1, 2) - c
        if maxwell < 0: continue
        # cheap filter: compute pair defects first
        pairs = {}
        for i in range(len(ns)):
            for j in range(i + 1, len(ns)):
                key = (ns[i], ns[j])
                if key not in pairs:
                    pairs[key] = defect(key, m, 11 + i + 100 * j)
        pd = sum(pairs[(ns[i], ns[j])] for i in range(len(ns)) for j in range(i + 1, len(ns)))
        D = defect(ns, m, 5 + N)
        if D or pd:
            out.append((d, N, ns, D, pd, maxwell))
    return out
if __name__ == "__main__":
    d = int(sys.argv[1]); N0 = int(sys.argv[2]); N1 = int(sys.argv[3])
    with Pool(15) as pool:
        for res in pool.imap(job, [(d, N) for N in range(N0, N1 + 1)]):
            for r in res:
                print(*r, ("MISMATCH" if r[3] != r[4] else ""), flush=True)
