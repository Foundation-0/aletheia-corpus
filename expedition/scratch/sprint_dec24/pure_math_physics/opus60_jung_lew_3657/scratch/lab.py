"""Exploration lab (scratch, not a deliverable). Mod-p ranks, random integer points."""
import random, itertools, sys
P = (1 << 61) - 1

def rank_mod(rows, ncols, p=P):
    rows = [r[:] for r in rows]
    rank = 0
    piv_rows = []
    col = 0
    m = len(rows)
    for col in range(ncols):
        pr = None
        for i in range(rank, m):
            if rows[i][col] % p:
                pr = i; break
        if pr is None: continue
        rows[rank], rows[pr] = rows[pr], rows[rank]
        inv = pow(rows[rank][col], p - 2, p)
        rr = [(x * inv) % p for x in rows[rank]]
        rows[rank] = rr
        for i in range(rank + 1, m):
            f = rows[i][col] % p
            if f:
                ri = rows[i]
                rows[i] = [(a - f * b) % p for a, b in zip(ri, rr)]
        rank += 1
        if rank == m: break
    return rank

def parts_vertices(ns):
    lab = []
    for i, n in enumerate(ns):
        lab += [i] * n
    return lab

def primal_rank(ns, d, rng):
    lab = parts_vertices(ns); N = len(lab)
    pts = [[rng.randrange(1, P) for _ in range(d)] for _ in range(N)]
    rows = []
    for u in range(N):
        for v in range(u + 1, N):
            if lab[u] != lab[v]:
                r = [0] * (d * N)
                for c in range(d):
                    x = (pts[u][c] - pts[v][c]) % P
                    r[d * u + c] = x; r[d * v + c] = (-x) % P
                rows.append(r)
    return rank_mod(rows, d * N), len(rows), N

def target(N, d):
    if N <= d + 1:
        return N * (N - 1) // 2
    return d * N - d * (d + 1) // 2

def gale_rank(ns, d, rng):
    N = sum(ns); m = N - d - 1
    lab = parts_vertices(ns)
    ks = [[rng.randrange(1, P) for _ in range(m)] for _ in range(N)]
    idx = [(a, b) for a in range(m) for b in range(a, m)]
    rows = []
    for u in range(N):
        for v in range(u + 1, N):
            if lab[u] == lab[v]:
                ku, kv = ks[u], ks[v]
                rows.append([(ku[a] * kv[b] + (ku[b] * kv[a] if a != b else 0)) % P for a, b in idx])
    return rank_mod(rows, len(idx)), len(rows)

if __name__ == "__main__":
    rng = random.Random(1)
    # consistency check primal vs gale formula
    for ns, d in [((2, 2, 2), 3), ((3, 3), 2), ((4, 4), 3), ((3, 3, 1), 3), ((5, 2, 2), 3), ((4, 3, 2), 4), ((3,3,3),5)]:
        r, E, N = primal_rank(ns, d, rng)
        g, c = gale_rank(ns, d, rng)
        pred = d * N - d * (d + 1) // 2 - c + g
        print(ns, d, "primal", r, "target", target(N, d), "gale-pred", pred, "cond", c, "condrank", g)
