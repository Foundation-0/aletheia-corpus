import random, itertools
from math import comb
from flint import nmod_mat
p = 2**61 - 1  # flint nmod supports < 2^63? use 61-bit prime
p = 4611686018427387847  # prime < 2^62
def sym_rows(K, pairs, m):
    idx = [(a, b) for a in range(m) for b in range(a, m)]
    out = []
    for (x, y) in pairs:
        out.append([(x[a] * y[b] + (x[b] * y[a] if a != b else 0)) % p for a, b in idx])
    return out
def rank(rows, nc):
    if not rows: return 0
    return nmod_mat(rows, p).rank()
def gen(ns, m, rng):
    return [[[rng.randrange(p) for _ in range(m)] for _ in range(n)] for n in ns]
def offpairs(V):
    return [(V[u], V[v]) for u in range(len(V)) for v in range(u + 1, len(V))]
def allpairs(V):
    return [(V[u], V[v]) for u in range(len(V)) for v in range(u, len(V))]
def dimS(ns, d, rng):
    N = sum(ns); m = N - d - 1; nc = comb(m + 1, 2)
    K = gen(ns, m, rng)
    rows = sym_rows(None, [pr for V in K for pr in offpairs(V)], m)
    return nc - rank(rows, nc)
def dimI(dims, m, rng):
    nc = comb(m + 1, 2)
    K = gen(dims, m, rng)
    rows = sym_rows(None, [pr for V in K for pr in allpairs(V)], m)
    return nc - rank(rows, nc)
def conj(ns, d, rng, memo=None):
    N = sum(ns); m = N - d - 1; nc = comb(m + 1, 2); k = len(ns)
    best = nc - sum(comb(n, 2) for n in ns); arg = ()
    big = [i for i in range(k) if ns[i] >= 2]
    for t in range(1, len(big) + 1):
        for T in itertools.combinations(big, t):
            key = tuple(sorted(ns[i] for i in T))
            if memo is not None and (key, m) in memo: I = memo[(key, m)]
            else:
                I = dimI(list(key), m, rng)
                if memo is not None: memo[(key, m)] = I
            val = I - sum(comb(ns[i], 2) for i in range(k) if i not in T)
            if val > best: best, arg = val, T
    return max(best, 0), arg
