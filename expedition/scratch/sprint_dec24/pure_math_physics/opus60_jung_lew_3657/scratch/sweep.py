import random, sys
from lab import gale_rank, rank_mod
from math import comb
def partitions(n, k_min=1, maxpart=None):
    if maxpart is None: maxpart = n
    if n == 0:
        yield (); return
    for f in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - f, 1, f):
            yield (f,) + rest
rng = random.Random(7)
d = int(sys.argv[1]); Nmax = int(sys.argv[2])
for N in range(d + 2, Nmax + 1):
    m = N - d - 1
    for ns in partitions(N):
        if len(ns) < 3: continue
        c = sum(comb(n, 2) for n in ns)
        maxwell = comb(m + 1, 2) - c
        if maxwell < 0: continue
        g, _ = gale_rank(ns, d, rng)
        if g < c:
            print(d, N, ns, "FLEX defect", c - g, "maxwell", maxwell, flush=True)
