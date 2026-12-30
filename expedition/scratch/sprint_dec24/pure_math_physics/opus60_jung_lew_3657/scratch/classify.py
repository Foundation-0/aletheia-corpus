import itertools, random, sys
from math import comb
from functools import lru_cache
from fl import dimS
def partitions(n, maxpart=None, minpart=1):
    if maxpart is None: maxpart = n
    if n == 0:
        yield (); return
    for f in range(min(n, maxpart), minpart - 1, -1):
        for rest in partitions(n - f, f, minpart):
            yield (f,) + rest
def overlap_bound(sizes, m):
    """elementary lower bound on F_m(sizes) (quadrics through generic subspaces): sequential credit."""
    best = None
    for order in itertools.permutations(range(len(sizes))):
        tot = comb(m + 1, 2)
        for pos, i in enumerate(order):
            ni = sizes[i]; tot -= comb(ni + 1, 2)
            prev = order[:pos]; g = 0
            for j in prev:
                z = max(0, ni + sizes[j] - m); g = max(g, comb(z + 1, 2))
            for j, l in itertools.combinations(prev, 2):
                z1 = max(0, ni + sizes[j] - m); z2 = max(0, ni + sizes[l] - m)
                t = max(0, ni + sizes[j] + sizes[l] - 2 * m)
                g = max(g, comb(z1 + 1, 2) + comb(z2 + 1, 2) - comb(t + 1, 2))
            tot += g
        best = tot if best is None else max(best, tot)
        if len(sizes) > 4: break
    return max(best, 0)
def flex_certificate(ns, d):
    N = sum(ns); m = N - d - 1
    s0 = comb(m + 1, 2) - sum(comb(n, 2) for n in ns)
    if s0 < 0: return ("maxwell", s0)
    big = [i for i in range(len(ns)) if ns[i] >= 2]
    for t in range(2, len(big) + 1):
        for T in itertools.combinations(big, t):
            F = overlap_bound([ns[i] for i in T], m)
            # reducible bound for bipartitions of T
            for lab in itertools.product((1, 2), repeat=t):
                P = sum(ns[T[x]] for x in range(t) if lab[x] == 1); Q = sum(ns[T[x]] for x in range(t) if lab[x] == 2)
                a = max(0, m - P); b = max(0, m - Q); g = max(0, m - P - Q)
                F = max(F, a * b - comb(g + 1, 2))
            val = F - sum(comb(ns[i], 2) for i in range(len(ns)) if i not in T)
            if val > s0: return ("T", T, F, val, s0)
    return None
