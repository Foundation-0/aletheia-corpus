import sys, random, itertools, time
from math import comb
from functools import lru_cache
from fl import dimS
def parts_ge2(n, maxpart):
    if n == 0:
        yield (); return
    for f in range(min(n, maxpart), 1, -1):
        for rest in parts_ge2(n - f, f):
            yield (f,) + rest
def ub_overlap(sz, m):
    best = None
    for order in set(itertools.permutations(sz)) if len(sz) <= 5 else [tuple(sorted(sz, reverse=True))]:
        tot = 0; prev = []
        for ni in order:
            a = min(ni, m); tot += comb(a + 1, 2); g = 0
            for j in prev:
                z = max(0, a + min(j, m) - m); g = max(g, comb(z + 1, 2))
            for j, l in itertools.combinations(prev, 2):
                z1 = max(0, a + min(j, m) - m); z2 = max(0, a + min(l, m) - m)
                t = max(0, a + min(j, m) + min(l, m) - 2 * m)
                g = max(g, comb(z1 + 1, 2) + comb(z2 + 1, 2) - comb(t + 1, 2))
            tot -= g; prev.append(ni)
        best = tot if best is None else min(best, tot)
    return min(best, comb(m + 1, 2))
def ub_red(sz, m):
    best = 0
    t = len(sz)
    for lab in itertools.product((0, 1), repeat=t - 1):
        lab = (0,) + lab
        P = sum(sz[i] for i in range(t) if lab[i] == 0); Q = sum(sz[i] for i in range(t) if lab[i] == 1)
        if P > m or Q > m: continue
        g = max(0, m - P - Q)
        best = max(best, (m - P) * (m - Q) - comb(g, 2))
    return comb(m + 1, 2) - best
def cert(ns, m, tmax=6):
    subs = set()
    k = len(ns)
    for t in range(2, min(k, tmax) + 1):
        for T in itertools.combinations(ns, t):
            subs.add(T)
    for T in sorted(subs):
        cnt = sum(comb(n, 2) for n in T)
        if cnt > ub_overlap(T, m): return ("ov", T)
        if cnt > ub_red(T, m): return ("red", T)
    return None
if __name__ == "__main__":
    d = int(sys.argv[1]); rng = random.Random(d)
    t0 = time.time(); tot = 0; flex = 0; nocert = []; rig = 0
    for N in range(d + 2, comb(d + 2, 2)):
        m = N - d - 1
        for ns in parts_ge2(N, m):
            if sum(comb(n, 2) for n in ns) > comb(m + 1, 2): continue
            tot += 1
            S = dimS(ns, d, rng); s0 = comb(m + 1, 2) - sum(comb(n, 2) for n in ns)
            c = cert(ns, m)
            if S != s0:
                flex += 1
                if c is None: nocert.append(ns)
            else:
                rig += 1
                if c is not None: print("CERT-ON-RIGID!!", d, ns, c)
    print("d", d, "window", tot, "rigid", rig, "flex", flex, "flex-no-cert", len(nocert), nocert[:20], "t", round(time.time() - t0, 1))
