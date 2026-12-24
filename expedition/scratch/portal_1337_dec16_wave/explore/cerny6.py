"""Max reset threshold over: minimal connected family of transposition/3-cycle letters + one singular letter."""
from itertools import combinations, permutations, product
import sys, time
def connected(n, letters):
    reached = {0}
    while True:
        new = reached.union(*(set(c) for c in letters if reached & set(c)))
        if new == reached: return len(reached) == n
        reached = new
def families(n):
    letters = list(combinations(range(n), 2))
    for i, j, k in combinations(range(n), 3): letters += [(i, j, k), (i, k, j)]
    for size in range(1, n):
        for fam in combinations(letters, size):
            if connected(n, fam) and all(not connected(n, fam[:i] + fam[i+1:]) for i in range(size)):
                yield fam
def perm_of(n, cyc):
    p = list(range(n))
    for x, y in zip(cyc, cyc[1:] + cyc[:1]): p[x] = y
    return tuple(p)
def canon(n, fam):
    best = None
    for s in permutations(range(n)):
        key = tuple(sorted(tuple(s[x] for x in c) if len(c) == 2 and s[c[0]] < s[c[1]] else
                           (tuple(sorted((s[c[0]], s[c[1]]))) if len(c) == 2 else
                            min([(s[c[0]], s[c[1]], s[c[2]]), (s[c[1]], s[c[2]], s[c[0]]), (s[c[2]], s[c[0]], s[c[1]])])) for c in fam))
        if best is None or key < best: best = key
    return best
def tables(n, maps):
    N = 1 << n; tabs = []
    for f in maps:
        t = [0] * N
        for S in range(1, N):
            low = S & -S; b = low.bit_length() - 1
            t[S] = t[S ^ low] | (1 << f[b])
        tabs.append(t)
    return tabs
def reset_threshold(n, tabs):
    full = (1 << n) - 1
    dist = {full: 0}; frontier = [full]; d = 0
    while frontier:
        d += 1; nxt = []
        for S in frontier:
            for t in tabs:
                T = t[S]
                if T not in dist:
                    if T & (T - 1) == 0: return d
                    dist[T] = d; nxt.append(T)
        frontier = nxt
    return None

n = int(sys.argv[1]); rank_only = sys.argv[2] == "rank"
t0 = time.time(); reps = {}
for fam in families(n):
    reps.setdefault(canon(n, fam), fam)
print("orbits", len(reps), f"{time.time()-t0:.0f}s", flush=True)
perm_tabs = {k: tables(n, [perm_of(n, c) for c in fam]) for k, fam in reps.items()}
best = -1; wit = []; hist = {}; nonsync = 0
for c in product(range(n), repeat=n):
    r_ = len(set(c))
    if r_ == n or (rank_only and r_ != n - 1): continue
    ct = tables(n, [c])[0]
    for k, pt in perm_tabs.items():
        r = reset_threshold(n, pt + [ct])
        if r is None: nonsync += 1; continue
        hist[r] = hist.get(r, 0) + 1
        if r > best: best, wit = r, [(reps[k], c)]
        elif r == best and len(wit) < 5: wit.append((reps[k], c))
print("n", n, "rank_only", rank_only, "max reset", best, "(n-1)^2", (n-1)**2, "nonsync", nonsync, "top hist", sorted(hist.items())[-4:], "witnesses", wit, f"{time.time()-t0:.0f}s", flush=True)
