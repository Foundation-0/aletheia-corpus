import sys, time
from itertools import product
sys.path.insert(0, "/nonexistent")
def tables(n, maps):
    N = 1 << n; tabs = []
    for f in maps:
        t = [0] * N
        for S in range(1, N):
            low = S & -S; b = low.bit_length() - 1
            t[S] = t[S ^ low] | (1 << f[b])
        tabs.append(t)
    return tabs
def rt(n, tabs):
    full = (1 << n) - 1; seen = bytearray(1 << n); seen[full] = 1; fr = [full]; d = 0
    while fr:
        d += 1; nx = []
        for S in fr:
            for t in tabs:
                T = t[S]
                if not seen[T]:
                    if T & (T - 1) == 0: return d
                    seen[T] = 1; nx.append(T)
        fr = nx
def path_perms(n):
    out = []
    for i in range(n - 1):
        p = list(range(n)); p[i], p[i + 1] = i + 1, i; out.append(tuple(p))
    return out
for n in range(3, 15):
    c = list(range(n)); c[0] = 1   # merge end vertex 0 into neighbour 1
    r = rt(n, tables(n, path_perms(n) + [tuple(c)]))
    print("path+end-merge n", n, "reset", r, "n(n+1)/2-2", n * (n + 1) // 2 - 2, "(n-1)^2", (n - 1) ** 2, flush=True)
for n in (7, 8):
    base = tables(n, path_perms(n)); best = -1; wit = None; t0 = time.time()
    for c in product(range(n), repeat=n):
        if len(set(c)) != n - 1: continue
        r = rt(n, base + tables(n, [c]))
        if r is not None and r > best: best, wit = r, c
    print("path family, all rank n-1 c, n", n, "max", best, "witness", wit, f"{time.time()-t0:.0f}s", flush=True)
