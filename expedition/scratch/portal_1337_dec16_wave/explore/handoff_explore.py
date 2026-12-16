import sys, time
from itertools import product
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
    return None
for n in range(3, int(sys.argv[1]) + 1):
    m = n - 1; t0 = time.time()
    a = tuple([(i + 1) % m for i in range(m)] + [m]); b = tuple([m] + list(range(1, m)) + [0])
    base = tables(n, [a, b])
    for mode in ("rank", "all"):
        if mode == "all" and n >= 8: continue
        if mode == "rank" and n < 7: continue
        best = -1; wit = None; ns = 0; cnt = 0
        for c in product(range(n), repeat=n):
            r_ = len(set(c))
            if r_ == n or (mode == "rank" and r_ != n - 1): continue
            cnt += 1
            r = rt(n, base + tables(n, [c]))
            if r is None: ns += 1; continue
            if r > best: best, wit = r, c
        print("n", n, mode, "maps", cnt, "max reset", best, "(n-1)^2", (n - 1) ** 2, "nonsync", ns, "witness c", wit, f"{time.time()-t0:.0f}s", flush=True)
