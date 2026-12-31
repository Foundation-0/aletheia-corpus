import sys, time, itertools
from math import comb
P = (1 << 61) - 1
def lcg(seed):
    x = seed
    while True:
        x = (6364136223846793005 * x + 1442695040888963407) % (1 << 64)
        yield x >> 33
def rank_mod(rows, p=P):
    rows = [r[:] for r in rows if any(r)]
    rk = 0
    if not rows: return 0
    nc = len(rows[0])
    for col in range(nc):
        piv = None
        for i in range(rk, len(rows)):
            if rows[i][col]:
                piv = i; break
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = pow(rows[rk][col], p - 2, p)
        pr = [(x * inv) % p for x in rows[rk]]; rows[rk] = pr
        for i in range(rk + 1, len(rows)):
            f = rows[i][col]
            if f:
                rows[i] = [(a - f * b) % p for a, b in zip(rows[i], pr)]
        rk += 1
        if rk == len(rows): break
    return rk
def gale_witness(ns, d, seed):
    N = sum(ns); m = N - d - 1
    g = lcg(seed)
    idx = [(a, b) for a in range(m) for b in range(a, m)]
    rows = []
    for n in ns:
        K = [[next(g) % 1000 + 1 for _ in range(m)] for _ in range(n)]
        for u in range(n):
            for v in range(u + 1, n):
                x, y = K[u], K[v]
                rows.append([(x[a] * y[b] + x[b] * y[a]) % P if a != b else (x[a] * y[a]) % P for a, b in idx])
    return rank_mod(rows) == len(rows)
def ub_overlap(sz, m):
    best = None
    perms = set(itertools.permutations(sz)) if len(sz) <= 5 else [tuple(sorted(sz, reverse=True))]
    for order in perms:
        tot = 0; prev = []
        for ni in order:
            a = min(ni, m); tot += comb(a + 1, 2); g = 0
            for j in prev:
                g = max(g, comb(max(0, a + min(j, m) - m) + 1, 2))
            for j, l in itertools.combinations(prev, 2):
                z1 = max(0, a + min(j, m) - m); z2 = max(0, a + min(l, m) - m)
                t = max(0, a + min(j, m) + min(l, m) - 2 * m)
                g = max(g, comb(z1 + 1, 2) + comb(z2 + 1, 2) - comb(t + 1, 2))
            tot -= g; prev.append(ni)
        best = tot if best is None else min(best, tot)
    return min(best, comb(m + 1, 2))
def ub_red(sz, m):
    best = 0; t = len(sz)
    for lab in itertools.product((0, 1), repeat=t - 1):
        lab = (0,) + lab
        A = sum(sz[i] for i in range(t) if lab[i] == 0); B = sum(sz[i] for i in range(t) if lab[i] == 1)
        if A > m or B > m: continue
        best = max(best, (m - A) * (m - B) - comb(max(0, m - A - B), 2))
    return comb(m + 1, 2) - best
def cert(ns, m):
    subs = set()
    for t in range(2, len(ns) + 1):
        for T in itertools.combinations(ns, t):
            subs.add(T)
        if t >= 6: break
    for T in sorted(subs):
        cnt = sum(comb(n, 2) for n in T)
        if cnt > ub_overlap(T, m): return ("overlap", T)
        if cnt > ub_red(T, m): return ("reducible", T)
    return None
def parts(n, maxpart, minpart=1):
    if n == 0:
        yield (); return
    for f in range(min(n, maxpart), minpart - 1, -1):
        for rest in parts(n - f, f, minpart):
            yield (f,) + rest
W = {}
def status(d, ns):
    ns = tuple(sorted(ns, reverse=True)); N = sum(ns)
    if d == 1: return len(ns) >= 2 or N == 1
    if N <= d + 1: return all(x == 1 for x in ns)
    if ns[-1] == 1: return status(d - 1, ns[:-1])
    m = N - d - 1
    if sum(comb(x, 2) for x in ns) > comb(m + 1, 2): return False
    if N >= comb(d + 2, 2) and (d >= 3 or N >= 7): return True
    return W[(d, ns)]
def preds(ns):
    out = set()
    for i in range(len(ns)):
        x = list(ns); x[i] -= 1
        out.add(tuple(sorted([y for y in x if y], reverse=True)))
    for i, j in itertools.combinations(range(len(ns)), 2):
        x = [ns[l] for l in range(len(ns)) if l not in (i, j)] + [ns[i] + ns[j]]
        out.add(tuple(sorted(x, reverse=True)))
    return out
if __name__ == "__main__":
    D = int(sys.argv[1]); t0 = time.time()
    for d in range(2, D + 1):
        nw = nf = nwit = 0; flex = []; wl = []
        for N in range(d + 2, (comb(d + 2, 2) if d >= 3 else 7)):
            m = N - d - 1
            for ns in sorted(parts(N, N, 2), key=len):
                if sum(comb(x, 2) for x in ns) > comb(m + 1, 2): continue
                nw += 1
                rp = any(status(d, x) for x in preds(ns))
                if rp: W[(d, ns)] = True; continue
                c = cert(ns, m)
                if c is not None:
                    W[(d, ns)] = False; nf += 1; flex.append((ns, c[0], c[1])); continue
                nwit += 1; wl.append(ns)
                ok = gale_witness(ns, d, 1000 * d + N)
                if not ok: print("GAP", d, ns); W[(d, ns)] = None; continue
                W[(d, ns)] = True
        print("WIT", d, wl, flush=True)
        print("d", d, "window", nw, "flex", nf, "witnesses", nwit, "t", round(time.time() - t0, 1), flex if d <= 8 else "", flush=True)
