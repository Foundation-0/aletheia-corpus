import math, time
from pathlib import Path

def build_2layer(q, s1):
    m = q * (q - 1) // 2
    N = 2 * m + 1
    adj = [[0]*N for _ in range(N)]
    edges_of_col = [[] for _ in range(m)]
    for x in range(m):
        for y in range(m):
            if x != y:
                adj[x][y] = (x + y) % m
                adj[m+x][m+y] = (x + y + s1) % m
            adj[x][m+y] = adj[m+y][x] = (x + y) % m
        adj[x][2*m] = adj[2*m][x] = (2*x) % m
        adj[m+x][2*m] = adj[2*m][m+x] = (2*x + s1) % m
    for u in range(N):
        for v in range(u + 1, N):
            edges_of_col[adj[u][v]].append((u, v))
    return m, N, adj, edges_of_col

def gen_cert(q, s1):
    m, N, adj, edges_of_col = build_2layer(q, s1)
    U = [u for u in range(1, m) if math.gcd(u, m) == 1 and (u * s1) % m == s1 % m]
    orbit_min = {x: min((u * x) % m for u in U) for x in range(1, m)}
    reps = sorted(set(orbit_min.values()))
    min_a = q // 2 if q % 2 == 0 else (q - 1) // 2
    maskA = (1 << m) - 1

    def valid_pair_orb(u, v, r):
        if u < m and v < m:
            if orbit_min[(v - u) % m] < r or orbit_min[(u - v) % m] < r:
                return False
        return True

    def filter_avail(chosen, used_mask, avail_mask, r):
        out = 0
        # only check bits in avail_mask
        am = avail_mask
        while am:
            lsb = am & -am
            w = lsb.bit_length() - 1
            am ^= lsb
            ok = True
            for u in chosen:
                if not valid_pair_orb(u, w, r):
                    ok = False; break
            if not ok: continue
            seen = used_mask
            for u in chosen:
                bit = 1 << adj[u][w]
                if seen & bit:
                    ok = False; break
                seen |= bit
            if ok:
                out |= (1 << w)
        return out

    def try_add(chosen, used_mask, avail_mask, vs, r):
        ch = list(chosen)
        um = used_mask
        for v in vs:
            if v in ch: continue
            for u in ch:
                if not valid_pair_orb(u, v, r): return None
                bit = 1 << adj[u][v]
                if um & bit: return None
                um |= bit
            ch.append(v)
        if len(ch) > q: return None
        am = avail_mask
        for v in ch:
            am &= ~(1 << v)
        am = filter_avail(ch, um, am, r)
        return ch, um, am

    stats = [0, 0] # nodes, leaves

    def build_tree(chosen, used_mask, avail_mask, r):
        stats[0] += 1
        k = len(chosen)
        if k == q:
            raise RuntimeError(f"FOUND RAINBOW K_{q}: {chosen}")
        need = q - k
        if avail_mask.bit_count() < need:
            stats[1] += 1
            return ("deadSize",)
        nA = sum(1 for u in chosen if u < m)
        if nA + (avail_mask & maskA).bit_count() < min_a:
            stats[1] += 1
            return ("deadA",)

        in_ch = set(chosen)
        best_c = -1
        best_opts = None
        for c in range(m):
            if used_mask & (1 << c): continue
            opts = []
            for u, v in edges_of_col[c]:
                u_ch, v_ch = (u in in_ch), (v in in_ch)
                u_al, v_al = bool(avail_mask & (1 << u)), bool(avail_mask & (1 << v))
                if (u_ch or u_al) and (v_ch or v_al):
                    add = []
                    if not u_ch: add.append(u)
                    if not v_ch: add.append(v)
                    if len(add) <= need:
                        if len(add) == 2 and not valid_pair_orb(u, v, r):
                            continue
                        opts.append((u, v, tuple(add)))
            if len(opts) == 0:
                stats[1] += 1
                return ("deadCol", c)
            if best_opts is None or len(opts) < len(best_opts):
                best_c = c
                best_opts = opts
                if len(best_opts) == 1:
                    break

        kids = []
        cur_am = avail_mask
        for u, v, add in best_opts:
            if any(not (cur_am & (1 << w)) for w in add):
                continue
            res = try_add(chosen, used_mask, cur_am, add, r)
            if res is not None:
                sub = build_tree(res[0], res[1], res[2], r)
                kids.append((u, v, sub))
            if len(add) == 1:
                cur_am &= ~(1 << add[0])
        return ("branchCol", best_c, kids)

    trees = {}
    t0 = time.time()
    for r in reps:
        init_am = ((1 << N) - 1) & ~(1 << 0) & ~(1 << r)
        res = try_add([], 0, init_am, [0, r], r)
        if res is None: continue
        trees[r] = build_tree(res[0], res[1], res[2], r)
    dt = time.time() - t0
    print(f"q={q}, s1={s1}: {len(reps)} reps, nodes={stats[0]}, leaves={stats[1]}, gen_time={dt:.3f}s")
    for r in sorted(trees.keys()):
        def count_t(t):
            if t[0] == "branchCol":
                return 1 + sum(count_t(sub) for _, _, sub in t[2])
            return 1
        print(f"  r={r:2d}: {count_t(trees[r])} nodes")
    return trees, reps

t8, r8 = gen_cert(8, 7)
t9, r9 = gen_cert(9, 9)
