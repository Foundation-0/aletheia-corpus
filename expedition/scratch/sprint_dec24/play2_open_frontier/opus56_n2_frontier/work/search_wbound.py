"""Test chi'_s <= min(W_A, W_B) and chi'_s <= floor(theta^2/4) on all connected
bipartite graphs with Ore-degree <= TMAX and n <= NMAX vertices (exhaustive, nauty dedupe).

W_A = max_{x in A} sum_{b in N(x)} d(b)  (Adnan-Wang Theorem 1.2: fractional index <= min(W_A, W_B)).
"""
import sys, time, itertools, json
import pynauty
from sci import colorable, conflict_pairs, adj_of

TMAX = int(sys.argv[1]); NMAX = int(sys.argv[2])
OUT = sys.argv[3] if len(sys.argv) > 3 else None


def cert(n, adj):
    return pynauty.certificate(pynauty.Graph(n, adjacency_dict={i: [j for j in range(n) if adj[i] >> j & 1] for i in range(n)}))


popc = lambda x: bin(x).count("1")
level = {cert(2, (2, 1)): (2, (2, 1), 0b10)}
t0 = time.time()
fails_W = []
fails_T = []
tight = []
for n in range(2, NMAX + 1):
    cnt = 0
    for (nn, adj, side) in level.values():
        deg = [popc(a) for a in adj]
        edges = [(u, v) for u in range(nn) for v in range(u + 1, nn) if adj[u] >> v & 1]
        th = max(deg[u] + deg[v] for u, v in edges)
        WA = max(sum(deg[w] for w in range(nn) if adj[x] >> w & 1) for x in range(nn) if not side >> x & 1)
        WB = max(sum(deg[w] for w in range(nn) if adj[x] >> w & 1) for x in range(nn) if side >> x & 1)
        W = min(WA, WB)
        T = th * th // 4
        if len(edges) <= W:
            continue
        cnt += 1
        if not colorable(nn, edges, W):
            ok_T = colorable(nn, edges, T)
            rec = dict(n=nn, edges=edges, theta=th, WA=WA, WB=WB, T=T, colorable_T=ok_T)
            fails_W.append(rec)
            if not ok_T:
                fails_T.append(rec)
                print("CONJECTURE 1.1 COUNTEREXAMPLE", rec, flush=True)
    print(f"n={n}: {len(level)} graphs, W-tested {cnt}, W-fails so far {len(fails_W)}, Conj-fails {len(fails_T)}, {time.time()-t0:.0f}s", flush=True)
    if n == NMAX:
        break
    nxt = {}
    for (nn, adj, side) in level.values():
        deg = [popc(a) for a in adj]
        for part in (0, 1):
            opp = [v for v in range(nn) if ((side >> v & 1) != part)]
            for r in range(1, min(TMAX - 1, len(opp)) + 1):
                for S in itertools.combinations(opp, r):
                    ok = True
                    for s in S:
                        ds = deg[s] + 1
                        if ds + r > TMAX:
                            ok = False; break
                        a = adj[s]
                        while a:
                            lb = a & -a; w = lb.bit_length() - 1; a ^= lb
                            if ds + deg[w] > TMAX:
                                ok = False; break
                        if not ok:
                            break
                    if not ok:
                        continue
                    nadj = list(adj)
                    mask = 0
                    for s in S:
                        nadj[s] |= 1 << nn; mask |= 1 << s
                    nadj.append(mask)
                    c = cert(nn + 1, nadj)
                    if c not in nxt:
                        nxt[c] = (nn + 1, tuple(nadj), side | (part << nn))
    level = nxt
print(f"done: W-fails {len(fails_W)}, Conjecture-1.1 fails {len(fails_T)}")
for r in fails_W[:20]:
    print("W-fail:", r)
if OUT:
    json.dump(dict(fails_W=fails_W, fails_T=fails_T), open(OUT, "w"))
