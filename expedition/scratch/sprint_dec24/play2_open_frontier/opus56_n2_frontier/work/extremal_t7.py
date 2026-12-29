"""Theta = 7 extremal graphs: connected bipartite, theta exactly 7, chi'_s = 12, on n <= NMAX vertices.
Reports whether each contains K_{3,4} as a subgraph, its strong clique number, and min(W_A, W_B)."""
import sys, itertools, json
from search_exhaustive_lib import levels
from sci import colorable, conflict_pairs, adj_of
NMAX = int(sys.argv[1])
def k34(nn, adj, side):
    A = [v for v in range(nn) if not side >> v & 1]; B = [v for v in range(nn) if side >> v & 1]
    for X, Y in ((A, B), (B, A)):
        for S in itertools.combinations(X, 3):
            common = [y for y in Y if all(adj[s] >> y & 1 for s in S)]
            if len(common) >= 4: return True
    return False
def omega(m, pairs):
    nb = [set() for _ in range(m)]
    for i, j in pairs: nb[i].add(j); nb[j].add(i)
    best = 0
    def bk(R, P, X):
        nonlocal best
        if not P and not X: best = max(best, R); return
        u = max(P | X, key=lambda v: len(nb[v] & P))
        for v in list(P - nb[u]):
            bk(R + 1, P & nb[v], X & nb[v]); P = P - {v}; X = X | {v}
    bk(0, set(range(m)), set()); return best
popc = lambda x: bin(x).count("1")
res = []
for n, level in levels(7, NMAX):
    ext = 0
    for (nn, adj, side) in level:
        deg = [popc(a) for a in adj]
        edges = [(u, v) for u in range(nn) for v in range(u + 1, nn) if adj[u] >> v & 1]
        if len(edges) < 12 or max(deg[u] + deg[v] for u, v in edges) != 7: continue
        if colorable(nn, edges, 11): continue
        ext += 1
        hasK = k34(nn, adj, side)
        if not hasK:
            om = omega(len(edges), conflict_pairs(nn, edges))
            print("EXTREMAL without K34:", nn, edges, "omega", om, flush=True)
            res.append(dict(n=nn, edges=edges, omega=om))
    print(f"n={n}: extremal (chi'_s=12) graphs {ext}", flush=True)
json.dump(res, open(f"extremal_t7_n{NMAX}.json", "w"))
