"""Extremal graphs: connected bipartite, Ore-degree exactly T, chi'_s = floor(T^2/4), n <= NMAX."""
import sys, json
from search_exhaustive_lib import levels
from sci import colorable
T = int(sys.argv[1]); NMAX = int(sys.argv[2]); K = T * T // 4
popc = lambda x: bin(x).count("1")
out = []
for n, level in levels(T, NMAX):
    ext = []
    for (nn, adj, side) in level:
        deg = [popc(a) for a in adj]
        edges = [(u, v) for u in range(nn) for v in range(u + 1, nn) if adj[u] >> v & 1]
        if len(edges) < K or max(deg[u] + deg[v] for u, v in edges) != T: continue
        if colorable(nn, edges, K - 1): continue
        ext.append(edges)
    print(f"T={T} n={n}: {len(level)} graphs; extremal {len(ext)}", [ (e if len(e) <= 16 else len(e)) for e in ext[:3]], flush=True)
    out += [dict(n=n, edges=e) for e in ext]
json.dump(out, open(f"extremal_T{T}_n{NMAX}.json", "w"))
