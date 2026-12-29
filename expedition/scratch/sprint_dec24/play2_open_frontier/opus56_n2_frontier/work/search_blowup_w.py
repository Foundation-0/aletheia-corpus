"""Search A: vertex blow-ups of small connected bipartite templates.

Template: bipartite graph with parts of sizes (a, b), a + b <= NMAX, connected.
Blow-up: each vertex v replaced by an independent set of size w_v in 1..WMAX,
each template edge by a complete bipartite graph.  We keep blow-ups with
Ore-degree theta in THETAS and test chi'_s <= floor(theta^2/4) by SAT.
Weight-1 blow-ups are the templates themselves, so all connected bipartite
graphs on <= NMAX vertices are covered for those theta.
"""
import sys, itertools, time
import pynauty
from sci import colorable, adj_of, ore

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 8
WMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 3
THETAS = set(range(2, int(sys.argv[3]) + 1))


def canon(n, adj):
    g = pynauty.Graph(n, adjacency_dict={i: list(adj[i]) for i in range(n)})
    return pynauty.certificate(g)


def connected(n, adj):
    seen = {0}
    st = [0]
    while st:
        u = st.pop()
        for w in adj[u]:
            if w not in seen:
                seen.add(w); st.append(w)
    return len(seen) == n


templates = {}
for n in range(2, NMAX + 1):
    for a in range(1, n // 2 + 1):
        b = n - a
        cells = [(i, a + j) for i in range(a) for j in range(b)]
        for mask in range(1, 1 << len(cells)):
            edges = [cells[t] for t in range(len(cells)) if mask >> t & 1]
            adj = adj_of(n, edges)
            if any(not adj[v] for v in range(n)):
                continue
            if not connected(n, adj):
                continue
            c = canon(n, adj)
            if c not in templates:
                templates[c] = (n, edges)
print(f"templates (connected bipartite, n<={NMAX}): {len(templates)}", flush=True)

tested = 0
bad = []
t0 = time.time()
stats = {}
for (n, edges) in templates.values():
    adj = adj_of(n, edges)
    col = [0]*n; st=[0]; seen={0}
    while st:
        u=st.pop()
        for v2 in adj[u]:
            if v2 not in seen: seen.add(v2); col[v2]=1-col[u]; st.append(v2)
    Aset = {v for v in range(n) if col[v]==0}
    for w in itertools.product(range(1, WMAX + 1), repeat=n):
        deg = [sum(w[u] for u in adj[v]) for v in range(n)]
        th = max(deg[u] + deg[v] for u, v in edges)
        if th not in THETAS:
            continue
        WA = max(sum(w[u] * deg[u] for u in adj[x]) for x in range(n) if x in Aset)
        WB = max(sum(w[u] * deg[u] for u in adj[x]) for x in range(n) if x not in Aset)
        k = min(WA, WB)
        m = sum(w[u] * w[v] for u, v in edges)
        if m <= k:
            continue
        # build blow-up
        base = [0]
        for v in range(n):
            base.append(base[-1] + w[v])
        N = base[-1]
        E = []
        for u, v in edges:
            for i in range(w[u]):
                for j in range(w[v]):
                    x, y = base[u] + i, base[v] + j
                    E.append((min(x, y), max(x, y)))
        tested += 1
        stats[th] = stats.get(th, 0) + 1
        if not colorable(N, E, k):
            bad.append((n, edges, w, th))
            print("W-FAIL", n, edges, w, "theta", th, "W", k, "conj_ok", colorable(N, E, th*th//4), flush=True)
print(f"tested {tested} blow-ups by theta {stats}; counterexamples {len(bad)}; {time.time()-t0:.1f}s")
