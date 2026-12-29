"""Strong chromatic index tools (SAT via CaDiCaL) for bipartite Ore-degree search.

Graph format: n, list of edges (u, v) with u < v; bipartiteness checked separately.
"""
from itertools import combinations
from pysat.solvers import Cadical153


def adj_of(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    return adj


def ore(n, edges, adj=None):
    adj = adj or adj_of(n, edges)
    return max((len(adj[u]) + len(adj[v]) for u, v in edges), default=0)


def is_bipartite(n, adj):
    col = [-1] * n
    for s in range(n):
        if col[s] >= 0:
            continue
        col[s] = 0
        st = [s]
        while st:
            u = st.pop()
            for w in adj[u]:
                if col[w] < 0:
                    col[w] = 1 - col[u]
                    st.append(w)
                elif col[w] == col[u]:
                    return None
    return col


def conflict_pairs(n, edges, adj=None):
    """Pairs (i, j), i < j, of conflicting edges (incident or joined by an edge)."""
    adj = adj or adj_of(n, edges)
    m = len(edges)
    pairs = []
    for i in range(m):
        a, b = edges[i]
        na = adj[a] | {a}
        nb = adj[b] | {b}
        for j in range(i + 1, m):
            c, d = edges[j]
            if c in na or c in nb or d in na or d in nb:
                pairs.append((i, j))
    return pairs


def greedy_clique(m, nbrs):
    best = []
    for s in range(m):
        cl = [s]
        cand = set(nbrs[s])
        while cand:
            v = max(cand, key=lambda x: len(nbrs[x] & cand))
            cl.append(v)
            cand &= nbrs[v]
        if len(cl) > len(best):
            best = cl
    return best


def colorable(n, edges, k, adj=None, want_coloring=False):
    """True iff the strong chromatic index is <= k."""
    adj = adj or adj_of(n, edges)
    m = len(edges)
    if m == 0:
        return (True, []) if want_coloring else True
    pairs = conflict_pairs(n, edges, adj)
    nbrs = [set() for _ in range(m)]
    for i, j in pairs:
        nbrs[i].add(j)
        nbrs[j].add(i)
    cl = greedy_clique(m, nbrs)
    if len(cl) > k:
        return (False, None) if want_coloring else False
    var = lambda e, c: e * k + c + 1
    s = Cadical153()
    for e in range(m):
        s.add_clause([var(e, c) for c in range(k)])
    for i, j in pairs:
        for c in range(k):
            s.add_clause([-var(i, c), -var(j, c)])
    for idx, e in enumerate(cl):  # symmetry breaking on a clique
        s.add_clause([var(e, idx)])
    ok = s.solve()
    col = None
    if ok and want_coloring:
        model = set(x for x in s.get_model() if x > 0)
        col = [next(c for c in range(k) if var(e, c) in model) for e in range(m)]
    s.delete()
    return (ok, col) if want_coloring else ok


def sci(n, edges, lo=1, hi=None):
    adj = adj_of(n, edges)
    hi = hi or len(edges)
    k = lo
    while not colorable(n, edges, k, adj):
        k += 1
    return k


def verify_coloring(n, edges, col):
    adj = adj_of(n, edges)
    for i, j in conflict_pairs(n, edges, adj):
        if col[i] == col[j]:
            return False
    return True
