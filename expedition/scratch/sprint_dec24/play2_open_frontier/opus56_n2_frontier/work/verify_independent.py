"""Independent checks (no code shared with sci.py / search_exhaustive_lib.py except the SAT call in B).

A. Generator completeness for n <= 8: brute-force all bipartite graphs on parts (a, n-a),
   keep connected ones with Ore-degree <= 7, dedupe with networkx exact isomorphism,
   and compare with the counts of the nauty level generator (1,1,3,5,17,44,127).
B. Theta = 7, delta >= 2, m >= 13 graphs with n <= NB: get a 12-colouring from SAT and
   re-check it with an adjacency-matrix checker written here.
C. Lift theorem for all positive (a,b,c,d) with a+b+c+d <= CMAX: Ore-degree = a+b+c+d,
   the pairing colouring is strong with (a+c)(b+d) colours, no 3 pairwise non-conflicting
   edges, m = 2(a+c)(b+d).  Pure enumeration, no SAT.
"""
import sys, itertools
import networkx as nx

NB = int(sys.argv[1]) if len(sys.argv) > 1 else 12
CMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 10


def conflicts_matrix(n, E):
    A = [[False] * n for _ in range(n)]
    for u, v in E:
        A[u][v] = A[v][u] = True
    def conf(e, f):
        (a, b), (c, d) = e, f
        if len({a, b, c, d}) < 4:
            return True
        return A[a][c] or A[a][d] or A[b][c] or A[b][d]
    return conf


def ore_deg(n, E):
    d = [0] * n
    for u, v in E:
        d[u] += 1; d[v] += 1
    return max(d[u] + d[v] for u, v in E), d


# ---------- A
def brute_counts(nmax, T=7):
    out = {}
    for n in range(2, nmax + 1):
        reps = []
        for a in range(1, n // 2 + 1):
            cells = [(i, a + j) for i in range(a) for j in range(n - a)]
            for mask in range(1, 1 << len(cells)):
                E = [cells[t] for t in range(len(cells)) if mask >> t & 1]
                G = nx.Graph(); G.add_nodes_from(range(n)); G.add_edges_from(E)
                if not nx.is_connected(G):
                    continue
                if max(G.degree(u) + G.degree(v) for u, v in E) > T:
                    continue
                if any(nx.is_isomorphic(G, H) for H in reps if H.number_of_edges() == len(E)
                       and sorted(d for _, d in H.degree()) == sorted(d for _, d in G.degree())):
                    continue
                reps.append(G)
        out[n] = len(reps)
    return out

expected = {2: 1, 3: 1, 4: 3, 5: 5, 6: 17, 7: 44, 8: 127}
got = brute_counts(8)
print("A. brute-force class counts (theta<=7, connected):", got)
assert got == expected, "generator mismatch"
print("A. matches nauty level generator: OK")

# ---------- B
from search_exhaustive_lib import levels
from sci import colorable
popc = lambda x: bin(x).count("1")
checked = 0
for n, level in levels(7, NB):
    for (nn, adj, side) in level:
        E = [(u, v) for u in range(nn) for v in range(u + 1, nn) if adj[u] >> v & 1]
        th, d = ore_deg(nn, E)
        if th != 7 or min(d) < 2 or len(E) <= 12:
            continue
        assert all(((side >> u) ^ (side >> v)) & 1 for u, v in E), "not bipartite"
        ok, col = colorable(nn, E, 12, want_coloring=True)
        assert ok, ("COUNTEREXAMPLE", E)
        conf = conflicts_matrix(nn, E)
        assert max(col) < 12
        for i, j in itertools.combinations(range(len(E)), 2):
            if conf(E[i], E[j]):
                assert col[i] != col[j], ("bad colouring", E)
        checked += 1
print(f"B. theta=7, delta>=2, m>=13, n<={NB}: {checked} graphs, every SAT 12-colouring re-verified: OK")

# ---------- C
def lift(a, b, c, d):
    w = [a, b, c, d, a, b, c, d]
    base = [0]
    for x in w:
        base.append(base[-1] + x)
    off = [0, a * b, a * b + b * c, a * b + b * c + c * d]
    E, col = [], []
    for i in range(8):
        j = (i + 1) % 8
        for x in range(w[i]):
            for y in range(w[j]):
                E.append((base[i] + x, base[j] + y)); col.append(off[i % 4] + x * w[j] + y)
    return base[-1], E, col

cnt = 0
for s in range(4, CMAX + 1):
    for a, b, c in itertools.product(range(1, s), repeat=3):
        d = s - a - b - c
        if d < 1:
            continue
        n, E, col = lift(a, b, c, d)
        k = (a + c) * (b + d)
        th, _ = ore_deg(n, E)
        assert th == s and len(E) == 2 * k and max(col) < k
        conf = conflicts_matrix(n, E)
        m = len(E)
        C = [[conf(E[i], E[j]) if i != j else True for j in range(m)] for i in range(m)]
        for i, j in itertools.combinations(range(m), 2):
            if C[i][j]:
                assert col[i] != col[j]
        free = [(i, j) for i, j in itertools.combinations(range(m), 2) if not C[i][j]]
        assert free, "no free pair"
        for i, j in free:
            for l in range(j + 1, m):
                assert C[i][l] or C[j][l], "three pairwise free edges"
        cnt += 1
print(f"C. lift(a,b,c,d), 4 <= a+b+c+d <= {CMAX}: {cnt} parameter tuples, chi'_s = (a+c)(b+d) and theta = a+b+c+d: OK")
