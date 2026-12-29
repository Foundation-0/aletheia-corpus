"""Search C: all connected bipartite graphs with Ore-degree <= THETA on n <= NMAX vertices.

Level-by-level: every connected graph on n+1 vertices has a non-cut vertex, and
Ore-degree is monotone under vertex deletion, so extending every level-n graph
by one vertex (adjacent to a nonempty subset of one colour class) reaches all
level-(n+1) graphs.  Isomorphism classes are removed with nauty certificates.

At each level we SAT-test every graph with Ore-degree exactly THETA, minimum
degree >= 2 and more than floor(THETA^2/4) edges.  (Graphs with a leaf are
never minimal counterexamples for THETA = 7: a leaf edge conflicts with at most
(b-1)(7-b) <= 9 other edges, where b is the degree of its non-leaf end.)
"""
import sys, time, itertools
import pynauty
from sci import colorable

THETA = int(sys.argv[1]) if len(sys.argv) > 1 else 7
NMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 12
K = THETA * THETA // 4


def cert(n, adj):
    g = pynauty.Graph(n, adjacency_dict={i: [j for j in range(n) if adj[i] >> j & 1] for i in range(n)})
    return pynauty.certificate(g)


def popc(x):
    return bin(x).count("1")


# graph: (n, adj tuple of bitmasks, side bitmask (vertices in part 1))
level = {cert(2, (2, 1)): (2, (2, 1), 0b10)}
t0 = time.time()
tested_total = 0
for n in range(2, NMAX + 1):
    tested = 0
    for (nn, adj, side) in level.values():
        deg = [popc(a) for a in adj]
        if min(deg) < 2:
            continue
        edges = [(u, v) for u in range(nn) for v in range(u + 1, nn) if adj[u] >> v & 1]
        if len(edges) <= K:
            continue
        th = max(deg[u] + deg[v] for u, v in edges)
        if th != THETA:
            continue
        tested += 1
        if not colorable(nn, edges, K):
            print("COUNTEREXAMPLE", nn, edges, flush=True)
    tested_total += tested
    print(f"n={n}: {len(level)} graphs, SAT-tested {tested}, elapsed {time.time()-t0:.0f}s", flush=True)
    if n == NMAX:
        break
    nxt = {}
    for (nn, adj, side) in level.values():
        deg = [popc(a) for a in adj]
        for part in (0, 1):
            opp = [v for v in range(nn) if ((side >> v & 1) != part)]
            # new vertex joins part `part`, neighbours in opposite class
            for r in range(1, min(THETA - 1, len(opp)) + 1):
                for S in itertools.combinations(opp, r):
                    # Ore check on new edges and on edges at S
                    ok = True
                    for s in S:
                        ds = deg[s] + 1
                        if ds + r > THETA:
                            ok = False; break
                        a = adj[s]
                        while a:
                            lb = a & -a
                            w = lb.bit_length() - 1
                            a ^= lb
                            if ds + deg[w] > THETA:
                                ok = False; break
                        if not ok:
                            break
                    if not ok:
                        continue
                    mask = 0
                    for s in S:
                        mask |= 1 << s
                    nadj = list(adj)
                    for s in S:
                        nadj[s] |= 1 << nn
                    nadj.append(mask)
                    nside = side | (part << nn)
                    c = cert(nn + 1, nadj)
                    if c not in nxt:
                        nxt[c] = (nn + 1, tuple(nadj), nside)
    level = nxt
print(f"done THETA={THETA} NMAX={NMAX}: tested {tested_total}, {time.time()-t0:.0f}s")
