"""Generator: connected bipartite graphs with Ore-degree <= T, level by level (nauty dedupe)."""
import itertools, pynauty
popc = lambda x: bin(x).count("1")
def cert(n, adj):
    return pynauty.certificate(pynauty.Graph(n, adjacency_dict={i: [j for j in range(n) if adj[i] >> j & 1] for i in range(n)}))
def levels(T, NMAX):
    level = {cert(2, (2, 1)): (2, (2, 1), 0b10)}
    for n in range(2, NMAX + 1):
        yield n, list(level.values())
        if n == NMAX: return
        nxt = {}
        for (nn, adj, side) in level.values():
            deg = [popc(a) for a in adj]
            for part in (0, 1):
                opp = [v for v in range(nn) if ((side >> v & 1) != part)]
                for r in range(1, min(T - 1, len(opp)) + 1):
                    for S in itertools.combinations(opp, r):
                        ok = True
                        for s in S:
                            ds = deg[s] + 1
                            if ds + r > T: ok = False; break
                            a = adj[s]
                            while a:
                                lb = a & -a; w = lb.bit_length() - 1; a ^= lb
                                if ds + deg[w] > T: ok = False; break
                            if not ok: break
                        if not ok: continue
                        nadj = list(adj); mask = 0
                        for s in S: nadj[s] |= 1 << nn; mask |= 1 << s
                        nadj.append(mask)
                        c = cert(nn + 1, nadj)
                        if c not in nxt: nxt[c] = (nn + 1, tuple(nadj), side | (part << nn))
        level = nxt
