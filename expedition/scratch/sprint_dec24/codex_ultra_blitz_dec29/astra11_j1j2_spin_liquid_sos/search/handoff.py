import sys, json

sys.path.insert(0, ".")
import verify_handoff as C
from pathlib import Path

c = json.loads(Path("work/local8.json").read_text())
edges = C.cluster_edges(8, c["coeff"], c["den"], c["s"])
c.update(sites=C.geom(8)[0], edges=[[i, j, w] for (i, j), w in edges], blocks=[])
for weight in range(9):
    for sig, vs in C.spaces(8, weight):
        n = len(vs)
        M = [[r.get(j, 0) for j in range(n)] for r in C.block(vs, edges, c["shift"])]
        v = [r[:] for r in M]
        L = [[] for _ in vs]
        D = []
        prev = 1
        for k in range(n):
            p = v[k][k]
            C.need(p > 0, "positive")
            for i in range(k, n):
                L[i].append(v[i][k])
            D.append(p * prev)
            for i in range(k + 1, n):
                for j in range(k + 1, n):
                    x = p * v[i][j] - v[i][k] * v[k][j]
                    C.need(x % prev == 0, "division")
                    v[i][j] = x // prev
            prev = p
        c["blocks"].append(
            dict(sector=[weight, *sig], basis=list(map(C.vec, vs)), M=M, L=L, D=D)
        )
Path("lean_handoff.json").write_text(json.dumps(c, separators=(",", ":")) + "\n")
