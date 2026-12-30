import sys, json

sys.path.insert(0, ".")
import verify_handoff as C
from pathlib import Path


def factor(M):
    n = len(M)
    v = [r[:] for r in M]
    L = [[] for _ in v]
    D = []
    prev = 1
    for k in range(n):
        p = v[k][k]
        C.need(p > 0, "pivot")
        for i in range(k, n):
            L[i].append(v[i][k])
        D.append(prev * p)
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                x = p * v[i][j] - v[i][k] * v[k][j]
                C.need(x % prev == 0, "division")
                v[i][j] = x // prev
        prev = p
    return L, D


c = dict(sites=C.SITES, scale=C.SCALE, cases=[])
for g, r, b in C.CLAIMS:
    e = C.edges(g, r)
    B = []
    for sig, vs in C.basis():
        M = [[C.dot(v, C.multiply(w, e, b)) for w in vs] for v in vs]
        L, D = factor(M)
        B.append(dict(sector=sig, basis=list(map(C.vec, vs)), M=M, L=L, D=D))
    c["cases"].append(dict(g8=g, rim=r, bound=b, edges=e, blocks=B))
C.check(c)
Path("lean_handoff.json").write_text(json.dumps(c, separators=(",", ":")) + "\n")
