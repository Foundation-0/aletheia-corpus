import sys, json

sys.path.insert(0, ".")
import numpy as np, scipy.sparse as sp
import verify_handoff as C
from pathlib import Path
from scipy.sparse.linalg import eigsh


def freeze(n):
    mode = int(n != 8)
    p = C.geom(n)[-1]
    z = np.loadtxt(f"work/opt{n}_{mode}")
    D = 2000 if n == 8 else 10**7
    a = list(map(int, np.rint(z[:-1] * D)))
    s = 2 * round(z[-1] * D / 2)
    for t in sorted(set(t for t, r in p)):
        ix = [i for i, (k, r) in enumerate(p) if k == t]
        b = s if t == (1, 0) else (s // 2 + mode * D // 10 if t == (1, 1) else 0)
        a[ix[0]] += b - sum(a[i] for i in ix)
    edges = C.cluster_edges(n, a, D, s)
    lam = 0
    for k, vs in C.spaces(n):
        rows = C.block(vs, edges, 0)
        norms = np.sqrt(list(map(len, vs)))
        entries = [
            (i, j, x / (16 * norms[i] * norms[j]))
            for i, r in enumerate(rows)
            for j, x in r.items()
        ]
        i, j, x = zip(*entries)
        X = sp.csr_matrix((x, (i, j)), shape=(len(vs),) * 2)
        l = eigsh(X, k=1, which="SA", return_eigenvectors=False, tol=1e-12)[0]
        print(k, l / D)
        lam = min(l, lam)
    b = int(np.floor(lam)) - (4 if mode else 0)
    obj = dict(n=n, coeff=a, den=D, s=s, shift=b)
    print(obj, "combined", b / D - 0.503815 * (1 - s / D))
    Path(f"work/local{n}.json").write_text(json.dumps(obj) + "\n")


for n in sys.argv[1:]:
    freeze(int(n))
