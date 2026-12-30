import sys, json

sys.path.insert(0, ".")
from check_ceilings import basis, graph
from pathlib import Path
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla


def trial(n, g, step=1, par=1):
    bs = basis(n, step, par)
    N = len(bs)
    edges = graph(n)
    ix = {s: (j, t) for j, v in enumerate(bs) for s, t in v.items()}
    norms = np.sqrt(list(map(len, bs)))
    ii = []
    jj = []
    vv = []
    for i, v in enumerate(bs):
        s = next(iter(v))
        z = 0
        for m, k in edges:
            w = g if k else 16
            if s & m in (0, m):
                z += w
            else:
                z -= w
                if s ^ m in ix:
                    j, t = ix[s ^ m]
                    ii.append(i)
                    jj.append(j)
                    vv.append(2 * w * t * norms[i] / norms[j])
        ii.append(i)
        jj.append(i)
        vv.append(z)
    H = sp.csr_matrix((vv, (ii, jj)), shape=(N, N)) / (64 * n)
    val, V = sla.eigsh(H, k=1, which="SA", tol=1e-10)
    print(n, g, step, par, N, val, flush=True)
    return val[0], dict(
        n=n,
        g16=g,
        step=step,
        parity=par,
        v=np.rint(V[:, 0] / norms * 10**9).astype(int).tolist(),
    )


c = [trial(16, g)[1] for g in [2, 3]]
c.append(min(trial(21, 0, 3, p) for p in [1, -1])[1])
Path("ceilings.json").write_text(json.dumps(c, separators=(",", ":")) + "\n")
