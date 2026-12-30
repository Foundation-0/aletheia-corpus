import sys

sys.path.insert(0, ".")
import verify_handoff as C, numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog
from scipy.sparse.linalg import eigsh


def solve(n, mode):
    pairs = C.geom(n)[-1]
    alpha = -0.503815
    blocks = []
    for k, vs in C.spaces(n):
        ix = {s: (i, t) for i, v in enumerate(vs) for s, t in v.items()}
        m = len(vs)
        S = np.sqrt([len(v) for v in vs])
        M = []
        for typ, r in pairs:
            ii = []
            jj = []
            xx = []
            for i, v in enumerate(vs):
                for j, x in C.element(v, [(e, 1) for e in r], ix, i).items():
                    ii.append(i)
                    jj.append(j)
                    xx.append(x / (S[i] * S[j] * 2 * len(r)))
            M.append(sp.csr_matrix((xx, (ii, jj)), shape=(m, m)))
        blocks.append((k, M))
    print(n, mode, len(pairs), [M[0].shape[0] for k, M in blocks], flush=True)
    A = []
    b = []
    for t in sorted(set(t for t, r in pairs)):
        a = [int(z == t) for z, r in pairs]
        val = 0
        if t == (1, 0):
            a.append(-1)
            val = 0
        elif t == (1, 1):
            a.append(-0.5)
            val = 0.1 if mode else 0
        else:
            a.append(0)
        A.append(a + [0])
        b.append(val)
    rng = np.random.default_rng(49)
    X = np.array(
        [
            (1 if t == (1, 0) else 0.5 if t == (1, 1) else 0)
            * len(r)
            / sum(len(q) for z, q in pairs if z == t)
            for t, r in pairs
        ]
        + [1.0]
    )
    if mode:
        X = X * 0.22
        X[:] = [
            x * (0.21 / 0.11 if t == (1, 1) else 1) for x, (t, r) in zip(X, pairs)
        ] + [0.22]
    cuts = []
    best = -2
    vec = [None] * len(blocks)
    for it in range(121):
        cur = 2
        vals = []
        for j, (k, M) in enumerate(blocks):
            H = sum(w * m for w, m in zip(X, M))
            if H.shape[0] < 10:
                e, V = np.linalg.eigh(H.toarray())
            else:
                u = vec[j]
                if u is not None:
                    u = u + 1.0e-4 * rng.normal(size=u.shape)
                e, V = eigsh(H, k=1, which="SA", v0=u, tol=1.0e-10)
            v = vec[j] = V[:, 0]
            val = e[0] - X[-1] * (alpha if mode else 0)
            vals.append(val)
            cur = min(cur, val)
            cuts.append([-v @ (m @ v) for m in M] + [alpha if mode else 0, 1])
        if cur > best:
            best = cur
            print(it, cur + (alpha if mode else 0), X[-1], flush=True)
            np.savetxt(f"work/opt{n}_{mode}", X)
        out = linprog(
            [0] * len(X) + [-1],
            cuts,
            [0] * len(cuts),
            A,
            b,
            bounds=[(-1, 1)] * (len(X) - 1)
            + ([(0, 1)] if mode else [(1, 1)])
            + [(None, None)],
            method="highs",
            options={"threads": 1},
        )
        if -out.fun - best < 2.0e-6:
            break
        X = out.x[:-1]
    print("done", -out.fun + (alpha if mode else 0), flush=True)


for s in sys.argv[1:]:
    solve(*map(int, s.split(",")))
