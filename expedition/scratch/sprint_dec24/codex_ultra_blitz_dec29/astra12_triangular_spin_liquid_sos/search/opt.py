import sys

sys.path.insert(0, ".")
import geometry as C
import numpy as np
import scipy.sparse as sp, scipy.sparse.linalg as sla
import scipy.optimize as so
import time


def build(n, deg):
    terms = C.terms(n, deg)
    groups = [g for k, Y in terms for g in Y]
    s = C.states(n, n // 2)
    N = len(s)
    S = np.array(s)
    index = np.zeros(1 << n, dtype=np.int32)
    index[S] = np.arange(N)
    bases = []
    for key, bs in C.spaces(n):
        i, j, x = zip(
            *[(index[t], i, x) for i, v in enumerate(bs) for t, x in v.items()]
        )
        u = sp.csr_matrix((np.array(x, dtype=float), (i, j)), shape=(N, len(bs)))
        u = u @ sp.diags(1 / np.sqrt(u.power(2).sum(axis=0).A1))
        bases.append((key, u, []))
    print(n, deg, len(groups), [u.shape[1] for k, u, b in bases], flush=True)
    for g in groups:
        m = sp.csr_matrix((N, N))
        for w in g:
            a = S
            for i, j in w:
                a = a ^ (((a >> i ^ a >> j) & 1) * ((1 << i) | (1 << j)))
            m += sp.csr_matrix((np.ones(N), (np.arange(N), index[a])), shape=(N, N))
        m = m / len(g)
        if len(g[0]) == 1:
            m = 1.5 * m - 0.75 * sp.eye(N)
        for k, u, b in bases:
            q = (u.T @ (m @ u)).tocsr()
            b.append(q)
    result = []
    for k, u, b in bases:
        m = u.shape[1]
        rows = []
        cols = []
        data = []
        for j, q in enumerate(b):
            q = q.tocoo()
            rows.append(q.row.astype(np.int64) * m + q.col)
            cols.append(np.full(q.nnz, j))
            data.append(q.data)
        rows, ii = np.unique(np.concatenate(rows), return_inverse=True)
        op = sp.csr_matrix(
            (np.concatenate(data), (ii, np.concatenate(cols))),
            shape=(len(rows), len(b)),
        )
        H = sp.csr_matrix((np.zeros(len(rows)), (rows // m, rows % m)), shape=(m, m))
        result.append((H, op, rows // m, rows % m))
    return terms, result


def solve(n, deg, gs):
    terms, res = build(n, deg)
    size = sum(len(gs) for k, gs in terms)
    G = []
    a = 0
    for k, orb in terms:
        for i in range(1, len(orb)):
            y = np.zeros(size)
            y[a + i] = 1
            y[a] = -1
            G.append(y)
        a += len(orb)
    G = np.array(G)
    rng = np.random.default_rng(88)
    for j2 in gs:
        x = np.array(
            [
                (1 if k == C.NN else j2 if k == C.NNN else 0)
                * len(g)
                / sum(map(len, orb))
                for k, orb in terms
                for g in orb
            ]
        )
        vec = [None] * len(res)
        planes = []
        best = -10
        tic = time.monotonic()
        for it in range(240):
            vals = []
            for j, (H, op, ii, jj) in enumerate(res):
                H.data[:] = op @ x
                if H.shape[0] < 25:
                    e, V = np.linalg.eigh(H.toarray())
                else:
                    u = vec[j]
                    if u is not None:
                        u = u + 1e-4 * rng.normal(size=len(u))
                    e, V = sla.eigsh(H, k=1, which="SA", v0=u, tol=1e-8)
                v = vec[j] = V[:, 0]
                vals.append(e[0])
                planes.append((v[ii] * v[jj]) @ op)
            cur = min(vals)
            if cur > best:
                best = cur
                X = x.copy()
                print(j2, it, round(time.monotonic() - tic, 2), best, flush=True)
                np.savetxt(f"work/opt{n}_{deg}_{j2}", x)
            A = np.array(planes)
            opts = {"threads": 1, "primal_feasibility_tolerance": 1e-9}
            out = so.linprog(
                [0] * len(G) + [-1],
                np.c_[-A @ G.T, np.ones(len(A))],
                A @ X,
                bounds=[
                    (-0.05, 0.05) if i < 10 else (-0.008, 0.008) for i in range(len(G))
                ]
                + [(None, None)],
                options=opts,
            )
            if not out.success:
                raise ValueError(out)
            if -out.fun - best < 1e-7:
                break
            x = X + out.x[:-1] @ G
        print("done", j2, best, -out.fun, X[:10], flush=True)


if __name__ == "__main__":
    solve(int(sys.argv[1]), int(sys.argv[2]), list(map(float, sys.argv[3:])))
