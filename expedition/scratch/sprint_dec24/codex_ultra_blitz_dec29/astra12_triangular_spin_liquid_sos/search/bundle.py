import sys, time
import numpy as np
import scipy.sparse.linalg as sla
from opt import build


def prox(A, b):
    # min .5 |A^T p|^2 + b.p for probability vector p; dual active set
    K = A @ A.T
    K.flat[:: len(K) + 1] += 1e-13
    i = np.argmin(b)
    s = [i]
    p = np.ones(1)
    for _ in range(300):
        C = K[np.ix_(s, s)]
        D = np.linalg.solve(C, np.array([np.ones(len(s)), b[s]]).T)
        t = (1 + D[:, 1].sum()) / D[:, 0].sum()
        q = t * D[:, 0] - D[:, 1]
        if q.min() < -1e-10:
            f = np.where(q < 0, p / np.maximum(p - q, 1e-100), 2)
            j = np.argmin(f)
            p = np.delete(p + (q - p) * f[j], j)
            del s[j]
        else:
            p = q
            y = K[:, s] @ p + b
            j = np.argmin(y)
            if y[j] > t - 1e-12 or j in s:
                break
            s.append(j)
            p = np.append(p, 0)
    return s, p


def run(n, deg, gs, steps):
    terms, res = build(n, deg)
    sizes = [len(orbs) for k, orbs in terms]
    size = sum(sizes)
    D = np.array(
        [len(g) * (1 if len(k) == 1 else 0.7) for k, orb in terms for g in orb]
    )
    L = np.cumsum([0] + sizes)

    def project(p):
        return p - np.repeat(
            np.add.reduceat(p * D, L[:-1]) / np.add.reduceat(D, L[:-1]), sizes
        )

    rng = np.random.default_rng(88)
    print("sizes", size, sum(len(A.data) for H, A, i, j in res), flush=True)
    for j2 in gs:
        vec = [None] * len(res)
        x0 = iter(np.loadtxt(f"work/opt{n}_1_{j2}"))
        x = np.array([next(x0) if len(k) == 1 else 0 for k, orb in terms for g in orb])
        B = []
        best = -5
        rate = 0.005
        tic = time.monotonic()
        pred = 0
        for it in range(steps):
            vals = []
            for j, (H, op, ii, jj) in enumerate(res):
                H.data[:] = op @ x
                u = vec[j]
                if u is not None:
                    u = u + 1e-3 * rng.normal(size=len(u))
                e, V = sla.eigsh(H, k=1, which="SA", v0=u, tol=1e-7, ncv=24)
                v = vec[j] = V[:, 0]
                vals.append(e[0])
                B.append((v[ii] * v[jj]) @ op)
            cur = min(vals)
            if it and cur < best + 0.15 * pred:
                rate = max(1e-5, rate * 0.78)
            elif it and cur > best + 0.55 * pred:
                rate = min(0.12, rate * 1.3)
            if cur > best:
                best = cur
                X = x.copy()
                np.savetxt(f"work/bun{n}_{deg}_{j2}", x)
            A = np.array(B)
            F = np.array([project(p) for p in A])
            b = A @ X
            s, p = prox(F * np.sqrt(D), (b - best) / rate)
            x = X + rate * D * (p @ F[s])
            pred = min(A @ x) - best
            if it % 10 == 0 or it == steps - 1:
                print(
                    j2,
                    it,
                    round(time.monotonic() - tic, 2),
                    best,
                    cur,
                    pred,
                    rate,
                    len(s),
                    flush=True,
                )
            if len(B) > 90:
                B = [p @ A[s]] + [B[j] for j in s[-40:]] + B[-20:]


if __name__ == "__main__":
    run(int(sys.argv[1]), 2, list(map(float, sys.argv[3:])), int(sys.argv[2]))
