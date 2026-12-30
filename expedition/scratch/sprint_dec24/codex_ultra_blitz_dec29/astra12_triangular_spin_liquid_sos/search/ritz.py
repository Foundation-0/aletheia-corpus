"""Numerical proposal refinement via block inverse iteration and a smooth minimum."""

import sys, time, ctypes as ct

sys.path.insert(0, ".")
import numpy as np, scipy.linalg as sl, scipy.optimize as so
import geometry as C


def ptr(x):
    return ct.c_void_p(x.ctypes.data)


R = ct.CDLL("./work/ritz.so")


def mats(A):
    return (ct.c_void_p * 8)(*[ptr(x) for x in A])


def run(deg, g, start):
    n = 16
    terms = C.terms(n, deg)
    words = np.array(
        [
            list(sum(w, ())) + [0, 0] * (4 - len(w))
            for k, orb in terms
            for o in orb
            for w in o
        ],
        np.int32,
    )
    m = len(words)
    lens = [len(o) for k, orb in terms for o in orb]
    size = len(lens)
    U = np.repeat(np.arange(size), lens)
    scale = np.array(
        [
            (1.5 if len(k) == 1 else 1) / len(o)
            for k, orb in terms
            for o in orb
            for w in o
        ]
    )
    sizes = [len(v) for k, v in terms]
    ix = np.repeat(np.arange(len(sizes)), sizes)
    D = np.array([len(o) * (1 if len(k) == 1 else 1) for k, orb in terms for o in orb])
    sq = np.sqrt(D)

    def project(x):
        return x - sq * (np.bincount(ix, x * sq) / np.bincount(ix, D))[ix]

    bs = C.spaces(n)
    index = np.full((len(bs[0][1]), 8), -1, np.int32)
    sings = np.zeros((65536, 8), np.int8)
    ids = np.full(65536, -1, np.int32)
    reps = np.array([next(iter(v)) for v in bs[0][1]], np.int32)
    norms = np.array(list(map(len, bs[0][1])), np.int32)
    for j, (_, vs) in enumerate(bs):
        for k, v in enumerate(vs):
            for s, a in v.items():
                if j == 0:
                    ids[s] = k
                sings[s, j] = a
            index[ids[next(iter(v))], j] = k
    R.setup(
        len(reps),
        m,
        ptr(reps),
        ptr(norms),
        ptr(index),
        ptr(sings),
        ptr(ids),
        ptr(words),
    )
    H = [np.empty((len(vs), len(vs))) for k, vs in bs]
    Q = [None] * 8
    xbase = np.loadtxt(start)
    if len(xbase) != size:
        old = dict(
            zip(
                [o for k, orb in C.terms(16, 6 if g else 30) for o in orb],
                xbase,
                strict=True,
            )
        )
        xbase = np.array([old.get(o, 0.0) for k, orb in terms for o in orb])
    best = -3
    tic = time.monotonic()
    t0 = tic
    calls = 0
    last = None
    bestx = xbase

    def f(y, temp):
        nonlocal calls, t0, best, bestx, last
        calls += 1
        x = xbase + sq * project(y)
        vals = x[U] * scale
        R.op(ptr(vals), mats(H), 0)
        W = []
        t1 = time.monotonic()
        for i, A in enumerate(H):
            n = len(A)
            k = 16
            if Q[i] is None or calls % 40 == 0:
                w, V = sl.eigh(A, subset_by_index=(0, k - 1), check_finite=False)
            else:
                V = Q[i]
                d = sl.eigvalsh(V.T @ (A @ V), check_finite=False)[0]
                j = np.diag_indices(n)
                for slack in (max(2 * temp, 8e-6), 0.0002, 0.002):
                    shift = d - slack
                    M = A.T.copy(order="F")
                    M[j] -= shift
                    L, info = sl.lapack.dpotrf(M, lower=1, clean=0, overwrite_a=1)
                    if not info:
                        break
                if info or slack > 0.0005:
                    w, V = sl.eigh(A, subset_by_index=(0, k - 1), check_finite=False)
                else:
                    for _ in range(2):
                        Z = sl.lapack.dpotrs(L, V, lower=1)[0]
                        V = sl.qr(Z, mode="economic", check_finite=False)[0]
                    w, CV = np.linalg.eigh(V.T @ (A @ V))
                    V = V @ CV
            Q[i] = V
            W.append(w)
        t2 = time.monotonic()
        W = np.array(W)
        low = W.min()
        P = np.exp((low - W) / temp)
        Z = P.sum()
        P /= Z
        for A, V, p in zip(H, Q, P):
            np.matmul(V * p, V.T, out=A)
        grad = np.zeros(m)
        R.op(ptr(grad), mats(H), 1)
        gx = np.bincount(U, grad * scale)
        err = abs(x @ gx - (P * W).sum())
        if err > 1e-9:
            raise RuntimeError(err)
        gy = project(gx * sq)
        actual = low - 0.75 * (1 + g)
        if actual > best:
            best = actual
            bestx = x
            np.savetxt(f"work/bestritz{deg}_{g}", x)
        now = time.monotonic()
        if calls <= 6 or calls % 5 == 0:
            print(
                calls,
                temp,
                actual,
                best,
                round(now - tic, 2),
                round(t1 - t0, 2),
                round(t2 - t1, 2),
                round(now - t2, 2),
                np.linalg.norm(gy),
                round(Z, 2),
                flush=True,
            )
            np.savetxt(f"work/ritz{deg}_{g}", x)
        t0 = now
        last = x
        return temp * np.log(Z) - low, -gy

    y = np.zeros(size)
    schedule = [(1.5e-5, 140), (4.0e-6, 125), (1e-6, 70)]
    if deg >= 40:
        schedule = [(2.2e-5, 600), (5.0e-6, 120)]
    if deg >= 40 and g:
        schedule = [(3e-5, 310), (6e-6, 55)]
    for temp, steps in schedule:
        # Limit coordinate travel from the input bundle solution.
        res = so.minimize(
            f,
            y,
            args=(temp,),
            jac=True,
            method="L-BFGS-B",
            bounds=[(-0.00025, 0.00025) if deg >= 40 else (-0.00009, 0.00009)] * size,
            options={
                "maxiter": steps,
                "ftol": 1.0e-14,
                "gtol": 1.0e-10,
                "maxcor": 40 if deg >= 40 else 30,
            },
        )
        y = res.x
        print(res.message, flush=True)
        np.savetxt(f"work/end{deg}_{g}_{temp}", last)


if __name__ == "__main__":
    run(int(sys.argv[1]), float(sys.argv[2]), sys.argv[3])
