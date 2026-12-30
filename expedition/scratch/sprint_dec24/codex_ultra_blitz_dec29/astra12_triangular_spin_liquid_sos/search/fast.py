import sys, time, os
import numpy as np
from bundle import prox
import geometry as C
import ctypes as ct
import concurrent.futures

R = ct.CDLL("./work/quad.so")


def ptr(a):
    return ct.c_void_p(a.ctypes.data)


def solve_fast(n, deg, gs, steps):
    terms = C.terms(n, deg)
    sizes = [len(orbs) for k, orbs in terms]
    size = sum(sizes)
    D = np.array(
        [
            len(g) * (1 if len(k) == 1 else 0.7 if len(k) == 2 else 0.6)
            for k, orb in terms
            for g in orb
        ]
    )
    L = np.cumsum([0] + sizes)

    def project(p):
        return p - np.repeat(
            np.add.reduceat(p * D, L[:-1]) / np.add.reduceat(D, L[:-1]), sizes
        )

    words = np.array(
        [
            list(sum(w, ())) + [0, 0] * (4 - len(w))
            for k, orb in terms
            for g in orb
            for w in g
        ],
        np.int32,
    )
    m = len(words)
    lens = [len(g) for k, orb in terms for g in orb]
    U = np.repeat(np.arange(size), lens)
    scale = np.array(
        [
            (1.5 if len(k) == 1 else 1) / len(g)
            for k, orb in terms
            for g in orb
            for w in g
        ]
    )
    blocks = C.spaces(n)
    for key, bs in blocks:
        src = np.array([next(iter(v)) for v in bs], np.int32)
        norms = np.array(list(map(len, bs)), np.int32)
        idx = np.full(1 << n, -1, np.int32)
        amp = np.zeros(1 << n, np.int32)
        for i, v in enumerate(bs):
            for s, a in v.items():
                idx[s] = i
                amp[s] = a
        R.make(len(bs), ptr(src), ptr(idx), ptr(amp), ptr(norms), m, ptr(words))
    print("setup", n, m, size, flush=True)
    rng = np.random.default_rng(34)

    def mv(j, x):
        y = np.empty_like(x)
        R.matvec(j, ptr(x), ptr(y))
        return y

    def get(j):
        u = vec[j]
        N = len(blocks[j][1])
        # simple Lanczos; refresh from random noise periodically
        q = np.zeros(N)
        v = noise[j] + u if u is not None else noise[j]
        v = v / np.linalg.norm(v)
        aa = []
        bb = []
        vs = []
        b = 0
        for h in range(140 if it % 8 == 0 else 48):
            vs.append(v)
            z = mv(j, v) - b * q
            a = v @ z
            aa.append(a)
            z -= a * v
            b = np.linalg.norm(z)
            bb.append(b)
            if h % 8 == 7 or h == 139:
                M = np.diag(aa) + np.diag(bb[:-1], 1) + np.diag(bb[:-1], -1)
                d, W = np.linalg.eigh(M)
                if abs(b * W[-1, 0]) < 1e-6:
                    break
            q = v
            v = z / b
        v = np.ascontiguousarray(W[:, 0] @ np.array(vs))
        v /= np.linalg.norm(v)
        vec[j] = v
        g = np.empty(m)
        R.grad(j, ptr(v), ptr(g), m)
        return np.bincount(U, g * scale)

    for j2 in gs:
        vec = [None] * len(blocks)
        x0 = iter(np.loadtxt(f"work/opt{n}_1_{j2}"))
        x = np.array([next(x0) if len(k) == 1 else 0 for k, orb in terms for g in orb])
        if deg > 2:
            old = iter(np.loadtxt(f"work/fast{n}_2_{j2}"))
            x = np.array(
                [next(old) if len(k) < 3 else 0 for k, orb in terms for g in orb]
            )
        if deg > 6:
            old = dict(
                zip(
                    [g for k, orb in C.terms(n, 6) for g in orb],
                    np.loadtxt(f"work/fast{n}_6_{j2}"),
                )
            )
            x = np.array([old.get(g, 0.0) for k, orb in terms for g in orb])
        if deg >= 30:
            old = dict(
                zip(
                    [g for k, orb in C.terms(n, 23) for g in orb],
                    np.loadtxt(f"work/fast{n}_23_{j2}"),
                )
            )
            x = np.array([old.get(g, 0.0) for k, orb in terms for g in orb])
        if os.path.exists(f"work/fast{n}_{deg}_{j2}"):
            x = np.loadtxt(f"work/fast{n}_{deg}_{j2}")
        B = []
        best = -5
        vstep = np.zeros_like(x)
        rate = 0.0015
        tic = time.monotonic()
        pred = 0
        X = x.copy()
        with concurrent.futures.ThreadPoolExecutor(4) as pool:
            for it in range(steps):
                XW = x[U] * scale
                R.build(ptr(XW), m)
                noise = [
                    rng.normal(size=len(v)) * (0.0002 if it % 8 == 0 else 0.000001)
                    for k, v in blocks
                ]
                J = np.array(list(pool.map(get, range(len(blocks)))))
                B.extend(J)
                vals = J @ x
                cur = min(vals)
                if it:
                    best = min(best, min(J @ X))
                if it and cur < best + 0.15 * pred:
                    rate = max(0.00001, rate * 0.75)
                elif it and cur > best + 0.55 * pred:
                    rate = min(0.005, rate * 1.35)
                if cur > best:
                    if it:
                        vstep = x - X
                    best = cur
                    X = x.copy()
                elif deg > 6:
                    vstep *= 0.38
                A = np.array(B)
                F = np.array([project(p) for p in A])
                anchor = X + 0.80 * vstep if deg > 6 else X
                b = A @ anchor
                s, p = prox(F * np.sqrt(D), (b - best) / rate)
                x = anchor + rate * D * (p @ F[s])
                pred = min(A @ x) - best
                if it % 10 == 0 or it == steps - 1:
                    print(
                        j2,
                        it,
                        round(time.monotonic() - tic, 2),
                        best - 0.75 * (1 + j2),
                        cur - 0.75 * (1 + j2),
                        pred,
                        rate,
                        len(s),
                        flush=True,
                    )
                    np.savetxt(f"work/fast{n}_{deg}_{j2}", X)
                if len(B) > 160:
                    B = [p @ A[s]] + [B[j] for j in s[-90:]] + B[-20:]


if __name__ == "__main__":
    solve_fast(16, int(sys.argv[1]), list(map(float, sys.argv[3:])), int(sys.argv[2]))
