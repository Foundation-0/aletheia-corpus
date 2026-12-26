"""Exact fixed-point E8 experiments. No native encoder, LUT or weights imported."""
import itertools
import json
import os
import random
from fractions import Fraction as F

import numpy as np


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def encode(x, step, bounded=True):
    """Inputs in common integer units. Return doubled coordinates; optionally wire ranks."""
    x = np.asarray(x, dtype=np.int64).reshape(-1, 8)
    check(step > 0, "nonpositive scale")
    ix = np.arange(len(x))
    best = rank = cost = None
    for c, off in enumerate((-2, -3)):
        # a is a digit, q2=2*a+off. In either coset sum(a) must be even.
        target = 2*x - off*step
        a = (target + step) // (2*step)
        if bounded:
            a = a.clip(0, 3)
        err = 2*step*a - target
        odd = a.sum(1) % 2 != 0
        # Cheapest one-coordinate parity repair, considering both directions
        # (clipping can make the preferred unrestricted direction infeasible).
        up, down = 4*step*(step + err), 4*step*(step - err)
        if bounded:
            up[a == 3] = down[a == 0] = np.iinfo(np.int64).max
        j = np.minimum(up, down).argmin(1)
        a[ix[odd], j[odd]] += np.where(up[ix, j] < down[ix, j], 1, -1)[odd]
        q = 2*a + off
        d = ((2*x - step*q)**2).sum(1)
        if c == 0:
            cost, best = d.copy(), q.copy()
            rank = np.zeros(len(x), dtype=np.uint16)
        use = (d < cost) if c else np.ones(len(x), dtype=bool)
        best[use], cost[use] = q[use], d[use]
        if bounded:
            word = ((a[:, :7] << (2*np.arange(7))).sum(1)
                    + ((a[:, 7]//2) << 14) + (c << 15))
            rank[use] = word[use]
    return best, cost, rank if bounded else None


def book():
    # Enumeration by parity and Cartesian product, independent of encoder repair.
    b = np.empty((65536, 8), dtype=np.int8)
    for c, off in enumerate((-2, -3)):
        for prefix in itertools.product(range(4), repeat=7):
            lo = sum(prefix) % 2
            n = sum(a * 4**i for i, a in enumerate(prefix))
            for hi in (0, 1):
                b[n + 16384*hi + 32768*c] = tuple(2*a+off for a in (*prefix, lo+2*hi))
    return b


def test_cells():
    roots = [s for s in itertools.product((-1, 1), repeat=8) if sum(s) % 4 == 0]
    for i, j in itertools.combinations(range(8), 2):
        for a, b in itertools.product((-2, 2), repeat=2):
            r = [0]*8
            r[i], r[j] = a, b
            roots.append(tuple(r))
    roots = np.array(roots, dtype=np.int64)
    check(len(np.unique(roots, axis=0)) == 240 and ((roots**2).sum(1) == 8).all(), "root system")
    rng = random.Random(2108)
    x = np.array([[rng.randrange(-4096, 4097) for _ in range(8)] for _ in range(10000)])
    # Include facets, large translations, both glue cosets and exact points.
    x[:4] = np.array([[0]*8, [64]*8, [128, 0, 0, 0, 0, 0, 0, 0], [256, 256]+[0]*6])
    q, _, _ = encode(x, 256, False)
    check(((q-q[:, :1]) % 2 == 0).all() and (q.sum(1) % 4 == 0).all(), "not E8")
    residual = 2*x - 256*q
    maximum = max(int((r @ roots.T).max()) for r in np.array_split(residual, 20))
    check(maximum <= 4*256, "outside exact root half-spaces")
    b = book().astype(np.int64)
    fq, fd, words = encode(x, 256)
    check(np.array_equal(b[words], fq), "wire decode mismatch")
    _, zero, ids = encode(b, 2)
    check(not zero.any() and np.array_equal(ids, np.arange(65536)), "finite bijection")
    for i in range(64):
        check(int(((2*x[i]-256*b)**2).sum(1).min()) == fd[i], "exhaustive finite nearest")
    return dict(vectors=len(x), roots=len(roots), inequalities=len(x)*len(roots),
                max_dot=maximum, bound=1024, roundtrips=len(b), exhaustive_finite=64)


def samples(seed, n):
    rng = random.Random(seed)
    g = np.array([[round(1024*rng.gauss(0, 1)) for _ in range(8)] for _ in range(n)])
    h = np.array([[round(1024*rng.gauss(0, 1)*(8 if rng.random() < .025 else 1))
                   for _ in range(8)] for _ in range(n)])
    # H16/4 is exactly orthonormal over Q; no irrational sqrt(8) or float FWHT.
    H = np.array([[(-1)**((i & j).bit_count()) for i in range(16)] for j in range(16)])
    rot = (h.reshape(-1, 16) @ H).reshape(-1, 8)
    check(int((rot*rot).sum()) == 16*int((h*h).sum()), "rotation energy")
    return dict(gaussian=(g, 1024), outlier=(h, 1024), outlier_h16=(rot, 4096))


def errors(x, scale, arm):
    if arm == "e8":
        return int(encode(x, scale)[1].sum())
    # Uniform INT2 mid-rise {-1.5,-.5,.5,1.5} vs mid-tread ternary.
    levels = (-2, 0, 2) if arm == "ternary" else (-3, -1, 1, 3)
    return int(np.minimum.reduce([(2*x-scale*q)**2 for q in levels]).sum())


def run():
    check(os.environ.get("CUDA_VISIBLE_DEVICES") == "", "CPU only")
    metrics = {"geometry": test_cells(), "laws": {}}
    train = samples(71511, 1024)
    for law, (x, unit) in samples(71512, 10000).items():
        cal, _ = train[law]
        mse, scales = {}, {}
        for arm in ("e8", "ternary", "int2"):
            scale = min(range(unit//4, 5*unit+1, unit//32),
                        key=lambda s: errors(cal, s, arm))
            mse[arm] = F(errors(x, scale, arm), 4*unit**2*x.size)
            scales[arm] = str(F(scale, unit))
        metrics["laws"][law] = dict(
            n=len(x), mse={k: str(v) for k, v in mse.items()}, scale=scales,
            ratio_ternary=str(mse["e8"]/mse["ternary"]),
            ratio_int2=str(mse["e8"]/mse["int2"]),
            prediction_met=mse["e8"]*1920 <= mse["ternary"]*929)
    return metrics


if __name__ == "__main__":
    print(json.dumps(run(), sort_keys=True, indent=2))
