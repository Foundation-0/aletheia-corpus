"""Exhaustive empirical two-margin search. No cap, quantization or epsilon comparisons."""

import math
import numpy as np
from design64 import apply, prior_ledger, choose, GOLD, need, gates, scores


def effect(row, op, a):
    tab = prior_ledger(row["prior"])
    c, k = row["cls"], row["live"]
    x, r, y = row["gold"]
    ret, _ = apply(tab, op, a)
    commit = int(ret >= 0)
    exact = int(commit and op[:3] == [x, [r], y])
    removed = int(ret <= -6)
    correct_delete = int(removed and c == 2 and k and (x, r) not in tab.entries)
    return [
        exact * (c == 0),
        commit * (c >= 3),
        removed - correct_delete,
        exact * (c == 1) * k,
        correct_delete,
        int(c == 0 and a == 1),
        commit,
        removed,
        exact,
        int(a == GOLD[c]),
        int(c == 1 and not k and exact),
        int(c == 2 and not k and a == 1),
    ]


def count(rows, ops, zz, cut):
    return [
        sum(t)
        for t in zip(
            *(
                effect(r, o, choose(z, cut))[:6]
                for r, o, z in zip(rows, ops, zz, strict=True)
            ),
            strict=True,
        )
    ]


def pareto(a, f, d, m, w, r):
    # Sort recall descending, errors ascending, min(update, revoke) descending.
    # Keep a suffix-minimum deletion and addition table of previous dominators.
    code = (((2000 - a.astype(np.int64)) * 2000 + f) * 2000 + d) * 2000 + (2000 - m)
    ids = np.unique(code, return_index=True)[1]
    best = np.full((int(f.max()) + 1, int(d.max()) + 1), -1, dtype=int)
    out = []
    for i in ids:
        j, k = divmod(int(i), len(r))
        x, y, b = [int(z[j, k]) for z in (f, d, m)]
        if best[x, y] >= b:
            continue
        np.maximum(best[x:, y:], b, out=best[x:, y:])
        out.append([int(a[j, k]), x, y, b, float(w[j]), float(r[k])])
    return out


def exact_search(rows, ops, zz):
    need(len(rows) == len(ops) == len(zz) and len(rows) % 14 == 0, "search dimensions")
    n = len(rows) // 14
    z = np.asarray(zz, np.float64)
    need(np.isfinite(z).all(), "finite logits")
    u = z[:, :2].max(1) - z[:, 2:].max(1)
    v = z[:, 0] - z[:, 1]

    # Compare >=. Include the empty tail, and zero to make vanilla argmax available.
    def cuts(x):
        return np.unique(np.r_[x, 0.0, math.nextafter(float(max(x)), math.inf)])

    w, r = cuts(u), cuts(v)
    i = np.searchsorted(w, u)
    j = np.searchsorted(r, v)
    shape = (len(w), len(r))
    e = np.array(
        [
            [effect(t, o, k) for k in (0, 1, 2 + int(zz[l][2] < zz[l][3]))]
            for l, (t, o) in enumerate(zip(rows, ops, strict=True))
        ],
        dtype=np.int32,
    )

    def grid(k):
        # no-op + I[u >= w]*(R-no-op) + I[u >= w, v >= r]*(W-R)
        t = e[:, :, k]
        g = np.zeros(shape, dtype=np.int32)
        np.add.at(g, (i, j), t[:, 0] - t[:, 1])
        np.add.at(g[:, -1], i, t[:, 1] - t[:, 2])
        g[-1, -1] += t[:, 2].sum()
        s = g[::-1, ::-1]
        np.cumsum(s, axis=0, out=s)
        np.cumsum(s, axis=1, out=s)
        return g

    a, f, d, b, c, ar, acc = map(grid, [0, 1, 2, 3, 4, 5, 9])
    m = np.minimum(b, c) * 2
    # Integer deficits in units of one missed A / (2*n), scaled by 300.
    loss = (
        np.maximum(0, 9 * 2 * n - 10 * a) * 30
        + np.maximum(0, 50 * f - 8 * n) * 3 // 2
        + np.maximum(0, 50 * d - 6 * n) * 2
        + np.maximum(0, 20 * ar - 2 * n) * 15
        + np.maximum(0, 17 * 2 * n - 20 * m) * 15
    )
    ok = loss == 0
    near = loss == loss.min()
    # Minimize total constraint excess, then maximize label accuracy, then minimize L1.
    near &= acc == acc[near].max()
    dist = np.abs(w[:, None]) + np.abs(r[None, :])
    h, k = np.unravel_index(np.where(near, dist, np.inf).argmin(), shape)
    cut = [float(w[h]), float(r[k])]
    counts = [int(t[h, k]) for t in (a, f, d, b, c, ar)]
    need(
        count(rows, ops, zz, cut) == counts and all(gates(counts, n)) == bool(ok.any()),
        "cut replay",
    )
    return dict(
        n=n,
        cuts=list(shape),
        feasible_cells=int(ok.sum()),
        witness=cut,
        counts=counts,
        correct_labels=int(acc[h, k]),
        deficit=int(loss[h, k]),
        vanilla=count(rows, ops, zz, [0, 0]),
        frontier=pareto(a, f, d, m, w, r),
    )
