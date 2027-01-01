#!/usr/bin/env python3
"""Stdlib rerun of the caustic-burst top-1. No peer imports, no numpy.

Noise is random.Random.gauss, so seed streams are not bit-identical to
numpy Generator. Noiseless margins are deterministic and are the geometry check.
"""

from __future__ import annotations

import math
import random

from v4_open_claims import (
    BURST_NOISE,
    L0,
    N_FREQ,
    burst_times,
    g_of,
    ntk_omega,
    rope_omega,
    yarn_omega,
)


def build():
    times = burst_times()
    t_q = times[-1]
    lags = [t_q - t for t in times]
    cache = {}
    om_rope = rope_omega()
    specs = [
        ("rope", om_rope, "rope", float(L0)),
        ("ntk_s4", ntk_omega(4.0), "rope", float(L0)),
        ("yarn_s4", yarn_omega(4.0), "rope", float(L0)),
    ]
    for kind in ("loxo", "mobius", "equant", "eq_bisect", "zoom8", "zoom20"):
        specs.append((kind, om_rope, kind, float(L0)))
    phases = {}
    stretch = {}
    for name, om, kind, calib in specs:
        g = [g_of(kind, ell, calib, cache) for ell in lags]
        phases[name] = [
            [complex(math.cos(g[i] * om[j]), math.sin(g[i] * om[j])) for j in range(N_FREQ)]
            for i in range(len(lags))
        ]
        stretch[name] = (g_of(kind, 0.04, calib, cache) - g_of(kind, 0.0, calib, cache)) / 0.04
    return times, phases, stretch


def row_stats(clean, recent_ids, older_ids, query=None):
    """query defaults to clean (noiseless). Returns top1 and mean margin."""
    n = len(clean)
    if query is None:
        query = clean
    nf = N_FREQ

    def pack(ids):
        hits = 0
        margin_sum = 0.0
        for i in ids:
            qi = query[i]
            best = -1e300
            best_k = -1
            self_s = 0.0
            for k in range(n):
                ck = clean[k]
                s = 0.0
                for j in range(nf):
                    s += qi[j].real * ck[j].real + qi[j].imag * ck[j].imag
                if k == i:
                    self_s = s
                if k != i and s > best:
                    best = s
                    best_k = k
            # argmax including self: top1 if self_s >= best (ties go to the
            # lowest index only when self loses a strict tie... numpy argmax
            # returns the first maximum, so a tie with an earlier key loses).
            if self_s > best:
                hits += 1
            margin_sum += (self_s - best) / nf
        m = len(ids)
        if m == 0:
            return 1.0, 0.0
        return hits / m, margin_sum / m

    return pack(recent_ids), pack(older_ids)


def noisy_query(clean, rng):
    out = []
    for row in clean:
        q = []
        for z in row:
            th = rng.gauss(0.0, BURST_NOISE)
            c = math.cos(th)
            s = math.sin(th)
            q.append(complex(z.real * c - z.imag * s, z.real * s + z.imag * c))
        out.append(q)
    return out


def main():
    times, phases, stretch = build()
    n = len(times)
    recent = list(range(n - 32, n))
    older = list(range(160))
    print("stretch", {k: round(v, 6) for k, v in stretch.items()})
    print("--- noiseless ---")
    for name, clean in phases.items():
        (rt, rm), (ot, om) = row_stats(clean, recent, older)
        print(f"{name}: recent_top1={rt:.4f} recent_margin={rm:.6e} older_top1={ot:.4f} older_margin={om:.6e}")

    seeds = [9155 + i for i in range(40)]
    acc = {name: [] for name in phases}
    print("--- 40 seeds stdlib gauss, base 9155 ---")
    for seed in seeds:
        rng = random.Random(seed)
        # one noise field, applied by rebuilding per clock from the same rng
        # would DESYNC. Draw noise angles once, then rotate every clock by them.
        angles = [[rng.gauss(0.0, BURST_NOISE) for _ in range(N_FREQ)] for _ in range(n)]
        for name, clean in phases.items():
            query = []
            for i, row in enumerate(clean):
                q = []
                ang = angles[i]
                for j, z in enumerate(row):
                    th = ang[j]
                    c = math.cos(th)
                    s = math.sin(th)
                    q.append(complex(z.real * c - z.imag * s, z.real * s + z.imag * c))
                query.append(q)
            (rt, _), _ = row_stats(clean, recent, [], query=query)
            acc[name].append(rt)
    for name, hits in acc.items():
        mean = sum(hits) / len(hits)
        var = sum((h - mean) ** 2 for h in hits) / (len(hits) - 1)
        print(f"{name}: mean={mean:.6f} std={var ** 0.5:.6f}")


if __name__ == "__main__":
    main()
