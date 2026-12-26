#!/usr/bin/env python3
"""Second-pass Popper escalation probe on FWHT, F2 linear codes, and sym3/M-matrix."""
from __future__ import annotations

import math
import random
from fractions import Fraction
import sys

sys.path.insert(0, "/tmp/popper_src/studies/popper-machine")
import popper_falsifier as pf


def probe_fwht_crest_opt() -> None:
    print("=== FWHT H8 & H16_MC crest product / kurtosis minimization ===")
    # Coordinate descent on real vectors in R^8 to minimize (8*max(x^2)/||x||^2) * (max(y^2)/||x||^2)
    def eval_h8(x: list[float]) -> tuple[float, float, float]:
        # H8 transform
        y = list(x)
        step = 1
        while step < 8:
            for i in range(0, 8, step * 2):
                for j in range(step):
                    a, b = y[i + j], y[i + j + step]
                    y[i + j], y[i + j + step] = a + b, a - b
            step *= 2
        l2 = sum(v * v for v in x)
        cx = 8.0 * max(v * v for v in x) / l2
        cy = max(v * v for v in y) / l2
        return cx * cy, cx, cy

    rng = random.Random(123)
    best = (1e9, None)
    for trial in range(400):
        x = [rng.uniform(-1, 1) for _ in range(8)]
        val, _, _ = eval_h8(x)
        step_sz = 0.5
        for _ in range(120):
            improved = False
            for idx in range(8):
                for d in (-step_sz, step_sz):
                    x[idx] += d
                    v2, _, _ = eval_h8(x)
                    if v2 < val:
                        val = v2
                        improved = True
                    else:
                        x[idx] -= d
            if not improved:
                step_sz *= 0.6
        if val < best[0]:
            best = (val, list(x))
    print(f"H8 continuous min crest_x_sq*crest_y_sq = {best[0]:.6f}")
    if best[1] is not None and best[0] < 2.0:
        # Quantize to integers and check exact!
        for scale in (10, 50, 100, 1000):
            xi = [int(round(v * scale)) for v in best[1]]
            if not any(xi):
                continue
            g = math.gcd(*[abs(v) for v in xi])
            xi = [v // g for v in xi]
            obs = pf.obs_fwht({"x": xi}, expected_n=8, require_mc=False)
            p = obs["crest_x_sq"] * obs["crest_y_sq"]
            s = obs["crest_x_sq"] + obs["crest_y_sq"]
            print(f"  scale={scale}: x={xi}, prod={p} ({float(p):.6f}), sum={s} ({float(s):.6f})")

    # Now same for H16 mean-centered!
    def eval_h16_mc(x: list[float]) -> tuple[float, float, float, float]:
        m = sum(x) / 16.0
        xc = [v - m for v in x]
        y = list(xc)
        step = 1
        while step < 16:
            for i in range(0, 16, step * 2):
                for j in range(step):
                    a, b = y[i + j], y[i + j + step]
                    y[i + j], y[i + j + step] = a + b, a - b
            step *= 2
        l2 = sum(v * v for v in xc)
        if l2 < 1e-12:
            return 1e9, 1e9, 1e9, 1e9
        cx = 16.0 * max(v * v for v in xc) / l2
        cy = max(v * v for v in y) / l2
        kx = 16.0 * sum(v**4 for v in xc) / (l2 * l2)
        ky = 16.0 * sum(v**4 for v in y) / ((16.0 * l2) ** 2)
        return cx * cy, cx, cy, kx * ky

    best16 = (1e9, None)
    bestk16 = (1e9, None)
    for trial in range(250):
        x = [rng.uniform(-1, 1) for _ in range(16)]
        val, _, _, kval = eval_h16_mc(x)
        step_sz = 0.5
        for _ in range(100):
            improved = False
            for idx in range(16):
                for d in (-step_sz, step_sz):
                    x[idx] += d
                    v2, _, _, k2 = eval_h16_mc(x)
                    if v2 < val:
                        val = v2
                        improved = True
                    else:
                        x[idx] -= d
            if not improved:
                step_sz *= 0.6
        m = sum(x) / 16.0
        xc = [v - m for v in x]
        if val < best16[0]:
            best16 = (val, xc)
        _, _, _, kv = eval_h16_mc(xc)
        if kv < bestk16[0]:
            bestk16 = (kv, xc)
    print(f"H16_MC continuous min crest_x_sq*crest_y_sq = {best16[0]:.6f}")
    if best16[1] is not None and best16[0] < 2.0:
        for scale in (10, 50, 200):
            xi = [int(round(v * scale)) for v in best16[1]]
            # make exact sum 0 by adjusting smallest-abs coord
            s0 = sum(xi)
            idx_min = min(range(16), key=lambda i: abs(xi[i]))
            xi[idx_min] -= s0
            if not any(xi):
                continue
            g = math.gcd(*[abs(v) for v in xi])
            xi = [v // g for v in xi]
            obs = pf.obs_fwht({"x": xi}, expected_n=16, require_mc=True)
            p = obs["crest_x_sq"] * obs["crest_y_sq"]
            s = obs["crest_x_sq"] + obs["crest_y_sq"]
            kp = obs["kurt_x"] * obs["kurt_y"]
            print(f"  scale={scale}: x={xi}, prod={p} ({float(p):.6f}), sum={s} ({float(s):.6f}), kurt_prod={kp} ({float(kp):.6f})")

    # Check H4 sym_0441: crest_x_sq + crest_y_sq <= 6
    # Wait: for H4, x = [1, 0, 0, 0] -> crest_x=4, crest_y=1, sum=5. What about x = [3, 1, 1, 1]?
    # y = [6, 2, 2, 2] -> crest_x = 4*9/12 = 3, crest_y = 36/12 = 3, sum = 6!
    # Can crest_x_sq + crest_y_sq exceed 6 in H4?
    best_sum4 = 0.0
    best_x4 = None
    for trial in range(300):
        x = [rng.uniform(-1, 1) for _ in range(4)]
        def ev4(v):
            y = [v[0]+v[1]+v[2]+v[3], v[0]-v[1]+v[2]-v[3], v[0]+v[1]-v[2]-v[3], v[0]-v[1]-v[2]+v[3]]
            l2 = sum(t*t for t in v)
            return 4*max(t*t for t in v)/l2 + max(t*t for t in y)/l2
        val = ev4(x)
        ss = 0.3
        for _ in range(80):
            imp = False
            for idx in range(4):
                for d in (-ss, ss):
                    x[idx] += d
                    v2 = ev4(x)
                    if v2 > val:
                        val = v2
                        imp = True
                    else:
                        x[idx] -= d
            if not imp:
                ss *= 0.6
        if val > best_sum4:
            best_sum4 = val
            best_x4 = list(x)
    print(f"H4 max crest_x_sq + crest_y_sq = {best_sum4:.6f} (vs sym_0441 <= 6) at {[round(t,3) for t in best_x4]}")


def probe_f2_linear() -> None:
    print("\n=== F2 linear codes beyond n<=16 ===")
    # Check sym_2565: k + d <= 15*n/10 (always true since k+d <= n+1 <= 1.5*n for n>=2!)
    # Check sym_1264: k * d <= n^2 / 2 (Wait: k + d <= n + 1 -> kd <= ((n+1)/2)^2. For n=3: (4/2)^2=4 <= 4.5. Wait for n=2: k=1,d=2 -> kd=2 = n^2/2; n=1: k=1,d=1 -> kd=1 > 1/2! Wait can n=1 happen in obs_f2_linear_code?)
    obs1 = pf.obs_f2_linear_code({"n": 1, "rows": [1]})
    print(f"n=1 code [1,1,1]: k*d={obs1['k']*obs1['d']} vs n^2/2={obs1['n']**2/2} -> sym_1264 REFUTED={obs1['k']*obs1['d'] > obs1['n']**2/2}")
    print(f"  k+d={obs1['k']+obs1['d']} vs 15*n/10={Fraction(15,10)*obs1['n']} -> sym_2565 REFUTED={obs1['k']+obs1['d'] > Fraction(15,10)*obs1['n']}")
    # Check sym_1303: 2 * sum_wt >= nz_cols * a_d
    # Wait: sum_wt = nz_cols * 2^(k-1)! Because every nonzero column has 1 in exactly half (2^(k-1)) of all 2^k codewords!!
    # So 2 * sum_wt = nz_cols * 2^k >= nz_cols * (2^k - 1) >= nz_cols * a_d ALWAYS!!
    # WAIT A SECOND! That's a BEAUTIFUL universal coding theory theorem (Plotkin column-parity identity: 2 * sum_wt = nz_cols * 2^k)!
    print("NOTE: sym_1303 (2*sum_wt >= nz_cols * a_d) is UNIVERSALLY TRUE by exact identity sum_wt = nz_cols * 2^(k-1)!")


if __name__ == "__main__":
    probe_fwht_crest_opt()
    probe_f2_linear()
