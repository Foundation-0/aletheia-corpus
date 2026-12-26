#!/usr/bin/env python3
"""Prototype exact rational Delsarte/Gegenbauer kissing-number certificates."""
from fractions import Fraction
import math
import numpy as np
from scipy.optimize import linprog


def gegenbauer_polys_q(d: int, max_k: int) -> list[list[Fraction]]:
    """Return G_0^(d), ..., G_{max_k}^(d) in monomial basis [a_0, a_1, ...]."""
    polys: list[list[Fraction]] = [[Fraction(1)]]
    if max_k >= 1:
        polys.append([Fraction(0), Fraction(1)])
    for k in range(1, max_k):
        # (k + d - 2) G_{k+1} = (2k + d - 2) t G_k - k G_{k-1}
        denom = Fraction(k + d - 2)
        c1 = Fraction(2 * k + d - 2) / denom
        c2 = Fraction(k) / denom
        gk = polys[k]
        gkm1 = polys[k - 1]
        gkp1 = [Fraction(0)] * (k + 2)
        for i, v in enumerate(gk):
            gkp1[i + 1] += c1 * v
        for i, v in enumerate(gkm1):
            gkp1[i] -= c2 * v
        polys.append(gkp1)
    return polys


def poly_eval_q(p: list[Fraction], x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def poly_mul_q(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            if y != 0:
                out[i + j] += x * y
    return out


def expand_in_gegenbauer(d: int, p: list[Fraction]) -> list[Fraction]:
    """Express polynomial p in basis G_0^(d), ..., G_m^(d) via triangular back-sub."""
    m = len(p) - 1
    G = gegenbauer_polys_q(d, m)
    rem = list(p)
    coeffs = [Fraction(0)] * (m + 1)
    for k in range(m, -1, -1):
        lead = G[k][k]
        ck = rem[k] / lead
        coeffs[k] = ck
        for i in range(k + 1):
            rem[i] -= ck * G[k][i]
    for v in rem:
        if v != 0:
            raise RuntimeError(f"Nonzero remainder {v}")
    return coeffs


def check_sharp_anchor(d: int, roots_simple: list[Fraction], roots_double: list[Fraction]):
    """Build P(t) = prod (r - t) * prod (t - s)^2, check -P(t) in Gegenbauer basis."""
    # Want f(t) <= 0 on [-1, 1/2], so f(t) = -P(t) where P(t) >= 0 on [-1, 1/2].
    # Use (1/2 - t) * (t + 1) * prod (t - r)^2
    P = [Fraction(1)]
    for r in roots_simple:
        if r == Fraction(1, 2):
            P = poly_mul_q(P, [Fraction(1, 2), Fraction(-1)])
        elif r == Fraction(-1):
            P = poly_mul_q(P, [Fraction(1), Fraction(1)])
    for r in roots_double:
        fac = [-r, Fraction(1)]
        P = poly_mul_q(P, poly_mul_q(fac, fac))
    f = [-x for x in P]
    c = expand_in_gegenbauer(d, f)
    c0 = c[0]
    cnorm = [x / c0 for x in c]
    f1 = sum(cnorm)
    print(f"SHARP d={d}: c0_raw={c0}, f(1)={f1}, min(c_k)={min(cnorm[1:])}, all_ge_0={all(x >= 0 for x in cnorm)}")
    print(f"  coeffs={cnorm}")


def solve_delsarte_lp(d: int, deg: int):
    """Untrusted LP oracle using cutting-plane refinement on [-1, 1/2]."""
    G_q = gegenbauer_polys_q(d, deg)
    G_f = [np.array([float(x) for x in p], dtype=np.float64) for p in G_q]

    def eval_basis(ts: np.ndarray) -> np.ndarray:
        M = np.zeros((len(ts), deg), dtype=np.float64)
        for k in range(1, deg + 1):
            # Horner
            acc = np.zeros_like(ts)
            for c in reversed(G_f[k]):
                acc = acc * ts + c
            M[:, k - 1] = acc
        return M

    # Chebyshev nodes mapped to [-1, 1/2] plus dense uniform grid
    n_grid = 2001
    theta = np.linspace(0.0, math.pi, n_grid)
    ts = -0.25 + 0.75 * np.cos(theta)
    ts = np.unique(np.concatenate([ts, np.linspace(-1.0, 0.5, 1001)]))

    c_obj = np.ones(deg, dtype=np.float64)
    bounds = [(0.0, None)] * deg

    for it in range(8):
        A_ub = eval_basis(ts)
        b_ub = -np.ones(len(ts), dtype=np.float64)
        res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
        if not res.success:
            raise RuntimeError(f"LP failed d={d} deg={deg}: {res.message}")
        ck = res.x
        # Find worst violation on ultra-dense grid
        probe = np.linspace(-1.0, 0.5, 20001)
        vals = 1.0 + eval_basis(probe) @ ck
        max_idx = int(np.argmax(vals))
        max_val = float(vals[max_idx])
        if max_val <= 1e-11:
            break
        # Add local maxima
        local_max = np.where((vals[1:-1] > vals[:-2]) & (vals[1:-1] >= vals[2:]) & (vals[1:-1] > 1e-12))[0] + 1
        add_pts = np.unique(np.concatenate([probe[local_max], [probe[max_idx]]]))
        ts = np.unique(np.concatenate([ts, add_pts]))

    f1 = 1.0 + float(np.sum(ck))
    # Count positive c_k
    pos = [k + 1 for k in range(deg) if ck[k] > 1e-7]
    print(f"LP d={d:2d} (deg={deg:2d}): f(1)={f1:12.6f} -> floor={int(math.floor(f1)):6d} (slack={math.floor(f1)+1-f1:.4f}) max_viol={max_val:.2e} nz={len(pos)}/{deg}")
    return ck, f1


if __name__ == "__main__":
    check_sharp_anchor(8, [Fraction(-1), Fraction(1, 2)], [Fraction(-1, 2), Fraction(0)])
    check_sharp_anchor(24, [Fraction(-1), Fraction(1, 2)], [Fraction(-1, 2), Fraction(-1, 4), Fraction(0), Fraction(1, 4)])
    # Odlyzko-Sloane optimal degrees vary from 9 to 16
    degs = {3: 9, 4: 9, 5: 10, 6: 10, 7: 11, 8: 6, 9: 11, 10: 11, 11: 11, 12: 12, 13: 12, 14: 13, 15: 13, 16: 14}
    for d in range(3, 17):
        solve_delsarte_lp(d, degs[d])
