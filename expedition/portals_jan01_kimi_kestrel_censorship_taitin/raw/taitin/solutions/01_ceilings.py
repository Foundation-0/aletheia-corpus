"""Guaranteed-ceiling candidates for subset-sum counts S(t).

Stdlib + numpy only. No enumeration is used by any ceiling:
each ceiling is computed from the weights (and target) alone.
Exact S(t) for scoring is computed separately by meet-in-the-middle.
"""
import math
from bisect import bisect_left, bisect_right
from math import comb, gcd

import numpy as np


def exact_counts(weights, targets):
    """Exact S(t) for each target by meet-in-the-middle (scoring only)."""
    n = len(weights)
    left, right = weights[: n // 2], weights[n // 2 :]
    sums_l = [0]
    for w in left:
        sums_l += [s + w for s in sums_l]
    sums_r = [0]
    for w in right:
        sums_r += [s + w for s in sums_r]
    sums_r.sort()
    out = []
    for t in targets:
        total = 0
        for s in sums_l:
            need = t - s
            total += bisect_right(sums_r, need) - bisect_left(sums_r, need)
        out.append(total)
    return out


def brute_counts(weights, targets):
    from collections import Counter

    c = Counter({0: 1})
    for w in weights:
        nxt = Counter(c)
        for s, k in c.items():
            nxt[s + w] += k
        c = nxt
    return [c.get(t, 0) for t in targets], max(c.values())


def fourier_integral(weights, grid_cap=400001, grid_override=None):
    """I(w) = integral_{-1/2}^{1/2} prod_i |cos(pi theta w_i)| d theta.

    Exact identity: S(t)/2^n = integral e^{-2pi i theta t} phi(theta) d theta
    with |phi(theta)| = prod |cos(pi theta w_i)|, so S(t) <= 2^n I(w) for
    every t. That is a theorem for the exact integral; here I is estimated
    by a periodic trapezoid grid, so the numeric value carries quadrature
    error (measured in calibration against finer grids).

    Weights too large to resolve on the grid are dropped from the product:
    dropping factors |cos| <= 1 only enlarges the integrand, so the subset
    integral is still an upper bound for the full integral.
    Returns (I_estimate, n_dropped, grid_n).
    """
    ws = sorted(weights)
    # Keep weights resolvable: grid spacing ~1/(41*max kept weight).
    kept = [w for w in ws if 41 * w <= grid_cap]
    if not kept:
        kept = [ws[0]]
    dropped = len(ws) - len(kept)
    max_w = max(kept)
    grid_n = grid_override or max(20001, min(grid_cap, 41 * max_w))
    if grid_n % 2 == 0:
        grid_n += 1
    theta = np.arange(grid_n, dtype=np.float64) / grid_n - 0.5
    prod = np.ones(grid_n, dtype=np.float64)
    for w in kept:
        prod *= np.abs(np.cos(np.pi * theta * w))
    return float(prod.mean()), dropped, grid_n


def ceilings(weights, target, fourier_i=None):
    """All ceiling candidates for one (weights, target). Dict of floats."""
    n = len(weights)
    total = sum(weights)
    mu = total / 2.0
    sigma2 = sum(w * w for w in weights) / 4.0
    sigma = math.sqrt(sigma2)
    g = 0
    for w in weights:
        g = gcd(g, w)
    d = abs(target - mu)
    trivial = float(2**n)
    sperner = float(comb(n, n // 2))
    if target % g != 0:
        gcd_ceiling = 0.0
    else:
        gcd_ceiling = trivial
    if d > 0:
        hoeffding = trivial * math.exp(-(d * d) / (2.0 * sigma2))
        chebyshev = trivial * sigma2 / (d * d)
    else:
        hoeffding = trivial
        chebyshev = trivial
    proven = min(sperner, hoeffding, chebyshev, gcd_ceiling)
    # Candidate (not a theorem): local-limit moment ceiling.
    moment_local = g * trivial / (math.sqrt(2.0 * math.pi) * sigma)
    # Candidate (not a theorem): effective-dimension ceiling.
    n_eff = (total * total) / sum(w * w for w in weights)
    effective_n = trivial / math.sqrt(n_eff)
    out = {
        "trivial": trivial,
        "sperner": sperner,
        "hoeffding": hoeffding,
        "chebyshev": chebyshev,
        "gcd": gcd_ceiling,
        "proven_combined": proven,
        "moment_local": moment_local,
        "effective_n": effective_n,
    }
    if fourier_i is not None:
        fourier = math.ceil(trivial * fourier_i * 1.02)
        out["fourier"] = fourier
        out["fourier_combined"] = min(fourier, proven)
    return out
