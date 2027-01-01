#!/usr/bin/env python3
"""Exact rational enclosure and independent Gaussian test for phase_e8 v9.

Run python3 astra_moments.py > astra_moments.json. Standard library only.
Analytic model uses exact unit roots and a real least-squares scale. The
simulation optionally rounds just that scale to binary16 for comparison.
"""
import itertools
import json
import math
import random
import struct
from fractions import Fraction as F
from functools import cache

D = 8
N = 68  # polynomial degree retained
PLACES = 20
INDICES = tuple(range(D))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def solve(matrix, rhs):
    """Positive definite matrix, so no pivoting needed."""
    a = [list(map(F, row)) + [F(x)] for row, x in zip(matrix, rhs)]
    for i, row in enumerate(a):
        a[i] = [x / row[i] for x in row]
        for j in range(len(a)):
            if j != i and a[j][i]:
                a[j] = [x - a[j][i] * y for x, y in zip(a[j], a[i])]
    return [r[-1] for r in a]


def chamber():
    """Use doubled vectors throughout the finite checks."""
    unit = [tuple(int(i == j) for j in INDICES) for i in INDICES]
    simple = [(1, -1, -1, -1, -1, -1, -1, 1), (2, 2, 0, 0, 0, 0, 0, 0)]
    simple += [tuple(2 * (j == i + 1) - 2 * (j == i) for j in INDICES)
               for i in range(6)]
    roots = {s for s in itertools.product((-1, 1), repeat=D) if math.prod(s) == 1}
    for i, j in itertools.combinations(INDICES, 2):
        for x, y in itertools.product((-2, 2), repeat=2):
            roots.add(tuple(x * (k == i) + y * (k == j) for k in INDICES))
    assert len(roots) == 240
    assert set(simple) <= roots
    C = [[F(dot(a, b), 4) for a in simple] for b in simple]
    gram = [solve(C, u) for u in unit]  # dual weights
    h = gram[-1]
    assert h == [2, 3, 4, 6, 5, 4, 3, 2]
    assert tuple(dot(h, x) for x in zip(*simple)) in roots
    for r in roots:
        pairing = [F(dot(r, a), 4) for a in simple]
        for a, z in zip(simple, pairing):
            assert tuple(x - z * y for x, y in zip(r, a)) in roots
        coeff = [dot(row, pairing) for row in gram]
        assert all(x >= 0 for x in coeff) or all(x <= 0 for x in coeff)
        assert all(abs(x) <= m for x, m in zip(coeff, h))
    # Gram matrix on the section <theta,x>=1.
    G = [[x / h[i] / h[j] for j, x in enumerate(row)] for i, row in enumerate(gram)]
    assert min(min(row) for row in G) == F(1, 2)
    assert max(max(row) for row in G) == 1
    return G, sorted(roots)


def integrals(G):
    """M(a)=E[(1-y)^(-a)] on the uniform 7-simplex, y=1-4|x|²/3."""
    @cache
    def moments(face):
        # Project 0 to the affine hull of this face in barycentric coordinates.
        g = [[G[i][j] for j in face] for i in face]
        u = solve(g, [1] * len(face))
        b = [x / sum(u) for x in u]
        y_foot = 1 - F(4, 3) / sum(u)
        d = len(face) - 1
        children = [(x, moments(face[:i] + face[i+1:]))
                    for i, x in enumerate(b) if d and x]
        # Divergence of (x - foot) y^n on the face.
        m = [F(1)]
        for n in range(1, N + 1):
            bdry = d * sum(x * child[n] for x, child in children)
            m.append((bdry + 2 * n * y_foot * m[-1]) / (d + 2 * n))
            assert abs(m[-1]) <= F(1, 3) ** n
        return m

    def total(a):
        s, c = F(0), F(1)
        for n, moment in enumerate(moments(INDICES)):
            s += moment * c
            c *= (a + n) / (n + 1)
        # c=(a)_{N+1}/(N+1)!. Majorize absolute tail via decreasing ratios.
        ratio = (a + N + 1) / (3 * (N + 2))
        err = c * F(1, 3) ** (N + 1) / (1 - ratio)
        assert s > err > 0
        return s - err, s + err

    return total(F(4)), total(F(9, 2)), total(F(5))


def pi_bounds():
    def atan_recip(k):
        terms = [F((-1)**i, (2*i+1)*k**(2*i+1)) for i in range(30)]
        return sum(terms), sum(terms[:-1])
    a, b = atan_recip(5)
    c, d = atan_recip(239)
    return 16*a - 4*d, 16*b - 4*c


def sqrt_bounds(a, b):
    scale = 10 ** (PLACES + 5)
    return F(math.isqrt(int(a * scale**2)), scale), F(math.isqrt(int(b * scale**2)) + 1, scale)


def enclose(a, b):
    """Round outward in base ten."""
    scale = 10**PLACES
    def fixed(n):
        return f"{n // scale}.{n % scale:0{PLACES}d}"
    assert 0 < a < b
    return [fixed(a * scale // 1), fixed(-(-b * scale // 1))]


def exact(G):
    (a, b), (c, d), (e, f) = integrals(G)
    cos2 = F(2, 3) * e / b, F(2, 3) * f / a
    sqcos = F(2, 3) * (c/b)**2, F(2, 3) * (d/a)**2
    radial = tuple(F(11025, 36864) * x for x in pi_bounds())
    limit = tuple(x*y for x, y in zip(radial, sqcos))
    pools = {m: tuple((x + (m-1)*y) / m for x, y in zip(cos2, limit))
             for m in [1, 4, 8, 16, 32, 64]}
    lo, hi = pools[16]
    return {
        "degree": N,
        "mean_cos": enclose(*sqrt_bounds(*sqcos)),
        "mean_cos_squared": enclose(*cos2),
        "square_of_mean_cos": enclose(*sqcos),
        "chi8_efficiency": enclose(*radial),
        "alpha": {m: enclose(*v) for m, v in pools.items()},
        "alpha_infinity": enclose(*limit),
        "alpha16_minus_0.6801": enclose(lo - F("0.6801"), hi - F("0.6801")),
        "inverse_alpha16": enclose(1/hi, 1/lo),
        "inverse_sqrt_alpha16": enclose(*sqrt_bounds(1/hi, 1/lo)),
    }


def trial(roots, target, pools=32768, seed=507):
    rg = random.Random(seed)
    scores, diffs, deltas, losses = [], [], [], []
    for i in range(pools):
        energy, total = 0., 0.
        for _ in range(16):
            x = [rg.gauss(0, 1) for _ in INDICES]
            vals = sorted(map(abs, x))
            a = 2 * (vals[-2] + vals[-1])
            b = sum(vals) - 2 * vals[0] * (sum(v < 0 for v in x) % 2)
            score = max(a, b) / math.sqrt(8)
            if i < 8:
                brute = max(dot(x, r) for r in roots) / math.sqrt(8)
                assert math.isclose(score, brute, abs_tol=1e-13)
            total += score
            energy += dot(x, x)
        scale = total / 16
        half = struct.unpack("e", struct.pack("e", scale))[0]
        alpha = total * scale / energy
        scores.append(alpha)
        diffs.append(alpha - target)
        deltas.append((half - scale) * total / energy)
        losses.append(16 * (half - scale)**2 / energy)

    def mean(v):
        return math.fsum(v) / len(v)

    mean_score = mean(scores)
    se = math.sqrt(math.fsum((x - mean_score)**2 for x in scores)
                   / (pools * (pools - 1)))
    assert abs(mean(diffs)) < 6 * se
    return {"seed": seed, "independent_128d_pools": pools, "mean_alpha": mean_score,
            "standard_error": se, "mean_minus_certificate": mean(diffs),
            "binary16_scale_only_mean_slope_change": mean(deltas),
            "binary16_scale_only_mean_extra_nmse": mean(losses)}


if __name__ == "__main__":
    gram, root_set = chamber()
    bounds = exact(gram)
    empirical = trial(root_set, float(bounds["alpha"][16][0]))
    print(json.dumps({"rational_outward_bounds": bounds,
                      "gaussian_monte_carlo": empirical}, indent=2))
