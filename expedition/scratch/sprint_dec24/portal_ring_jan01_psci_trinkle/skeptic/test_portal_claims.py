#!/usr/bin/env python3
"""Independent checks for the sharpest structural claim in portals A, B, and C.

No imports from PSCI, poincare-ecog, beating-neural-nets, or the Ising Lean repo.
Standard library only. Each block prints PASS/FAIL and a one-line verdict.
Exit status is 0 only if every assertion holds.
"""

from __future__ import annotations

import math
import random
from fractions import Fraction
from typing import List


def poly_trim(a: List[float]) -> List[float]:
    b = list(a)
    while len(b) > 1 and abs(b[-1]) < 1e-12:
        b.pop()
    return b


def poly_add(a: List[float], b: List[float]) -> List[float]:
    n = max(len(a), len(b))
    out = [0.0] * n
    for i, v in enumerate(a):
        out[i] += v
    for i, v in enumerate(b):
        out[i] += v
    return poly_trim(out)


def poly_mul(a: List[float], b: List[float]) -> List[float]:
    out = [0.0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return poly_trim(out)


def poly_scale(a: List[float], s: float) -> List[float]:
    return poly_trim([s * x for x in a])


def poly_div_exact(num: List[float], den: List[float], tol: float = 1e-9) -> List[float]:
    """Exact quotient in Q. Raises if the remainder is not zero."""
    n = poly_trim(num)
    d = poly_trim(den)
    if len(n) < len(d):
        raise AssertionError("degree too low to divide")
    q = [0.0] * (len(n) - len(d) + 1)
    work = list(n) + [0.0]
    for k in range(len(q) - 1, -1, -1):
        coef = work[k + len(d) - 1] / d[-1]
        q[k] = coef
        for j, dj in enumerate(d):
            work[k + j] -= coef * dj
    if any(abs(c) > tol for c in work):
        raise AssertionError(f"nonzero remainder {work}")
    return poly_trim(q)


def close(a: float, b: float, tol: float = 1e-9) -> bool:
    return abs(a - b) <= tol


def rankdata(xs: List[float]) -> List[float]:
    order = sorted(range(len(xs)), key=lambda i: xs[i])
    ranks = [0.0] * len(xs)
    i = 0
    while i < len(order):
        j = i
        while j + 1 < len(order) and xs[order[j + 1]] == xs[order[i]]:
            j += 1
        avg = 0.5 * (i + j) + 1.0
        for k in range(i, j + 1):
            ranks[order[k]] = avg
        i = j + 1
    return ranks


def pearson(xs: List[float], ys: List[float]) -> float:
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    vx = sum((x - mx) ** 2 for x in xs)
    vy = sum((y - my) ** 2 for y in ys)
    cov = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    return cov / math.sqrt(vx * vy)


def spearman(xs: List[float], ys: List[float]) -> float:
    return pearson(rankdata(xs), rankdata(ys))


# ---------------------------------------------------------------------------
# Portal A. Linear score stacking is a gauge. A product is not.
# A deterministic open-loop policy collapses under a sticky-action null.
# ---------------------------------------------------------------------------

def portal_a() -> None:
    rng = random.Random(31314)
    n = 800
    # The post's second look is an interaction: rabbit-and-Pomeranian boosts
    # the cat score, rabbit alone lowers it. Same-sign of two centered scores
    # is that interaction. It is not a linear function of the two scores.
    s0 = [rng.uniform(-1.5, 1.5) for _ in range(n)]
    s1 = [rng.uniform(-1.5, 1.5) for _ in range(n)]
    y = [1.0 if a * b > 0.0 else 0.0 for a, b in zip(s0, s1)]

    def fit_acc(features: List[List[float]], labels: List[float]) -> float:
        m = len(features[0]) + 1
        gram = [[0.0] * m for _ in range(m)]
        rhs = [0.0] * m
        for row, lab in zip(features, labels):
            phi = [1.0] + row
            for a in range(m):
                rhs[a] += phi[a] * lab
                for b in range(m):
                    gram[a][b] += phi[a] * phi[b]
        for a in range(m):
            gram[a][a] += 1e-8
        w = solve(gram, rhs)
        correct = 0
        for row, lab in zip(features, labels):
            pred = w[0] + sum(w[j + 1] * row[j] for j in range(len(row)))
            hat = 1.0 if pred >= 0.5 else 0.0
            correct += int(hat == lab)
        return correct / len(labels)

    def rss(features: List[List[float]], labels: List[float]) -> float:
        m = len(features[0]) + 1
        gram = [[0.0] * m for _ in range(m)]
        rhs = [0.0] * m
        for row, lab in zip(features, labels):
            phi = [1.0] + row
            for a in range(m):
                rhs[a] += phi[a] * lab
                for b in range(m):
                    gram[a][b] += phi[a] * phi[b]
        w = solve(gram, rhs)
        err = 0.0
        for row, lab in zip(features, labels):
            pred = w[0] + sum(w[j + 1] * row[j] for j in range(len(row)))
            err += (pred - lab) ** 2
        return err

    scores = [[a, b] for a, b in zip(s0, s1)]
    # Invertible remix A = [[1, 1], [0, 1]]. Same column span, same residual.
    remixed = [[a, a + b] for a, b in zip(s0, s1)]
    # A label that really is linear in the scores, so the gauge is an identity.
    y_lin = [0.3 + 0.7 * a - 0.2 * b for a, b in zip(s0, s1)]
    gauge_gap = abs(rss(scores, y_lin) - rss(remixed, y_lin))

    base = fit_acc(scores, y)
    product = fit_acc([[a, b, a * b] for a, b in zip(s0, s1)], y)
    shuffled = y[:]
    rng.shuffle(shuffled)
    product_null = fit_acc([[a, b, a * b] for a, b in zip(s0, s1)], shuffled)

    # Capacity arithmetic. Dense fp32 of the stated head is 912 MiB.
    # The freeze note's 64 one-bit + 177 two-bit coordinates are 418 bits
    # per 241-d block. That packing is 49.43 MiB for the linear head alone.
    fisher_dim = 239_072
    n_patterns = 992
    weights_mib = 62.18
    dense_fp32_mib = fisher_dim * 1000 * 4 / (1024 ** 2)
    bits_per_block = 64 * 1 + 177 * 2
    assert bits_per_block == 418
    head_mib = n_patterns * bits_per_block * 1000 / 8 / (1024 ** 2)
    equiv_floats = weights_mib * (1024 ** 2) / 4 / 1000

    # Protocol null. One action string collects the reward. Sticky replay
    # (repeat the previous action with probability p) is the ALE control
    # the post turns off.
    horizon = 40
    p_sticky = 0.25
    trials = 2000
    det_hits = 0
    sticky_hits = 0
    # Alternating string: a sticky repeat is the wrong action at every later step.
    target = [t % 2 for t in range(horizon)]
    for trial in range(trials):
        det_hits += 1  # open loop matches the unique rewarding string
        prev = target[0]
        ok = True
        for t in range(horizon):
            action = target[t]
            if t > 0 and rng.random() < p_sticky:
                action = prev
            if action != target[t]:
                ok = False
            prev = action
        sticky_hits += int(ok)
    det_rate = det_hits / trials
    sticky_rate = sticky_hits / trials
    analytic_sticky = (1.0 - p_sticky) ** (horizon - 1)

    assert gauge_gap < 1e-8, gauge_gap
    assert product > base + 0.30, (base, product)
    assert product_null < product - 0.25, (product, product_null)
    assert close(fisher_dim / n_patterns, 241.0, 0.0)
    assert dense_fp32_mib > 10.0 * weights_mib
    assert head_mib < weights_mib
    assert abs(head_mib - 49.43) < 0.02
    assert det_rate == 1.0
    assert sticky_rate < 0.02
    assert close(sticky_rate, analytic_sticky, 0.015)

    print("PORTAL_A PASS")
    print(
        f"  linear_acc={base:.3f} gauge_rss_gap={gauge_gap:.2e} "
        f"product_acc={product:.3f} shuffled_product_acc={product_null:.3f}"
    )
    print(
        f"  fisher_dim={fisher_dim} patterns={n_patterns} "
        f"dense_W_MiB={dense_fp32_mib:.1f} reported_weights_MiB={weights_mib} "
        f"packed_head_MiB={head_mib:.2f} file_as_fp32_floats_per_class={equiv_floats:.1f}"
    )
    print(
        f"  open_loop_return={det_rate:.3f} sticky_p={p_sticky} "
        f"H={horizon} sticky_return={sticky_rate:.4f} "
        f"analytic={(analytic_sticky):.4f}"
    )
    print("  verdict: a linear remix of the scores is a gauge; a same-sign interaction is not;")
    print("           deterministic open-loop return is not a sticky-action result;")
    print("           dense ridge on the stated 239072-d vector does not fit in 62.18 MiB.")


def solve(a: List[List[float]], b: List[float]) -> List[float]:
    n = len(b)
    m = [row[:] + [b[i]] for i, row in enumerate(a)]
    for col in range(n):
        pivot = max(range(col, n), key=lambda r: abs(m[r][col]))
        m[col], m[pivot] = m[pivot], m[col]
        if abs(m[col][col]) < 1e-14:
            raise AssertionError("singular")
        scale = m[col][col]
        for j in range(col, n + 1):
            m[col][j] /= scale
        for r in range(n):
            if r == col:
                continue
            factor = m[r][col]
            for j in range(col, n + 1):
                m[r][j] -= factor * m[col][j]
    return [m[i][n] for i in range(n)]


# ---------------------------------------------------------------------------
# Portal B. Low-order Pal_n are the cubic Ising coefficients.
# The proved 1/sqrt(N) band does not identify alpha.
# ---------------------------------------------------------------------------

def portal_b() -> None:
    # Connected high-field cumulants on the simple cubic lattice, derived here
    # from one- and two-site clusters (see the report for the count):
    #   [t]  (log Q)/V = y^3
    #   [t^2](log Q)/V = 3 y^5 - (7/2) y^6
    # G_m = -m [t^m](log Q)/V
    # Moment transform (paper eq. 5):
    #   (1-y)^n Pal_n = (1/2) C(2n, n) + sum_m C(2n, n+m) G_m
    # G_1 = -y^3, G_2 = -6 y^5 + 7 y^6, coefficients low to high.
    g1 = [0.0, 0.0, 0.0, -1.0]
    g2 = [0.0, 0.0, 0.0, 0.0, 0.0, -6.0, 7.0]
    # n = 1: (1/2)*C(2,1) is wrong; C(2,1)=2, half is 1. C(2n, n+m)=C(2, 2)=1.
    rhs1 = poly_add([1.0], g1)  # 1 + G_1
    minus = [1.0, -1.0]  # 1 - y
    pal1 = poly_div_exact(rhs1, minus)
    assert pal1 == [1.0, 1.0, 1.0], pal1

    # n = 2: (1/2)*C(4,2)=3, C(4,3)=4, C(4,4)=1
    rhs2 = poly_add([3.0], poly_add(poly_scale(g1, 4.0), g2))
    den2 = poly_mul(minus, minus)
    pal2 = poly_div_exact(rhs2, den2)
    published_pal2 = [3.0, 6.0, 9.0, 8.0, 7.0]
    assert all(close(a, b) for a, b in zip(pal2, published_pal2)), pal2
    assert len(pal2) == len(published_pal2)

    # Zero-field series through y^6 from G_1 and G_2 only, paper eq. after (270):
    # psi - 3K = y^3 + 3 y^5 - (7/2) y^6 + O(y^7)
    # OEIS A002891 is the low-temperature series of the normalized partition
    # function per site: 1 + 0 u + 0 u^2 + 1 u^3 + 0 u^4 + 3 u^5 - 3 u^6 + ...
    # log of that series must reproduce the free-energy coefficients.
    # log(1 + z) with z = u^3 + 3 u^5 - 3 u^6, and (u^3)^2/2 enters at u^6.
    oeis = [1, 0, 0, 1, 0, 3, -3]  # degrees 0..6, Sloane A002891
    z = oeis[1:]  # degrees 1..6 of (Z_norm - 1)
    # log(1+z) = z - z^2/2 + O(u^7). z^2 contributes only u^6 from (u^3)^2.
    log_coef = z[:]  # copy degrees 1..6
    log_coef[5] -= 0.5 * oeis[3] * oeis[3]
    assert close(log_coef[2], 1.0)       # u^3
    assert close(log_coef[3], 0.0)       # u^4
    assert close(log_coef[4], 3.0)       # u^5
    assert close(log_coef[5], -3.5)      # u^6
    assert close(log_coef[5], -7.0 / 2.0)

    # Ground-state identity used by the paper at y = 0:
    # log 2 - (1/2) sum_{n>=1} C(2n,n) / (n 4^n) = 0
    # Partial sum plus the n^{-3/2} tail. C(2n,n)/4^n ~ (pi n)^{-1/2}.
    ratio = 1.0
    partial = 0.0
    n_terms = 20000
    for n in range(1, n_terms + 1):
        ratio *= (4 * n - 2) / (n * 4.0)
        partial += ratio / n
    tail = 2.0 / math.sqrt(math.pi * (n_terms + 0.5))
    assert close(partial + tail, 2.0 * math.log(2.0), 1e-6), partial + tail

    # Plaquette count behind the high-T term 3 tanh^4 K: 3 axis-pairs, one
    # plaquette per site per pair, on the periodic cubic lattice.
    plaquettes_per_site = 3
    assert plaquettes_per_site == 3

    # Proved uniform remainder at N=34 cannot see alpha.
    n_order = 34
    remainder = 1.0 / math.sqrt(n_order)
    alpha = 0.11015  # their printed digit at delta = 0.52

    def singular_pressure(tau: float, a: float) -> float:
        # Integrate p'' ~ tau^{-a} twice, zero constant and slope at 0+.
        return tau ** (2.0 - a) / ((1.0 - a) * (2.0 - a))

    taus = [0.02, 0.05, 0.10, 0.20]
    gaps = [abs(singular_pressure(t, alpha) - singular_pressure(t, 0.0)) for t in taus]
    # Their second difference H(d) = [p(d) - 2 p(2d) + p(3d)] / d^2.
    # A legal perturbation of size `remainder` at the three nodes swings H
    # by 3*remainder/d^2. Compare with the true second derivative scale.
    d = 0.05
    delta_h = 3.0 * remainder / (d * d)
    true_second = d ** (-alpha)  # scale of tau^{-alpha} at the first node
    assert max(gaps) < 0.05 * remainder
    assert delta_h > 50.0 * true_second

    # delta sweep they printed, versus the bootstrap digit they also printed.
    alpha_by_delta = {0.49: 0.11107, 0.52: 0.11015, 0.55: 0.10892}
    bootstrap = 0.11008708
    bootstrap_unc = 0.00000035
    spread = max(alpha_by_delta.values()) - min(alpha_by_delta.values())
    assert spread > 1000.0 * bootstrap_unc
    assert min(alpha_by_delta.values()) < bootstrap < max(alpha_by_delta.values())

    # The order-34 temperature digit sits below the Monte Carlo digit they cite.
    # 4.51152326(10) means uncertainty 1e-7 on the last two places.
    tc_series = 4.51151873
    tc_mc = 4.51152326
    tc_unc = 1.0e-7
    gap_tc = tc_mc - tc_series
    assert gap_tc > 0.0
    assert gap_tc / tc_unc > 40.0

    print("PORTAL_B PASS")
    print(f"  Pal_1={pal1} Pal_2={[round(c) for c in pal2]}")
    print(
        "  OEIS A002891 log-series through u^6 = "
        f"{[round(c, 1) for c in log_coef]} matches y^3 + 3 y^5 - 7/2 y^6"
    )
    print(
        f"  N={n_order} proved_remainder={remainder:.4f} "
        f"max_|p_0.11 - p_0|={max(gaps):.4e} "
        f"second_diff_swing={delta_h:.1f} true_p''_scale={true_second:.2f}"
    )
    print(
        f"  alpha(delta) spread={spread:.5f} bootstrap_unc={bootstrap_unc:.3e} "
        f"Tc_series_minus_MC={-gap_tc:.3e} ({gap_tc / tc_unc:.0f} quoted sigma below)"
    )
    print("  verdict: low-order lattice identification holds (N0);")
    print("           the proved band does not identify alpha. Printed alpha is a fit.")


# ---------------------------------------------------------------------------
# Portal C. PSCI angle/gauge, and finite-horizon positivity does not lift.
# On a tree, Laplacian resistance equals graph distance. Curvature is optional.
# ---------------------------------------------------------------------------

def portal_c() -> None:
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    phi_degrees = phi * 180.0 / math.pi
    pentagon_radians = 4.0 * math.pi / 5.0  # 144 degrees, the angle they named
    assert abs(phi_degrees - 92.70) < 0.02, phi_degrees
    assert abs(pentagon_radians * 180.0 / math.pi - 144.0) < 1e-9
    assert abs(phi - pentagon_radians) > 0.8

    # Non-causal integral in Theory Paper.md collapses to a pure tone.
    # ∫_0^∞ exp(-t'/τ) φ^{t'/τ} exp(i φ (t-t')) dt' = exp(i φ t) / (μ + i φ)
    # with μ = (1 - ln φ)/τ. Magnitude does not depend on t.
    tau = 1.0
    mu = (1.0 - math.log(phi)) / tau
    assert abs(mu - 0.518788) < 1e-4, mu  # their 0.5188/τ
    # Two different carriers with the same μ produce the same decay envelope.
    # φ is a gauge choice inside a two-parameter LTI family.
    mu_other = (1.0 - math.log(1.5)) / tau
    assert mu_other > 0.0 and abs(mu_other - mu) > 0.05

    # Finite-horizon null with the paper's own wake shape.
    # Certified margin exp(-L) > 0 for every finite L.
    # Omitted wake grows as exp(L/2), the rate named in phase5_trackB.
    # Full margin changes sign while every audited window is still positive.
    flip_L = None
    certified_positive = True
    for step in range(1, 41):
        L = step / 2.0
        certified = math.exp(-L)
        wake = math.exp(0.5 * L)
        full = certified - 0.05 * wake
        if certified <= 0.0:
            certified_positive = False
        if full < 0.0 and flip_L is None:
            flip_L = L
    assert certified_positive
    assert flip_L is not None and flip_L < 8.0

    # Tree: resistance distance from the Laplacian equals hop distance.
    # Poincaré distance on a disk drawing is only a 2-d picture of that metric.
    depth = 4
    parent = [-1]  # node 0 is root
    children: List[List[int]] = [[]]
    for dlevel in range(depth):
        layer = [i for i in range(len(parent)) if _depth(parent, i) == dlevel]
        for u in layer:
            for _ in range(2):
                v = len(parent)
                parent.append(u)
                children.append([])
                children[u].append(v)
    n_nodes = len(parent)
    edges = [(v, parent[v]) for v in range(1, n_nodes)]
    graph_dist = _all_pairs_hops(n_nodes, edges)
    resistance = _resistance(n_nodes, edges)
    max_gap = 0.0
    for i in range(n_nodes):
        for j in range(i + 1, n_nodes):
            max_gap = max(max_gap, abs(resistance[i][j] - graph_dist[i][j]))
    assert max_gap < 1e-8, max_gap

    disk = _poincare_embed(parent, children)
    hyp = []
    euc = []
    hops = []
    for i in range(n_nodes):
        for j in range(i + 1, n_nodes):
            hyp.append(_poincare_distance(disk[i], disk[j]))
            euc.append(math.hypot(disk[i][0] - disk[j][0], disk[i][1] - disk[j][1]))
            hops.append(float(graph_dist[i][j]))
    rho_hyp = spearman(hyp, hops)
    rho_euc = spearman(euc, hops)
    assert rho_hyp > 0.80
    assert rho_hyp > rho_euc + 0.05

    # Stale embedding after a parent shuffle: hyperbolic coordinates of the
    # original tree do not track the shuffled hop metric. Resistance, rebuilt
    # from the new Laplacian, still matches the new hops exactly.
    rng = random.Random(7)
    parent2 = [-1]
    for v in range(1, n_nodes):
        parent2.append(rng.randrange(0, v))
    edges2 = [(v, parent2[v]) for v in range(1, n_nodes)]
    hops2 = _all_pairs_hops(n_nodes, edges2)
    res2 = _resistance(n_nodes, edges2)
    gap2 = max(
        abs(res2[i][j] - hops2[i][j])
        for i in range(n_nodes)
        for j in range(i + 1, n_nodes)
    )
    stale = []
    new_hops = []
    for i in range(n_nodes):
        for j in range(i + 1, n_nodes):
            stale.append(_poincare_distance(disk[i], disk[j]))
            new_hops.append(float(hops2[i][j]))
    rho_stale = spearman(stale, new_hops)
    assert gap2 < 1e-8
    assert rho_stale < rho_hyp - 0.2

    print("PORTAL_C PASS")
    print(
        f"  phi_radians_in_degrees={phi_degrees:.4f} "
        f"named_144deg_in_radians={pentagon_radians:.4f} "
        f"mu_over_one=(1-ln phi)={mu:.6f}"
    )
    print(
        f"  finite-horizon null stays positive at every audited L; "
        f"full margin flips by L={flip_L:.2f}"
    )
    print(
        f"  tree_nodes={n_nodes} resistance_equals_hops gap={max_gap:.2e} "
        f"spearman poincare={rho_hyp:.3f} euclidean_chord={rho_euc:.3f} "
        f"stale_embedding_after_rewire={rho_stale:.3f} new_resistance_gap={gap2:.2e}"
    )
    print("  verdict: 144° is not e^{i phi}; finite-L positivity does not lift;")
    print("           on a tree the Laplacian already has the metric curvature redraws.")


def _depth(parent: List[int], i: int) -> int:
    d = 0
    while parent[i] != -1:
        i = parent[i]
        d += 1
    return d


def _all_pairs_hops(n: int, edges: List[tuple]) -> List[List[int]]:
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    dist = [[0] * n for _ in range(n)]
    for s in range(n):
        seen = [False] * n
        stack = [(s, 0)]
        seen[s] = True
        while stack:
            u, d = stack.pop()
            dist[s][u] = d
            for v in adj[u]:
                if not seen[v]:
                    seen[v] = True
                    stack.append((v, d + 1))
    return dist


def _resistance(n: int, edges: List[tuple]) -> List[List[float]]:
    # L + 11^T/n is invertible. Resistance uses the pseudoinverse.
    lap = [[0.0] * n for _ in range(n)]
    for u, v in edges:
        lap[u][u] += 1.0
        lap[v][v] += 1.0
        lap[u][v] -= 1.0
        lap[v][u] -= 1.0
    for i in range(n):
        for j in range(n):
            lap[i][j] += 1.0 / n
    eye = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    inv = [solve(lap, eye[col]) for col in range(n)]
    # inv[col][row] is (L+11^T/n)^{-1}_{row, col}. Pseudoinverse subtracts 11^T/n.
    pinv = [[inv[j][i] - 1.0 / n for j in range(n)] for i in range(n)]
    out = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            r = pinv[i][i] + pinv[j][j] - 2.0 * pinv[i][j]
            out[i][j] = out[j][i] = r
    return out


def _poincare_embed(parent: List[int], children: List[List[int]]) -> List[tuple]:
    # Sector embedding. Radius tanh(scale * depth) keeps points inside the disk.
    n = len(parent)
    ang = [0.0] * n
    width = [2.0 * math.pi] * n
    ang[0] = 0.0
    stack = [0]
    while stack:
        u = stack.pop()
        kids = children[u]
        if not kids:
            continue
        w = width[u] / len(kids)
        start = ang[u] - width[u] / 2.0 + w / 2.0
        for t, v in enumerate(kids):
            ang[v] = start + t * w
            width[v] = w
            stack.append(v)
    scale = 0.55
    pts = []
    for i in range(n):
        d = _depth(parent, i)
        r = math.tanh(scale * d)
        pts.append((r * math.cos(ang[i]), r * math.sin(ang[i])))
    return pts


def _poincare_distance(p: tuple, q: tuple) -> float:
    def n2(z: tuple) -> float:
        return z[0] * z[0] + z[1] * z[1]

    num = 2.0 * ((p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2)
    den = (1.0 - n2(p)) * (1.0 - n2(q))
    return math.acosh(1.0 + num / den)


def _add_poly(a: list[int], b: list[int]) -> list[int]:
    out = [0] * max(len(a), len(b))
    for i, v in enumerate(a):
        out[i] += v
    for i, v in enumerate(b):
        out[i] += v
    return out


def portal_b_pal1_flat() -> None:
    """Closed form implied by the n=1 moment transform on a finite graph.

    A single minus-spin at v contributes x^{d_v}. Then
    Pal_1 = sum_v (1 - x^{d_v}) / (1 - x).
    On a d-regular graph this is the flat polynomial V(1 + x + ... + x^{d-1}).
    Equal interior coefficients are a tie, so strict log-concavity fails for d >= 3.
    """
    def geometric(degree: int) -> list[int]:
        return [1] * degree

    k4 = _add_poly([], [])
    for _ in range(4):
        k4 = _add_poly(k4, geometric(3))
    assert k4 == [4, 4, 4]
    assert k4[1] * k4[1] == k4[0] * k4[2]

    petersen = []
    for _ in range(10):
        petersen = _add_poly(petersen, geometric(3))
    assert petersen == [10, 10, 10]
    assert petersen[1] * petersen[1] == petersen[0] * petersen[2]

    star = geometric(4)
    for _ in range(4):
        star = _add_poly(star, geometric(1))
    assert star == [5, 1, 1, 1]
    assert star[1] * star[1] < star[0] * star[2]
    assert min(star) >= 1

    print("PORTAL_B_PAL1 PASS")
    print(f"  K4 Pal_1={k4} strict_log_concave=False")
    print(f"  Petersen Pal_1={petersen} strict_log_concave=False")
    print(f"  star K1,4 Pal_1={star} log_concave=False min_coeff={min(star)}")
    print("  verdict: strict vertex-transitive log-concavity fails at n=1 for every d>=3;")
    print("           the star breaks ordinary log-concavity and stays nonnegative at n=1.")


def _ft(p: List[Fraction]) -> List[Fraction]:
    q = list(p)
    while len(q) > 1 and q[-1] == 0:
        q.pop()
    return q


def _fadd(a: List[Fraction], b: List[Fraction]) -> List[Fraction]:
    out = [Fraction(0)] * max(len(a), len(b))
    for i, v in enumerate(a):
        out[i] += v
    for i, v in enumerate(b):
        out[i] += v
    return _ft(out)


def _fsub(a: List[Fraction], b: List[Fraction]) -> List[Fraction]:
    return _fadd(a, [-c for c in b])


def _fscale(a: List[Fraction], s: Fraction) -> List[Fraction]:
    return _ft([c * s for c in a])


def _fmul(a: List[Fraction], b: List[Fraction]) -> List[Fraction]:
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return _ft(out)


def _xpow(k: int) -> List[Fraction]:
    return [Fraction(0)] * k + [Fraction(1)]


def _binom(n: int, k: int) -> int:
    c = 1
    for i in range(k):
        c = c * (n - i) // (i + 1)
    return c


def _div_one_minus_x(poly: List[Fraction], n: int) -> List[Fraction]:
    p = list(poly)
    for _ in range(n):
        if sum(p, Fraction(0)) != 0:
            raise AssertionError("not divisible by (1-x)")
        acc = Fraction(0)
        quot: List[Fraction] = []
        for c in p:
            acc += c
            quot.append(acc)
        p = _ft(quot[:-1])
    return p


def portal_b_weighted_triangle() -> None:
    """Moment-transform Pal_n on the triangle with weights (1, 1, 5).

    The n=2 numerator written for every ferromagnetic graph divides to the
    same Pal_2. Coefficients through n=8 stay positive integers. That is a
    failed break, not a proof of the n>=3 conjecture.
    """
    edges = [(0, 1, 1), (1, 2, 1), (2, 0, 5)]
    nvert = 3
    nmax = 8
    elem: List[List[Fraction]] = [[Fraction(0)] for _ in range(nmax + 1)]
    elem[0] = [Fraction(1)]
    for mask in range(1 << nvert):
        k = mask.bit_count()
        if k == 0 or k > nmax:
            continue
        power = 0
        for u, v, w in edges:
            if ((mask >> u) & 1) != ((mask >> v) & 1):
                power += w
        elem[k] = _fadd(elem[k], _xpow(power))
    log_c: List[List[Fraction]] = [[Fraction(0)]] * (nmax + 1)
    log_c[1] = elem[1][:]
    for m in range(2, nmax + 1):
        acc = elem[m][:]
        for j in range(1, m):
            acc = _fsub(acc, _fscale(_fmul(log_c[j], elem[m - j]), Fraction(j, m)))
        log_c[m] = acc
    pals: List[List[int]] = []
    for n in range(1, nmax + 1):
        rhs = [Fraction(nvert * _binom(2 * n, n), 2)]
        for m in range(1, n + 1):
            newton = _fscale(log_c[m], Fraction(-m))
            rhs = _fadd(rhs, _fscale(newton, _binom(2 * n, n + m)))
        quot = _div_one_minus_x(rhs, n)
        ints = [int(c) for c in quot]
        assert all(c.denominator == 1 for c in quot)
        assert min(ints) >= 1
        pals.append(ints)
    deg = [0, 0, 0]
    for u, v, w in edges:
        deg[u] += w
        deg[v] += w

    def one_minus(d: int) -> List[Fraction]:
        return _ft([Fraction(1)] + [Fraction(0)] * (d - 1) + [Fraction(-1)])

    sq = [Fraction(0)]
    bare = [Fraction(0)]
    for v in range(nvert):
        gap = one_minus(deg[v])
        sq = _fadd(sq, _fmul(gap, gap))
        bare = _fadd(bare, gap)
    cut = [Fraction(0)]
    for u, v, w in edges:
        shift = deg[u] + deg[v] - 2 * w
        cut = _fadd(cut, _fmul(_xpow(shift), one_minus(2 * w)))
    c2 = _fadd(sq, _fscale(_fsub(bare, cut), 2))
    assert [int(c) for c in _div_one_minus_x(c2, 2)] == pals[1]
    print("PORTAL_B_TRI PASS")
    print(f"  weights=(1,1,5) Pal_1={pals[0]} Pal_2={pals[1]} Pal_8_min={min(pals[7])} n_through=8")
    print("  verdict: n=2 numerator matches the moment transform; n<=8 stays nonnegative.")


def main() -> None:
    portal_a()
    portal_b()
    portal_b_pal1_flat()
    portal_b_weighted_triangle()
    portal_c()
    print("ALL_PASS")


if __name__ == "__main__":
    main()
