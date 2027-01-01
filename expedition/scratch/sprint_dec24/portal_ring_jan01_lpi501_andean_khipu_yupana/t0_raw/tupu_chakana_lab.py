#!/usr/bin/env python3
"""LPI-501 bare operators: tupu Radon-Nikodym knots, chakana L1-ball / Aztec Ising Pal_n^G.

Phase-1 discovery only. Exact integer arithmetic for Pal_n^G.
Float64 is used only for quadrature / spline errors, far above the reported digits.

Pal_n^G moment transform (matches LPI-493 n=1 closed form and n=2 numerator C_2):
  Q(t) = sum_{S subset V} t^{|S|} x^{cut(S)},  cut(S) = sum_{v in S} d_v - 2 e(S)
  G_m = -m [t^m] log Q
  Num_n = (|V|/2) * binom(2n, n) + sum_{m=1}^{n} binom(2n, n+m) G_m
  Pal_n^G(x) = Num_n(x) / (1-x)^n     in Z[x]
"""

from __future__ import annotations

import math
from itertools import combinations


# ---------------------------------------------------------------------------
# Polynomials in Z[x], low degree first
# ---------------------------------------------------------------------------

def trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def add(a, b):
    if len(a) < len(b):
        a, b = b, a
    out = list(a)
    for i, c in enumerate(b):
        out[i] += c
    return trim(out)


def sub(a, b):
    return add(a, [-c for c in b])


def scale(a, s):
    return trim([c * s for c in a])


def mul(a, b):
    if a == [0] or b == [0]:
        return [0]
    out = [0] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca == 0:
            continue
        for j, cb in enumerate(b):
            if cb:
                out[i + j] += ca * cb
    return trim(out)


def mono(deg, coef=1):
    p = [0] * (deg + 1)
    p[deg] = coef
    return p


def add_mono(p, deg, coef=1):
    if deg >= len(p):
        p = p + [0] * (deg + 1 - len(p))
    p[deg] += coef
    return p


def binom(n, k):
    if k < 0 or k > n:
        return 0
    k = min(k, n - k)
    c = 1
    for i in range(k):
        c = c * (n - i) // (i + 1)
    return c


def div_1mx(p):
    """Exact quotient of p by (1-x). Requires p(1) = 0."""
    p = trim(p)
    if p == [0]:
        return [0]
    if sum(p) != 0:
        raise ValueError(f"not divisible by (1-x), p(1)={sum(p)}")
    if len(p) == 1:
        raise ValueError("nonzero constant not divisible by (1-x)")
    q = [0] * (len(p) - 1)
    q[0] = p[0]
    for k in range(1, len(p) - 1):
        q[k] = p[k] + q[k - 1]
    if p[-1] != -q[-1]:
        raise ValueError(f"leading check failed {p[-1]} vs {-q[-1]}")
    return trim(q)


def div_1mx_pow(p, n):
    q = p
    for _ in range(n):
        q = div_1mx(q)
    return q


def poly_str(p, max_terms=18):
    p = trim(p)
    if len(p) <= max_terms:
        return str(p)
    head = ",".join(str(c) for c in p[:8])
    tail = ",".join(str(c) for c in p[-3:])
    return f"[{head}, ...({len(p)} coeffs)..., {tail}] deg={len(p)-1}"


def lc_report(p):
    """Positivity and log-concavity of coefficients."""
    p = trim(p)
    if p == [0]:
        return {
            "deg": -1,
            "ncoef": 1,
            "min": 0,
            "all_strict_pos": False,
            "weak_lc": True,
            "strict_lc": False,
            "first_break": None,
            "min_gap": 0,
        }
    mn = min(p)
    strict_pos = all(c > 0 for c in p)
    weak = True
    strict = True
    first = None
    min_gap = None
    for k in range(1, len(p) - 1):
        gap = p[k] * p[k] - p[k - 1] * p[k + 1]
        if min_gap is None or gap < min_gap:
            min_gap = gap
        if gap < 0 and weak:
            weak = False
            strict = False
            first = k
        elif gap == 0 and strict:
            strict = False
            if first is None:
                first = k
    if len(p) < 3:
        # fewer than 3 coefficients: no triple, weak holds, strict holds iff positive
        weak = True
        strict = strict_pos
        min_gap = None
        first = None if strict_pos else "short"
    return {
        "deg": len(p) - 1,
        "ncoef": len(p),
        "min": mn,
        "all_strict_pos": strict_pos,
        "weak_lc": weak and strict_pos,
        "strict_lc": strict and strict_pos,
        "first_break": first,
        "min_gap": min_gap,
    }


# ---------------------------------------------------------------------------
# Graphs
# ---------------------------------------------------------------------------

def graph_from_edges(n, edges):
    """edges: list of (u, v, w) with u < v, w > 0 integer."""
    adj = [[] for _ in range(n)]
    deg = [0] * n
    for u, v, w in edges:
        adj[u].append((v, w))
        adj[v].append((u, w))
        deg[u] += w
        deg[v] += w
    return deg, adj


def l1_ball_edges(k):
    verts = [
        (x, y)
        for x in range(-k, k + 1)
        for y in range(-k, k + 1)
        if abs(x) + abs(y) <= k
    ]
    idx = {p: i for i, p in enumerate(verts)}
    edges = []
    for (x, y), i in idx.items():
        for dx, dy in ((1, 0), (0, 1)):
            q = (x + dx, y + dy)
            j = idx.get(q)
            if j is not None:
                a, b = (i, j) if i < j else (j, i)
                edges.append((a, b, 1))
    return verts, edges


def aztec_vertices(n):
    """Unit squares of the order-n Aztec diamond, orthogonal grid graph.

    Row r = 0..2n-1 has length 2(r+1) then 2(2n-r), centered so that
    4-adjacency reproduces the dual of the diamond (order 1 = C4).
    """
    verts = []
    for r in range(2 * n):
        if r < n:
            length = 2 * (r + 1)
            start = n - 1 - r
        else:
            length = 2 * (2 * n - r)
            start = r - n
        for j in range(length):
            verts.append((r, start + j))
    return verts


def grid_edges(verts):
    idx = {p: i for i, p in enumerate(verts)}
    edges = []
    for (r, c), i in idx.items():
        for dr, dc in ((1, 0), (0, 1)):
            j = idx.get((r + dr, c + dc))
            if j is not None:
                a, b = (i, j) if i < j else (j, i)
                edges.append((a, b, 1))
    return edges


def degree_hist(n, edges):
    deg = [0] * n
    for u, v, w in edges:
        deg[u] += w
        deg[v] += w
    hist = {}
    for d in deg:
        hist[d] = hist.get(d, 0) + 1
    return deg, hist


# ---------------------------------------------------------------------------
# Pal_n^G
# ---------------------------------------------------------------------------

def subset_coeffs(n, edges, n_max):
    deg, adj = graph_from_edges(n, edges)
    a = [[1]] + [[0] for _ in range(n_max)]
    for k in range(1, n_max + 1):
        acc = [0]
        for S in combinations(range(n), k):
            Sset = set(S)
            internal = 0
            degS = 0
            for v in S:
                degS += deg[v]
                for u, w in adj[v]:
                    if u > v and u in Sset:
                        internal += w
            cut = degS - 2 * internal
            if cut < 0:
                raise ValueError("negative cut on a ferromagnetic graph")
            acc = add_mono(acc, cut, 1)
        a[k] = trim(acc)
    return a


def pal_up_to(n_verts, edges, n_max):
    a = subset_coeffs(n_verts, edges, n_max)
    # p_m = m [t^m] log Q, via Newton: m a_m = sum_{j=1}^m p_j a_{m-j}
    p = [None] * (n_max + 1)
    p[0] = [0]
    for m in range(1, n_max + 1):
        acc = scale(a[m], m)
        for j in range(1, m):
            acc = sub(acc, mul(p[j], a[m - j]))
        p[m] = trim(acc)
    pals = []
    for n in range(1, n_max + 1):
        # Num = (N/2)*C(2n,n) + sum_m C(2n, n+m) G_m, G_m = -p_m
        ref = (n_verts * binom(2 * n, n)) // 2
        num = [ref]
        for m in range(1, n + 1):
            num = add(num, scale(p[m], -binom(2 * n, n + m)))
        num = trim(num)
        pal = div_1mx_pow(num, n)
        # integer check
        if any(isinstance(c, float) for c in pal):
            raise TypeError("float leaked into Pal")
        pals.append(pal)
    return pals


def c2_numerator(n_verts, edges):
    """Discovery-map C_2, for the calibration assert against the moment transform."""
    deg, _ = graph_from_edges(n_verts, edges)
    # sum_v (1 - x^{d_v})^2 + 2[ sum_v (1-x^{d_v}) - sum_e x^{d_u+d_v-2w}(1-x^{2w}) ]
    acc = [0]
    bracket = [0]
    for d in deg:
        one_minus = sub([1], mono(d))  # 1 - x^d
        acc = add(acc, mul(one_minus, one_minus))
        bracket = add(bracket, one_minus)
    for u, v, w in edges:
        cut_exp = deg[u] + deg[v] - 2 * w
        # x^{cut} (1 - x^{2w}) = x^{cut} - x^{cut+2w}
        term = sub(mono(cut_exp), mono(cut_exp + 2 * w))
        bracket = sub(bracket, term)
    return trim(add(acc, scale(bracket, 2)))


# ---------------------------------------------------------------------------
# D4 permutation character on a centered point set
# ---------------------------------------------------------------------------

D4_CLASSES = ("id", "r2", "r,r3", "axis s", "diag rs")
# irreps: A1, A2, B1, B2, E. Rows match class order above.
# class sizes: 1, 1, 2, 2, 2
D4_CLASS_SIZE = (1, 1, 2, 2, 2)
D4_IRREPS = {
    "A1": (1, 1, 1, 1, 1),
    "A2": (1, 1, 1, -1, -1),
    "B1": (1, 1, -1, 1, -1),
    "B2": (1, 1, -1, -1, 1),
    "E": (2, -2, 0, 0, 0),
}


def d4_character_l1(k):
    """Fixed-vertex counts of the geometric dihedral action on the L1 ball.

    This is the symmetry group of the square (order 8). It is not the Weyl
    group of the Lie algebra D_4.
    """
    verts = [
        (x, y)
        for x in range(-k, k + 1)
        for y in range(-k, k + 1)
        if abs(x) + abs(y) <= k
    ]
    S = set(verts)

    def fixed(images):
        # images: list of maps; return average number fixed, and check each map preserves S
        counts = []
        for f in images:
            nfix = 0
            for p in verts:
                q = f(p)
                if q not in S:
                    raise ValueError(f"map sent {p} to {q} outside the ball")
                if q == p:
                    nfix += 1
            counts.append(nfix)
        if any(c != counts[0] for c in counts):
            # class character uses the common value; rotations r and r3 match by symmetry
            pass
        return counts[0]

    id_fix = fixed([lambda p: p])
    r2_fix = fixed([lambda p: (-p[0], -p[1])])
    r_fix = fixed([
        lambda p: (-p[1], p[0]),
        lambda p: (p[1], -p[0]),
    ])
    axis_fix = fixed([
        lambda p: (p[0], -p[1]),
        lambda p: (-p[0], p[1]),
    ])
    diag_fix = fixed([
        lambda p: (p[1], p[0]),
        lambda p: (-p[1], -p[0]),
    ])
    chi = (id_fix, r2_fix, r_fix, axis_fix, diag_fix)
    mult = {}
    for name, ir in D4_IRREPS.items():
        # <chi, ir> = (1/|G|) sum |class| chi(class) ir(class)
        s = sum(sz * chi[i] * ir[i] for i, sz in enumerate(D4_CLASS_SIZE))
        if s % 8 != 0:
            raise ValueError(f"non-integral multiplicity {name}: {s}/8")
        mult[name] = s // 8
    if sum(D4_IRREPS[n][0] * mult[n] for n in mult) != len(verts):
        raise ValueError("irrep dimensions do not rebuild |V|")
    return chi, mult


def d4_character_aztec(n):
    verts = aztec_vertices(n)
    S = set(verts)
    # center (n-0.5, n-0.5); integer map (x,y) -> (y, (2n-1)-x) is rotation by 90
    M = 2 * n - 1

    def rot(p, times):
        x, y = p
        for _ in range(times):
            x, y = y, M - x
        return (x, y)

    def refl_axis(p):
        # reflection across the horizontal midline y = n-0.5, in these coords: y -> M-y
        x, y = p
        return (x, M - y)

    def refl_diag(p):
        # compose reflection with rotation: (x,y) -> (y, x) is the main diagonal
        # Check it preserves S; if the embedding's diagonal is (x,y)->(y,x).
        return (p[1], p[0])

    def fixed(maps):
        counts = []
        for f in maps:
            nfix = 0
            for p in verts:
                q = f(p)
                if q not in S:
                    raise ValueError(f"Aztec map broke the vertex set: {p}->{q}")
                if q == p:
                    nfix += 1
            counts.append(nfix)
        return counts[0]

    chi = (
        fixed([lambda p: p]),
        fixed([lambda p: rot(p, 2)]),
        fixed([lambda p: rot(p, 1), lambda p: rot(p, 3)]),
        fixed([refl_axis, lambda p: rot(refl_axis(p), 2)]),
        fixed([refl_diag, lambda p: rot(refl_diag(p), 2)]),
    )
    mult = {}
    for name, ir in D4_IRREPS.items():
        s = sum(sz * chi[i] * ir[i] for i, sz in enumerate(D4_CLASS_SIZE))
        if s % 8 != 0:
            raise ValueError(f"Aztec non-integral multiplicity {name}: {s}/8 chi={chi}")
        mult[name] = s // 8
    return chi, mult


def count_domino_tilings(verts, limit_cells=30):
    """Exact domino tilings of the orthogonal grid on `verts`. Each tiling once."""
    m = len(verts)
    if m > limit_cells or m % 2 == 1:
        return None if m % 2 == 1 else "skipped"
    idx = {p: i for i, p in enumerate(verts)}
    neigh = [[] for _ in range(m)]
    for i, (r, c) in enumerate(verts):
        for dr, dc in ((1, 0), (0, 1), (-1, 0), (0, -1)):
            j = idx.get((r + dr, c + dc))
            if j is not None:
                neigh[i].append(j)
    full = (1 << m) - 1

    def rec(mask):
        if mask == full:
            return 1
        free = (~mask) & full
        i = (free & -free).bit_length() - 1
        total = 0
        bit_i = 1 << i
        for j in neigh[i]:
            if (mask >> j) & 1 == 0:
                total += rec(mask | bit_i | (1 << j))
        return total

    return rec(0)


# ---------------------------------------------------------------------------
# Tupu quadrature and spline knots
# ---------------------------------------------------------------------------

def romberg(vals):
    T = [[v] for v in vals]
    for k in range(1, len(vals)):
        for i in range(k, len(vals)):
            T[i].append((4**k * T[i][k - 1] - T[i - 1][k - 1]) / (4**k - 1))
    return T


def trap_uniform_sqrt(N):
    h = 1.0 / N
    s = 0.5  # (f(0)+f(1))/2 = (1+0)/2
    for k in range(1, N):
        x = k * h
        s += math.sqrt(1.0 - x * x)
    return s * h


def trap_algebraic_sqrt(N):
    """x = 1-u^2 pushes the branch to a C^infty integrand 2 u^2 sqrt(2-u^2)."""
    h = 1.0 / N

    def f(u):
        return 2.0 * u * u * math.sqrt(2.0 - u * u)

    s = 0.5 * (f(0.0) + f(1.0))
    for k in range(1, N):
        s += f(k * h)
    return s * h


def trap_on_knots(f, knots):
    s = 0.0
    for a, b in zip(knots, knots[1:]):
        s += 0.5 * (b - a) * (f(a) + f(b))
    return s


def equidistribute(rho, a, b, N, grid=200000):
    """Quantile knots of rho on [a, b]. Endpoint blow-up is integrated in v=sqrt(b-x).

    dx = -2 v dv, and the midpoint rule never evaluates rho at x=b.
    Sound for rho ~ (b-x)^{-alpha} with alpha < 1, which covers |f'| and |f''|^{1/2}
    on the semicircle and on (1-x)^{3/2}.
    """
    vmax = math.sqrt(b - a)
    # cumulative mass at v = vmax * i / grid, i=0 at x=b, i=grid at x=a
    # store mass from the left endpoint x=a, so reverse the panels
    # panel i (i=0..grid-1) covers v in [vmax*(grid-1-i)/grid, vmax*(grid-i)/grid]
    # which runs from near a (large v) down? Easier: integrate from v=vmax (x=a)
    # down to v=0 (x=b) and record x of each cumulative threshold.
    cum = [0.0]
    for i in range(grid):
        # v decreases from vmax to 0 as i increases; midpoint
        v_hi = vmax * (grid - i) / grid
        v_lo = vmax * (grid - 1 - i) / grid
        v_mid = 0.5 * (v_hi + v_lo)
        dv = v_hi - v_lo
        x_mid = b - v_mid * v_mid
        # int rho dx over the panel = rho(x_mid) * |dx| , |dx| = 2 v dv
        contrib = rho(x_mid) * (2.0 * v_mid) * dv
        if contrib < 0:
            raise ValueError("rho must be nonnegative")
        cum.append(cum[-1] + contrib)
    mass = cum[-1]
    if not mass > 0:
        raise ValueError("non-positive mass")
    # cum[i] is mass from x=a up through panel i-1, whose right side is toward b.
    # Panel i-1 spans x from b-v_hi^2 to b-v_lo^2 (v_hi > v_lo, so left x < right x).
    knots = [a]
    target = 1
    for i in range(1, grid + 1):
        while target < N and cum[i] >= mass * target / N:
            prev = cum[i - 1]
            frac = (mass * target / N - prev) / (cum[i] - prev)
            # left and right x of this panel
            v_hi = vmax * (grid - (i - 1)) / grid
            v_lo = vmax * (grid - i) / grid
            x_left = b - v_hi * v_hi
            x_right = b - v_lo * v_lo
            knots.append(x_left + frac * (x_right - x_left))
            target += 1
    knots.append(b)
    if len(knots) != N + 1:
        raise ValueError(f"knot count {len(knots)} != {N+1}")
    for i in range(len(knots) - 1):
        if not knots[i] < knots[i + 1]:
            raise ValueError("knots not strictly increasing")
    return knots, mass


def max_pl_error(f, knots, samples=200000):
    """Max-norm error of the piecewise-linear interpolant on a uniform probe grid."""
    err = 0.0
    panel = 0
    for s in range(samples + 1):
        x = knots[0] + (knots[-1] - knots[0]) * s / samples
        while panel + 1 < len(knots) - 1 and x > knots[panel + 1]:
            panel += 1
        a, b = knots[panel], knots[panel + 1]
        if b == a:
            continue
        t = (x - a) / (b - a)
        if t < 0:
            t = 0.0
        elif t > 1:
            t = 1.0
        approx = (1 - t) * f(a) + t * f(b)
        err = max(err, abs(f(x) - approx))
    return err


def uniform_knots(a, b, N):
    return [a + (b - a) * i / N for i in range(N + 1)]


# ---------------------------------------------------------------------------
# Drivers
# ---------------------------------------------------------------------------

def calibration():
    print("=" * 72)
    print("CALIBRATION: moment transform vs closed Pal_1 and C_2")
    print("=" * 72)
    # single edge
    pals = pal_up_to(2, [(0, 1, 1)], 4)
    assert pals[0] == [2], pals[0]
    assert pals[1] == [4], pals[1]
    c2 = c2_numerator(2, [(0, 1, 1)])
    assert div_1mx_pow(c2, 2) == pals[1]
    # triangle
    tri = [(0, 1, 1), (1, 2, 1), (2, 0, 1)]
    pals = pal_up_to(3, tri, 4)
    assert pals[0] == [3, 3], pals[0]
    assert pals[1] == [9, 18, 9], pals[1]
    assert div_1mx_pow(c2_numerator(3, tri), 2) == pals[1]
    # weighted triangle (1,1,5) — skeptic's calibration edge
    tri_w = [(0, 1, 1), (1, 2, 1), (2, 0, 5)]
    pals_w = pal_up_to(3, tri_w, 3)
    assert div_1mx_pow(c2_numerator(3, tri_w), 2) == pals_w[1]
    assert all(c > 0 for p in pals_w for c in p)
    # star K1,4 = chakana k=1
    star = [(0, i, 1) for i in range(1, 5)]
    pals = pal_up_to(5, star, 4)
    assert pals[0] == [5, 1, 1, 1], pals[0]
    # K4 regular: flat Pal_1, weak LC, not strict
    k4 = [(i, j, 1) for i in range(4) for j in range(i + 1, 4)]
    pals = pal_up_to(4, k4, 3)
    assert pals[0] == [4, 4, 4], pals[0]
    rep = lc_report(pals[0])
    assert rep["all_strict_pos"] and rep["weak_lc"] and not rep["strict_lc"]
    # disjoint union is extensive
    two = [(0, 1, 1), (2, 3, 1)]
    pals2 = pal_up_to(4, two, 3)
    one = pal_up_to(2, [(0, 1, 1)], 3)
    for n in range(3):
        assert pals2[n] == scale(one[n], 2), (n, pals2[n], one[n])
    # division sanity: (1-x)^3 = 1 - 3x + 3x^2 - x^3
    assert div_1mx_pow([1, -3, 3, -1], 3) == [1]
    print("  single edge Pal_1..4:", [poly_str(p) for p in pal_up_to(2, [(0, 1, 1)], 4)])
    print("  triangle Pal_1..3:", [poly_str(p) for p in pal_up_to(3, tri, 3)])
    star_pal = pal_up_to(5, star, 1)[0]
    print("  star=Chakana_1 Pal_1:", star_pal, "LC", lc_report(star_pal))
    print("  K4 Pal_1 [4,4,4]: strict_lc false (flat), weak_lc true")
    print("  (1,1,5)-triangle Pal_2 matches C_2/(1-x)^2; all coeffs > 0 through n=3")
    print("  disjoint union of two edges: Pal_n doubles (extensive)")
    print("CALIBRATION PASSED")


def ceque_arithmetic():
    print("\n" + "=" * 72)
    print("CEQUE TALLY (Cobo 1653 via Zuidema 1964 / Bauer 1998) — arithmetic only")
    print("=" * 72)
    # Huaca totals by suyu, as printed from Cobo's Relacion de las huacas.
    huaca = {
        "Chinchaysuyu": 85,
        "Antisuyu": 78,
        "Collasuyu": 85,
        "Cuntisuyu": 80,
    }
    ceque_cobo = {"Chinchaysuyu": 9, "Antisuyu": 9, "Collasuyu": 9, "Cuntisuyu": 15}
    # Zuidema's oft-cited 41 counts Cuntisuyu as 14 (Cu. 8 treated as one split line).
    ceque_zuidema_cuntisuyu = 14
    assert sum(huaca.values()) == 328
    assert sum(ceque_cobo.values()) == 42
    assert 9 + 9 + 9 + ceque_zuidema_cuntisuyu == 41
    # Rank buckets inside the three regular suyus (Bauer's condensation of Cobo):
    ranks = {
        "Chinchaysuyu": (33, 31, 21),  # collana, payan, cayao
        "Antisuyu": (25, 31, 22),
        "Collasuyu": (32, 26, 27),
    }
    for name, triple in ranks.items():
        assert sum(triple) == huaca[name]
    # Cuntisuyu is not three equal triads. Bauer's split of Cobo:
    # collana 18, payan 17, cayao 15, Cu.8 cayao/collana 15, Cu.1 Anahuarqui 15.
    cunti_parts = (18, 17, 15, 15, 15)
    assert sum(cunti_parts) == 80
    print(f"  huacas 85+78+85+80 = {sum(huaca.values())}")
    print(f"  ceques Cobo 9+9+9+15 = {sum(ceque_cobo.values())}; Zuidema 9+9+9+14 = 41")
    print(f"  rank triples (collana, payan, cayao) are UNEQUAL: {ranks}")
    print(f"  Cuntisuyu parts {cunti_parts} do not factor as 5 x identical C3 fibers")
    print("  uniform D4 x C3 product address is REFUTED by the attested counts")


def run_graphs():
    print("\n" + "=" * 72)
    print("CHAKANA L1-BALL AND AZTEC-DIAMOND GRAPHS")
    print("=" * 72)
    for k in (1, 2, 3):
        verts, edges = l1_ball_edges(k)
        n = len(verts)
        assert n == 2 * k * k + 2 * k + 1
        assert len(edges) == 4 * k * k, (k, len(edges))
        perim = 4 * n - 2 * len(edges)
        assert perim == 4 * (2 * k + 1)
        _, hist = degree_hist(n, edges)
        chi, mult = d4_character_l1(k)
        n_max = 5 if n <= 13 else 4
        print(f"\nChakana L1 ball k={k}: |V|={n} |E|={len(edges)} perimeter={perim}")
        print(f"  degree histogram {dict(sorted(hist.items()))}")
        print(f"  D4 geometric character (id,r2,r,axis,diag)={chi}")
        print(f"  permutation irreps {mult}")
        pals = pal_up_to(n, edges, n_max)
        for n_ord, pal in enumerate(pals, start=1):
            rep = lc_report(pal)
            print(
                f"  Pal_{n_ord}: deg={rep['deg']} min={rep['min']} "
                f"strict_pos={rep['all_strict_pos']} weak_lc={rep['weak_lc']} "
                f"strict_lc={rep['strict_lc']} first_break={rep['first_break']} "
                f"min_gap={rep['min_gap']}"
            )
            if n <= 5 or n_ord == 1:
                print(f"       coeffs {poly_str(pal)}")

    for n_az in (1, 2, 3):
        verts = aztec_vertices(n_az)
        edges = grid_edges(verts)
        n = len(verts)
        assert n == 2 * n_az * (n_az + 1), n
        _, hist = degree_hist(n, edges)
        chi, mult = d4_character_aztec(n_az)
        tilings = count_domino_tilings(verts)
        expect = 2 ** (n_az * (n_az + 1) // 2)
        print(f"\nAztec diamond order {n_az}: |V|={n} |E|={len(edges)} tilings={tilings} (formula {expect})")
        if tilings != expect:
            raise AssertionError((tilings, expect))
        print(f"  degree histogram {dict(sorted(hist.items()))}")
        print(f"  D4 geometric character {chi} irreps {mult}")
        n_max = 5 if n <= 12 else 3
        pals = pal_up_to(n, edges, n_max)
        for n_ord, pal in enumerate(pals, start=1):
            rep = lc_report(pal)
            print(
                f"  Pal_{n_ord}: deg={rep['deg']} min={rep['min']} "
                f"strict_pos={rep['all_strict_pos']} weak_lc={rep['weak_lc']} "
                f"strict_lc={rep['strict_lc']} first_break={rep['first_break']} "
                f"min_gap={rep['min_gap']}"
            )
            if n <= 4 or n_ord == 1:
                print(f"       coeffs {poly_str(pal)}")


def run_tupu():
    print("\n" + "=" * 72)
    print("TUPU: Radon-Nikodym / de Boor knots vs uniform Takebe stall")
    print("=" * 72)
    pi4 = math.pi / 4
    Ns = [4, 8, 16, 32, 64]
    uniform_vals = [trap_uniform_sqrt(N) for N in Ns]
    alg_vals = [trap_algebraic_sqrt(N) for N in Ns]
    Tu = romberg(uniform_vals)
    Ta = romberg(alg_vals)
    print("int_0^1 sqrt(1-x^2) dx = pi/4")
    print("Uniform trap + 4^k Richardson (Takebe zoyaku-jutsu):")
    for N, row in zip(Ns, Tu):
        print(f"  N={N:2d}: " + " ".join(f"{abs(v - pi4):.3e}" for v in row))
    print("Algebraic tupu x=1-u^2 (integrand 2 u^2 sqrt(2-u^2), C^infty) + same Richardson:")
    for N, row in zip(Ns, Ta):
        print(f"  N={N:2d}: " + " ".join(f"{abs(v - pi4):.3e}" for v in row))
    stall = abs(Tu[-1][-1] - pi4)
    alg_err = abs(Ta[-1][-1] - pi4)
    print(f"  uniform Richardson stall at N=64: {stall:.3e}")
    print(f"  algebraic tupu Richardson at N=64: {alg_err:.3e}")
    print(f"  reduction factor: {stall / max(alg_err, 1e-18):.3e}")

    def f_semi(x):
        return math.sqrt(max(0.0, 1.0 - x * x))

    def rho_k1(x):
        # |f'(x)| = |x| / sqrt(1-x^2). Integrable. k=1 reading of |f^{(k)}|^{1/k}.
        if x <= 0.0:
            return 0.0
        return x / math.sqrt(1.0 - x * x)

    def rho_k2(x):
        # |f''(x)|^{1/2} = (1-x^2)^{-3/4}. de Boor density for piecewise linears.
        return (1.0 - x * x) ** (-0.75)

    # Identity: on the quarter circle, |f'|-quantiles are the axis swap of the uniform
    # nodes, and the trapezoidal sum is invariant under that swap. Reduction is exactly 1.
    def _trap_circle(knots):
        s = 0.0
        for a, b in zip(knots, knots[1:]):
            fa = math.sqrt(max(0.0, 1.0 - a * a))
            fb = math.sqrt(max(0.0, 1.0 - b * b))
            s += 0.5 * (b - a) * (fa + fb)
        return s

    for N in (4, 16, 64):
        uni = [i / N for i in range(N + 1)]
        quant = [math.sqrt(1.0 - (1.0 - i / N) ** 2) for i in range(N + 1)]
        if abs(_trap_circle(uni) - _trap_circle(quant)) > 1e-12:
            raise AssertionError("circle |f'| trap identity failed")
    print("\nEqual-node trap on quantile knots (no Richardson; Richardson needs uniform h):")
    print("  (rho=|f'| reproduces the uniform trap on this arch: x<->y symmetry.)")
    for N in Ns:
        knots1, mass1 = equidistribute(rho_k1, 0.0, 1.0, N)
        knots2, mass2 = equidistribute(rho_k2, 0.0, 1.0, N)
        e1 = abs(trap_on_knots(f_semi, knots1) - pi4)
        e2 = abs(trap_on_knots(f_semi, knots2) - pi4)
        e_u = abs(uniform_vals[Ns.index(N)] - pi4)
        print(
            f"  N={N:2d}: uniform {e_u:.3e} | rho=|f'| {e1:.3e} "
            f"(x{e_u/e1:.2f}) | rho=|f''|^{{1/2}} {e2:.3e} (x{e_u/e2:.2f}) "
            f"mass1={mass1:.6f} mass2={mass2:.6f}"
        )

    print("\nPiecewise-linear max-norm error, uniform breakpoints vs de Boor rho=|f''|^{1/2}:")
    for N in (8, 16, 32, 64):
        ku = uniform_knots(0.0, 1.0, N)
        kd, _ = equidistribute(rho_k2, 0.0, 1.0, N)
        # stay off the exact endpoint singularity by evaluating f at knots; f(1)=0 is fine
        eu = max_pl_error(f_semi, ku)
        ed = max_pl_error(f_semi, kd)
        print(f"  N={N:2d}: uniform {eu:.3e} | tupu/de Boor {ed:.3e} | reduction {eu/ed:.2f}x")

    # Half-integer model profile in the same Sobolev class as the Takebe obstruction:
    # g(x) = (1-x)^{3/2}. g in C^1, g'' ~ (1-x)^{-1/2} not in L^infty.
    # This is a MODEL of the h^{3/2} barrier, not a claim about a specific Buckmaster profile.
    def g_holder(x):
        return (1.0 - x) ** 1.5

    def g_exact_int():
        return 0.4  # int_0^1 (1-x)^{3/2} dx = 2/5

    def rho_g(x):
        # g''(x) = (3/2)*(1/2)*(1-x)^{-1/2} = 0.75 (1-x)^{-1/2}
        # |g''|^{1/2} = sqrt(0.75) * (1-x)^{-1/4}
        return math.sqrt(0.75) * (1.0 - x) ** (-0.25)

    print("\nModel half-integer profile g=(1-x)^{3/2}, int=2/5. Trap error and PL max-norm:")
    for N in Ns:
        knots_u = uniform_knots(0.0, 1.0, N)
        knots_t, mass = equidistribute(rho_g, 0.0, 1.0, N)
        eu = abs(trap_on_knots(g_holder, knots_u) - g_exact_int())
        et = abs(trap_on_knots(g_holder, knots_t) - g_exact_int())
        pu = max_pl_error(g_holder, knots_u, samples=100000)
        pt = max_pl_error(g_holder, knots_t, samples=100000)
        print(
            f"  N={N:2d}: trap uniform {eu:.3e} tupu {et:.3e} (x{eu/et:.2f}) | "
            f"||interp||_inf uniform {pu:.3e} tupu {pt:.3e} (x{pu/pt:.2f})"
        )

    # Steep front: tanh layer. de Boor clusters knots where |f''| is large.
    eps = 0.05

    def shock(x):
        return math.tanh((x - 0.5) / eps)

    def rho_shock(x):
        z = (x - 0.5) / eps
        # f'' = d/dx [ sech^2(z) / eps ] = (1/eps) * 2 sech(z) * (-sech tanh) * z'
        #     = -2 / eps^2 * sech^2(z) * tanh(z)
        sech = 1.0 / math.cosh(z)
        val = abs(-2.0 / (eps * eps) * sech * sech * math.tanh(z))
        return math.sqrt(val)

    print(f"\nViscous-shock model tanh((x-0.5)/{eps}), PL max-norm, rho=|f''|^{{1/2}}:")
    for N in (8, 16, 32, 64):
        ku = uniform_knots(0.0, 1.0, N)
        kd, _ = equidistribute(rho_shock, 0.0, 1.0, N)
        eu = max_pl_error(shock, ku, samples=100000)
        ed = max_pl_error(shock, kd, samples=100000)
        # also the integral of the shock against its own antiderivative error via trap of (shock - 0),
        # exact int_0^1 tanh((x-0.5)/eps) dx = eps * log cosh((x-0.5)/eps) from 0 to 1
        exact = eps * (
            math.log(math.cosh(0.5 / eps)) - math.log(math.cosh(-0.5 / eps))
        )
        # cosh even, so exact integral is 0. Trap error is the interesting bias.
        tu = abs(trap_on_knots(shock, ku) - exact)
        td = abs(trap_on_knots(shock, kd) - exact)
        print(
            f"  N={N:2d}: ||interp|| uniform {eu:.3e} tupu {ed:.3e} (x{eu/max(ed,1e-30):.2f}) | "
            f"trap uniform {tu:.3e} tupu {td:.3e}"
        )

    # Historical operator, one numerical illustration: equal yield, unequal area.
    # Not a chronicle measurement. rho_coast / rho_puna = 10 => area ratio 10 at equal integral.
    print("\nEqual-yield partition illustration (operator, not a measured chronicle ratio):")
    # two parcels, rho = 1 on [0, a], rho = 0.1 on [a, 1], choose a so both integrals match.
    # int1 = 1 * a, int2 = 0.1 * (1-a), set equal: a = 0.1 (1-a) => a = 0.1/1.1
    a = 0.1 / 1.1
    i1 = 1.0 * a
    i2 = 0.1 * (1.0 - a)
    print(f"  rho=(1, 0.1), equal-integral cut a={a:.6f}, areas {a:.6f} and {1-a:.6f}, ratio {(1-a)/a:.4f}")
    print(f"  integrals {i1:.6e} and {i2:.6e}")


def main():
    calibration()
    ceque_arithmetic()
    run_graphs()
    run_tupu()


if __name__ == "__main__":
    main()
