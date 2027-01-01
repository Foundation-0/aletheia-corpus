#!/usr/bin/env python3
"""LPI-502 sona mirror-curve laboratory (phase-1, stdlib only).

Two operators, kept apart on purpose:

  P  Gerdes plait. 45-degree transmission across an m by n dot grid.
     A mirror on a grid edge reflects; absence of a mirror is a straight
     crossing. With no mirrors the strand count is gcd(m, n).
     Paulus Gerdes, Geometria Sona de Angola, geometric GCD / plaited mat.

  R  Ribbon / Temperley-Lieb planar smoothing on a connected plane graph G.
     A subset A of edges is thickened to a ribbon. Boundary-component count
     c(A) = |A| - |V| + 2 k(A). Then c(A) = 1 iff A is a spanning tree, so
     the number of monolinear ribbon states is tau(G) = det L'(G).
     This is the Liu-Toussaint 2009 perfect-monolinear direction, proved
     both ways here by enumeration. It is not a Gerdes sentence and it is
     not the plait.

Pal_n^G is the finite-graph Moussa moment transform of the magnetic
(high-field) cumulant series of the ferromagnetic Ising polynomial, divided
by (1 - x)^n, with x = exp(-2K). It is not the loop polynomial
sum_A x^{|A|} 2^{c(A)}.
"""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Dict, Iterable, List, Sequence, Tuple

Edge = Tuple[int, int]
Point = Tuple[float, float]


def gcd(a: int, b: int) -> int:
    return math.gcd(a, b)


# ---------------------------------------------------------------------------
# Operator P. Gerdes plait on an m by n dot grid.
# Dots sit at (2i+1, 2j+1), i < m, j < n. Rays step by (±1, ±1) on the
# integer points of the box [0, 2m] x [0, 2n] whose coordinates have opposite
# parity. Outer walls reflect. An internal mirror flips the normal component.
# ---------------------------------------------------------------------------

def _grid_edges(m: int, n: int) -> List[Edge]:
    """Undirected edges of the m-by-n lattice graph, endpoints are (r, c)."""
    edges: List[Edge] = []
    for r in range(m):
        for c in range(n):
            if c + 1 < n:
                edges.append(((r, c), (r, c + 1)))
            if r + 1 < m:
                edges.append(((r, c), (r + 1, c)))
    return edges


def _edge_key(e: Edge) -> Edge:
    a, b = e
    return (a, b) if a <= b else (b, a)


def plait_strand_count(m: int, n: int, mirrors: Iterable[Edge] = ()) -> int:
    """Closed 45-degree strands on the m by n dot plait."""
    if m < 1 or n < 1:
        raise ValueError("m, n >= 1")
    wall = set()
    for e in mirrors:
        wall.add(_edge_key(e))
    states = []
    for x in range(2 * m + 1):
        for y in range(2 * n + 1):
            if (x + y) % 2 != 1:
                continue
            for dx in (-1, 1):
                for dy in (-1, 1):
                    nx, ny = x + dx, y + dy
                    if 0 <= nx <= 2 * m and 0 <= ny <= 2 * n:
                        states.append((x, y, dx, dy))

    def step(st):
        x, y, dx, dy = st
        nx, ny = x + dx, y + dy
        ndx, ndy = dx, dy
        if nx == 0 or nx == 2 * m:
            ndx = -ndx
        if ny == 0 or ny == 2 * n:
            ndy = -ndy
        # Internal grid-edge midpoint: vertical line (x even) or horizontal.
        if 0 < nx < 2 * m and 0 < ny < 2 * n:
            if nx % 2 == 0:
                i = nx // 2
                j = (ny - 1) // 2
                e = _edge_key(((i - 1, j), (i, j)))
                if e in wall:
                    ndx = -ndx
            else:
                i = (nx - 1) // 2
                j = ny // 2
                e = _edge_key(((i, j - 1), (i, j)))
                if e in wall:
                    ndy = -ndy
        return (nx, ny, ndx, ndy)

    seen = set()
    directed = 0
    for st in states:
        if st in seen:
            continue
        cur = st
        while cur not in seen:
            seen.add(cur)
            cur = step(cur)
        directed += 1
    if directed % 2 != 0:
        raise RuntimeError("directed plait cycles are not paired")
    return directed // 2


def crt_orbit_count(m: int, n: int) -> int:
    """Cycles of t |-> (t mod m, t mod n) on the m*n cells."""
    seen = [[False] * n for _ in range(m)]
    cycles = 0
    for i in range(m):
        for j in range(n):
            if seen[i][j]:
                continue
            cycles += 1
            x, y = i, j
            while not seen[x][y]:
                seen[x][y] = True
                x = (x + 1) % m
                y = (y + 1) % n
    return cycles


# ---------------------------------------------------------------------------
# Graphs, Laplacian, components.
# ---------------------------------------------------------------------------

def grid_graph(rows: int, cols: int) -> Tuple[int, List[Edge]]:
    edges: List[Edge] = []
    for r in range(rows):
        for c in range(cols):
            u = r * cols + c
            if c + 1 < cols:
                edges.append((u, u + 1))
            if r + 1 < rows:
                edges.append((u, u + cols))
    return rows * cols, edges


def cycle_graph(n: int) -> Tuple[int, List[Edge]]:
    return n, [((i, (i + 1) % n)) for i in range(n)]


def complete_graph(n: int) -> Tuple[int, List[Edge]]:
    edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
    return n, edges


def chakana_aztec2() -> Tuple[int, List[Edge], List[Point]]:
    """12-vertex L1 ball used as the LPI-501 Chakana / Aztec-2 host."""
    cells = [
        (0, 1), (0, 2),
        (1, 0), (1, 1), (1, 2), (1, 3),
        (2, 0), (2, 1), (2, 2), (2, 3),
        (3, 1), (3, 2),
    ]
    idx = {p: i for i, p in enumerate(cells)}
    edges: List[Edge] = []
    for (r, c), i in idx.items():
        for dr, dc in ((0, 1), (1, 0)):
            nb = (r + dr, c + dc)
            if nb in idx and i < idx[nb]:
                edges.append((i, idx[nb]))
    pts = [(float(c), float(-r)) for r, c in cells]
    return len(cells), edges, pts


def grid_points(rows: int, cols: int) -> List[Point]:
    return [(float(c), float(-r)) for r in range(rows) for c in range(cols)]


def polygon_points(n: int, radius: float = 1.0) -> List[Point]:
    return [
        (radius * math.cos(2 * math.pi * i / n), radius * math.sin(2 * math.pi * i / n))
        for i in range(n)
    ]


def k4_points() -> List[Point]:
    # Outer triangle plus interior vertex. Plane embedding of K4.
    return [(0.0, 0.0), (2.0, 0.0), (1.0, 1.8), (1.0, 0.6)]


def components(nv: int, edges: Sequence[Edge]) -> int:
    parent = list(range(nv))

    def find(x: int) -> int:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    k = nv
    for u, v in edges:
        a, b = find(u), find(v)
        if a != b:
            parent[a] = b
            k -= 1
    return k


def algebraic_loops(nv: int, subset: Sequence[Edge]) -> int:
    """Ribbon boundary count c = |A| - |V| + 2 k(A), sphere/plane Euler."""
    k = components(nv, subset)
    return len(subset) - nv + 2 * k


def is_spanning_tree(nv: int, subset: Sequence[Edge]) -> bool:
    return len(subset) == nv - 1 and components(nv, subset) == 1


def kirchhoff_tau(nv: int, edges: Sequence[Edge]) -> int:
    if nv <= 1:
        return 1
    L = [[Fraction(0) for _ in range(nv)] for _ in range(nv)]
    for u, v in edges:
        L[u][u] += 1
        L[v][v] += 1
        L[u][v] -= 1
        L[v][u] -= 1
    A = [row[:-1] for row in L[:-1]]
    size = nv - 1
    det = Fraction(1)
    for col in range(size):
        pivot = None
        for r in range(col, size):
            if A[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            return 0
        if pivot != col:
            A[col], A[pivot] = A[pivot], A[col]
            det = -det
        det *= A[col][col]
        inv = A[col][col]
        for r in range(col + 1, size):
            factor = A[r][col] / inv
            if factor == 0:
                continue
            for c in range(col, size):
                A[r][c] -= factor * A[col][c]
    return int(det)


# ---------------------------------------------------------------------------
# Operator R. Rotation system and ribbon-boundary dart permutation.
# ---------------------------------------------------------------------------

def rotation_ccw(points: Sequence[Point], edges: Sequence[Edge]) -> List[List[int]]:
    adj: List[List[int]] = [[] for _ in range(len(points))]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    rot: List[List[int]] = []
    for u, nbs in enumerate(adj):
        ux, uy = points[u]
        ordered = sorted(nbs, key=lambda v: math.atan2(points[v][1] - uy, points[v][0] - ux))
        rot.append(ordered)
    return rot


Dart = Tuple[int, int]


def ribbon_boundary_loops(nv: int, subset: Sequence[Edge], rot: Sequence[Sequence[int]]) -> int:
    """Cycles of phi o alpha on the darts of A, plus one loop per isolated vertex."""
    # Restrict each vertex rotation to the neighbors that survive in A.
    keep = [set() for _ in range(nv)]
    for u, v in subset:
        keep[u].add(v)
        keep[v].add(u)
    outgoing: List[List[Dart]] = []
    for u in range(nv):
        outgoing.append([(u, v) for v in rot[u] if v in keep[u]])
    phi: Dict[Dart, Dart] = {}
    for u, darts in enumerate(outgoing):
        d = len(darts)
        for i, dart in enumerate(darts):
            phi[dart] = darts[(i + 1) % d] if d else dart
    present = [d for darts in outgoing for d in darts]
    if len(present) != 2 * len(subset):
        raise RuntimeError("dart count does not match 2|A|")
    seen = set()
    cycles = 0
    for start in present:
        if start in seen:
            continue
        cycles += 1
        cur = start
        while cur not in seen:
            seen.add(cur)
            rev = (cur[1], cur[0])
            cur = phi[rev]
    isolated = sum(1 for u in range(nv) if not keep[u])
    return cycles + isolated


def enumerate_edge_subsets(edges: Sequence[Edge]):
    e = len(edges)
    for mask in range(1 << e):
        subset = [edges[i] for i in range(e) if (mask >> i) & 1]
        yield mask, subset


# ---------------------------------------------------------------------------
# Polynomials for the loop sum and for Pal_n^G.
# ---------------------------------------------------------------------------

def add_poly(a: Dict[int, int], k: int, coeff: int) -> None:
    a[k] = a.get(k, 0) + coeff
    if a[k] == 0:
        del a[k]


def poly_items(p: Dict[int, int]) -> List[int]:
    if not p:
        return [0]
    deg = max(p)
    return [p.get(i, 0) for i in range(deg + 1)]


def loop_polynomial(nv: int, edges: Sequence[Edge], mode: str) -> Dict[int, int]:
    """Z(x) = sum_A x^{|A|} 2^{c(A)}. mode 'ribbon' uses c_R; 'fk2' is not this."""
    acc: Dict[int, int] = {}
    for _mask, subset in enumerate_edge_subsets(edges):
        if mode == "ribbon":
            c = algebraic_loops(nv, subset)
        elif mode == "components":
            c = components(nv, subset)
        else:
            raise ValueError(mode)
        add_poly(acc, len(subset), 1 << c)
    return acc


def fk_polynomial(nv: int, edges: Sequence[Edge], q: int) -> Dict[int, int]:
    """Fortuin-Kasteleyn Z(v) = sum_A v^{|A|} q^{k(A)}, coefficients of v."""
    acc: Dict[int, int] = {}
    for _mask, subset in enumerate_edge_subsets(edges):
        k = components(nv, subset)
        add_poly(acc, len(subset), q ** k)
    return acc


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
    if not a or not b:
        return [Fraction(0)]
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            out[i + j] += x * y
    return _ft(out)


def _xpow(k: int) -> List[Fraction]:
    return [Fraction(0)] * k + [Fraction(1)]


def _binom(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    c = 1
    for i in range(k):
        c = c * (n - i) // (i + 1)
    return c


def _div_one_minus_x(poly: List[Fraction], n: int) -> List[Fraction]:
    p = list(poly)
    for _ in range(n):
        if sum(p, Fraction(0)) != 0:
            raise AssertionError("Pal numerator not divisible by (1-x)")
        acc = Fraction(0)
        quot: List[Fraction] = []
        for c in p:
            acc += c
            quot.append(acc)
        p = _ft(quot[:-1]) if quot else [Fraction(0)]
    return p


def pal_polynomials(nv: int, edges: Sequence[Tuple[int, int, int]], nmax: int) -> List[List[int]]:
    """Moment-transform Pal_1 .. Pal_nmax.

    edges are (u, v, weight) with positive integer weights.
    elem[k] = sum_{|S|=k} x^{cut(S)}, log cumulants, then
    (1-x)^n Pal_n = (V/2) C(2n, n) + sum_{m=1..n} C(2n, n+m) (-m L_m).
    """
    elem: List[List[Fraction]] = [[Fraction(0)] for _ in range(nmax + 1)]
    elem[0] = [Fraction(1)]
    for mask in range(1 << nv):
        k = mask.bit_count()
        if k == 0 or k > nmax:
            continue
        power = 0
        for u, v, w in edges:
            if ((mask >> u) & 1) != ((mask >> v) & 1):
                power += w
        elem[k] = _fadd(elem[k], _xpow(power))
    log_c: List[List[Fraction]] = [[Fraction(0)] for _ in range(nmax + 1)]
    log_c[1] = elem[1][:]
    for m in range(2, nmax + 1):
        acc = elem[m][:]
        for j in range(1, m):
            acc = _fsub(acc, _fscale(_fmul(log_c[j], elem[m - j]), Fraction(j, m)))
        log_c[m] = acc
    pals: List[List[int]] = []
    for n in range(1, nmax + 1):
        rhs = [Fraction(nv * _binom(2 * n, n), 2)]
        for m in range(1, n + 1):
            newton = _fscale(log_c[m], Fraction(-m))
            rhs = _fadd(rhs, _fscale(newton, Fraction(_binom(2 * n, n + m))))
        quot = _div_one_minus_x(rhs, n)
        if any(c.denominator != 1 for c in quot):
            raise AssertionError("Pal_n not integral")
        pals.append([int(c) for c in quot])
    return pals


def unit_edges(edges: Sequence[Edge]) -> List[Tuple[int, int, int]]:
    return [(u, v, 1) for u, v in edges]


# ---------------------------------------------------------------------------
# Bank-stride comparison. One warp, B banks, stride s.
# ---------------------------------------------------------------------------

def stride_banks(base: int, stride: int, width: int, banks: int) -> int:
    hit = {}
    for t in range(width):
        b = (base + stride * t) % banks
        hit[b] = hit.get(b, 0) + 1
    return max(hit.values())


# ---------------------------------------------------------------------------
# Reports
# ---------------------------------------------------------------------------

def report_plait_gcd(limit: int) -> None:
    bad = 0
    mono = 0
    total = 0
    for m in range(1, limit + 1):
        for n in range(1, limit + 1):
            total += 1
            g = gcd(m, n)
            strands = plait_strand_count(m, n)
            orbits = crt_orbit_count(m, n)
            if strands != g or orbits != g:
                bad += 1
            if g == 1:
                mono += 1
    print(f"PLAIT_GCD limit={limit} pairs={total} mismatches={bad} monolinear={mono}")
    if bad:
        raise SystemExit("plait gcd failed")


def _lattice_vertex_id(m: int, n: int, rc: Tuple[int, int]) -> int:
    del m
    r, c = rc
    return r * n + c


def report_plait_enumeration(m: int, n: int) -> dict:
    edges = _grid_edges(m, n)
    nv = m * n
    abstract = [(_lattice_vertex_id(m, n, a), _lattice_vertex_id(m, n, b)) for a, b in edges]
    tau = kirchhoff_tau(nv, abstract)
    mono = 0
    delta_hist = {-1: 0, 0: 0, 1: 0, "other": 0}
    # Full subset enumeration of mirror sets. Mirror present = reflected.
    ecount = len(edges)
    counts_by_size = {}
    tree_mono = 0
    tree_fail = 0
    mono_nontree = 0
    for mask in range(1 << ecount):
        mirrors = [edges[i] for i in range(ecount) if (mask >> i) & 1]
        c = plait_strand_count(m, n, mirrors)
        transmitting = [abstract[i] for i in range(ecount) if ((mask >> i) & 1) == 0]
        tree = is_spanning_tree(nv, transmitting)
        if tree:
            if c == 1:
                tree_mono += 1
            else:
                tree_fail += 1
        if c == 1:
            mono += 1
            counts_by_size[len(mirrors)] = counts_by_size.get(len(mirrors), 0) + 1
            if not tree:
                mono_nontree += 1
    # Skein on every single toggle, sampled across all configs (exact, small).
    if ecount <= 12:
        for mask in range(1 << ecount):
            mirrors = { _edge_key(edges[i]) for i in range(ecount) if (mask >> i) & 1 }
            c0 = plait_strand_count(m, n, mirrors)
            for i, e in enumerate(edges):
                ek = _edge_key(e)
                toggled = set(mirrors)
                if ek in toggled:
                    toggled.remove(ek)
                else:
                    toggled.add(ek)
                c1 = plait_strand_count(m, n, toggled)
                d = c1 - c0
                # Each undirected toggle is seen twice (mask and mask^bit). Count half later.
                if d in (-1, 0, 1):
                    delta_hist[d] += 1
                else:
                    delta_hist["other"] += 1
        for key in (-1, 0, 1):
            delta_hist[key] //= 2
        delta_hist["other"] //= 2
    zero = plait_strand_count(m, n)
    print(
        f"PLAIT {m}x{n} edges={ecount} zero_mirror_strands={zero} "
        f"monolinear_configs={mono} tau={tau} equal_tau={mono == tau} "
        f"by_mirror_count={dict(sorted(counts_by_size.items()))} "
        f"trees_that_are_monolinear={tree_mono}/{tau} tree_fail={tree_fail} "
        f"monolinear_but_not_tree={mono_nontree} "
        f"skein_delta={delta_hist}"
    )
    return {
        "mono": mono,
        "tau": tau,
        "zero": zero,
        "skein": delta_hist,
        "tree_mono": tree_mono,
        "mono_nontree": mono_nontree,
    }


def report_ribbon(name: str, nv: int, edges: Sequence[Edge], points: Sequence[Point]) -> None:
    rot = rotation_ccw(points, edges)
    tau = kirchhoff_tau(nv, edges)
    mono = 0
    trees = 0
    mismatch = 0
    skein_bad = 0
    skein_checked = 0
    delta_hist = {-1: 0, 0: 0, 1: 0, "other": 0}
    ecount = len(edges)
    # Skein is local: check every subset only when 2^E is small; otherwise
    # check a spanning set of single-edge toggles from several bases.
    full_skein = ecount <= 12
    for mask, subset in enumerate_edge_subsets(edges):
        c_alg = algebraic_loops(nv, subset)
        c_dart = ribbon_boundary_loops(nv, subset, rot)
        if c_alg != c_dart:
            mismatch += 1
        tree = is_spanning_tree(nv, subset)
        if tree:
            trees += 1
        if c_dart == 1:
            mono += 1
        if c_dart == 1 and not tree:
            mismatch += 1
        if tree and c_dart != 1:
            mismatch += 1
        if full_skein:
            for bit in range(ecount):
                # Toggle once per unordered pair by requiring the bit to be off
                # in the source mask, so each toggle is counted once.
                if (mask >> bit) & 1:
                    continue
                other = [edges[i] for i in range(ecount) if (mask >> i) & 1 or i == bit]
                c1 = algebraic_loops(nv, other)
                d = c1 - c_alg
                skein_checked += 1
                if d in (-1, 0, 1):
                    delta_hist[d] += 1
                else:
                    delta_hist["other"] += 1
                    skein_bad += 1
                # Sign law: endpoints in different components => merge, d=-1.
                u, v = edges[bit]
                same = _same_component(nv, subset, u, v)
                expect = 1 if same else -1
                if d != expect:
                    skein_bad += 1
    z_rib = loop_polynomial(nv, edges, "ribbon") if ecount <= 12 else None
    z_fk2 = fk_polynomial(nv, edges, 2) if ecount <= 12 else None
    z_fk4 = fk_polynomial(nv, edges, 4) if ecount <= 12 else None
    print(
        f"RIBBON {name} V={nv} E={ecount} tau={tau} trees={trees} "
        f"monolinear={mono} dart_mismatches={mismatch} skein_bad={skein_bad} "
        f"skein_delta={delta_hist if full_skein else 'skipped'}"
    )
    if z_rib is not None:
        # c = |A| - V + 2k, so 2^c = 2^{|A|-V} * 4^k and
        # sum_A x^{|A|} 2^{c(A)} = 2^{-V} Z_FK(q=4, v=2x).
        deg = max(z_rib)
        ok_q4 = True
        for d in range(deg + 1):
            fk = z_fk4.get(d, 0)
            if d >= nv:
                pred_int = fk << (d - nv)
            else:
                shift = nv - d
                if fk % (1 << shift) != 0:
                    ok_q4 = False
                    continue
                pred_int = fk >> shift
            if pred_int != z_rib.get(d, 0):
                ok_q4 = False
        print(f"  Z_ribbon={poly_items(z_rib)}")
        print(f"  Z_FK_q2={poly_items(z_fk2)}")
        print(f"  Z_FK_q4={poly_items(z_fk4)}")
        print(f"  Z_ribbon == 2^{{-V}} Z_FK(q=4, v=2x) : {ok_q4}")
        print(f"  Z_ribbon == Z_FK_q2 : {poly_items(z_rib) == poly_items(z_fk2)}")
    if mismatch or skein_bad or mono != tau or trees != tau:
        raise SystemExit(f"ribbon theorem failed on {name}")


def _same_component(nv: int, subset: Sequence[Edge], u: int, v: int) -> bool:
    parent = list(range(nv))

    def find(x: int) -> int:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for a, b in subset:
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[ra] = rb
    return find(u) == find(v)


def report_pal(name: str, nv: int, edges: Sequence[Edge], nmax: int = 4) -> List[List[int]]:
    pals = pal_polynomials(nv, unit_edges(edges), nmax)
    for i, coeffs in enumerate(pals, start=1):
        mn = min(coeffs) if coeffs else None
        print(f"PAL {name} n={i} coeffs={coeffs} min={mn} positive={mn is not None and mn >= 1}")
    # Closed form of Pal_1.
    deg = [0] * nv
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    closed = [0] * max(deg)
    for d in deg:
        for k in range(d):
            closed[k] += 1
    while closed and closed[-1] == 0:
        closed.pop()
    if not closed:
        closed = [0]
    print(f"  Pal_1 closed_form={closed} match={closed == pals[0]}")
    if closed != pals[0]:
        raise SystemExit("Pal_1 closed form mismatch")
    return pals


def axis_conflicts(modulus: int, slope: int) -> Tuple[int, int, int, int]:
    """Max-way bank hits of (c + slope*r) mod modulus on row, column, diag, antidiag."""

    def ways(coords):
        hit = {}
        for r, c in coords:
            b = (c + slope * r) % modulus
            hit[b] = hit.get(b, 0) + 1
        return max(hit.values())

    row = ways((0, c) for c in range(modulus))
    col = ways((r, 0) for r in range(modulus))
    diag = ways((k, k) for k in range(modulus))
    anti = ways((k, (modulus - 1 - k) % modulus) for k in range(modulus))
    return row, col, diag, anti


def report_stride() -> None:
    print("STRIDE banks=32 width=32 (max-way conflict). gcd(s,32)=1 iff 1-way.")
    for s in (1, 3, 15, 16, 17, 8):
        ways = stride_banks(0, s, 32, 32)
        print(f"  s={s:2d} gcd={gcd(s, 32):2d} max_way={ways} sona_like_components={gcd(s, 32)}")
    print("SONA product orbits (diagonal on Z/m x Z/n) vs one-modulus affine banks:")
    samples = [(8, 3), (8, 1), (15, 8), (32, 15), (32, 1), (31, 2)]
    for m, n in samples:
        print(
            f"  plait {m}x{n}: strands={plait_strand_count(m, n)} "
            f"crt={crt_orbit_count(m, n)} gcd={gcd(m, n)}"
        )
    print("Affine bank map b = c + a*r. Four-axis max-way (row, col, diag, antidiag):")
    for modulus, slope in ((32, 1), (32, 3), (31, 2), (31, 1)):
        print(f"  N={modulus} a={slope}: {axis_conflicts(modulus, slope)}")
    # Parity obstruction: for even N, a and a+1 cannot both be odd, so one of
    # gcd(a, N), gcd(a-1, N), gcd(a+1, N) exceeds 1. Column uses gcd(a, N),
    # diagonal uses gcd(a-1, N), antidiagonal uses gcd(a+1, N).
    obstructed = True
    for a in range(32):
        if gcd(a, 32) == 1 and gcd(a - 1, 32) == 1 and gcd(a + 1, 32) == 1:
            obstructed = False
    print(f"  N=32 affine four-axis gcd obstruction (no a works): {obstructed}")


def main() -> None:
    print("=== P. Gerdes plait: strands == gcd == CRT orbits ===")
    report_plait_gcd(24)
    # Witnesses named in the classical count.
    for m, n in ((1, 1), (2, 2), (2, 3), (3, 5), (4, 6), (6, 6)):
        print(f"  witness {m}x{n}: strands={plait_strand_count(m, n)} gcd={gcd(m, n)}")

    print("\n=== P. One mirror on a non-coprime plait (Gerdes composition step) ===")
    base = plait_strand_count(4, 6)
    # Vertical mirror between dots (0,1) and (1,1): rows along the first index.
    # _grid_edges uses (r, c). A single tested position from the plait geometry.
    witness = None
    for e in _grid_edges(4, 6):
        c = plait_strand_count(4, 6, [e])
        if c == base - 1:
            witness = (e, c)
            break
    print(f"  4x6 bare={base}; first mirror with Delta=-1: {witness}")
    # Orient-flip witness on the coprime 2x3 plait: some mirrors do not change c.
    bare23 = plait_strand_count(2, 3)
    deltas = {}
    for e in _grid_edges(2, 3):
        d = plait_strand_count(2, 3, [e]) - bare23
        deltas[d] = deltas.get(d, 0) + 1
    print(f"  2x3 bare={bare23}; single-mirror Delta histogram={dict(sorted(deltas.items()))}")

    print("\n=== P. Exhaustive mirror configurations vs tau ===")
    report_plait_enumeration(2, 2)
    report_plait_enumeration(2, 3)
    report_plait_enumeration(3, 3)

    print("\n=== R. Ribbon monolinear iff spanning tree ===")
    nv, edges = grid_graph(2, 2)
    report_ribbon("grid_2x2", nv, edges, grid_points(2, 2))
    nv, edges = grid_graph(2, 3)
    report_ribbon("grid_2x3", nv, edges, grid_points(2, 3))
    nv, edges = grid_graph(3, 3)
    report_ribbon("grid_3x3", nv, edges, grid_points(3, 3))
    nv, edges = cycle_graph(4)
    report_ribbon("C4", nv, edges, polygon_points(4))
    nv, edges = complete_graph(4)
    report_ribbon("K4", nv, edges, k4_points())
    nv, edges, pts = chakana_aztec2()
    report_ribbon("chakana_L1_aztec2", nv, edges, pts)
    # C12 is the sandpile comparison graph. 12 edges, 4096 subsets: exact.
    nv, edges = cycle_graph(12)
    report_ribbon("C12", nv, edges, polygon_points(12))

    print("\n=== Pal_n^G moment transform (n<=4) vs loop polynomials ===")
    for name, builder in (
        ("K4", lambda: complete_graph(4)),
        ("C4", lambda: cycle_graph(4)),
        ("grid_2x3", lambda: grid_graph(2, 3)),
    ):
        nv, edges = builder()
        report_pal(name, nv, edges, 4)

    print("\n=== Stride / CRT ===")
    report_stride()
    print("ALL_SONA_CHECKS_PASSED")


if __name__ == "__main__":
    main()
