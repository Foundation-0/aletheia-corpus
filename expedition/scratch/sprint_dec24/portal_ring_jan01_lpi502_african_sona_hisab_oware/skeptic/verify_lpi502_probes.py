#!/usr/bin/env python3
"""Independent Law-5 probes for LPI-502. Stdlib only.

Does not import or copy the neon laboratory. Geometric sona tracing,
Laplacian minors, affine-bank search, Bahire Hasab residues, and
Tchoukaillon reversal are each written from the stated identities.
"""

from __future__ import annotations

import math
from collections import Counter
from fractions import Fraction


# ---------------------------------------------------------------------------
# Sona billiard. Dots are an m by n array. Box is [0, 2n] x [0, 2m].
# An OPEN grid-edge is a gap with no mirror (the ray goes straight).
# A CLOSED grid-edge is a mirror (the normal component of velocity flips).
# ---------------------------------------------------------------------------

def _grid_edges(m: int, n: int):
    edges = []
    for r in range(m):
        for c in range(n - 1):
            edges.append(("H", r, c))  # dots (r,c)--(r,c+1); mirror is vertical
    for r in range(m - 1):
        for c in range(n):
            edges.append(("V", r, c))  # dots (r,c)--(r+1,c); mirror is horizontal
    return edges


def sona_components(m: int, n: int, open_edges, walls_are_open: bool = False) -> int:
    """Undirected loop count of the 45-degree mirror curve.

    open_edges contains ("H", r, c) or ("V", r, c) labels.
    If walls_are_open is False, a label in the set means NO mirror.
    If walls_are_open is True, a label in the set means MIRROR.
    """
    width, height = 2 * n, 2 * m
    open_set = set(open_edges)

    def is_mirror(kind, r, c) -> bool:
        present = (kind, r, c) in open_set
        return present if walls_are_open else (not present)

    states = []
    for x in range(0, width + 1):
        for y in range(0, height + 1):
            if x % 2 == 0 and y % 2 == 1:
                for dx in (-1, 1):
                    if not (0 <= x + dx <= width):
                        continue
                    for dy in (-1, 1):
                        if 0 <= y + dy <= height:
                            states.append((x, y, dx, dy))
            elif x % 2 == 1 and y % 2 == 0:
                for dy in (-1, 1):
                    if not (0 <= y + dy <= height):
                        continue
                    for dx in (-1, 1):
                        if 0 <= x + dx <= width:
                            states.append((x, y, dx, dy))

    def step(st):
        x, y, dx, dy = st
        nx, ny = x + dx, y + dy
        ndx, ndy = dx, dy
        if nx % 2 == 0:
            if nx == 0 or nx == width:
                ndx = -ndx
            else:
                c = nx // 2 - 1
                r = (ny - 1) // 2
                if is_mirror("H", r, c):
                    ndx = -ndx
        else:
            if ny == 0 or ny == height:
                ndy = -ndy
            else:
                r = ny // 2 - 1
                c = (nx - 1) // 2
                if is_mirror("V", r, c):
                    ndy = -ndy
        return (nx, ny, ndx, ndy)

    seen = set()
    directed = 0
    for st in states:
        if st in seen:
            continue
        cur = st
        guard = 0
        while cur not in seen:
            seen.add(cur)
            cur = step(cur)
            guard += 1
            if guard > len(states) + 2:
                raise RuntimeError(f"ray failed to cycle on {m}x{n}")
        directed += 1
    if directed % 2 != 0:
        raise RuntimeError(f"odd directed cycles on {m}x{n}: {directed}")
    if len(seen) != len(states):
        raise RuntimeError("state leak")
    return directed // 2


def laplacian_tree_count(m: int, n: int) -> int:
    """tau(G) = det of a reduced Laplacian, exact over Q."""
    nvert = m * n
    L = [[Fraction(0) for _ in range(nvert)] for _ in range(nvert)]

    def vid(r, c):
        return r * n + c

    for r in range(m):
        for c in range(n):
            u = vid(r, c)
            for dr, dc in ((0, 1), (1, 0)):
                rr, cc = r + dr, c + dc
                if rr < m and cc < n:
                    v = vid(rr, cc)
                    L[u][u] += 1
                    L[v][v] += 1
                    L[u][v] -= 1
                    L[v][u] -= 1
    size = nvert - 1
    A = [row[:size] for row in L[:size]]
    det = Fraction(1)
    for col in range(size):
        pivot = next(r for r in range(col, size) if A[r][col] != 0)
        if pivot != col:
            A[col], A[pivot] = A[pivot], A[col]
            det = -det
        det *= A[col][col]
        inv = 1 / A[col][col]
        for r in range(col + 1, size):
            factor = A[r][col] * inv
            if factor == 0:
                continue
            for c in range(col, size):
                A[r][c] -= factor * A[col][c]
    return int(det)


def laplacian_tree_count_float(m: int, n: int) -> float:
    """Product of path-Laplacian eigenvalues of the grid, divided by |V|."""
    def path_eigs(nv):
        return [2 - 2 * math.cos(math.pi * k / nv) for k in range(nv)]

    ev = []
    for a in path_eigs(m):
        for b in path_eigs(n):
            ev.append(a + b)
    ev.remove(min(ev))  # the zero eigenvalue
    prod = 1.0
    for lam in ev:
        prod *= lam
    return prod / (m * n)


def is_spanning_tree(m: int, n: int, edges) -> bool:
    nvert = m * n
    if len(edges) != nvert - 1:
        return False
    parent = list(range(nvert))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def unite(a, b):
        ra, rb = find(a), find(b)
        if ra == rb:
            return False
        parent[rb] = ra
        return True

    for kind, r, c in edges:
        if kind == "H":
            u, v = r * n + c, r * n + (c + 1)
        else:
            u, v = r * n + c, (r + 1) * n + c
        if not unite(u, v):
            return False
    return True


def component_nullity(m: int, n: int, edges):
    nvert = m * n
    parent = list(range(nvert))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    comps = nvert
    for kind, r, c in edges:
        if kind == "H":
            u, v = r * n + c, r * n + (c + 1)
        else:
            u, v = r * n + c, (r + 1) * n + c
        ru, rv = find(u), find(v)
        if ru != rv:
            parent[rv] = ru
            comps -= 1
    nullity = len(edges) - nvert + comps
    return comps, nullity


def probe_sona():
    print("=" * 72)
    print("PROBE A  sona billiard vs gcd, spanning trees, FK component count")
    gcd_fail = []
    for m in range(1, 11):
        for n in range(1, 11):
            edges = _grid_edges(m, n)
            got = sona_components(m, n, edges, walls_are_open=False)
            expect = math.gcd(m, n)
            if got != expect:
                gcd_fail.append((m, n, got, expect))
    print(f"zero mirrors, 1..10 x 1..10: failures={len(gcd_fail)} {gcd_fail[:6]}")

    # Skein: one mirror inserted into the empty-mirror picture changes c by ±1.
    skein_bad = 0
    skein_n = 0
    for m, n in ((2, 3), (3, 3), (3, 4), (4, 4), (2, 5), (5, 5)):
        edges = _grid_edges(m, n)
        base = sona_components(m, n, edges, False)
        for i in range(len(edges)):
            dropped = edges[:i] + edges[i + 1 :]
            c1 = sona_components(m, n, dropped, False)
            skein_n += 1
            if abs(c1 - base) != 1:
                skein_bad += 1
    print(f"single-mirror skein |Δc|=1 on six grids: bad={skein_bad}/{skein_n}")

    edges23 = _grid_edges(2, 3)
    c23 = sona_components(2, 3, edges23, False)
    print(
        f"counterexample to monolinear iff tree: 2x3 with every edge open "
        f"has c={c23} and is_tree={is_spanning_tree(2, 3, edges23)} "
        f"(|E|={len(edges23)}, |V|=6)"
    )

    print("exhaustive open-edge subsets (PASS = label means no mirror):")
    for m, n in ((2, 2), (2, 3), (2, 4), (3, 3), (3, 4)):
        edges = _grid_edges(m, n)
        tau = laplacian_tree_count(m, n)
        tau_f = laplacian_tree_count_float(m, n)
        mono = trees = mono_and_tree = 0
        formula_bad = 0
        c_equals_k = 0
        total = 1 << len(edges)
        for mask in range(total):
            subset = [edges[i] for i in range(len(edges)) if (mask >> i) & 1]
            c = sona_components(m, n, subset, False)
            k, nu = component_nullity(m, n, subset)
            if c != k + nu:
                formula_bad += 1
            if c == k:
                c_equals_k += 1
            is_tree = is_spanning_tree(m, n, subset)
            if c == 1:
                mono += 1
            if is_tree:
                trees += 1
            if c == 1 and is_tree:
                mono_and_tree += 1
        print(
            f"  {m}x{n} edges={len(edges)} configs={total} "
            f"tau_exact={tau} tau_float={tau_f:.4f} trees={trees} "
            f"c=1 count={mono} intersection={mono_and_tree} "
            f"c==k+nullity failures={formula_bad} c==k count={c_equals_k}"
        )

    # Opposite encoding, same grids, cardinality only plus intersection.
    print("opposite encoding (label means MIRROR), c=1 vs spanning trees of the COMPLEMENT open set and of the mirror set:")
    for m, n in ((2, 2), (2, 3), (3, 3)):
        edges = _grid_edges(m, n)
        hit_mirror_set = hit_complement = mono = 0
        trees_mirror = 0
        total = 1 << len(edges)
        for mask in range(total):
            mirror_set = [edges[i] for i in range(len(edges)) if (mask >> i) & 1]
            open_set = [edges[i] for i in range(len(edges)) if not ((mask >> i) & 1)]
            c = sona_components(m, n, mirror_set, True)
            if c == 1:
                mono += 1
                if is_spanning_tree(m, n, mirror_set):
                    hit_mirror_set += 1
                if is_spanning_tree(m, n, open_set):
                    hit_complement += 1
            if is_spanning_tree(m, n, mirror_set):
                trees_mirror += 1
        print(
            f"  {m}x{n} c=1 {mono} trees(mirror-set)={trees_mirror} "
            f"c=1 AND mirror-set tree={hit_mirror_set} "
            f"c=1 AND open-complement tree={hit_complement}"
        )

    # FK random-cluster exponent is k(A), not the sona loop count.
    print("FK q=2 polynomial vs sona 2^c polynomial on the 2x3 grid (x marks |open|):")
    m, n = 2, 3
    edges = _grid_edges(m, n)
    fk = Counter()
    sona_poly = Counter()
    for mask in range(1 << len(edges)):
        subset = [edges[i] for i in range(len(edges)) if (mask >> i) & 1]
        c = sona_components(m, n, subset, False)
        k, _nu = component_nullity(m, n, subset)
        fk[len(subset)] += 2 ** k
        sona_poly[len(subset)] += 2 ** c
    degs = range(len(edges) + 1)
    print("  deg ", " ".join(f"{d:6d}" for d in degs))
    print("  FK  ", " ".join(f"{fk[d]:6d}" for d in degs))
    print("  sona", " ".join(f"{sona_poly[d]:6d}" for d in degs))
    print(f"  polynomials equal: {fk == sona_poly}")


# ---------------------------------------------------------------------------
# Affine awfaq walks and 32-bank swizzle.
# ---------------------------------------------------------------------------

def walk_cells(n, a, b, u, v):
    seen = {}
    for t in range(n * n):
        r = (a * t + u * (t // n)) % n
        c = (b * t + v * (t // n)) % n
        if (r, c) in seen:
            return None
        seen[(r, c)] = t + 1
    return seen


def gcd_cond(n, a, b, u, v) -> bool:
    return (
        math.gcd(a, n) == 1
        and math.gcd(b, n) == 1
        and math.gcd(a * v - b * u, n) == 1
    )


def is_magic(n, seen) -> bool:
    target = n * (n * n + 1) // 2
    rows = [0] * n
    cols = [0] * n
    diag = anti = 0
    for (r, c), val in seen.items():
        rows[r] += val
        cols[c] += val
        if r == c:
            diag += val
        if r + c == n - 1:
            anti += val
    return (
        all(s == target for s in rows)
        and all(s == target for s in cols)
        and diag == target
        and anti == target
    )


def diag_balanced(n, seen) -> bool:
    target = n * (n * n + 1) // 2
    diag = anti = 0
    for (r, c), val in seen.items():
        if r == c:
            diag += val
        if r + c == n - 1:
            anti += val
    return diag == target and anti == target


def axis_ways(n, a, b):
    """Max threads sharing a bank along row, column, main diag, anti diag."""

    def ways(coords):
        cnt = Counter((a * r + b * c) % n for r, c in coords)
        return max(cnt.values())

    row = ways([(0, c) for c in range(n)])
    col = ways([(r, 0) for r in range(n)])
    diag = ways([(k, k) for k in range(n)])
    anti = ways([(k, (n - 1 - k) % n) for k in range(n)])
    return row, col, diag, anti


def probe_hisab():
    print("=" * 72)
    print("PROBE B  affine walks, bank conflicts, Bahire Hasab")
    for n in (5, 7, 8, 9, 15):
        bij_fail = cond_fail = both = 0
        det_fail = 0
        magic_and_cond = magic_not_cond = cond_not_magic = 0
        diag_iff_fail = 0
        tested = 0
        shown = False
        for a in range(n):
            for b in range(n):
                for u in range(n):
                    for v in range(n):
                        tested += 1
                        seen = walk_cells(n, a, b, u, v)
                        bij = seen is not None
                        cond = gcd_cond(n, a, b, u, v)
                        det_ok = math.gcd(a * v - b * u, n) == 1
                        if bij != det_ok:
                            det_fail += 1
                        if bij != cond:
                            if bij and not cond:
                                bij_fail += 1
                            else:
                                cond_fail += 1
                        else:
                            both += 1
                        if bij:
                            magic = is_magic(n, seen)
                            if magic and cond:
                                magic_and_cond += 1
                            elif magic and not cond:
                                magic_not_cond += 1
                            elif cond and not magic:
                                cond_not_magic += 1
                                if not shown:
                                    shown = True
                                    print(
                                        f"    sum-balance failure n={n} "
                                        f"(a,b,u,v)=({a},{b},{u},{v}) "
                                        f"det={a*v - b*u}"
                                    )
                            diag_ok = diag_balanced(n, seen)
                            diag_cond = math.gcd(a + b, n) == 1 and math.gcd(abs(a - b), n) == 1
                            if diag_ok != diag_cond:
                                diag_iff_fail += 1
        print(
            f"  n={n} tested={tested} brief3gcd<=>bij {both}/{tested} "
            f"bij_without_3gcd={bij_fail} 3gcd_without_bij={cond_fail} "
            f"det_iff_failures={det_fail} "
            f"magic&3gcd={magic_and_cond} 3gcd_not_magic={cond_not_magic} "
            f"diag_iff_failures_among_bijections={diag_iff_fail}"
        )

    print("32-bank affine bank=a*r+b*c and XOR, worst axis over (row,col,diag,anti):")
    best = None
    n4 = 0
    winners = []
    for a in range(32):
        for b in range(32):
            ways = axis_ways(32, a, b)
            worst = max(ways)
            if best is None or worst < best[0]:
                best = (worst, a, b, ways)
                winners = [(a, b, ways)]
            elif worst == best[0]:
                winners.append((a, b, ways))
            if ways == (1, 1, 1, 1):
                n4 += 1
    print(f"  4-axis 1-way affine maps mod 32: {n4}")
    print(f"  best worst-axis={best[0]} example a={best[1]} b={best[2]} ways={best[3]} multiplicity={len(winners)}")
    xor_ways = []
    for name, fn in (
        ("xor", lambda r, c: r ^ c),
        ("r+c", lambda r, c: r + c),
        ("c+3r", lambda r, c: c + 3 * r),
        ("pad33", lambda r, c: (r * 33 + c) % 32),
    ):
        def ways_of(fn=fn):
            def ways(coords):
                cnt = Counter(fn(r, c) % 32 for r, c in coords)
                return max(cnt.values())

            return (
                ways([(0, c) for c in range(32)]),
                ways([(r, 0) for r in range(32)]),
                ways([(k, k) for k in range(32)]),
                ways([(k, 31 - k) for k in range(32)]),
            )

        print(f"  {name:6s} {ways_of()}")

    for p in (3, 5, 17, 31):
        hit = [(a, b) for a in range(p) for b in range(p) if axis_ways(p, a, b) == (1, 1, 1, 1)]
        print(f"  prime p={p} 4-axis 1-way pairs: {len(hit)} example={hit[:3]}")

    # Storage bijection gcd(det, n)=1 is not the bank condition.
    n = 32
    det_ok = 0
    det_ok_and_4axis = 0
    # Sample the linear address map (r,c) -> (r, a*r+b*c): matrix [[1,0],[a,b]], det=b.
    for a in range(n):
        for b in range(n):
            if math.gcd(b, n) == 1:
                det_ok += 1
                if axis_ways(n, a, b) == (1, 1, 1, 1):
                    det_ok_and_4axis += 1
    print(
        f"  maps (r,c)->(r, a*r+b*c) with gcd(det,32)=1: {det_ok}; "
        f"of those, 4-axis 1-way: {det_ok_and_4axis}"
    )

    print("Bahire Hasab residues:")
    sums = sorted({((11 * w) % 30 + (19 * w) % 30) for w in range(19)})
    cong = all(s % 30 == 0 for s in sums)
    print(f"  Abekte+Metqi raw sums over w=0..18: {sums}; all ≡0 mod 30: {cong}")
    print(f"  11+19={11+19}; 19*28={19*28}; gcd(19,28)={math.gcd(19,28)}")
    print(
        f"  gcd(28,30)={math.gcd(28,30)} gcd(28,7)={math.gcd(28,7)} "
        f"lcm(19,28,30,7)={math.lcm(19, 28, 30, 7)} "
        f"product={19*28*30*7}"
    )
    # Abekte is a function of Wenber alone, so the mod-30 coordinate is not free.
    pairs = {((w % 19), (11 * (w % 19)) % 30) for w in range(19 * 30)}
    print(f"  distinct (wenber, abekte) over a 19*30 window: {len(pairs)} (free CRT would be {19*30})")


# ---------------------------------------------------------------------------
# Tchoukaillon / Ayo operators / chip-firing / box-ball.
# ---------------------------------------------------------------------------

A002491_PREFIX = [
    1, 2, 4, 6, 10, 12, 18, 22, 30, 34, 42, 48, 58, 60, 78, 82, 102, 108,
    118, 132, 150, 154, 174, 192, 210, 214, 240, 258, 274, 282, 322, 330,
    360, 372, 402, 418, 442, 454, 498, 510, 540, 570, 612, 622, 648, 672,
    718, 732, 780, 802, 840, 870, 918,
]


def tchoukaillon_sequence(max_n: int):
    """Reverse play: smallest empty pit k is set to k and earlier pits drop by 1.

    Each step adds exactly one stone. s[n] is the stone total the first time
    pit n is occupied. Returns s, plus pit-1..pit-4 as functions of the stone total.
    """
    pits = {}
    first = {}
    by_stones = []
    total = 0
    while len(first) < max_n:
        k = 1
        while pits.get(k, 0) > 0:
            k += 1
        prev = dict(pits)
        pits[k] = k
        for j in range(1, k):
            pits[j] -= 1
        total += 1
        if sum(pits.values()) != total:
            raise RuntimeError("stone accounting drifted")
        # Inverse step must recover prev: zero k, increment earlier pits.
        back = dict(pits)
        if back.get(k, None) != k:
            raise RuntimeError("forward precondition failed")
        back[k] = 0
        for j in range(1, k):
            back[j] = back.get(j, 0) + 1
        if back.get(k, 0) == 0:
            back.pop(k, None)
        # prev may store explicit zeros; compare nonzero support
        def nz(d):
            return {i: v for i, v in d.items() if v}

        if nz(back) != nz(prev):
            raise RuntimeError(f"inverse failed at total {total}")
        if k not in first:
            first[k] = total
        by_stones.append(tuple(pits.get(i, 0) for i in range(1, 5)))
    return first, by_stones


def probe_oware():
    print("=" * 72)
    print("PROBE C  Tchoukaillon, sowing commutation, sandpile, box-ball")
    first, by_stones = tchoukaillon_sequence(200)
    mismatch = [
        n for n, a in enumerate(A002491_PREFIX, start=1) if first[n] != a
    ]
    print(f"s(n) vs OEIS A002491 prefix n=1..53 mismatches={mismatch}")
    print(f"{'n':>4} {'s(n)':>8} {'n^2/pi':>10} {'s*pi/n^2':>10} {'s-n^2/pi':>12}")
    for n in (1, 2, 3, 10, 20, 50, 100, 150, 200):
        s = first[n]
        asym = n * n / math.pi
        print(f"{n:4d} {s:8d} {asym:10.3f} {s * math.pi / (n * n):10.6f} {s - asym:12.3f}")
    err_over_n = max(abs(first[n] - n * n / math.pi) / n for n in range(1, 201))
    err_abs = max(abs(first[n] - n * n / math.pi) for n in range(1, 201))
    print(f"max |s-n^2/pi| for n<=200: {err_abs:.3f}; max of that over n: {err_over_n:.3f}")

    # Periodicity of the first k pits in the stone index. Claimed period lcm(1..k+2).
    print("pit-content period lcm(1..k+2) on the unique s-stone winning position:")
    for k in (1, 2, 3, 4):
        period = math.lcm(*range(1, k + 3))
        ok = True
        checked = 0
        # by_stones[s-1] holds pits 1..4 of the s-stone position; index 0 is empty (0 stones) omitted.
        # Compare s and s+period for s>=1, within range.
        limit = len(by_stones)
        for s in range(1, limit - period):
            if by_stones[s - 1][:k] != by_stones[s - 1 + period][:k]:
                ok = False
                break
            checked += 1
        print(f"  k={k} period={period} holds={ok} comparisons={checked}")

    # Real Ayo sowing on 12 pits: skip origin iff seeds >= 12, capture 2 or 3 on the enemy side.
    def sow(board, pit):
        b = list(board)
        seeds = b[pit]
        b[pit] = 0
        if seeds == 0:
            return tuple(b), 0
        pos = pit
        odu = seeds >= 12
        left = seeds
        while left:
            pos = (pos + 1) % 12
            if odu and pos == pit:
                continue
            b[pos] += 1
            left -= 1
        enemy = set(range(6, 12)) if pit < 6 else set(range(0, 6))
        captured = 0
        if pos in enemy:
            while pos in enemy and b[pos] in (2, 3):
                captured += b[pos]
                b[pos] = 0
                pos = (pos - 1) % 12
        return tuple(b), captured

    witness = None
    # Search a slice of boards with small heights.
    from itertools import product

    for heights in product(range(4), repeat=6):
        board = tuple(heights) + (0, 0, 0, 0, 1, 1)
        for i, j in ((0, 1), (0, 2), (1, 2), (0, 4)):
            if board[i] == 0 or board[j] == 0 or i == j:
                continue
            a1, c1 = sow(board, i)
            a2, c2 = sow(a1, j)
            b1, d1 = sow(board, j)
            b2, d2 = sow(b1, i)
            if (a2, c1 + c2) != (b2, d1 + d2):
                witness = (board, i, j, a2, c1 + c2, b2, d1 + d2)
                break
        if witness:
            break
    print(f"Ayo 12-pit non-commutation witness: {witness}")

    # Chip-firing operators always commute (Laplacian columns).
    def fire(config, v, degree, nbrs):
        c = list(config)
        c[v] -= degree
        for u in nbrs:
            c[u] += 1
        return tuple(c)

    cycle_nbrs = {i: ((i - 1) % 12, (i + 1) % 12) for i in range(12)}
    cfg = tuple(range(12))
    chip_bad = 0
    for i in range(12):
        for j in range(12):
            if fire(fire(cfg, i, 2, cycle_nbrs[i]), j, 2, cycle_nbrs[j]) != fire(
                fire(cfg, j, 2, cycle_nbrs[j]), i, 2, cycle_nbrs[i]
            ):
                chip_bad += 1
    print(f"chip-fire commutation failures on C_12 (all ordered pairs, one config): {chip_bad}")
    # Reduced Laplacian of C_12 has det 12. That is tau(C_12), not an Oware invariant.
    # Build it.
    N = 12
    L = [[Fraction(0) for _ in range(N)] for _ in range(N)]
    for i in range(N):
        L[i][i] = Fraction(2)
        L[i][(i + 1) % N] = Fraction(-1)
        L[i][(i - 1) % N] = Fraction(-1)
    A = [row[: N - 1] for row in L[: N - 1]]
    det = Fraction(1)
    for col in range(N - 1):
        piv = next(r for r in range(col, N - 1) if A[r][col] != 0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        det *= A[col][col]
        inv = Fraction(1) / A[col][col]
        for r in range(col + 1, N - 1):
            f = A[r][col] * inv
            for c in range(col, N - 1):
                A[r][c] -= f * A[col][c]
    print(f"det L'(C_12) = {int(det)} (matrix-tree count tau(C_12), equal to 12 for every labeling)")

    # Deterministic policy cycles for capture-free circular sowing on 6 pits.
    def sow_plain(board, pit):
        b = list(board)
        seeds = b[pit]
        b[pit] = 0
        pos = pit
        for _ in range(seeds):
            pos = (pos + 1) % len(b)
            b[pos] += 1
        return tuple(b)

    def policy_orbit(start):
        seen = {}
        cur = start
        while cur not in seen:
            seen[cur] = len(seen)
            pit = next(i for i, v in enumerate(cur) if v)
            cur = sow_plain(cur, pit)
            if len(seen) > 5000:
                return None
        return len(seen) - seen[cur]

    # All compositions of 4 seeds on 4 pits, nonzero.
    cycles = Counter()
    for h in product(range(5), repeat=4):
        if sum(h) != 4 or all(x == 0 for x in h):
            continue
        cyc = policy_orbit(tuple(h))
        cycles[cyc] += 1
    print(f"capture-free 4-pit policy cycle lengths (4 seeds): {dict(sorted(cycles.items(), key=lambda kv: (kv[0] is None, kv[0])))}")

    def bbs(state):
        carry = 0
        out = []
        for x in state:
            if x == 1:
                carry += 1
                out.append(0)
            elif carry:
                carry -= 1
                out.append(1)
            else:
                out.append(0)
        return tuple(out)

    def runs(state):
        return tuple(sorted(len(block) for block in "".join(map(str, state)).split("0") if block))

    # Long right margin so the carrier does not walk off the tape during the collision.
    s0 = (1, 1, 1) + (0,) * 8 + (1,) + (0,) * 24
    traj = [s0]
    for _ in range(8):
        traj.append(bbs(traj[-1]))
    print(
        "BBS soliton runs on a long tape (mass stays 4; lengths return after the crossing): "
        + " ".join(f"{i}:{runs(t)}/{sum(t)}" for i, t in enumerate(traj))
    )


def main():
    probe_sona()
    probe_hisab()
    probe_oware()
    print("DONE")


if __name__ == "__main__":
    main()
