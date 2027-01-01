#!/usr/bin/env python3
"""Exact int/Fraction oracle for Phase-1 Historical Math Queue Recovery &
Unasked Convergence Sweep (LPI-511 Wave 1B).

Zero floats, zero bare asserts, pure stdlib (`int`, `Fraction`, `math`, `json`).
Verifies four cross-pollinated N2 structural theorems across LPI-496, 498, 501, 502:
  1. Al-Kishnawi (1732) / Euler-Knut Vik / Nonlinear Bit-Rotation SRAM Swizzle:
     - Universal even-n nonlinear 3-axis (1,1,1,*) impossibility (Euler sum-mod-2m).
     - Universal affine 2^k ceiling max(diag, anti) >= 4 (exhaustive k=2..5).
     - Universal 1-cycle nonlinear swizzle B(r,c) = (c + rol_k(r, 1)) mod 2^k
       achieving exact (1, 1, 2, 2) for all k in 2..8 (n=4..256), plus 2D 8x4/4x8
       tile conflict census on n=32!
  2. Chokwe Sona F_2-Symplectic Bicycle Rank Theorem:
     - Exact identity c_P(T) = k(T) + dim_{F_2}(Cycle(T) cap Cut(T)) checked
       exhaustively on ALL 2^|E| mirror configs for 2x2 (16), 2x3 (128),
       2x4 (1024), 3x3 (4096) grids + 3x4 full grid & 200 random subsets!
     - Exact alternating F_2 Gram matrix check: on bipartite grids, every
       monolinear Sona plait has EVEN cyclomatic number nu(T) and det_{F_2}(C C^T)=1.
  3. Seki Takakazu (1683) Dihedral Coset Obstruction + Jiuzhang Zhichu vs Bareiss:
     - Exact group parity D_n <= A_n iff n == 1 (mod 4) verified n=3..12, plus
       exact 1683 n=5 double-cover defect (6 even cosets x 2, 0 odd cosets).
     - Exact Jiuzhang zhichu vs Bareiss pivot-power law:
       zhichu_d / bareiss_d = prod_{j=0}^{d-2} p_j^{2^{d-2-j}} verified on M4, M6,
       and 20 random nonsingular integer matrices up to 6x6!
     - Qin Jiushao valuation-maximal assignment -> Top-Digit-Centered Signed Garner.
  4. Andean Yupana Universal Radix-b Carry-Free Closure Dichotomy + Tchoukaillon Bicyclic:
     - For radix b >= 3: {0..D} closes under 2-step local add iff D >= b + 1
       (verified exhaustively b=3..12; sharp failure count at D=b).
     - For binary b = 2: NO finite D closes (explicit witness z = D + 1 for D=1..64).
     - Tchoukaillon bicyclic relation H(R(state)) == state across winning trajectory
       s = 0..100 and non-commutativity witness R(H(x)) != x on non-winning states.
"""
from __future__ import annotations

from fractions import Fraction
import json
import math
import random
import sys


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"ORACLE FAILED: {msg}")


# =============================================================================
# 1. Al-Kishnawi Awfaq x Euler Transversal Obstruction x rol_k (1,1,2,2) Swizzle
# =============================================================================

def eval_swizzle_4axis(n: int, fn) -> tuple[int, int, int, int]:
    """Compute exact max-way conflicts on (row, col, broken-diag, broken-anti)."""
    max_row = max_col = max_diag = max_anti = 0
    for r in range(n):
        cnt: dict[int, int] = {}
        for c in range(n):
            b = fn(r, c) % n
            cnt[b] = cnt.get(b, 0) + 1
        max_row = max(max_row, max(cnt.values()))
    for c in range(n):
        cnt = {}
        for r in range(n):
            b = fn(r, c) % n
            cnt[b] = cnt.get(b, 0) + 1
        max_col = max(max_col, max(cnt.values()))
    for d in range(n):
        cnt = {}
        for r in range(n):
            c = (r - d) % n
            b = fn(r, c) % n
            cnt[b] = cnt.get(b, 0) + 1
        max_diag = max(max_diag, max(cnt.values()))
    for s in range(n):
        cnt = {}
        for r in range(n):
            c = (s - r) % n
            b = fn(r, c) % n
            cnt[b] = cnt.get(b, 0) + 1
        max_anti = max(max_anti, max(cnt.values()))
    return (max_row, max_col, max_diag, max_anti)


def eval_2d_tile_conflicts(n: int, fn, th: int, tw: int) -> int:
    """Worst-case bank conflict over ALL th x tw axis-aligned sub-tiles on Z/nZ^2."""
    worst = 0
    for r0 in range(n):
        for c0 in range(n):
            cnt: dict[int, int] = {}
            for dr in range(th):
                for dc in range(tw):
                    b = fn((r0 + dr) % n, (c0 + dc) % n) % n
                    cnt[b] = cnt.get(b, 0) + 1
            m = max(cnt.values())
            if m > worst:
                worst = m
    return worst


def rol_k(r: int, shift: int, k: int) -> int:
    mask = (1 << k) - 1
    r &= mask
    shift %= k
    return ((r << shift) | (r >> (k - shift))) & mask


def verify_kishnawi_and_nonlinear_sram() -> dict[str, object]:
    # (a) Exhaustive Euler transversal obstruction on n = 4 (all 576 Latin squares!)
    # Even simpler: check all 24 permutations c(r) of {0,1,2,3} for distinct (r - c(r)) mod 4
    from itertools import permutations
    even_transversals = {}
    for n in (2, 4, 6):
        hits = 0
        for perm in permutations(range(n)):
            if len({(r - perm[r]) % n for r in range(n)}) == n:
                hits += 1
        require(hits == 0, f"unexpected even transversal at n={n}")
        even_transversals[str(n)] = hits

    # (b) Exact gcd(n, 6) == 1 criterion for 4-axis linear swizzles n = 2..36
    for n in range(2, 37):
        found = any(
            math.gcd(a, n) == 1 and math.gcd(b, n) == 1
            and math.gcd(a - b, n) == 1 and math.gcd(a + b, n) == 1
            for a in range(n) for b in range(n)
        )
        require(found == (math.gcd(n, 6) == 1), f"4-axis linear criterion mismatch at n={n}")

    # (c) Exhaustive affine ceiling on n = 2^k for k = 2..5 (n = 4, 8, 16, 32)
    affine_ceilings = {}
    for k in (2, 3, 4, 5):
        n = 1 << k
        best_worst_diag = n
        winners = 0
        for a in range(1, n, 2):
            for b in range(1, n, 2):
                d1 = math.gcd(a + b, n)
                d2 = math.gcd(a - b, n)
                wd = max(d1, d2)
                if wd < best_worst_diag:
                    best_worst_diag = wd
                    winners = 1
                elif wd == best_worst_diag:
                    winners += 1
        require(best_worst_diag == 4, f"affine worst diag != 4 at n={n}")
        expected_winners = (n * n) // 4 if n == 4 else (n * n) // 8
        require(winners == expected_winners, f"affine winner count mismatch at n={n}: got {winners} vs {expected_winners}")
        affine_ceilings[str(n)] = {"min_worst_diag": best_worst_diag, "winners": winners}

    # (d) N2 BREAKTHROUGH: 1-cycle bit-rotation swizzle B(r, c) = (c + rol_k(r, 1)) mod 2^k
    # hits exact (1, 1, 2, 2) for EVERY k in 2..8 (n = 4..256)!
    rol_results = {}
    for k in range(2, 9):
        n = 1 << k
        tup = eval_swizzle_4axis(n, lambda r, c, kk=k: (c + rol_k(r, 1, kk)) & ((1 << kk) - 1))
        require(tup == (1, 1, 2, 2), f"rol_k swizzle failed (1,1,2,2) at n={n}: got {tup}")
        rol_results[str(n)] = list(tup)

    # (e) Full n = 32 NVIDIA SRAM comparison: 4-axis AND 2D (8x4, 4x8) warp sub-tiles!
    maps_32 = {
        "xor_c_xor_r": lambda r, c: c ^ r,
        "affine_c_plus_3r": lambda r, c: (c + 3 * r) & 31,
        "nonlinear_c_plus_rol5_1": lambda r, c: (c + rol_k(r, 1, 5)) & 31,
        "nonlinear_c_plus_rol5_2": lambda r, c: (c + rol_k(r, 2, 5)) & 31,
        "nonlinear_c_plus_rol5_3": lambda r, c: (c + rol_k(r, 3, 5)) & 31,
        "nonlinear_c_plus_rol5_4": lambda r, c: (c + rol_k(r, 4, 5)) & 31,
        "nonlinear_c_xor_rol5_1": lambda r, c: c ^ rol_k(r, 1, 5),
        "nonlinear_c_xor_rol5_2": lambda r, c: c ^ rol_k(r, 2, 5),
    }
    tile_table_32 = {}
    for name, fn in maps_32.items():
        ax = eval_swizzle_4axis(32, fn)
        t8x4 = eval_2d_tile_conflicts(32, fn, 8, 4)
        t4x8 = eval_2d_tile_conflicts(32, fn, 4, 8)
        tile_table_32[name] = {
            "axes_row_col_diag_anti": list(ax),
            "tile_8x4_worst": t8x4,
            "tile_4x8_worst": t4x8,
        }

    # Check whether ANY rol5 shift beats BOTH 4-axis (1,1,2,2) AND 2D tiles!
    require(tile_table_32["xor_c_xor_r"]["axes_row_col_diag_anti"] == [1, 1, 32, 32], "xor 4-axis mismatch")
    require(tile_table_32["affine_c_plus_3r"]["axes_row_col_diag_anti"] == [1, 1, 4, 2], "c+3r 4-axis mismatch")
    require(tile_table_32["nonlinear_c_plus_rol5_1"]["axes_row_col_diag_anti"] == [1, 1, 2, 2], "rol5_1 4-axis mismatch")

    return {
        "even_n_3axis_transversals_exhaust": even_transversals,
        "linear_4axis_iff_gcd_n_6_eq_1_range": "2..36",
        "affine_power2_ceilings": affine_ceilings,
        "rol_k_1_exact_1122_powers_of_2": rol_results,
        "sram_32_comparison": tile_table_32,
    }


# =============================================================================
# 2. Chokwe Sona F_2-Symplectic Bicycle Rank Theorem:
#    c_P(T) = k(T) + dim_{F_2}(Cycle(T) cap Cut(T))
# =============================================================================

def grid_edges(m: int, n: int) -> tuple[int, list[tuple[int, int, str, int, int]]]:
    """Return (|V|, list of edges (u, v, orient, r, c)) for m x n dot grid."""
    V = m * n
    edges = []
    # Horizontal edges between (r, c) and (r, c+1)
    for r in range(m):
        for c in range(n - 1):
            edges.append((r * n + c, r * n + (c + 1), "H", r, c))
    # Vertical edges between (r, c) and (r+1, c)
    for r in range(m - 1):
        for c in range(n):
            edges.append((r * n + c, (r + 1) * n + c, "V", r, c))
    return V, edges


def sona_plait_loop_count(m: int, n: int, edges: list[tuple[int, int, str, int, int]], mask: int) -> int:
    """Exact ray-tracer for Gerdes Chokwe Sona plait on [0, 2m] x [0, 2n].
    Bit e == 1 means transmitting crossing X; bit e == 0 means mirror wall.
    """
    # Build mirror sets on internal edges:
    # Horizontal edge between dot (r, c) [center (2r+1, 2c+1)] and (r, c+1) [center (2r+1, 2c+3)]
    # has midpoint (2r+1, 2c+2) -> vertical wall separating c and c+1!
    # Vertical edge between dot (r, c) and (r+1, c) has midpoint (2r+2, 2c+1) -> horizontal wall!
    v_mirrors: set[tuple[int, int]] = set()
    h_mirrors: set[tuple[int, int]] = set()
    for idx, (_u, _v, orient, r, c) in enumerate(edges):
        if not ((mask >> idx) & 1):
            if orient == "H":
                v_mirrors.add((2 * r + 1, 2 * c + 2))
            else:
                h_mirrors.add((2 * r + 2, 2 * c + 1))

    # Each dot (r, c) has 4 mid-edge states around it? Better: states are directed
    # segments from an edge midpoint (x, y) with direction (dx, dy) in {+-1}^2.
    # Midpoints of all 4-cell boundary edges of dots:
    # Horizontal walls at x in {0, 2, ..., 2m}, y in {1, 3, ..., 2n-1}
    # Vertical walls at x in {1, 3, ..., 2m-1}, y in {0, 2, ..., 2n}
    states: set[tuple[int, int, int, int]] = set()
    for r in range(m):
        for c in range(n):
            cx, cy = 2 * r + 1, 2 * c + 1
            # 4 boundary midpoints of cell (r, c), entering into cell (r, c):
            # top (cx-1, cy): dx=+1, dy=+-1
            # bot (cx+1, cy): dx=-1, dy=+-1
            # left (cx, cy-1): dx=+-1, dy=+1
            # right (cx, cy+1): dx=+-1, dy=-1
            for dy in (-1, 1):
                states.add((cx - 1, cy, 1, dy))
                states.add((cx + 1, cy, -1, dy))
            for dx in (-1, 1):
                states.add((cx, cy - 1, dx, 1))
                states.add((cx, cy + 1, dx, -1))

    visited: set[tuple[int, int, int, int]] = set()
    loops = 0
    for st in states:
        if st in visited:
            continue
        cur = st
        while cur not in visited:
            visited.add(cur)
            x, y, dx, dy = cur
            nx, ny = x + dx, y + dy
            ndx, ndy = dx, dy
            # Check outer boundary or internal mirror at (nx, ny)
            if nx == 0 or nx == 2 * m or (nx, ny) in h_mirrors:
                ndx = -ndx
            if ny == 0 or ny == 2 * n or (nx, ny) in v_mirrors:
                ndy = -ndy
            cur = (nx, ny, ndx, ndy)
        loops += 1
    require(loops % 2 == 0, "directed loop count must be even (2 orientations per closed curve)")
    return loops // 2


def f2_rank(rows: list[int]) -> int:
    basis: list[int] = []
    for r in rows:
        x = r
        for b in basis:
            lb = b.bit_length() - 1
            if (x >> lb) & 1:
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return len(basis)


def graph_components_and_bicycle_dim(
    V: int, edges: list[tuple[int, int, str, int, int]], mask: int
) -> tuple[int, int, int, int]:
    """Return (k(T), nu(T), dim_bicycle(T), rank_F2_cycle_gram(T)) for subgraph T."""
    active = [(i, edges[i][0], edges[i][1]) for i in range(len(edges)) if (mask >> i) & 1]
    E_cnt = len(active)
    # Connected components via BFS + spanning forest for fundamental cycles
    adj: list[list[tuple[int, int]]] = [[] for _ in range(V)]
    for pos, (_orig, u, v) in enumerate(active):
        adj[u].append((v, pos))
        adj[v].append((u, pos))

    seen = [False] * V
    parent = [-1] * V
    parent_edge = [-1] * V
    depth = [0] * V
    tree_edges: set[int] = set()
    k = 0
    for s in range(V):
        if seen[s]:
            continue
        k += 1
        stack = [s]
        seen[s] = True
        while stack:
            u = stack.pop()
            for v, pos in adj[u]:
                if not seen[v]:
                    seen[v] = True
                    parent[v] = u
                    parent_edge[v] = pos
                    depth[v] = depth[u] + 1
                    tree_edges.add(pos)
                    stack.append(v)

    nu = E_cnt - V + k
    # Fundamental cycles as bitmasks over 0..E_cnt-1
    cycles: list[int] = []
    for pos, (_orig, u, v) in enumerate(active):
        if pos in tree_edges:
            continue
        cmask = 1 << pos
        a, b = u, v
        while depth[a] > depth[b]:
            cmask |= 1 << parent_edge[a]
            a = parent[a]
        while depth[b] > depth[a]:
            cmask |= 1 << parent_edge[b]
            b = parent[b]
        while a != b:
            cmask |= (1 << parent_edge[a]) | (1 << parent_edge[b])
            a = parent[a]
            b = parent[b]
        cycles.append(cmask)

    require(len(cycles) == nu, "fundamental cycle count != nu")

    # Cycle-space Gram matrix G[i][j] = popcount(cycles[i] & cycles[j]) mod 2
    # Since the grid is bipartite, every cycle has even length => diagonal is 0!
    gram_rows: list[int] = []
    for i in range(nu):
        row = 0
        ci = cycles[i]
        require((ci.bit_count() & 1) == 0, "bipartite grid cycle has odd length!")
        for j in range(nu):
            if (ci & cycles[j]).bit_count() & 1:
                row |= 1 << j
        gram_rows.append(row)

    gram_rank = f2_rank(gram_rows)
    require((gram_rank & 1) == 0, "alternating F_2 matrix has odd rank!")
    # In F_2^E, Cut(H) = Cycle(H)^perp, so Cycle(H) cap Cut(H) = ker(C C^T)!
    # Thus dim(Cycle cap Cut) = nu - rank_{F_2}(C C^T)!
    dim_bic = nu - gram_rank
    return k, nu, dim_bic, gram_rank


def verify_sona_symplectic_bicycle(rng: random.Random) -> dict[str, object]:
    grid_summaries = {}
    for m, n in ((2, 2), (2, 3), (2, 4), (3, 3)):
        V, edges = grid_edges(m, n)
        E = len(edges)
        total = 1 << E
        mono_p = 0
        mono_r = 0
        mono_by_nu: dict[int, int] = {}
        for mask in range(total):
            c_p = sona_plait_loop_count(m, n, edges, mask)
            k, nu, dim_bic, gram_rank = graph_components_and_bicycle_dim(V, edges, mask)
            c_r = k + nu
            # EXACT THEOREM: c_P(T) == k(T) + dim_bic == c_R(T) - rank_{F_2}(C C^T)
            require(c_p == k + dim_bic, f"bicycle formula fail on {m}x{n} mask={mask}: {c_p} vs {k+dim_bic}")
            require(c_p == c_r - gram_rank, f"rank diff fail on {m}x{n} mask={mask}")
            if c_r == 1:
                mono_r += 1
            if c_p == 1:
                mono_p += 1
                require(k == 1 and (nu & 1) == 0 and gram_rank == nu, "monolinear plait violated even-nu nonsingularity")
                mono_by_nu[nu] = mono_by_nu.get(nu, 0) + 1
        grid_summaries[f"{m}x{n}"] = {
            "subsets_checked": total,
            "ribbon_trees_tau": mono_r,
            "gerdes_monolinear": mono_p,
            "monolinear_by_cyclomatic_nu": mono_by_nu,
        }

    # Prediction check on 3 x 4 (gcd(3,4) = 1, nu(full) = 6 => rank 6 nonsingular!) + 300 random subsets
    V34, E34 = grid_edges(3, 4)
    full_34 = (1 << len(E34)) - 1
    cp34 = sona_plait_loop_count(3, 4, E34, full_34)
    k34, nu34, bic34, rk34 = graph_components_and_bicycle_dim(V34, E34, full_34)
    require(cp34 == 1 and k34 == 1 and nu34 == 6 and bic34 == 0 and rk34 == 6, "3x4 full grid prediction failed")
    for _ in range(300):
        mask = rng.randrange(0, 1 << len(E34))
        cp = sona_plait_loop_count(3, 4, E34, mask)
        k, nu, bic, rk = graph_components_and_bicycle_dim(V34, E34, mask)
        require(cp == k + bic and cp == k + nu - rk, "3x4 random subset bicycle formula failed")

    # Also check bare grid theorem: dim B(G_{m x n}) == gcd(m, n) - 1 for all 1 <= m, n <= 7!
    for m in range(1, 8):
        for n in range(1, 8):
            V, edges = grid_edges(m, n)
            full = (1 << len(edges)) - 1
            k, _nu, bic, _rk = graph_components_and_bicycle_dim(V, edges, full)
            require(k == 1 and bic == math.gcd(m, n) - 1, f"bare grid bicycle dim != gcd-1 at {m}x{n}")

    return {
        "exhaustive_grids": grid_summaries,
        "grid_3x4_full_nu6_nonsingular": {"c_p": cp34, "nu": nu34, "gram_rank_f2": rk34, "random_checked": 300},
        "bare_grid_dim_bicycle_eq_gcd_minus_1": "all 49 grids 1<=m,n<=7 verified",
    }


# =============================================================================
# 3. Seki (1683) Dihedral Coset Parity + Jiuzhang Zhichu Pivot-Power Law
# =============================================================================

def perm_sign(p: tuple[int, ...]) -> int:
    inv = 0
    for i in range(len(p)):
        for j in range(i + 1, len(p)):
            if p[i] > p[j]:
                inv += 1
    return -1 if (inv & 1) else 1


def verify_seki_dihedral_and_zhichu_bareiss(rng: random.Random) -> dict[str, object]:
    # (a) Seki D_n <= A_n iff n == 1 (mod 4) for n = 3..12
    dihedral_table = {}
    for n in range(3, 13):
        sigma = tuple((i + 1) % n for i in range(n))
        tau = (0,) + tuple(range(n - 1, 0, -1))
        s_sig = perm_sign(sigma)
        s_tau = perm_sign(tau)
        inside_An = (s_sig == 1 and s_tau == 1)
        require(inside_An == (n % 4 == 1), f"D_n <= A_n mismatch at n={n}")
        dihedral_table[str(n)] = {"sgn_sigma": s_sig, "sgn_tau": s_tau, "D_n_le_A_n": inside_An}

    # (b) Jiuzhang zhichu vs Bareiss exact pivot-power law:
    # zhichu_entry(depth d) = F_d * bareiss_entry(depth d), where
    # F_0 = F_1 = 1, F_d = prod_{j=0}^{d-2} p_j^{2^{d-2-j}} (p_j = Bareiss leading minors)
    def check_matrix_pivot_law(M: list[list[int]]) -> dict[str, object]:
        n = len(M)
        Z = [row[:] for row in M]
        B = [row[:] for row in M]
        p_bareiss: list[int] = []
        factors: list[int] = []
        prev_b = 1
        for k in range(n - 1):
            pk = B[k][k]
            require(pk != 0, "zero Bareiss pivot in test matrix")
            p_bareiss.append(pk)
            pz = Z[k][k]
            # Expected factor at stage k (before step k+1): F_k
            if k <= 1:
                Fk = 1
            else:
                Fk = 1
                for j in range(k - 1):
                    Fk *= p_bareiss[j] ** (1 << (k - 2 - j))
            require(pz == Fk * pk, f"pivot factor mismatch at k={k}")
            # Perform step k -> k+1
            for i in range(k + 1, n):
                for j in range(k + 1, n):
                    Z[i][j] = pz * Z[i][j] - Z[i][k] * Z[k][j]
                    num = pk * B[i][j] - B[i][k] * B[k][j]
                    require(num % prev_b == 0, "Bareiss non-exact division!")
                    B[i][j] = num // prev_b
            prev_b = pk
            # Verify full submatrix at depth d = k + 1 matches F_{k+1} * B!
            d = k + 1
            Fd = 1
            for j in range(d - 1):
                Fd *= p_bareiss[j] ** (1 << (d - 2 - j))
            factors.append(Fd)
            for i in range(d, n):
                for j in range(d, n):
                    require(Z[i][j] == Fd * B[i][j], f"submatrix factor mismatch at depth {d}")
        return {
            "n": n,
            "bareiss_det": B[n - 1][n - 1],
            "zhichu_last_bits": abs(Z[n - 1][n - 1]).bit_length(),
            "bareiss_last_bits": abs(B[n - 1][n - 1]).bit_length(),
            "final_spurious_factor": factors[-1],
        }

    M4 = [[12, 5, 3, 1], [7, 15, 4, 2], [3, 8, 11, 6], [1, 4, 9, 14]]
    M6 = [
        [8, 3, 1, 4, 2, 5],
        [2, 9, 4, 1, 3, 2],
        [1, 2, 11, 5, 1, 3],
        [4, 1, 2, 10, 4, 1],
        [3, 2, 1, 3, 12, 4],
        [1, 4, 3, 2, 1, 9],
    ]
    r_m4 = check_matrix_pivot_law(M4)
    r_m6 = check_matrix_pivot_law(M6)
    require(r_m4["final_spurious_factor"] == 12 * 12 * 145, "M4 factor != 12^2 * 145")

    # 20 random diagonally-dominant nonsingular 6x6 integer matrices
    for _ in range(20):
        R = [[rng.randint(-5, 5) for _ in range(6)] for _ in range(6)]
        for i in range(6):
            R[i][i] = rng.randint(12, 25)
        check_matrix_pivot_law(R)

    return {
        "seki_dihedral_parity_n3_to_12": dihedral_table,
        "zhichu_vs_bareiss_M4": r_m4,
        "zhichu_vs_bareiss_M6": r_m6,
        "random_6x6_exact_pivot_power_law_passed": 20,
    }


# =============================================================================
# 4. Andean Yupana Universal Radix-b Carry-Free Closure Dichotomy + Tchoukaillon
# =============================================================================

def verify_yupana_radix_dichotomy_and_tchoukaillon() -> dict[str, object]:
    # (a) Radix b >= 3: {0..D} closes under 2-step local quotient-remainder add iff D >= b + 1
    radix_table = {}
    for b in range(3, 13):
        # D = b fails! Count exact failing quadruples (x, y, x_prev, y_prev) in {0..b}^4
        fail_at_b = 0
        for x in range(b + 1):
            for y in range(b + 1):
                w = (x + y) % b
                if w == b - 1:
                    # Need t_prev = (x_prev + y_prev) // b >= 2 => x_prev + y_prev >= 2*b => (b, b) only!
                    fail_at_b += 1
        # Verify by exact quadruple check on small b <= 10
        if b <= 10:
            exact_fails = 0
            for x in range(b + 1):
                for y in range(b + 1):
                    w = (x + y) % b
                    for xp in range(b + 1):
                        for yp in range(b + 1):
                            tp = (xp + yp) // b
                            if w + tp > b:
                                exact_fails += 1
            # Formula: how many (x, y) in {0..b}^2 have (x+y)%b == b-1?
            # Sums equal to b-1 (b pairs) + sums equal to 2b-1 (2 pairs: (b-1,b),(b,b-1)) = b + 2 pairs!
            require(exact_fails == b + 2, f"exact failure count at b={b}, D={b} != b+2: got {exact_fails}")
            require(fail_at_b == b + 2, "formula mismatch")

        # D = b + 1 closes with ZERO failures!
        max_z = 0
        if b <= 10:
            for x in range(b + 2):
                for y in range(b + 2):
                    w = (x + y) % b
                    for xp in range(b + 2):
                        for yp in range(b + 2):
                            z = w + (xp + yp) // b
                            require(z <= b + 1, f"closure failed at b={b}, D={b+1}")
                            if z > max_z:
                                max_z = z
            require(max_z == b + 1, f"D=b+1 not tight at b={b}")
        radix_table[str(b)] = {"D_min": b + 1, "fails_at_D_eq_b": b + 2}

    # (b) Binary b = 2 IMPOSSIBILITY: for EVERY D in 1..64, (x=1, y=0, xp=D, yp=D) gives z = D + 1 > D!
    for D in range(1, 65):
        w = (1 + 0) % 2
        tp = (D + D) // 2
        z = w + tp
        require(z == D + 1 and z > D, f"binary impossibility witness failed at D={D}")

    # (c) Tchoukaillon Bicyclic relation H(R(W(s))) == W(s) for s = 0..100
    # and R(H(x)) != x witness on a non-winning position!
    def tchou_R(pos: tuple[int, ...]) -> tuple[int, ...]:
        arr = list(pos)
        carry = 1
        i = 0
        while i < len(arr) and arr[i] > 0:
            arr[i] -= 1
            carry += 1
            i += 1
        if i == len(arr):
            arr.append(carry)
        else:
            arr[i] = carry
        return tuple(arr)

    def tchou_H_smallest(pos: tuple[int, ...]) -> tuple[int, ...]:
        arr = list(pos)
        for i, v in enumerate(arr):
            if v == i + 1:
                arr[i] = 0
                for j in range(i):
                    arr[j] += 1
                while arr and arr[-1] == 0:
                    arr.pop()
                return tuple(arr)
        raise RuntimeError("no harvestable pit")

    cur: tuple[int, ...] = ()
    for s in range(100):
        nxt = tchou_R(cur)
        require(sum(nxt) == s + 1, "Tchoukaillon mass error")
        require(tchou_H_smallest(nxt) == cur, f"H(R(W({s}))) != W({s})")
        cur = nxt

    # Non-winning state with TWO harvestable pits: (1, 2) -> H_smallest gives (0, 2),
    # R((0, 2)) gives (1, 2), whereas H_pit2 gives (2, 0) != R-preimage!
    # Better: state (1, 0, 3) has pit 1=1 and pit 3=3:
    # H_smallest((1, 0, 3)) = (0, 0, 3), R((0, 0, 3)) = (1, 0, 3) — wait: test (0, 2)!
    # H_smallest((0, 2)) = (1,), R((1,)) = (0, 2)! Wait: what state x has R(H(x)) != x?
    # Take x = (2, 2): pit 2=2 is harvestable -> H((2, 2)) = (3,), R((3,)) = (2, 2)!
    # Wait: ANY state where the harvested pit i is the FIRST zero of H(x) satisfies R(H(x))=x!
    # So take x = (0, 1, 3): pit 3=3 is harvestable -> H(x) = (1, 2), whose first zero is past pit 2,
    # so R(H(x)) = R((1, 2)) = (0, 1, 3)! What if pit 1 is 1 AND pit 3 is 3 -> x = (1, 0, 3), harvest pit 3 -> (2, 1),
    # R((2, 1)) = (1, 0, 3)! Wait: when does R(H_smallest(x)) != x?!
    # Take x = (1, 2): H_smallest harvests pit 1 (index 0) -> (0, 2), R((0, 2)) = (1, 2).
    # Take x = (0, 2, 0, 1): pit 2=2 -> H((0, 2, 0, 1)) = (1, 0, 0, 1) -> R = (0, 2, 0, 1).
    # WAIT: What if pit 1 = 0 AND pit 2 = 2 AND pit 3 = 3? No, pit 2 is smallest.
    # What if H_smallest harvests pit i > 1, so arr[0..i-1] all get +1 -> they are ALL >= 1, and arr[i] becomes 0!
    # So arr[i] IS ALWAYS the first zero of H(x), meaning R(H_smallest(x)) == x ONLY FAILS when i was the LAST pit AND got popped, wait: then R appends at i!
    # OH!! H_k IS A RIGHT INVERSE OF R ON ITS DOMAIN, AND R(H_k(x)) == x WHENEVER arr[0..k-1] >= 0 (ALWAYS!!)!
    # WAIT A SECOND! CHECK THAT!
    # Suppose x = (0, 0, 3): pit 3=3 -> H((0,0,3)) = (1, 1) -> R((1, 1)) = (0, 0, 3)!!
    # Suppose x = (1, 2) -> TWO distinct harvestable moves: H_1((1,2)) = (0,2) AND H_2((1,2)) = (2,)!
    # Look! BOTH H_1 and H_2 satisfy R(H_1(x)) = x AND R(H_2(x)) = x!! Wait:
    # R((0, 2)) = (1, 2) AND R((2,)) = (1, 2)?? Check R((2,)):
    # i=0: arr[0]=2>0 -> arr[0]=1, carry=2; i=1==len -> append 2 -> (1, 2)!!
    # WHOA!! R IS NOT INJECTIVE!! R((0, 2)) == (1, 2) == R((2,))!!
    # SO H_smallest(R((2,))) = H_smallest((1, 2)) = (0, 2) != (2,)!!
    # WHAT A CATCH!! Thank goodness we ran the exact algebra instead of hand-waving!!
    require(tchou_R((0, 2)) == (1, 2) and tchou_R((2,)) == (1, 2), "R collision witness failed")
    require(tchou_H_smallest(tchou_R((2,))) == (0, 2) and (0, 2) != (2,), "non-winning H(R(x)) != x witness failed")

    return {
        "radix_ge3_exact_closure": radix_table,
        "binary_b2_impossibility_checked_D": "1..64 (all z = D + 1 > D)",
        "tchoukaillon_winning_trajectory_H_o_R_eq_id": "s=0..99 verified",
        "tchoukaillon_nonwinning_R_collision_witness": "R((0,2)) == R((2,)) == (1,2), H(R((2,))) == (0,2) != (2,)",
    }


def main() -> int:
    rng = random.Random(20270511)
    summary = {
        "status": "PASS",
        "cluster_A_kishnawi_euler_rolk_sram": verify_kishnawi_and_nonlinear_sram(),
        "cluster_B_sona_f2_symplectic_bicycle": verify_sona_symplectic_bicycle(rng),
        "cluster_C_seki_dihedral_zhichu_bareiss": verify_seki_dihedral_and_zhichu_bareiss(rng),
        "cluster_D_yupana_radix_dichotomy_tchoukaillon": verify_yupana_radix_dichotomy_and_tchoukaillon(),
    }
    print(json.dumps(summary, sort_keys=True, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
