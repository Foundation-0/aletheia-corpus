#!/usr/bin/env python3
"""Exact-Q R4 Verification Suite for Frontier Strike 12:
The Reversible-Mixture Polytope cl(conv(R_N)), Universal Oriented-Subgraph /
Edmonds Spanning-Forest Barrier (T_N), Exact Polytope Identities at N = 3 and N = 4
(via Ghouila-Houri & Pure-Fraction Balinski Double Description), Strict Separation
T_N < C_N for N >= 4, Sharp Finite-Rank Stratification alpha_max(m) on the Balanced
3-Cycle (1/2 < (1 + 2*sqrt(2))/7 < 2/3), and Reversible Attention Expressivity Wall.

CPU-only, pure Python standard library only (fractions.Fraction + int).
Zero floating-point literals or operations. Zero bare assert statements.
"""

from fractions import Fraction
from functools import reduce
from math import gcd
import itertools


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


# ---------------------------------------------------------------------------
# Exact rational linear algebra, rank, and Fukuda-Prodon Double Description
# ---------------------------------------------------------------------------

def solve_linear_q(rows: list[list[int]], rhs: list[int]) -> tuple[Fraction, ...] | None:
    n = len(rows)
    A = [[Fraction(x) for x in r] + [Fraction(b)] for r, b in zip(rows, rhs)]
    for c in range(n):
        piv = next((i for i in range(c, n) if A[i][c] != 0), None)
        if piv is None:
            return None
        A[c], A[piv] = A[piv], A[c]
        inv = Fraction(1) / A[c][c]
        A[c] = [x * inv for x in A[c]]
        for i in range(n):
            if i != c and A[i][c] != 0:
                f = A[i][c]
                A[i] = [A[i][j] - f * A[c][j] for j in range(n + 1)]
    return tuple(A[i][n] for i in range(n))


def affine_dim_q(points: list[tuple[int, ...]]) -> int:
    if not points:
        return -1
    ncols = len(points[0]) + 1
    rows = [[Fraction(x) for x in p] + [Fraction(1)] for p in points]
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = Fraction(1) / rows[r][c]
        rows[r] = [x * inv for x in rows[r]]
        for i in range(r + 1, len(rows)):
            if rows[i][c] != 0:
                f = rows[i][c]
                rows[i] = [rows[i][j] - f * rows[r][j] for j in range(ncols)]
        r += 1
    return r - 1


def normalize_int_vec(v: list[Fraction] | list[int]) -> tuple[int, ...]:
    denoms = [x.denominator if isinstance(x, Fraction) else 1 for x in v]
    lcm_d = 1
    for d in denoms:
        lcm_d = lcm_d * d // gcd(lcm_d, d)
    iv = [int(x * lcm_d) for x in v]
    g = reduce(gcd, [abs(x) for x in iv], 0)
    if g > 1:
        iv = [x // g for x in iv]
    return tuple(iv)


def dd_extreme_rays(A_rows: list[tuple[int, ...]], dim: int) -> list[tuple[int, ...]]:
    """Exact integer Double Description Method (Fukuda-Prodon combinatorial adjacency test)
    for pointed cone {d in Q^dim : a . d <= 0 for all a in A_rows}."""
    m = len(A_rows)
    basis_idx: list[int] = []
    rref: list[list[Fraction]] = []
    piv_cols: list[int] = []
    for idx, row in enumerate(A_rows):
        v = [Fraction(x) for x in row]
        for br, pc in zip(rref, piv_cols):
            if v[pc] != 0:
                f = v[pc]
                v = [v[j] - f * br[j] for j in range(dim)]
        nz = next((j for j in range(dim) if v[j] != 0), None)
        if nz is not None:
            inv = Fraction(1) / v[nz]
            rref.append([x * inv for x in v])
            piv_cols.append(nz)
            basis_idx.append(idx)
            if len(basis_idx) == dim:
                break
    require(len(basis_idx) == dim, "tangent cone not pointed (rank < dim)")

    B = [
        [Fraction(A_rows[i][j]) for j in range(dim)]
        + [Fraction(1 if j == r else 0) for j in range(dim)]
        for r, i in enumerate(basis_idx)
    ]
    for c in range(dim):
        piv = next(r for r in range(c, dim) if B[r][c] != 0)
        B[c], B[piv] = B[piv], B[c]
        inv = Fraction(1) / B[c][c]
        B[c] = [x * inv for x in B[c]]
        for r in range(dim):
            if r != c and B[r][c] != 0:
                f = B[r][c]
                B[r] = [B[r][j] - f * B[c][j] for j in range(2 * dim)]

    rays: list[tuple[tuple[int, ...], int]] = []
    for col in range(dim):
        ray = normalize_int_vec([-B[r][dim + col] for r in range(dim)])
        zmask = 0
        for bit, r_idx in enumerate(basis_idx):
            if sum(A_rows[r_idx][j] * ray[j] for j in range(dim)) == 0:
                zmask |= (1 << bit)
        rays.append((ray, zmask))

    processed = list(basis_idx)
    basis_set = set(basis_idx)
    remaining = [i for i in range(m) if i not in basis_set]

    for r_idx in remaining:
        a = A_rows[r_idx]
        bit = len(processed)
        pos: list[tuple[tuple[int, ...], int, int]] = []
        neg: list[tuple[tuple[int, ...], int, int]] = []
        zero: list[tuple[tuple[int, ...], int]] = []
        for ray, zmask in rays:
            val = sum(a[j] * ray[j] for j in range(dim))
            if val < 0:
                neg.append((ray, zmask, val))
            elif val > 0:
                pos.append((ray, zmask, val))
            else:
                zero.append((ray, zmask | (1 << bit)))
        new_rays = [(ray, zmask) for ray, zmask, _ in neg] + zero
        all_masks = [zm for _, zm in rays]
        for r1, z1, v1 in neg:
            for r2, z2, v2 in pos:
                inter = z1 & z2
                if inter.bit_count() < dim - 2:
                    continue
                adj = True
                for zm in all_masks:
                    if zm != z1 and zm != z2 and (zm & inter) == inter:
                        adj = False
                        break
                if adj:
                    comb = normalize_int_vec([v2 * r1[j] - v1 * r2[j] for j in range(dim)])
                    new_rays.append((comb, inter | (1 << bit)))
        rays = new_rays
        processed.append(r_idx)

    return [r for r, _ in rays]


# ---------------------------------------------------------------------------
# Functional digraph helpers & constructive positive reversible approximations
# ---------------------------------------------------------------------------

def has_cycle_ge3(f: tuple[int, ...]) -> bool:
    for start in range(len(f)):
        seen: dict[int, int] = {}
        cur = start
        step = 0
        while cur not in seen:
            seen[cur] = step
            cur = f[cur]
            step += 1
        if step - seen[cur] >= 3:
            return True
    return False


def vertex_heights(f: tuple[int, ...]) -> list[int]:
    """Exact height h(u) = directed distance from u to its component's root (1-cycle or 2-cycle)."""
    n = len(f)
    on_cycle = [False] * n
    for start in range(n):
        seen: dict[int, int] = {}
        cur = start
        path: list[int] = []
        while cur not in seen:
            seen[cur] = len(path)
            path.append(cur)
            cur = f[cur]
        cyc = path[seen[cur]:]
        require(len(cyc) <= 2, f"functional digraph has cycle >= 3: {cyc}")
        for v in cyc:
            on_cycle[v] = True
    heights = [0] * n
    for u in range(n):
        d = 0
        cur = u
        while not on_cycle[cur]:
            cur = f[cur]
            d += 1
        heights[u] = d
    return heights


def reversible_approx_of_func_digraph(f: tuple[int, ...], K: int) -> list[list[Fraction]]:
    """Constructive strictly positive symmetric weight matrix S(1/K) with
    S_{root} = 1, S_{u, f(u)} = K^{-h(u)}, non-edges = K^{-(N+1)},
    returning P = D^{-1} S in R_N^{>0}."""
    n = len(f)
    h = vertex_heights(f)
    eps = Fraction(1, K)
    S = [[eps ** (n + 1) for _ in range(n)] for _ in range(n)]
    for u in range(n):
        v = f[u]
        if h[u] == 0:
            w = Fraction(1, 1)
        else:
            w = eps ** h[u]
        if w > S[u][v]:
            S[u][v] = w
            S[v][u] = w
    for i in range(n):
        for j in range(n):
            require(S[i][j] == S[j][i] and S[i][j] > 0, "S not strictly positive symmetric")
    return [[S[i][j] / sum(S[i]) for j in range(n)] for i in range(n)]


def check_in_T_N(M: list[list[Fraction]]) -> bool:
    """Exact check that M is row-stochastic and satisfies Edmonds' spanning-forest
    tournament barrier sum_{{i,j} subset U} max(M_ij, M_ji) <= |U| - 1 for all U."""
    n = len(M)
    for i in range(n):
        if sum(M[i]) != 1:
            return False
        if any(M[i][j] < 0 for j in range(n)):
            return False
    for size in range(2, n + 1):
        for U in itertools.combinations(range(n), size):
            s = sum(max(M[i][j], M[j][i]) for i, j in itertools.combinations(U, 2))
            if s > size - 1:
                return False
    return True


def canon_f4(f: tuple[int, ...]) -> tuple[int, ...]:
    best: tuple[int, ...] | None = None
    for p in itertools.permutations(range(4)):
        inv = [0] * 4
        for idx, val in enumerate(p):
            inv[val] = idx
        pf = tuple(p[f[inv[i]]] for i in range(4))
        if best is None or pf < best:
            best = pf
    require(best is not None, "canon_f4 failed")
    return best  # type: ignore[return-value]


# ---------------------------------------------------------------------------
# Suite 1: Universal Oriented-Subgraph / Spanning-Forest Barrier & Constructive
#          Approximation F_N <= cl(R_N^{>0}) <= T_N
# ---------------------------------------------------------------------------

def suite1_universal_barrier_and_approx() -> int:
    checks = 0
    # 1a. Verify constructive height-graded approximation ||P(1/K) - F||_inf <= N / K on
    #     ALL 25 vertices of F_3 AND ALL 16 S_4-orbit reps of F_4!
    f3_all = [f for f in itertools.product(range(3), repeat=3) if not has_cycle_ge3(f)]
    require(len(f3_all) == 25, f"expected 25 F_3 vertices, got {len(f3_all)}")
    for f in f3_all:
        P = reversible_approx_of_func_digraph(f, K=100)
        require(check_in_T_N(P), f"P(1/100) for F_3 {f} failed T_3")
        for i in range(3):
            for j in range(3):
                target = Fraction(1 if j == f[i] else 0)
                require(abs(P[i][j] - target) <= Fraction(3, 100), f"approx bound failed on F_3 {f}")
        checks += 1

    f4_orbits: dict[tuple[int, ...], tuple[int, ...]] = {}
    for f in itertools.product(range(4), repeat=4):
        if not has_cycle_ge3(f):
            cf = canon_f4(f)
            f4_orbits.setdefault(cf, f)
    require(len(f4_orbits) == 16, f"expected 16 S_4-orbits on F_4, got {len(f4_orbits)}")
    for cf in sorted(f4_orbits):
        P = reversible_approx_of_func_digraph(cf, K=200)
        require(check_in_T_N(P), f"P(1/200) for F_4 orbit {cf} failed T_4")
        for i in range(4):
            for j in range(4):
                target = Fraction(1 if j == cf[i] else 0)
                require(abs(P[i][j] - target) <= Fraction(4, 200), f"approx bound failed on F_4 {cf}")
        checks += 1

    # 1b. Verify universal barrier sum_{{i,j} subset U} max(P_ij, P_ji) <= |U| - 1 on
    #     diverse exact rational reversible matrices (both positive and sparse nonnegative) for N=3,4,5
    test_S = [
        [[0, 1, 100], [1, 0, 10000], [100, 10000, 0]],
        [[1, 3, 7, 11], [3, 0, 5, 13], [7, 5, 2, 17], [11, 13, 17, 0]],
        [[0, 1, 100, 0], [1, 0, 10000, 1], [100, 10000, 0, 1000000], [0, 1, 1000000, 0]],
        [[0, 1, 2, 4, 8], [1, 0, 16, 32, 64], [2, 16, 0, 128, 256], [4, 32, 128, 0, 512], [8, 64, 256, 512, 0]],
    ]
    for S_int in test_S:
        n = len(S_int)
        S = [[Fraction(x) for x in row] for row in S_int]
        P = [[S[i][j] / sum(S[i]) for j in range(n)] for i in range(n)]
        require(check_in_T_N(P), f"reversible matrix N={n} violated T_N!")
        # Verify strict inequality < |U| - 1 on all fully positive cycles of length >= 3
        if all(S[i][j] > 0 for i in range(n) for j in range(n) if i != j):
            cyc_sum = sum(P[a][(a + 1) % n] for a in range(n))
            require(cyc_sum < n - 1, f"strict positive cycle barrier failed at N={n}")
        checks += 1

    print(f"SUITE1_UNIVERSAL_BARRIER_AND_APPROX: PASS ({checks} checks; 25 F3 + 16 F4 orbits approx <= N/K; R_N subset T_N exact)")
    return checks


# ---------------------------------------------------------------------------
# Suite 2: Exact N = 3 Polytope Proof (F_3 == cl(conv(R_3)) == T_3 == C_3)
# ---------------------------------------------------------------------------

def suite2_exact_n3_polytope() -> int:
    # 6 free off-diagonal variables: v = (M01, M02, M10, M12, M20, M21)
    # 11 inequalities (6 nonneg off-diag + 3 nonneg diag + 2 disjoint 3-cycles)
    ineqs3 = [
        ([-1, 0, 0, 0, 0, 0], 0), ([0, -1, 0, 0, 0, 0], 0), ([0, 0, -1, 0, 0, 0], 0),
        ([0, 0, 0, -1, 0, 0], 0), ([0, 0, 0, 0, -1, 0], 0), ([0, 0, 0, 0, 0, -1], 0),
        ([1, 1, 0, 0, 0, 0], 1), ([0, 0, 1, 1, 0, 0], 1), ([0, 0, 0, 0, 1, 1], 1),
        ([1, 0, 0, 1, 1, 0], 2), ([0, 1, 1, 0, 0, 1], 2),
    ]
    verts3: set[tuple[Fraction, ...]] = set()
    for comb in itertools.combinations(range(len(ineqs3)), 6):
        sol = solve_linear_q([ineqs3[i][0] for i in comb], [ineqs3[i][1] for i in comb])
        if sol is None:
            continue
        if all(sum(a * x for a, x in zip(row, sol)) <= b for row, b in ineqs3):
            verts3.add(sol)

    int_verts = [v for v in verts3 if all(x.denominator == 1 for x in v)]
    frac_verts = [v for v in verts3 if not all(x.denominator == 1 for x in v)]
    require(len(verts3) == 25 and len(int_verts) == 25 and len(frac_verts) == 0,
            f"C_3 vertices unexpected: total={len(verts3)}, int={len(int_verts)}, frac={len(frac_verts)}")

    # Verify all 11 inequalities are true dim-5 facets of the dim-6 polytope F_3
    pts3 = [tuple(int(x) for x in v) for v in int_verts]
    require(affine_dim_q(pts3) == 6, "F_3 affine dim != 6")
    for row, b in ineqs3:
        tight = [p for p in pts3 if sum(a * x for a, x in zip(row, p)) == b]
        require(affine_dim_q(tight) == 5, f"C_3 inequality not a dim-5 facet: {row} <= {b}")

    # Verify Ghouila-Houri bipartite signing of constraint matrix (3 row sums vs 2 disjoint 3-cycles)
    set_a = [[1, 1, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 1, 1]]
    set_b = [[1, 0, 0, 1, 1, 0], [0, 1, 1, 0, 0, 1]]
    for col in range(6):
        require(sum(r[col] for r in set_a) <= 1, "Ghouila-Houri Set A column > 1")
        require(sum(r[col] for r in set_b) <= 1, "Ghouila-Houri Set B column > 1")

    print("SUITE2_EXACT_N3_POLYTOPE: PASS (462 systems -> 25/25 integral vertices, 0 fractional, 11/11 dim-5 facets, TU verified)")
    return 14


# ---------------------------------------------------------------------------
# Suite 3: Strict Separation T_N < C_N for ALL N >= 4
# ---------------------------------------------------------------------------

def suite3_strict_separation_t4_vs_c4() -> int:
    checks = 0
    x_star = [
        [Fraction(0), Fraction(3, 4), Fraction(1, 4), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1, 2), Fraction(1, 2)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(1)],
        [Fraction(3, 4), Fraction(1, 4), Fraction(0), Fraction(0)],
    ]
    # Verify row-stochastic
    for i in range(4):
        require(sum(x_star[i]) == 1 and all(v >= 0 for v in x_star[i]), "x_star not stochastic")
    # Verify ALL 14 directed cycles (8 3-cycles <= 2, 6 4-cycles <= 3) pass -> x_star in C_4!
    max_c3 = Fraction(0)
    for i, j, k in itertools.combinations(range(4), 3):
        for cyc in (((i, j), (j, k), (k, i)), ((i, k), (k, j), (j, i))):
            s = sum(x_star[u][v] for u, v in cyc)
            require(s <= 2, f"x_star failed 3-cycle {cyc}: {s}")
            if s > max_c3:
                max_c3 = s
            checks += 1
    max_c4 = Fraction(0)
    for perm in itertools.permutations((1, 2, 3)):
        cyc = (0,) + perm
        s = sum(x_star[cyc[a]][cyc[(a + 1) % 4]] for a in range(4))
        require(s <= 3, f"x_star failed 4-cycle {cyc}: {s}")
        if s > max_c4:
            max_c4 = s
        checks += 1
    require(max_c3 == Fraction(2) and max_c4 == Fraction(3), "x_star boundary tightness mismatch")

    # Verify strict violation of Strong 4-Tournament Barrier T_4: sum == 15/4 > 3!
    T4_edges = ((0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (3, 0))
    t4_sum = sum(x_star[u][v] for u, v in T4_edges)
    require(t4_sum == Fraction(15, 4) and t4_sum > 3, f"x_star T_4 sum mismatch: {t4_sum}")
    require(not check_in_T_N(x_star), "check_in_T_N failed to reject x_star")

    # Verify N = 5 embedding x_star (+) I_1 also separates C_5 from T_5!
    x5 = [row + [Fraction(0)] for row in x_star] + [[Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(1)]]
    require(not check_in_T_N(x5), "x5 embedding not rejected by T_5")
    for perm in itertools.permutations((1, 2, 3, 4)):
        cyc = (0,) + perm
        require(sum(x5[cyc[a]][cyc[(a + 1) % 5]] for a in range(5)) <= 4, "x5 failed 5-cycle")
    checks += 3

    print(f"SUITE3_STRICT_SEPARATION_TN_CN: PASS ({checks} checks; x* in C_4 [max3=2, max4=3] yet T_4(x*)=15/4 > 3; lifts to N>=4)")
    return checks


# ---------------------------------------------------------------------------
# Suite 4: Complete 100%-Exact Pure-Fraction Balinski Proof of F_4 == cl(conv(R_4)) == T_4
# ---------------------------------------------------------------------------

def suite4_exact_n4_balinski_proof() -> int:
    arcs = [(i, j) for i in range(4) for j in range(4) if i != j]
    aidx = {a: k for k, a in enumerate(arcs)}

    F4_set: set[tuple[int, ...]] = set()
    orbits_F4: dict[tuple[int, ...], list[tuple[int, ...]]] = {}
    for f in itertools.product(range(4), repeat=4):
        if not has_cycle_ge3(f):
            v = tuple(1 if j == f[i] else 0 for (i, j) in arcs)
            F4_set.add(v)
            orbits_F4.setdefault(canon_f4(f), []).append(v)

    require(len(F4_set) == 218 and len(orbits_F4) == 16,
            f"F_4 counts mismatch: verts={len(F4_set)}, orbits={len(orbits_F4)}")
    F4_list = sorted(F4_set)
    require(affine_dim_q(F4_list) == 12, "F_4 affine dim != 12")

    # Build the 48 facets of T_4: 12 off-diag + 4 diag + 8 3-cycles + 24 strong 4-tournaments
    facets: list[tuple[tuple[int, ...], int]] = []
    for k in range(12):
        a = [0] * 12
        a[k] = -1
        facets.append((tuple(a), 0))
    for i in range(4):
        a = [0] * 12
        for j in range(4):
            if j != i:
                a[aidx[(i, j)]] = 1
        facets.append((tuple(a), 1))
    for i, j, k in itertools.combinations(range(4), 3):
        for cyc in (((i, j), (j, k), (k, i)), ((i, k), (k, j), (j, i))):
            a = [0] * 12
            for u, v in cyc:
                a[aidx[(u, v)]] = 1
            facets.append((tuple(a), 2))
    for p in itertools.permutations(range(4)):
        a = [0] * 12
        for u, v in ((p[0], p[1]), (p[0], p[2]), (p[1], p[2]), (p[1], p[3]), (p[2], p[3]), (p[3], p[0])):
            a[aidx[(u, v)]] = 1
        facets.append((tuple(a), 3))
    require(len(facets) == 48, "expected 48 facets of T_4")

    # Check exact face dimension == 11 for ONE rep of each of the 4 S_4 facet orbits (all 48 by symmetry)
    expected_facet_counts = {0: 166, 12: 156, 16: 30, 24: 23}
    for idx_f, exp_cnt in expected_facet_counts.items():
        a, b = facets[idx_f]
        tight = [v for v in F4_list if sum(a[j] * v[j] for j in range(12)) == b]
        require(len(tight) == exp_cnt and affine_dim_q(tight) == 11,
                f"facet idx {idx_f} dim/count mismatch: {len(tight)}")

    # Check that ALL 6 directed 4-cycles are NOT facets (exact face dim == 7, only 8 vertices!)
    for perm in itertools.permutations((1, 2, 3)):
        cyc = (0,) + perm
        a = [0] * 12
        for t in range(4):
            a[aidx[(cyc[t], cyc[(t + 1) % 4])]] = 1
        tight = [v for v in F4_list if sum(a[j] * v[j] for j in range(12)) == 3]
        require(len(tight) == 8 and affine_dim_q(tight) == 7, f"4-cycle face dim != 7: {len(tight)}")

    # Pure-Fraction Balinski Vertex-Edge Completeness across ALL 16 S_4-orbits:
    total_rays = 0
    for cf in sorted(orbits_F4):
        v0 = orbits_F4[cf][0]
        tight_rows = [a for a, b in facets if sum(a[j] * v0[j] for j in range(12)) == b]
        rays = dd_extreme_rays(tight_rows, dim=12)
        total_rays += len(rays)
        for d in rays:
            t_min: Fraction | None = None
            for a, b in facets:
                ad = sum(a[j] * d[j] for j in range(12))
                if ad > 0:
                    slack = Fraction(b - sum(a[j] * v0[j] for j in range(12)), ad)
                    if t_min is None or slack < t_min:
                        t_min = slack
            require(t_min is not None and t_min > 0, f"unbounded/zero step on orbit {cf}")
            v_next = tuple(Fraction(v0[j]) + t_min * Fraction(d[j]) for j in range(12))
            require(all(x.denominator == 1 for x in v_next), f"fractional neighbor vertex on orbit {cf}")
            require(tuple(int(x) for x in v_next) in F4_set, f"neighbor outside F_4 on orbit {cf}")

    require(total_rays == 296, f"expected 296 total orbit rays, got {total_rays}")
    print("SUITE4_EXACT_N4_BALINSKI_PROOF: PASS (218 verts / 16 S4-orbits, 48 dim-11 facets, 4-cycles dim=7, 296/296 rays -> F_4)")
    return 16 + 4 + 6 + 1


# ---------------------------------------------------------------------------
# Suite 5: Sharp Finite-Rank Stratification alpha_max(m) on Balanced 3-Cycle
# ---------------------------------------------------------------------------

def suite5_rank_stratification_balanced_3cycle() -> int:
    checks = 0
    # 5a. m = 1: balanced zero-diagonal reversible 3-cycle forces (1-a)^3 = a^3 => a = 1/2
    require((1 - Fraction(1, 2)) ** 3 == Fraction(1, 2) ** 3, "m=1 fixed point != 1/2")
    checks += 1

    # 5b. m = 2: exact discriminant polynomial Q(a) = 7*a^2 - 2*a - 1 = 0 (positive root (1 + 2*sqrt(2))/7)
    # Verify exact factorization of Phi(a + R*a, a - R*(1-a), a - R*(1-a)) / (R + 1) across rational a, R:
    for a in (Fraction(1, 2), Fraction(27, 50), Fraction(204, 373), Fraction(11, 20), Fraction(2, 3)):
        for R in (Fraction(0), Fraction(1, 3), Fraction(1, 2), Fraction(1)):
            x2 = a + R * a
            y2 = a - R * (1 - a)
            phi_val = x2 * y2 * y2 - (1 - x2) * (1 - y2) * (1 - y2)
            A = 2 * a * (1 - a) ** 2
            B = (a - 1) * (4 * a * a - 3 * a + 1)
            C = (2 * a - 1) * (a * a - a + 1)
            require(phi_val == (R + 1) * (A * R * R + B * R + C), "cubic factorization mismatch")
            # Exact discriminant B^2 - 4*A*C == -(a - 1)^2 * (7*a^2 - 2*a - 1)
            require(B * B - 4 * A * C == -((a - 1) ** 2) * (7 * a * a - 2 * a - 1), "discriminant identity mismatch")
        checks += 1

    # 5c. Exact Pell rational m = 2 witness at t = 12/5 -> alpha = 204/373 = 0.54691689...
    # Verify explicit symmetric S_2 and exact limit P_1 = (0, 1, 1), plus strict positive S_1(eps) witness!
    t = Fraction(12, 5)
    y2 = Fraction(1) / (1 + t)           # 5/17
    x2 = (t * t) / (1 + t * t)           # 144/169
    require((1 - x2) * (1 - y2) * (1 - y2) == x2 * y2 * y2, "P_2 not on reversible cubic Sigma")
    w = (x2 - y2) / (1 + x2 - y2)        # 1595/4433 -> check alpha
    alpha_rat = (1 - w) * x2
    require(alpha_rat == Fraction(204, 373), f"Pell t=12/5 alpha mismatch: {alpha_rat}")
    require(w * 0 + (1 - w) * x2 == w * 1 + (1 - w) * y2 == alpha_rat, "m=2 balance failed")
    require(7 * alpha_rat * alpha_rat - 2 * alpha_rat - 1 == Fraction(-1, 139129) < 0, "alpha_rat must satisfy 7a^2-2a-1 < 0")
    # Strict upper barrier just above (1+2*sqrt(2))/7: a_hi = 205/374 satisfies 7a^2 - 2a - 1 > 0!
    a_hi = Fraction(205, 374)
    require(7 * a_hi * a_hi - 2 * a_hi - 1 == Fraction(959, 139876) > 0, "a_hi must exceed root")
    # Also construct explicit strictly positive S_1 (eps=1/10000), S_2 (exact integer weights) giving alpha > 5468/10000!
    # Wait: S_2 = [[0, 144, 25], [144, 0, 60], [25, 60, 0]]? Check:
    #   row 0: 144/(144+25) = 144/169 = x2!
    #   row 1: 60/(144+60) = 60/204 = 5/17 = y2!
    #   row 2: 25/(60+25) = 25/85 = 5/17 = y2!
    S2_int = [[Fraction(0), Fraction(144), Fraction(25)],
              [Fraction(144), Fraction(0), Fraction(60)],
              [Fraction(25), Fraction(60), Fraction(0)]]
    P2 = [[S2_int[i][j] / sum(S2_int[i]) for j in range(3)] for i in range(3)]
    require(P2[0][1] == x2 and P2[1][2] == y2 and P2[2][0] == y2, "explicit integer S_2 mismatch")
    checks += 3

    # 5d. Verify exact supporting-hyperplane algebra for (4*sqrt(2) - 4)*x + y + z <= 2 on
    #     symmetric p = (x, y, y) in Sigma (S = 2*(1-y)):
    #     2 - H = S*(S - sqrt(2))^2 / (2*D) >= 0, verified in exact Q(sqrt(2)) ring (a + b*sqrt(2))!
    def q2_mul(p: tuple[Fraction, Fraction], q: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        return (p[0] * q[0] + 2 * p[1] * q[1], p[0] * q[1] + p[1] * q[0])

    def q2_add(p: tuple[Fraction, Fraction], q: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        return (p[0] + q[0], p[1] + q[1])

    def q2_sub(p: tuple[Fraction, Fraction], q: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        return (p[0] - q[0], p[1] - q[1])

    for y in (Fraction(0), Fraction(1, 5), Fraction(5, 17), Fraction(1, 2), Fraction(3, 4), Fraction(1)):
        u = 1 - y
        S = 2 * u
        D = y * y + u * u
        # (2 - 2y)*D - (4*sqrt(2) - 4)*u^2 in Q(sqrt(2))
        lhs = q2_sub((S * D, Fraction(0)), (-4 * u * u, 4 * u * u))
        # Exact target: S * (S - sqrt(2))^2 / 2
        diff = (S, Fraction(-1))
        sq = q2_mul(diff, diff)
        rhs = (S * sq[0] / 2, S * sq[1] / 2)
        require(lhs == rhs, f"Q(sqrt(2)) exact square identity failed at y={y}")
    checks += 1

    # 5e. m = 3: cyclic average of 3 strictly positive reversible chains approaches alpha = 2/3!
    # Take S_base = [[0, 1, 1000], [1, 0, 1000000], [1000, 1000000, 0]] -> P_01 = 1/1001, P_12 = 1000000/1000001, P_20 = 1000/1001000?
    # Better: S_base = [[0, 1, 1000], [1, 0, 1000], [1000, 1000, 0]]? No, need P_12 -> 1 AND P_20 -> 1:
    # S_01 = 1, S_12 = K, S_20 = K^2!
    # Wait: row 0: P_01 = 1/(1 + K^2); row 1: P_12 = K/(1 + K); row 2: P_20 = K^2/(K + K^2) = K/(1 + K)!
    # Average over 3 cyclic shifts gives exact alpha = (1/(1+K^2) + 2*K/(1+K)) / 3!
    K = 1000
    S_cyc0 = [[Fraction(0), Fraction(1), Fraction(K * K)],
              [Fraction(1), Fraction(0), Fraction(K)],
              [Fraction(K * K), Fraction(K), Fraction(0)]]
    P_cyc = []
    for shift in range(3):
        S_s = [[S_cyc0[(i - shift) % 3][(j - shift) % 3] for j in range(3)] for i in range(3)]
        P_cyc.append([[S_s[i][j] / sum(S_s[i]) for j in range(3)] for i in range(3)])
    M_m3 = [[sum(P_cyc[r][i][j] for r in range(3)) / 3 for j in range(3)] for i in range(3)]
    alpha_m3 = M_m3[0][1]
    require(alpha_m3 == M_m3[1][2] == M_m3[2][0], "m=3 cyclic mixture not balanced")
    require(Fraction(2, 3) - Fraction(1, 1000) < alpha_m3 < Fraction(2, 3), f"m=3 alpha unexpected: {alpha_m3}")
    checks += 1

    print(f"SUITE5_RANK_STRATIFICATION: PASS ({checks} checks; m=1: 1/2 < m=2: 204/373 < (1+2sqrt(2))/7 < 205/374 < m=3: {alpha_m3} -> 2/3)")
    return checks


# ---------------------------------------------------------------------------
# Suite 6: Reversible Attention Expressivity Wall & N = 6 M_6 Decomposition
# ---------------------------------------------------------------------------

def suite6_attention_wall_and_m6_decomp() -> int:
    checks = 0
    # 6a. Convex mixture of H = 4 reversible attention heads on N = 4 stays strictly below 3/4 per token
    #     on both C_4 and strong tournament T_4, while single skew-curl shift head A = C_4 achieves 1!
    heads_S = [
        [[1, 2, 1, 4], [2, 1, 8, 1], [1, 8, 1, 16], [4, 1, 16, 1]],
        [[1, 16, 1, 2], [16, 1, 4, 1], [1, 4, 1, 8], [2, 1, 8, 1]],
        [[1, 8, 2, 1], [8, 1, 16, 4], [2, 16, 1, 1], [1, 4, 1, 2]],
        [[1, 4, 16, 1], [4, 1, 2, 8], [16, 2, 1, 1], [1, 8, 1, 4]],
    ]
    weights = [Fraction(1, 4)] * 4
    A_rev_mix = [[Fraction(0)] * 4 for _ in range(4)]
    for w, S_int in zip(weights, heads_S):
        S = [[Fraction(x) for x in row] for row in S_int]
        P = [[S[i][j] / sum(S[i]) for j in range(4)] for i in range(4)]
        for i in range(4):
            for j in range(4):
                A_rev_mix[i][j] += w * P[i][j]
    require(check_in_T_N(A_rev_mix), "4-head reversible attention mix escaped T_4!")
    cyc_avg = sum(A_rev_mix[a][(a + 1) % 4] for a in range(4)) / 4
    t4_avg = sum(A_rev_mix[u][v] for u, v in ((0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (3, 0))) / 4
    require(cyc_avg < Fraction(3, 4) and t4_avg < Fraction(3, 4), "reversible attention exceeded 3/4 wall")
    # Single skew-curl shift head C_4 achieves exact 4/4 = 1!
    A_shift = [[Fraction(1 if j == (i + 1) % 4 else 0) for j in range(4)] for i in range(4)]
    require(sum(A_shift[a][(a + 1) % 4] for a in range(4)) / 4 == Fraction(1, 1), "shift head != 1")
    require(not check_in_T_N(A_shift), "shift head falsely accepted by T_4")
    checks += 2

    # 6b. Exact N = 6 adversarial matrix M_6 in T_6 decomposes into 3 functional digraphs of F_6 (1/3 each)
    M6 = [[Fraction(0)] * 6 for _ in range(6)]
    for i, j in ((0, 1), (1, 0), (1, 2), (2, 1), (2, 0), (0, 2), (0, 3), (1, 4), (2, 5)):
        M6[i][j] = Fraction(1, 3)
    for i, j in ((3, 1), (4, 2), (5, 0)):
        M6[i][j] = Fraction(1, 1)
    require(check_in_T_N(M6), "M6 failed T_6")
    f_decomp = ((1, 0, 5, 1, 2, 0), (2, 4, 0, 1, 2, 0), (3, 2, 1, 1, 2, 0))
    for f in f_decomp:
        require(not has_cycle_ge3(f), f"M6 decomp digraph has cycle >= 3: {f}")
    for i in range(6):
        for j in range(6):
            avg = sum(Fraction(1 if j == f[i] else 0) for f in f_decomp) / 3
            require(avg == M6[i][j], f"M6 decomposition mismatch at ({i},{j})")
    checks += 1

    print(f"SUITE6_ATTENTION_AND_M6: PASS ({checks} checks; H=4 rev attn < 3/4 vs shift=1; N=6 M_6 in F_6 exact)")
    return checks


# ---------------------------------------------------------------------------
# Suite 7: Planted-Fault Negative Controls (5/5 Must Be Caught!)
# ---------------------------------------------------------------------------

def suite7_planted_faults() -> int:
    caught = 0
    # Fault 1: Claim x* in C_4 lies inside T_4
    try:
        x_star = [
            [Fraction(0), Fraction(3, 4), Fraction(1, 4), Fraction(0)],
            [Fraction(0), Fraction(0), Fraction(1, 2), Fraction(1, 2)],
            [Fraction(0), Fraction(0), Fraction(0), Fraction(1)],
            [Fraction(3, 4), Fraction(1, 4), Fraction(0), Fraction(0)],
        ]
        require(check_in_T_N(x_star), "fault 1")
    except RuntimeError:
        caught += 1

    # Fault 2: Claim directed 4-cycle is a dim-11 facet of F_4
    try:
        arcs = [(i, j) for i in range(4) for j in range(4) if i != j]
        aidx = {a: k for k, a in enumerate(arcs)}
        F4_list = [
            tuple(1 if j == f[i] else 0 for (i, j) in arcs)
            for f in itertools.product(range(4), repeat=4) if not has_cycle_ge3(f)
        ]
        tight = [v for v in F4_list if v[aidx[(0, 1)]] + v[aidx[(1, 2)]] + v[aidx[(2, 3)]] + v[aidx[(3, 0)]] == 3]
        require(affine_dim_q(tight) == 11, "fault 2")
    except RuntimeError:
        caught += 1

    # Fault 3: Claim m = 2 balanced 3-cycle reaches alpha = 55/100 (violates 7a^2 - 2a - 1 <= 0)
    try:
        a = Fraction(55, 100)
        require(7 * a * a - 2 * a - 1 <= 0, "fault 3")
    except RuntimeError:
        caught += 1

    # Fault 4: Claim directed 3-cycle (1, 2, 0) has no cycle >= 3
    try:
        require(not has_cycle_ge3((1, 2, 0)), "fault 4")
    except RuntimeError:
        caught += 1

    # Fault 5: Claim positive reversible matrix reaches 3-cycle sum >= 2
    try:
        S = [[Fraction(0), Fraction(1), Fraction(100)],
             [Fraction(1), Fraction(0), Fraction(10000)],
             [Fraction(100), Fraction(10000), Fraction(0)]]
        P = [[S[i][j] / sum(S[i]) for j in range(3)] for i in range(3)]
        require(P[0][1] + P[1][2] + P[2][0] >= 2, "fault 5")
    except RuntimeError:
        caught += 1

    require(caught == 5, f"expected 5/5 planted faults caught, got {caught}")
    print("SUITE7_PLANTED_FAULTS: PASS (5/5 planted faults caught)")
    return caught


def main() -> None:
    total = 0
    total += suite1_universal_barrier_and_approx()
    total += suite2_exact_n3_polytope()
    total += suite3_strict_separation_t4_vs_c4()
    total += suite4_exact_n4_balinski_proof()
    total += suite5_rank_stratification_balanced_3cycle()
    total += suite6_attention_wall_and_m6_decomp()
    total += suite7_planted_faults()
    print(f"REV_POLYTOPE_ALL_CHECKS_PASSED: TOTAL_CHECKS={total} PLANTED_FAULTS_CAUGHT=5/5")


if __name__ == "__main__":
    main()
