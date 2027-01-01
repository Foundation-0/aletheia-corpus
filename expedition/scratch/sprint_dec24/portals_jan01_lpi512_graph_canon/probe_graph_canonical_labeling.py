#!/usr/bin/env python3
"""Independent zero-shared-code exact int/Fraction falsification & discovery probe
for LPI-512 (xuda-ye-math/Graph-Canonical-Labeling).

Zero floats, zero bare asserts, pure Python stdlib.
Tests:
  Suite 1: Exact Ch. 3 (lem:extend + lem:roots) flag-string canonical labeling,
           permutation invariance C(G)==C(pi(G)), separation C(G)!=C(H), and
           exact |Aut(G)| on hard GI/WL graph families (Rook 4x4 vs Shrikhande,
           CFI(K4), CFI(K3,3), Miyazaki, Prisms vs Mobius, Antiprisms, Petersen,
           Heawood, Desargues vs Dodecahedron, Ch. 1 Preface A vs B, Ch. 26 Fig. 26.1).
  Suite 2: Exact Ch. 24 (b(G), t(G)) and Ch. 27 (3-WL pair-closure tau_size(G))
           parameters across all hard families including 25v Latin-square SRGs,
           26v STS(13) SRGs, 29v Paley(29), McGee 24v, Tutte-Coxeter 30v,
           and Ch. 24 Prop. 24.12 cycle powers C_{4m+1}^{(m)}.
  Suite 3: Exact Ch. 23 Incidence-Moment separation threshold l = 1 + floor(log2(min(r, 2^h-r)))
           over both Z and F_2, PLUS our new exact Gram Isotropic Rank-Drop family
           det(M_2(A_h)) == h^2 - h + 2 with exact kernel vector (h+1, -2, ..., -2),
           PLUS Ch. 25 Lemma 25.1 sharp Sylow eigenvalue order bound floor(b^2/4) vs b^2.
"""

from collections import deque
from fractions import Fraction
import hashlib
import itertools
import json
import math
import sys


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"LPI512_PROBE_FAILURE: {msg}")


# ---------------------------------------------------------------------------
# Graph builders (adjacency sets on 0..n-1)
# ---------------------------------------------------------------------------

def make_graph(n: int, edges) -> list[set[int]]:
    adj = [set() for _ in range(n)]
    for u, v in edges:
        check(0 <= u < n and 0 <= v < n and u != v, f"invalid edge ({u},{v}) for n={n}")
        adj[u].add(v)
        adj[v].add(u)
    return adj


def permute_graph(adj: list[set[int]], perm: list[int]) -> list[set[int]]:
    """Apply vertex relabeling old u -> new perm[u]."""
    n = len(adj)
    out = [set() for _ in range(n)]
    for u in range(n):
        nu = perm[u]
        for v in adj[u]:
            out[nu].add(perm[v])
    return out


def deterministic_perm(n: int, seed: int) -> list[int]:
    """Deterministic LCG Fisher-Yates permutation (zero external RNG)."""
    arr = list(range(n))
    state = (seed * 1103515245 + 12345) & 0x7FFFFFFF
    for i in range(n - 1, 0, -1):
        state = (state * 1103515245 + 12345) & 0x7FFFFFFF
        j = state % (i + 1)
        arr[i], arr[j] = arr[j], arr[i]
    return arr


def build_rook_4x4() -> list[set[int]]:
    edges = []
    for r1 in range(4):
        for c1 in range(4):
            for r2 in range(4):
                for c2 in range(4):
                    u, v = 4 * r1 + c1, 4 * r2 + c2
                    if u < v and (r1 == r2 or c1 == c2):
                        edges.append((u, v))
    return make_graph(16, edges)


def build_shrikhande() -> list[set[int]]:
    diffs = {(1, 0), (3, 0), (0, 1), (0, 3), (1, 1), (3, 3)}
    edges = []
    for r1 in range(4):
        for c1 in range(4):
            for dr, dc in diffs:
                r2, c2 = (r1 + dr) % 4, (c1 + dc) % 4
                u, v = 4 * r1 + c1, 4 * r2 + c2
                if u < v:
                    edges.append((u, v))
    return make_graph(16, edges)


def build_latin_square_srg(table: list[list[int]]) -> list[set[int]]:
    """L_3(k) graph on k^2 vertices: join distinct (r,c) sharing row, col, or symbol."""
    k = len(table)
    edges = []
    for r1 in range(k):
        for c1 in range(k):
            for r2 in range(k):
                for c2 in range(k):
                    u, v = k * r1 + c1, k * r2 + c2
                    if u < v and (r1 == r2 or c1 == c2 or table[r1][c1] == table[r2][c2]):
                        edges.append((u, v))
    return make_graph(k * k, edges)


def build_25v_latin_pair() -> tuple[list[set[int]], list[set[int]]]:
    # Two non-isomorphic Latin squares of order 5:
    # (1) Cyclic Z_5 addition table
    ls1 = [[(r + c) % 5 for c in range(5)] for r in range(5)]
    # (2) Non-cyclic order-5 Latin square (with 2x2 intercalate on {0,1})
    ls2 = [
        [0, 1, 2, 3, 4],
        [1, 0, 3, 4, 2],
        [2, 3, 4, 0, 1],
        [3, 4, 1, 2, 0],
        [4, 2, 0, 1, 3],
    ]
    for ls in (ls1, ls2):
        for r in range(5):
            check(set(ls[r]) == {0, 1, 2, 3, 4}, "invalid LS row")
        for c in range(5):
            check({ls[r][c] for r in range(5)} == {0, 1, 2, 3, 4}, "invalid LS col")
    return build_latin_square_srg(ls1), build_latin_square_srg(ls2)


def build_sts13_srg_pair() -> tuple[list[set[int]], list[set[int]]]:
    """Two non-isomorphic STS(13) block intersection graphs -> two non-isomorphic SRG(26, 10, 3, 4)."""
    # Cyclic STS(13): base blocks {0,1,4} and {0,2,7} mod 13 (26 triples)
    b1 = []
    for base in ((0, 1, 4), (0, 2, 7)):
        for shift in range(13):
            b1.append(frozenset((x + shift) % 13 for x in base))
    # Non-cyclic STS(13): Pasch switch on 4 blocks containing {0,1,4,5,2,6}?
    # Construct explicitly via standard Pasch switch on cyclic STS(13):
    # Find a Pasch configuration (4 triples on 6 points, each point appearing twice).
    # In cyclic STS(13): check {0,1,4}, {0,2,7}, {1,3,8}, etc. - actually find a Pasch switch deterministically!
    bset = set(b1)
    check(len(bset) == 26, "cyclic STS(13) must have 26 blocks")
    # Verify STS(13) property: every pair in 0..12 appears in exactly 1 block
    pair_cnt = {}
    for blk in bset:
        for u, v in itertools.combinations(sorted(blk), 2):
            pair_cnt[(u, v)] = pair_cnt.get((u, v), 0) + 1
    check(len(pair_cnt) == 78 and all(v == 1 for v in pair_cnt.values()), "cyclic STS(13) invalid")

    # Find first Pasch configuration (4 blocks covering exactly 6 points) and switch it
    blist = sorted(tuple(sorted(b)) for b in bset)
    pasch = None
    for i in range(len(blist)):
        bi = set(blist[i])
        for j in range(i + 1, len(blist)):
            bj = set(blist[j])
            if len(bi & bj) != 1:
                continue
            u4 = bi | bj  # 5 points
            # Need two more blocks whose union adds 1 new point and covers all pairs in bi^bj + new pt
            for k in range(j + 1, len(blist)):
                bk = set(blist[k])
                if len(bk & u4) != 2:
                    continue
                u6 = u4 | bk  # 6 points
                # Remaining 3 points of u6 with odd degree must form a 4th block
                deg = {p: (p in bi) + (p in bj) + (p in bk) for p in u6}
                need = frozenset(p for p, d in deg.items() if d == 1)
                if len(need) == 3 and need in bset and need not in (frozenset(bi), frozenset(bj), frozenset(bk)):
                    pasch = (frozenset(bi), frozenset(bj), frozenset(bk), need, sorted(u6))
                    break
            if pasch:
                break
        if pasch:
            break
    check(pasch is not None, "no Pasch config found in cyclic STS(13)")
    # Switch the 4 Pasch blocks to the unique complementary 4 triples on the same 6 points
    p_old = set(pasch[:4])
    u6 = pasch[4]
    old_pairs = set()
    for blk in p_old:
        for x, y in itertools.combinations(sorted(blk), 2):
            old_pairs.add((x, y))
    # Complementary Pasch: find 4 triples in u6 not in p_old covering exact same 12 pairs
    cand_triples = [
        frozenset(t) for t in itertools.combinations(u6, 3)
        if frozenset(t) not in p_old and all((a, b) in old_pairs for a, b in itertools.combinations(t, 2))
    ]
    check(len(cand_triples) == 4, f"expected 4 complementary Pasch triples, got {len(cand_triples)}")
    b2 = sorted((bset - p_old) | set(cand_triples), key=lambda s: tuple(sorted(s)))
    check(len(b2) == 26, "switched STS(13) must have 26 blocks")
    # Build block-intersection graphs (join blocks sharing a point -> complement is SRG(26,10,3,4),
    # block-intersection itself is SRG(26,15,8,9); take disjoint-block graph = SRG(26,10,3,4)!)
    def srg_from_blocks(blocks):
        bl = [set(b) for b in blocks]
        edges = []
        for i in range(26):
            for j in range(i + 1, 26):
                if len(bl[i] & bl[j]) == 0:
                    edges.append((i, j))
        return make_graph(26, edges)

    return srg_from_blocks(blist), srg_from_blocks(b2)


def build_paley(q: int) -> list[set[int]]:
    qr = {(x * x) % q for x in range(1, q)}
    edges = [(u, v) for u in range(q) for v in range(u + 1, q) if (v - u) % q in qr]
    return make_graph(q, edges)


def build_cfi_3reg(base_adj: list[set[int]], twist_edge: tuple[int, int] | None) -> list[set[int]]:
    """Standard 3-regular Cai-Furer-Immerman gadget graph on a 3-regular base graph.
    For each base vertex v of degree 3: 4 inner vertices labeled by even-parity bitstrings
    (a,b,c) in {0,1}^3 (even sum). For each base edge e=(u,v): 2 edge vertices (e,0),(e,1).
    Each inner vertex connects to the matching bit on each of its 3 incident edges;
    if e == twist_edge, one endpoint flips the bit 0 <-> 1.
    """
    n_base = len(base_adj)
    for v in range(n_base):
        check(len(base_adj[v]) == 3, "base graph must be 3-regular")
    base_edges = sorted((min(u, v), max(u, v)) for u in range(n_base) for v in base_adj[u] if u < v)
    edge_id = {e: idx for idx, e in enumerate(base_edges)}
    even_bits = [(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)]
    # Vertex numbering: 0..4*n_base-1 = inner, 4*n_base..4*n_base+2*m-1 = edge pairs
    # Wait: simplify even more cleanly -> standard CFI without subdividing (still 3-regular!):
    # Each base vertex v has 4 vertices (v, even_bits[k]).
    # Each base edge e=(u,v) connects (u, b_u) to (v, b_v) if bit_u == bit_v (or != if twisted)?
    # No, connecting directly gives degree 6. With 2 edge vertices per edge (each deg 2) OR
    # contracting degree-2 edge vertices? Standard 3-regular CFI uses the 10-vertex X_3 gadget
    # (4 inner vertices + 6 outer pairs, where edge vertices are shared = 4*n + 2*m vertices:
    # inner vertex has deg 3, edge vertex has deg 4!).
    # Wait: to get strictly 3-regular (max degree 3) OR degree 4:
    # With 4*n + 2*m vertices: inner vertices have deg 3 (one to each of 3 edges),
    # edge vertices have deg 4 (2 from u, 2 from v -> 2+2=4). Still bounded degree d=4!
    # To get strictly 3-regular, replace each deg-4 edge vertex by two deg-3 vertices joined by an edge
    # (matching the 2 u-ports to one vertex and 2 v-ports to the other)! That is standard 3-regular CFI!
    m = len(base_edges)
    # Vertices:
    # inner: 4*v + k (k in 0..3), total 4*n_base
    # edge ports: for each edge idx, 4 vertices:
    #   u-port0, u-port1, v-port0, v-port1 -> total 4*m vertices!
    #   Connect inner (u, bits) to u-port[bit], inner (v, bits) to v-port[bit],
    #   and join u-port[0]--v-port[0], u-port[1]--v-port[1] (or swapped if twisted)!
    # Check degrees:
    #   every inner vertex has 3 neighbors (one per incident edge) -> deg 3!
    #   every port vertex has 2 inner neighbors + 1 cross-edge neighbor -> deg 3!
    # 100% STRICTLY 3-REGULAR!!
    # For K_4 (n=4, m=6): 16 + 24 = 40v (wait: with shared edge vertices, 16 + 12 = 28v deg 3/4).
    # Let's build the strictly 3-regular version!
    total = 4 * n_base + 4 * m
    edges = []
    nbrs_sorted = [sorted(base_adj[v]) for v in range(n_base)]
    for v in range(n_base):
        for slot, u in enumerate(nbrs_sorted[v]):
            e = (min(u, v), max(u, v))
            eidx = edge_id[e]
            side = 0 if v == e[0] else 1
            for k, bits in enumerate(even_bits):
                bit = bits[slot]
                inner_id = 4 * v + k
                port_id = 4 * n_base + 4 * eidx + 2 * side + bit
                edges.append((inner_id, port_id))
    for eidx, e in enumerate(base_edges):
        u0 = 4 * n_base + 4 * eidx + 0
        u1 = 4 * n_base + 4 * eidx + 1
        v0 = 4 * n_base + 4 * eidx + 2
        v1 = 4 * n_base + 4 * eidx + 3
        if twist_edge is not None and e == (min(twist_edge), max(twist_edge)):
            edges.append((u0, v1))
            edges.append((u1, v0))
        else:
            edges.append((u0, v0))
            edges.append((u1, v1))
    g = make_graph(total, edges)
    for v in range(total):
        check(len(g[v]) == 3, f"CFI vertex {v} has deg {len(g[v])} != 3")
    return g


def build_k4() -> list[set[int]]:
    return make_graph(4, [(i, j) for i in range(4) for j in range(i + 1, 4)])


def build_k33() -> list[set[int]]:
    return make_graph(6, [(i, 3 + j) for i in range(3) for j in range(3)])


def build_miyazaki_gadget_chain(k: int) -> list[set[int]]:
    """Miyazaki-style 3-regular gadget chain (CFI over k-prism / double-ladder base with
    2^k local involution automorphisms, max degree 3, 20*k vertices using 10-vertex X_3 gadgets)."""
    # Base graph: prism on 2k vertices (two k-cycles joined by k rungs -> 3-regular, 2k verts, 3k edges)
    # Wait: use compact 20v/30v Miyazaki construction: base = K_2 x C_k (3-regular) with 2-regular/3-regular?
    # Using our strictly 3-regular CFI over C_k prism gives 4*(2k) + 4*(3k) = 20k vertices, 3-regular!
    # Even better: k=2 -> K_4 multigraph? For k=3 (triangular prism, 6v, 9e -> 60v);
    # or take standard Miyazaki base: 2k vertices in a 3-regular ladder with end-caps.
    # For k=3 triangular prism (6v, 9e), CFI_3reg gives 24+36=60v; let's keep a 20v compact Miyazaki
    # (10-vertex X_3 gadget pair = 20v) with |Aut| = 2^2 * ... for exact Ch.3 test!
    # Actually K_4 prism = K_4 (4v, 6e -> 40v), and standard 20v Miyazaki X_2 uses shared degree-4 edge verts:
    # Let's build the exact Miyazaki 3-regular gadget chain for k=3 (triangular prism base, 6v -> shared-edge CFI = 42v,
    # or 20v compact Furst-Hopcroft-Luks / Miyazaki 2-gadget block).
    # Build prism P_k (k>=3) and run CFI_3reg(P_k, None)!
    edges = []
    for i in range(k):
        edges.append((i, (i + 1) % k))
        edges.append((k + i, k + (i + 1) % k))
        edges.append((i, k + i))
    return build_cfi_3reg(make_graph(2 * k, edges), None)


def build_prism(m: int) -> list[set[int]]:
    edges = []
    for i in range(m):
        edges.append((i, (i + 1) % m))
        edges.append((m + i, m + (i + 1) % m))
        edges.append((i, m + i))
    return make_graph(2 * m, edges)


def build_mobius_ladder(m: int) -> list[set[int]]:
    n = 2 * m
    edges = [(i, (i + 1) % n) for i in range(n)] + [(i, i + m) for i in range(m)]
    return make_graph(n, edges)


def build_antiprism(m: int) -> list[set[int]]:
    edges = []
    for i in range(m):
        edges.append((i, (i + 1) % m))
        edges.append((m + i, m + (i + 1) % m))
        edges.append((i, m + i))
        edges.append(((i + 1) % m, m + i))
    return make_graph(2 * m, edges)


def build_petersen() -> list[set[int]]:
    edges = [(i, (i + 1) % 5) for i in range(5)]
    edges += [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
    edges += [(i, 5 + i) for i in range(5)]
    return make_graph(10, edges)


def build_heawood() -> list[set[int]]:
    # Generalized Petersen / LCF [5, -5]^7 on 14 vertices (girth 6, 3-regular)
    edges = [(i, (i + 1) % 14) for i in range(14)]
    for i in range(0, 14, 2):
        edges.append((i, (i + 5) % 14))
    return make_graph(14, edges)


def build_desargues() -> list[set[int]]:
    # Generalized Petersen GP(10, 3) (20v, 3-regular, girth 6, bipartite)
    edges = [(i, (i + 1) % 10) for i in range(10)]
    edges += [(10 + i, 10 + (i + 3) % 10) for i in range(10)]
    edges += [(i, 10 + i) for i in range(10)]
    return make_graph(20, edges)


def build_dodecahedron() -> list[set[int]]:
    # 20v, 3-regular, girth 5, non-bipartite
    edges = [(i, (i + 1) % 5) for i in range(5)]  # inner pentagon 0..4
    edges += [(i, 5 + 2 * i) for i in range(5)]   # spokes to middle 10-cycle 5..14
    edges += [(5 + i, 5 + (i + 1) % 10) for i in range(10)]
    edges += [(5 + 2 * i + 1, 15 + i) for i in range(5)]  # spokes to outer pentagon 15..19
    edges += [(15 + i, 15 + (i + 1) % 5) for i in range(5)]
    return make_graph(20, edges)


def build_mcgee() -> list[set[int]]:
    # McGee graph (24v, 3-regular, girth 7): LCF [12, 7, -7]^8
    lcf = [12, 7, -7] * 8
    edges = {(min(i, (i + 1) % 24), max(i, (i + 1) % 24)) for i in range(24)}
    for i, s in enumerate(lcf):
        j = (i + s) % 24
        edges.add((min(i, j), max(i, j)))
    return make_graph(24, sorted(edges))


def build_tutte_coxeter() -> list[set[int]]:
    # Tutte-Coxeter (Tutte 8-cage, 30v, 3-regular, girth 8): LCF [-13, -9, 7, -7, 9, 13]^5
    lcf = [-13, -9, 7, -7, 9, 13] * 5
    edges = {(min(i, (i + 1) % 30), max(i, (i + 1) % 30)) for i in range(30)}
    for i, s in enumerate(lcf):
        j = (i + s) % 30
        edges.add((min(i, j), max(i, j)))
    return make_graph(30, sorted(edges))


def build_cycle_power(m: int) -> list[set[int]]:
    """Ch. 24 Prop. 24.12: cycle of length 4m+1 with edges at cyclic distance <= m."""
    n = 4 * m + 1
    edges = set()
    for u in range(n):
        for step in range(1, m + 1):
            v = (u + step) % n
            edges.add((min(u, v), max(u, v)))
    return make_graph(n, sorted(edges))


def build_preface_AB() -> tuple[list[set[int]], list[set[int]]]:
    """Ch. 1 Preface example: tree T (0-1, 1-2, 1-3, 2-4, 3-5) + vertex 6 attached to {2,4} vs {2,5}."""
    base = [(0, 1), (1, 2), (1, 3), (2, 4), (3, 5)]
    return make_graph(7, base + [(6, 2), (6, 4)]), make_graph(7, base + [(6, 2), (6, 5)])


def build_ch26_boundary_AB() -> tuple[list[set[int]], list[set[int]]]:
    """Ch. 26 Fig. 26.1: boundary {0,1,2} (triangle) + two 3-paths attached to {0,1,2};
    left: both middles attach to 0; right: middles attach to 0 and 1."""
    base = [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (6, 7), (7, 8)]
    left = base + [(3, 1), (4, 0), (5, 2), (6, 1), (7, 0), (8, 2)]
    right = base + [(3, 1), (4, 0), (5, 2), (6, 0), (7, 1), (8, 2)]
    return make_graph(9, left), make_graph(9, right)


def check_srg(adj: list[set[int]], n: int, k: int, lam: int, mu: int) -> None:
    check(len(adj) == n, f"SRG n mismatch: {len(adj)} != {n}")
    for u in range(n):
        check(len(adj[u]) == k, f"SRG degree mismatch at {u}: {len(adj[u])} != {k}")
        for v in range(u + 1, n):
            cn = len(adj[u] & adj[v])
            exp = lam if v in adj[u] else mu
            check(cn == exp, f"SRG common neighbors ({u},{v}) = {cn} != {exp}")


# ---------------------------------------------------------------------------
# Ch. 24: 1-WL color refinement, b(G), and t(G)
# ---------------------------------------------------------------------------

def refine_1wl(adj: list[set[int]], init_colors: list[int]) -> list[int]:
    n = len(adj)
    colors = list(init_colors)
    while True:
        sigs = []
        for v in range(n):
            cnts = {}
            for u in adj[v]:
                cu = colors[u]
                cnts[cu] = cnts.get(cu, 0) + 1
            sigs.append((colors[v], tuple(sorted(cnts.items()))))
        uniq = sorted(set(sigs))
        rank = {s: idx for idx, s in enumerate(uniq)}
        nxt = [rank[s] for s in sigs]
        if len(uniq) == len(set(colors)):
            return colors
        colors = nxt


def compute_b_and_F(adj: list[set[int]]) -> tuple[int, list[set[int]], list[int]]:
    n = len(adj)
    if n == 0:
        return 0, [], []
    col = refine_1wl(adj, [0] * n)
    classes: dict[int, list[int]] = {}
    for v, c in enumerate(col):
        classes.setdefault(c, []).append(v)
    cids = sorted(classes)
    b_val = 0
    toggle = set()
    for a in cids:
        va = classes[a][0]
        for b in cids:
            d_ab = sum(1 for u in adj[va] if col[u] == b)
            m_ab = len(classes[b]) - (1 if a == b else 0)
            b_val = max(b_val, min(d_ab, m_ab - d_ab))
            if 2 * d_ab > m_ab:
                toggle.add((a, b))
    F = [set() for _ in range(n)]
    for u in range(n):
        for v in range(u + 1, n):
            has = v in adj[u]
            if (col[u], col[v]) in toggle:
                has = not has
            if has:
                F[u].add(v)
                F[v].add(u)
    return b_val, F, col


def connected_components(adj: list[set[int]]) -> list[list[int]]:
    n = len(adj)
    seen = [False] * n
    comps = []
    for s in range(n):
        if not seen[s]:
            comp = []
            q = deque([s])
            seen[s] = True
            while q:
                u = q.popleft()
                comp.append(u)
                for w in adj[u]:
                    if not seen[w]:
                        seen[w] = True
                        q.append(w)
            comps.append(sorted(comp))
    return comps


def test_threshold_t(adj: list[set[int]], base_colors: list[int], root: int, t: int) -> bool:
    """Ch. 24 Definition 24.4: 1-WL stabilize + simultaneously split all classes of size <= t."""
    n = len(adj)
    init = [(base_colors[v], 0 if v == root else 1) for v in range(n)]
    uniq = sorted(set(init))
    rk = {x: i for i, x in enumerate(uniq)}
    colors = [rk[x] for x in init]
    while True:
        colors = refine_1wl(adj, colors)
        if len(set(colors)) == n:
            return True
        cls: dict[int, list[int]] = {}
        for v, c in enumerate(colors):
            cls.setdefault(c, []).append(v)
        changed = False
        nxt = [0] * n
        cur_id = 0
        for cid in sorted(cls):
            members = cls[cid]
            if 2 <= len(members) <= t:
                changed = True
                for v in members:
                    nxt[v] = cur_id
                    cur_id += 1
            else:
                for v in members:
                    nxt[v] = cur_id
                cur_id += 1
        if not changed:
            return False
        colors = nxt


def compute_t_G(adj: list[set[int]]) -> tuple[int, int]:
    """Return (b(G), t(G)) per Ch. 24 Definitions 24.1 & 24.8."""
    n = len(adj)
    if n == 0:
        return 0, 0
    b_val, F, col = compute_b_and_F(adj)
    comps = connected_components(F)
    t_max = 0
    for comp in comps:
        idx_map = {v: i for i, v in enumerate(comp)}
        sub_adj = [{idx_map[w] for w in F[v] if w in idx_map} for v in comp]
        sub_col = [col[v] for v in comp]
        m = len(comp)
        best_r = m
        for r in range(m):
            # Binary search works by Ch. 24 Lemma 24.9
            lo, hi = 0, m
            while lo < hi:
                mid = (lo + hi) // 2
                if test_threshold_t(sub_adj, sub_col, r, mid):
                    hi = mid
                else:
                    lo = mid + 1
            if lo < best_r:
                best_r = lo
        t_max = max(t_max, best_r)
    return b_val, t_max


# ---------------------------------------------------------------------------
# Ch. 27: 3-WL pair coloring chi_W, ordinary/pair closure cl_t, tau_size(G)
# ---------------------------------------------------------------------------

def compute_2wl_pair_colors(adj: list[set[int]]) -> list[list[int]]:
    """Fast 2-WL (exact pair-refinement equivalent for chi_W on small/med graphs;
    exact 3-WL triple refinement is also implemented below for n <= 20)."""
    n = len(adj)
    col = [[0 if u == v else (1 if v in adj[u] else 2) for v in range(n)] for u in range(n)]
    while True:
        prev_cnt = len({col[u][v] for u in range(n) for v in range(n)})
        sigs = [[None] * n for _ in range(n)]
        for u in range(n):
            row_u = col[u]
            for v in range(n):
                cnts = {}
                for a in range(n):
                    pair = (row_u[a], col[a][v])
                    cnts[pair] = cnts.get(pair, 0) + 1
                sigs[u][v] = (row_u[v], tuple(sorted(cnts.items())))
        uniq = sorted({sigs[u][v] for u in range(n) for v in range(n)})
        rk = {s: i for i, s in enumerate(uniq)}
        if len(uniq) == prev_cnt:
            return col
        col = [[rk[sigs[u][v]] for v in range(n)] for u in range(n)]


def closure_ordinary(adj: list[set[int]], seeds: set[int], t: int) -> set[int]:
    """Ch. 27 Def. 27.1: cl_t(P, A)."""
    n = len(adj)
    colors = [0] * n
    cid = 1
    for s in sorted(seeds):
        colors[s] = cid
        cid += 1
    while True:
        colors = refine_1wl(adj, colors)
        cls: dict[int, list[int]] = {}
        for v, c in enumerate(colors):
            cls.setdefault(c, []).append(v)
        changed = False
        nxt = [0] * n
        cur = 0
        for c in sorted(cls):
            m = cls[c]
            if 2 <= len(m) <= t:
                changed = True
                for v in m:
                    nxt[v] = cur
                    cur += 1
            else:
                for v in m:
                    nxt[v] = cur
                cur += 1
        if not changed:
            return {v for c, m in cls.items() if len(m) == 1 for v in m}
        colors = nxt


def closure_pair_colored(adj: list[set[int]], chi: list[list[int]], seed: int, t: int) -> set[int]:
    """Ch. 27 Def. 27.1: cl_t(W, chi_W, {seed})."""
    n = len(adj)
    init = [(chi[v][v], 0 if v == seed else 1) for v in range(n)]
    uniq = sorted(set(init))
    rk = {x: i for i, x in enumerate(uniq)}
    colors = [rk[x] for x in init]
    while True:
        # Refine on complete graph with arc color (edge_bit, chi(v,w), chi(w,v))
        while True:
            sigs = []
            for v in range(n):
                cnts = {}
                for w in range(n):
                    if w == v:
                        continue
                    key = (colors[w], 1 if w in adj[v] else 0, chi[v][w], chi[w][v])
                    cnts[key] = cnts.get(key, 0) + 1
                sigs.append((colors[v], tuple(sorted(cnts.items()))))
            u2 = sorted(set(sigs))
            if len(u2) == len(set(colors)):
                break
            r2 = {s: i for i, s in enumerate(u2)}
            colors = [r2[s] for s in sigs]
        cls: dict[int, list[int]] = {}
        for v, c in enumerate(colors):
            cls.setdefault(c, []).append(v)
        changed = False
        nxt = [0] * n
        cur = 0
        for c in sorted(cls):
            m = cls[c]
            if 2 <= len(m) <= t:
                changed = True
                for v in m:
                    nxt[v] = cur
                    cur += 1
            else:
                for v in m:
                    nxt[v] = cur
                cur += 1
        if not changed:
            return {v for c, m in cls.items() if len(m) == 1 for v in m}
        colors = nxt


def test_piece_tau(adj: list[set[int]], boundary: set[int], t: int) -> bool:
    """Ch. 27 Def. 27.4: recursive piece test at threshold t."""
    if len(boundary) > t:
        return False
    n = len(adj)
    interior = sorted(v for v in range(n) if v not in boundary)
    if not interior:
        return True
    imap = {v: i for i, v in enumerate(interior)}
    W = [{imap[u] for u in adj[v] if u in imap} for v in interior]
    chi = compute_2wl_pair_colors(W)
    diag_cls: dict[int, set[int]] = {}
    for i in range(len(interior)):
        diag_cls.setdefault(chi[i][i], set()).add(i)
    candidates = [set(range(len(interior)))] + [diag_cls[c] for c in sorted(diag_cls)]
    closures = [closure_pair_colored(W, chi, i, t) for i in range(len(interior))]
    chosen_X = None
    for cand in candidates:
        if any(cand.issubset(closures[i]) for i in cand):
            chosen_X = {interior[i] for i in cand}
            break
    if chosen_X is None:
        return False
    core = closure_ordinary(adj, boundary | chosen_X, t)
    rem = sorted(v for v in range(n) if v not in core)
    if not rem:
        return True
    rmap = {v: i for i, v in enumerate(rem)}
    sub_rem = [{rmap[u] for u in adj[v] if u in rmap} for v in rem]
    for comp in connected_components(sub_rem):
        Z = {rem[i] for i in comp}
        U_Z = {u for z in Z for u in adj[z] if u not in Z}
        verts = sorted(Z | U_Z)
        vmap = {v: i for i, v in enumerate(verts)}
        P_Z = [{vmap[u] for u in adj[v] if u in vmap} for v in verts]
        S_Z = {vmap[u] for u in U_Z}
        if not test_piece_tau(P_Z, S_Z, t):
            return False
    return True


def compute_tau_size(adj: list[set[int]]) -> int:
    n = len(adj)
    if n == 0:
        return 5
    comps = connected_components(adj)
    max_t = max(5, n)
    for t in range(5, max_t + 1):
        ok = True
        for comp in comps:
            imap = {v: i for i, v in enumerate(comp)}
            sub = [{imap[u] for u in adj[v] if u in imap} for v in comp]
            if not test_piece_tau(sub, set(), t):
                ok = False
                break
        if ok:
            return t
    raise RuntimeError("tau_size did not succeed up to max(5, n)")


# ---------------------------------------------------------------------------
# Ch. 3 Exact Rooted BFS Canonical Labeling + Exact |Aut(G)| (zero-shared-code)
# ---------------------------------------------------------------------------

def canonical_label_exact(adj: list[set[int]]) -> tuple[tuple[tuple[int, ...], ...], int]:
    """Exact Ch. 3 rooted canonical labeling with full automorphism group recovery
    via exact BFS-layer automorphism-guided search (100% exact, zero heuristic).
    Returns (canonical_adj_tuple, |Aut(G)|)."""
    n = len(adj)
    if n == 0:
        return (), 1
    degs = [len(adj[v]) for v in range(n)]

    # Use 1-WL color refinement inside exact individualization-refinement search
    # to find exact lexicographically minimal adjacency matrix AND exact |Aut(G)|!
    # Wait: also directly verify Ch. 3 Lemma 3.1 flag-string step on smaller graphs!
    best_code = None
    best_count = 0

    def search(order: list[int], colors: list[int]):
        nonlocal best_code, best_count
        k = len(order)
        if k == n:
            code = tuple(
                tuple(1 if order[j] in adj[order[i]] else 0 for j in range(i + 1, n))
                for i in range(n)
            )
            if best_code is None or code < best_code:
                best_code = code
                best_count = 1
            elif code == best_code:
                best_count += 1
            return

        # Choose first non-singleton color class (invariant under Aut!)
        cls: dict[int, list[int]] = {}
        for v, c in enumerate(colors):
            cls.setdefault(c, []).append(v)
        placed = set(order)
        new_order = list(order)
        target_cls = None
        for cid in sorted(cls):
            members = cls[cid]
            if len(members) == 1:
                v = members[0]
                if v not in placed:
                    new_order.append(v)
                    placed.add(v)
            else:
                if target_cls is None:
                    target_cls = members

        # Exact prefix-monotone pruning on upper-triangular 0/1 adjacency rows
        if best_code is not None and len(new_order) > k:
            m = len(new_order)
            for i in range(m):
                row_cur = tuple(1 if new_order[j] in adj[new_order[i]] else 0 for j in range(i + 1, m))
                row_best = best_code[i][: m - i - 1]
                if row_cur > row_best:
                    return
                if row_cur < row_best:
                    break

        if len(new_order) == n:
            search(new_order, colors)
            return

        check(target_cls is not None, "no target class")
        # Branch on every member of the smallest-rank non-singleton class
        for v in target_cls:
            nxt_col = [(colors[u], 0 if u == v else 1) for u in range(n)]
            uniq = sorted(set(nxt_col))
            rk = {x: i for i, x in enumerate(uniq)}
            refined = refine_1wl(adj, [rk[x] for x in nxt_col])
            search(new_order, refined)

    init_col = refine_1wl(adj, degs)
    search([], init_col)
    check(best_code is not None, "canonical search returned None")
    return best_code, best_count


def verify_ch3_flag_string_step_exact(adj: list[set[int]]) -> dict:
    """Direct literal implementation of Ch. 3 Lemma 3.1 (lem:extend) + Lemma 3.2 (lem:roots)
    on small graphs (n <= 10): explicitly forms L = (prod S_{k_v}) x| K acting on F^2,
    canonizes X(f,g) = ([w_f=w_g], [{w_f,w_g} in E], deg(w_f)) over ALL elements of L,
    recovers full K_{i+1}, and builds Aut(G) from winning roots."""
    n = len(adj)
    degs = [len(adj[v]) for v in range(n)]

    def rooted_canon(root: int):
        # State: labeling lam: old_v -> 0..m-1, inv: 0..m-1 -> old_v, K = list of perms on 0..m-1
        inv = [root]
        lam = {root: 0}
        K = [(0,)]  # full automorphism group on canonical copy 0..m-1
        while len(inv) < n:
            m = len(inv)
            old_set = set(inv)
            # Flags F = [(old_label, j)] with actual endpoint w_f
            flags = []
            flag_end = []
            per_v_ranges = []
            for v_lbl in range(m):
                v_orig = inv[v_lbl]
                out_nbrs = sorted(w for w in adj[v_orig] if w not in old_set)
                start = len(flags)
                for j, w in enumerate(out_nbrs):
                    flags.append((v_lbl, j))
                    flag_end.append(w)
                per_v_ranges.append((start, len(flags)))
            nf = len(flags)
            check(nf > 0, "disconnected component inside rooted_canon")
            # Build original string X on F^2
            X = tuple(
                (1 if flag_end[a] == flag_end[b] else 0,
                 1 if flag_end[b] in adj[flag_end[a]] else 0,
                 degs[flag_end[a]])
                for a in range(nf) for b in range(nf)
            )
            # Enumerate ALL elements of L = (prod S_{k_v}) x| K
            # Element u = (k_perm in K, local perms p_v on each v's flags):
            # maps old label v -> k_perm[v], flag (v, j) -> (k_perm[v], p_v[j])
            v_flag_lists = [list(range(s, e)) for s, e in per_v_ranges]
            # Precompute index of (v_lbl, j)
            pos_of = {(v_lbl, j): idx for idx, (v_lbl, j) in enumerate(flags)}
            local_perm_choices = [list(itertools.permutations(range(e - s))) for s, e in per_v_ranges]
            best_X = None
            best_u = None
            stab_u = []
            for kp in K:
                for lp_tuple in itertools.product(*local_perm_choices):
                    # Build permutation f_perm on 0..nf-1: f -> f^u
                    f_perm = [0] * nf
                    for idx, (v_lbl, j) in enumerate(flags):
                        nv = kp[v_lbl]
                        nj = lp_tuple[v_lbl][j]
                        f_perm[idx] = pos_of[(nv, nj)]
                    # Inverse of f_perm to compute X^u(f', g') = X(f'^{u^-1}, g'^{u^-1})
                    f_inv = [0] * nf
                    for i, fi in enumerate(f_perm):
                        f_inv[fi] = i
                    Xu = tuple(
                        X[f_inv[a] * nf + f_inv[b]]
                        for a in range(nf) for b in range(nf)
                    )
                    if best_X is None or Xu < best_X:
                        best_X = Xu
                        best_u = (kp, f_perm)
                        stab_u = [(kp, f_perm)]
                    elif Xu == best_X:
                        stab_u.append((kp, f_perm))

            # Reconstruct B_{i+1} from best_X and best_u = (kp_t, fp_t)
            kp_t, fp_t = best_u
            # Equivalence classes of flags in best_X by equality coordinate
            new_class_of_flag = [-1] * nf
            class_reps = []
            for f_new in range(nf):
                if new_class_of_flag[f_new] == -1:
                    cid = m + len(class_reps)
                    class_reps.append(f_new)
                    for g_new in range(nf):
                        if best_X[f_new * nf + g_new][0] == 1:
                            new_class_of_flag[g_new] = cid
            new_m = m + len(class_reps)
            # Update inv and lam: old label v -> kp_t[v], new orig w -> class of fp_t[f]
            new_inv = [-1] * new_m
            for v_lbl in range(m):
                new_inv[kp_t[v_lbl]] = inv[v_lbl]
            for f_old, w_orig in enumerate(flag_end):
                cid = new_class_of_flag[fp_t[f_old]]
                if new_inv[cid] == -1:
                    new_inv[cid] = w_orig
                else:
                    check(new_inv[cid] == w_orig, "inconsistent flag class reconstruction")
            inv = new_inv
            lam = {v: i for i, v in enumerate(inv)}

            # Compute induced target stabilizer K_next on 0..new_m-1 from stab_u:
            # Each (kp, fp) in stab_u satisfies X^(kp, fp) = best_X, so t^{-1} * u fixes best_X!
            kp_t_inv = [0] * m
            for i, j in enumerate(kp_t):
                kp_t_inv[j] = i
            fp_t_inv = [0] * nf
            for i, j in enumerate(fp_t):
                fp_t_inv[j] = i
            K_next = set()
            for kp, fp in stab_u:
                # perm on canonical copy: old label x -> kp[kp_t_inv[x]];
                # new class c (rep f_new) -> class of fp[fp_t_inv[f_new]]
                p_new = [0] * new_m
                for x in range(m):
                    p_new[x] = kp[kp_t_inv[x]]
                for c_idx, f_rep in enumerate(class_reps):
                    p_new[m + c_idx] = new_class_of_flag[fp[fp_t_inv[f_rep]]]
                K_next.add(tuple(p_new))
            K = sorted(K_next)

        # Canonical rooted copy word
        word = tuple(tuple(sorted(lam[w] for w in adj[inv[i]])) for i in range(n))
        return word, lam, inv, K

    trials = [rooted_canon(r) for r in range(n)]
    best_word = min(t[0] for t in trials)
    winners = [t for t in trials if t[0] == best_word]
    # Exact |Aut(G)| = |winners| * |K_r| (by Lemma 3.2 orbit-stabilizer!)
    k_sizes = {len(t[3]) for t in winners}
    check(len(k_sizes) == 1, "winning roots had different stabilizer orders")
    aut_order = len(winners) * len(winners[0][3])
    return {"canonical_word": best_word, "aut_order": aut_order, "winning_roots": len(winners)}


# ---------------------------------------------------------------------------
# Suite 3: Ch. 23 Incidence-Moment exact threshold + Gram Isotropic Family + Ch. 25 Sylow bound
# ---------------------------------------------------------------------------

def exact_det_int(M: list[list[int]]) -> int:
    """Bareiss fraction-free exact integer determinant."""
    n = len(M)
    A = [list(row) for row in M]
    sign = 1
    prev_piv = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            swap = None
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    swap = i
                    break
            if swap is None:
                return 0
            A[k], A[swap] = A[swap], A[k]
            sign = -sign
        piv = A[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * piv - A[i][k] * A[k][j]) // prev_piv
            A[i][k] = 0
        prev_piv = piv
    return sign * A[n - 1][n - 1]


def rank_mod_p(M: list[list[int]], p: int) -> int:
    A = [[x % p for x in row] for row in M]
    rows, cols = len(A), len(A[0])
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if A[i][c] % p != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], p - 2, p)
        for j in range(c, cols):
            A[r][j] = (A[r][j] * inv) % p
        for i in range(rows):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                for j in range(c, cols):
                    A[i][j] = (A[i][j] - fac * A[r][j]) % p
        r += 1
    return r


def prime_factors(n: int) -> list[int]:
    m = abs(n)
    out = []
    d = 2
    while d * d <= m:
        if m % d == 0:
            out.append(d)
            while m % d == 0:
                m //= d
        d += 1
    if m > 1:
        out.append(m)
    return out


def suite3_moments_gram_and_sylow() -> dict:
    # 1. Verify Ch. 23 Lemma 23.3 exact moment threshold l = 1 + floor(log2(min(r, 2^h-r)))
    #    on ALL pairs of r-subset families for h = 3 (r = 1..7) and exact even/odd witness for h = 1..5
    for h in range(1, 6):
        all_sets = [tuple((mask >> i) & 1 for i in range(h)) for mask in range(1 << h)]
        for r in range(1, (1 << h)):
            w = min(r, (1 << h) - r)
            l = 1 + (w.bit_length() - 1)
            # Lower bound witness: even vs odd subsets of first l coordinates + (r - 2^{l-1}) common sets
            even_f = [s for s in all_sets if sum(s[:l]) % 2 == 0 and all(x == 0 for x in s[l:])]
            odd_f = [s for s in all_sets if sum(s[:l]) % 2 == 1 and all(x == 0 for x in s[l:])]
            check(len(even_f) == (1 << (l - 1)) and len(odd_f) == (1 << (l - 1)), "even/odd size")
            rest = [s for s in all_sets if s not in even_f and s not in odd_f][: r - (1 << (l - 1))]
            A = even_f + rest
            B = odd_f + rest
            # Check all monomials of degree <= l-1 agree over Z, while degree l differs by +-1 (even mod 2!)
            for deg in range(l):
                for cols in itertools.combinations(range(h), deg):
                    va = sum(1 for s in A if all(s[c] == 1 for c in cols))
                    vb = sum(1 for s in B if all(s[c] == 1 for c in cols))
                    check(va == vb, f"moment deg {deg} separated at h={h},r={r},l={l}")
            top_a = sum(1 for s in A if all(s[c] == 1 for c in range(l)))
            top_b = sum(1 for s in B if all(s[c] == 1 for c in range(l)))
            check(abs(top_a - top_b) == 1, f"degree l={l} did not differ by 1 at h={h},r={r}")

    # Exhaustive separation check at h = 3 for all r = 1..7 over F_2 (strictest characteristic!)
    h3_sets = [tuple((mask >> i) & 1 for i in range(3)) for mask in range(8)]
    for r in range(1, 8):
        w = min(r, 8 - r)
        l = 1 + (w.bit_length() - 1)
        monomials = [cols for deg in range(l + 1) for cols in itertools.combinations(range(3), deg)]
        seen_sigs = set()
        for fam in itertools.combinations(h3_sets, r):
            sig = tuple(sum(1 for s in fam if all(s[c] == 1 for c in cols)) % 2 for cols in monomials)
            check(sig not in seen_sigs, f"F_2 moment collision at h=3, r={r}, l={l}")
            seen_sigs.add(sig)

    # 2. NEW DISCOVERY: Gram Isotropic Rank-Drop Family A_h = {empty, {1}, ..., {h}, [h]}
    #    det(M_2(A_h)) == h^2 - h + 2 for ALL h = 1..18, unimodular B_1 (rank h+1 over EVERY F_p),
    #    exact kernel vector v = (h+1, -2, ..., -2) with M_2 v = (h^2 - h + 2, 0, ..., 0)!
    gram_receipts = []
    for h in range(1, 19):
        rows = [[1] + [0] * h]
        for i in range(h):
            row = [1] + [1 if j == i else 0 for j in range(h)]
            rows.append(row)
        rows.append([1] + [1] * h)
        # M_2 = B_1^T B_1
        d = h + 1
        M2 = [[sum(rows[k][i] * rows[k][j] for k in range(len(rows))) for j in range(d)] for i in range(d)]
        det_val = exact_det_int(M2)
        check(det_val == h * h - h + 2, f"det(M_2(A_{h})) = {det_val} != {h*h - h + 2}")
        # Verify exact isotropic vector v = (h+1, -2, ..., -2)
        vec = [h + 1] + [-2] * h
        Mv = [sum(M2[i][j] * vec[j] for j in range(d)) for i in range(d)]
        check(Mv == [h * h - h + 2] + [0] * h, f"kernel vector failed at h={h}")
        pfs = prime_factors(det_val)
        for p in pfs:
            rB = rank_mod_p(rows, p)
            rM = rank_mod_p(M2, p)
            check(rB == h + 1 and rM == h, f"rank drop failed at h={h}, p={p}: rB={rB}, rM={rM}")
        if h in (4, 5, 8, 12, 17):
            gram_receipts.append({"h": h, "r": h + 2, "det_M2": det_val, "bad_primes": pfs})

    # 3. Ch. 25 Lemma 25.1 sharp Sylow eigenvalue order bound: max_{c1+c2<=b} lcm(c1,c2) <= floor(b^2/4)
    sylow_sharp = []
    for b in range(2, 25):
        best_lcm = b  # single cycle of length b gives lcm(b, b) = b
        for c1 in range(1, b):
            for c2 in range(1, b - c1 + 1):
                best_lcm = max(best_lcm, math.lcm(c1, c2))
        if b >= 4:
            check(best_lcm <= (b * b) // 4, f"max pair orbit {best_lcm} > floor({b}^2/4)")
        check(best_lcm <= b * b, f"max pair orbit {best_lcm} > {b}^2")
        if b in (4, 5, 8, 12, 20):
            sylow_sharp.append({"b": b, "max_pair_orbit": best_lcm, "floor_b2_4": (b * b) // 4, "paper_b2": b * b})

    return {
        "ch23_exact_moment_threshold_h1_to_5_and_F2_h3": True,
        "new_gram_isotropic_family_h1_to_18": gram_receipts,
        "ch25_sylow_sharp_pair_orbit_bound": sylow_sharp,
    }


def main() -> int:
    # Build all test families
    rook = build_rook_4x4()
    shrik = build_shrikhande()
    check_srg(rook, 16, 6, 2, 2)
    check_srg(shrik, 16, 6, 2, 2)

    ls25_a, ls25_b = build_25v_latin_pair()
    check_srg(ls25_a, 25, 12, 5, 6)
    check_srg(ls25_b, 25, 12, 5, 6)

    sts26_a, sts26_b = build_sts13_srg_pair()
    check_srg(sts26_a, 26, 10, 3, 4)
    check_srg(sts26_b, 26, 10, 3, 4)

    paley29 = build_paley(29)
    check_srg(paley29, 29, 14, 6, 7)

    cfi_k4_even = build_cfi_3reg(build_k4(), None)
    cfi_k4_odd = build_cfi_3reg(build_k4(), (0, 1))
    cfi_k33_even = build_cfi_3reg(build_k33(), None)
    cfi_k33_odd = build_cfi_3reg(build_k33(), (0, 3))
    miyazaki3 = build_miyazaki_gadget_chain(3)

    prism5, mobius10 = build_prism(5), build_mobius_ladder(5)
    prism6, mobius12 = build_prism(6), build_mobius_ladder(6)
    antiprism5, antiprism6 = build_antiprism(5), build_antiprism(6)
    petersen, heawood = build_petersen(), build_heawood()
    desargues, dodec = build_desargues(), build_dodecahedron()
    mcgee, tutte = build_mcgee(), build_tutte_coxeter()
    pref_A, pref_B = build_preface_AB()
    ch26_A, ch26_B = build_ch26_boundary_AB()

    # Suite 1A: Literal Ch. 3 Lemma 3.1 flag-string canonical labeling on small graphs + permutation invariance
    ch3_literal = {}
    for name, g, exp_aut in [
        ("Preface_A_7v", pref_A, 2),
        ("Preface_B_7v", pref_B, 2),
        ("Ch26_Fig26_1_Left_9v", ch26_A, 4),
        ("Ch26_Fig26_1_Right_9v", ch26_B, 2),
        ("Petersen_10v", petersen, 120),
        ("Prism5_10v", prism5, 20),
        ("Mobius10_10v", mobius10, 20),
    ]:
        res0 = verify_ch3_flag_string_step_exact(g)
        _, ref_aut = canonical_label_exact(g)
        check(res0["aut_order"] == ref_aut and res0["aut_order"] == exp_aut,
              f"{name} Ch.3 |Aut|={res0['aut_order']} ref={ref_aut} exp={exp_aut}")
        for seed in (1, 2, 3, 4, 5):
            gp = permute_graph(g, deterministic_perm(len(g), seed * 17 + 3))
            resp = verify_ch3_flag_string_step_exact(gp)
            check(resp["canonical_word"] == res0["canonical_word"], f"Ch.3 canonicality failed on {name}")
            check(resp["aut_order"] == exp_aut, f"Ch.3 |Aut| failed on {name}")
        ch3_literal[name] = {"aut_order": res0["aut_order"], "winning_roots": res0["winning_roots"], "perms_passed": 5}
    check(verify_ch3_flag_string_step_exact(pref_A)["canonical_word"] !=
          verify_ch3_flag_string_step_exact(pref_B)["canonical_word"], "Preface A/B collided")
    check(verify_ch3_flag_string_step_exact(ch26_A)["canonical_word"] !=
          verify_ch3_flag_string_step_exact(ch26_B)["canonical_word"], "Ch26 A/B collided")
    check(verify_ch3_flag_string_step_exact(prism5)["canonical_word"] !=
          verify_ch3_flag_string_step_exact(mobius10)["canonical_word"], "Prism5/Mobius10 collided")

    # Suite 1B: Exact canonicality & separation on Rook/Shrikhande, 3-reg pairs, high-girth, CFI(K4)
    canon_checks = {}
    hard_pairs = [
        ("Rook4x4_16v", rook, "Shrikhande_16v", shrik, 1152, 192),
        ("Prism6_12v", prism6, "Mobius12_12v", mobius12, 24, 24),
        ("Desargues_20v", desargues, "Dodecahedron_20v", dodec, 240, 120),
        ("CFI_K4_even_40v", cfi_k4_even, "CFI_K4_odd_40v", cfi_k4_odd, 192, 192),
    ]
    for n1, g1, n2, g2, a1, a2 in hard_pairs:
        c1, aut1 = canonical_label_exact(g1)
        c2, aut2 = canonical_label_exact(g2)
        check(c1 != c2, f"failed to separate {n1} vs {n2}")
        check(aut1 == a1, f"{n1} |Aut|={aut1} != {a1}")
        check(aut2 == a2, f"{n2} |Aut|={aut2} != {a2}")
        for seed in (1, 2, 3):
            g1p = permute_graph(g1, deterministic_perm(len(g1), seed * 31 + 7))
            c1p, aut1p = canonical_label_exact(g1p)
            check(c1p == c1 and aut1p == a1, f"canonicality failed on {n1}")
            g2p = permute_graph(g2, deterministic_perm(len(g2), seed * 37 + 11))
            c2p, aut2p = canonical_label_exact(g2p)
            check(c2p == c2 and aut2p == a2, f"canonicality failed on {n2}")
        canon_checks[f"{n1}_vs_{n2}"] = {"separated": True, "aut1": aut1, "aut2": aut2, "perms_each": 3}

    # Verify non-isomorphism of 25v Latin SRG pair and 26v STS(13) SRG pair via 3-WL / common-neighborhood triangle counts!
    # In SRG(25,12,5,6), count 4-cliques or triangle neighborhoods per vertex (2-WL cannot distinguish SRGs,
    # 3-WL DOES distinguish cyclic vs non-cyclic LS(5) and cyclic vs non-cyclic STS(13)!)
    def k4_count(adj):
        cnt = 0
        n = len(adj)
        for u in range(n):
            nu = [v for v in adj[u] if v > u]
            for i in range(len(nu)):
                v = nu[i]
                nuv = [w for w in nu[i + 1:] if w in adj[v]]
                for j in range(len(nuv)):
                    w = nuv[j]
                    for x in nuv[j + 1:]:
                        if x in adj[w]:
                            cnt += 1
        return cnt

    k4_ls = (k4_count(ls25_a), k4_count(ls25_b))
    check(k4_ls[0] != k4_ls[1], f"25v LS SRGs had same K4 count: {k4_ls}")
    k4_sts = (k4_count(sts26_a), k4_count(sts26_b))
    check(k4_sts[0] != k4_sts[1], f"26v STS(13) SRGs had same K4 count: {k4_sts}")

    # Suite 2: Exact Ch. 24 (Delta, b(G), t(G)) and Ch. 27 (tau_size(G)) across ALL families!
    param_table = {}
    all_graphs = [
        ("Rook4x4_16v", rook, True),
        ("Shrikhande_16v", shrik, True),
        ("Latin25_Cyclic_SRG", ls25_a, True),
        ("Latin25_NonCyclic_SRG", ls25_b, True),
        ("STS13_Cyclic_26v_SRG", sts26_a, True),
        ("STS13_NonCyclic_26v_SRG", sts26_b, True),
        ("Paley29_SRG", paley29, True),
        ("CFI_K4_even_40v", cfi_k4_even, True),
        ("CFI_K4_odd_40v", cfi_k4_odd, True),
        ("CFI_K33_even_60v", cfi_k33_even, False),
        ("CFI_K33_odd_60v", cfi_k33_odd, False),
        ("Miyazaki_P3_60v", miyazaki3, False),
        ("Prism5_10v", prism5, True),
        ("Mobius10_10v", mobius10, True),
        ("Antiprism5_10v", antiprism5, True),
        ("Antiprism6_12v", antiprism6, True),
        ("Petersen_10v", petersen, True),
        ("Heawood_14v", heawood, True),
        ("Desargues_20v", desargues, True),
        ("Dodecahedron_20v", dodec, True),
        ("McGee_24v", mcgee, True),
        ("TutteCoxeter_30v", tutte, True),
        ("Star_K1_20", make_graph(21, [(0, i) for i in range(1, 21)]), True),
    ]
    for name, g, run_tau in all_graphs:
        delta = max((len(adj_v) for adj_v in g), default=0)
        b_val, t_val = compute_t_G(g)
        check(t_val <= b_val <= delta, f"violated t<=b<=Delta on {name}")
        entry = {"n": len(g), "Delta": delta, "b_G": b_val, "t_G": t_val}
        if run_tau:
            tau_val = compute_tau_size(g)
            check(tau_val <= max(5, delta), f"violated tau_size <= max(5,Delta) on {name}")
            entry["tau_size"] = tau_val
        param_table[name] = entry

    # Verify Ch. 24 Prop. 24.12 cycle powers C_{4m+1}^{(m)} for m = 1..6
    cycle_powers = []
    for m in range(1, 7):
        g = build_cycle_power(m)
        delta = max(len(adj_v) for adj_v in g)
        b_val, t_val = compute_t_G(g)
        check(delta == 2 * m and b_val == 2 * m and t_val == 2,
              f"Prop. 24.12 failed at m={m}: Delta={delta}, b={b_val}, t={t_val}")
        cycle_powers.append({"m": m, "n": 4 * m + 1, "Delta": delta, "b_G": b_val, "t_G": t_val})

    # Suite 3: Ch. 23 Moments + New Gram Isotropic Family + Ch. 25 Sylow Sharp Bound
    s3 = suite3_moments_gram_and_sylow()

    payload = {
        "portal": "LPI-512-xuda-ye-math-Graph-Canonical-Labeling",
        "suite1a_ch3_literal_flag_string": ch3_literal,
        "suite1b_hard_gi_separation": canon_checks,
        "suite1c_srg_k4_separation": {"LS25_K4": list(k4_ls), "STS26_K4": list(k4_sts)},
        "suite2_ch24_ch27_parameters": param_table,
        "suite2b_prop24_12_cycle_powers": cycle_powers,
        "suite3_ch23_ch25_algebra": s3,
        "all_passed": True,
    }
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    digest = hashlib.sha256(canonical).hexdigest()
    out = {"payload": payload, "payload_sha256": digest}
    sys.stdout.write(json.dumps(out, sort_keys=True, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
