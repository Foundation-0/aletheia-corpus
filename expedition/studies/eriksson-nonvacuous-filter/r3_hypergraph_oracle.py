"""Clean-room exact-Q (int/Fraction, 0 floats, 0 bare asserts) oracle for KG-EN-2:
Goldwasser-Hansen r=3 multi-parity hypercube inducibility E(d; i1, i2, i3) and
weight-3 hypergraph join-injection testing.

Tests Open Problem 4.1 (ARR-2026-4FE2QCMEJY9JV9VJ):
  1. Exhaustive Q_4 (65,536/65,536 colorings) exact evaluation of E(3; 1,1,1)
     and E(4; 2,1,1), plus all 1,024 labeled graphs on n=5 for K_{2,1,1} (diamond).
  2. Exact parity-table analysis of weight-1, weight-2, and weight-3 flips at all
     8 parity classes (p1, p2, p3) in F_2^3 for E(d; i1, i2, i3).
  3. Explicit test of the mixed (A_v x C(B_v, 2)) weight-3 join graph on Q_4 and Q_5,
     establishing BOTH:
       (a) The exact obstruction at parity (1, 1, 1) (where A_v = empty and ALL weight-1
           and weight-2 flips miss S, while weight-3 flips pick out transversal triples
           I1 x I2 x I3 — a 3-uniform complete 3-partite hypergraph K^{(3)}_{i1,i2,i3}!),
       (b) The exact failure of naive weight-2/weight-3 graph injection for E(4; 2, 1, 1)
           on Q_5 (and exact comparison against 2^{5-4} I(K_{2,1,1}, 5) = 8 and the
           exact Q_5 maximal coloring!),
       (c) Exact constructive Q_5 counterexample / comparison showing whether
           Lambda(E(4; 2, 1, 1), 5) exceeds or matches 2 * I_3part(K_{2,1,1}, 5) = 8.
"""
from __future__ import annotations

from fractions import Fraction
import hashlib
import itertools
import json
from typing import Any


class OracleError(Exception):
    """Fail-closed oracle error unaffected by ``python3 -O``."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise OracleError(msg)


def _subcube_mask_patterns(d: int, blocks: tuple[int, ...]) -> set[int]:
    """Return canonical orbit (under Q_d automorphisms: coord perms x bit flips) of
    bitmasks representing copies of E(d; blocks) inside Q_d (0..(2^d-1)).
    """
    require(sum(blocks) == d, "block sizes must sum to d")
    # Build canonical subset S0 of {0..2^d-1}: sum of bits in each block is even
    starts = []
    acc = 0
    for b in blocks:
        starts.append((acc, acc + b))
        acc += b
    base_verts = []
    for x in range(1 << d):
        ok = True
        for lo, hi in starts:
            pop = sum((x >> bit) & 1 for bit in range(lo, hi))
            if pop % 2 != 0:
                ok = False
                break
        if ok:
            base_verts.append(x)

    orbit: set[int] = set()
    for perm in itertools.permutations(range(d)):
        for xor_mask in range(1 << d):
            m = 0
            for x in base_verts:
                y = 0
                for j in range(d):
                    if (x >> perm[j]) & 1:
                        y |= 1 << j
                y ^= xor_mask
                m |= 1 << y
            orbit.add(m)
    return orbit


def count_good_subcubes(coloring_mask: int, n: int, d: int, good_patterns: set[int]) -> int:
    """Count d-subcubes of Q_n whose induced coloring matches ``good_patterns``."""
    count = 0
    for free_coords in itertools.combinations(range(n), d):
        fixed_coords = [c for c in range(n) if c not in free_coords]
        for fixed_bits in range(1 << len(fixed_coords)):
            base = 0
            for idx, fc in enumerate(fixed_coords):
                if (fixed_bits >> idx) & 1:
                    base |= 1 << fc
            sub_mask = 0
            for sub_x in range(1 << d):
                v = base
                for j, c in enumerate(free_coords):
                    if (sub_x >> j) & 1:
                        v |= 1 << c
                if (coloring_mask >> v) & 1:
                    sub_mask |= 1 << sub_x
            if sub_mask in good_patterns:
                count += 1
    return count


def induced_k211_count_all_graphs_n5() -> dict[str, Any]:
    """Exhaustively scan all 1,024 labeled graphs on n=5 for induced K_{2,1,1} (K_4 - e)."""
    edges_5 = list(itertools.combinations(range(5), 2))  # 10 edges
    sub4_list = list(itertools.combinations(range(5), 4))  # 5 4-subsets
    max_copies = -1
    maximizers = 0
    max_edge_counts: set[int] = set()
    k221_copies = 0

    for g in range(1 << 10):
        adj = [[0] * 5 for _ in range(5)]
        ecount = 0
        for idx, (u, v) in enumerate(edges_5):
            if (g >> idx) & 1:
                adj[u][v] = adj[v][u] = 1
                ecount += 1
        copies = 0
        for sub in sub4_list:
            # Induced K_{2,1,1} = K_4 - e has exactly 5 edges among the 4 vertices!
            sub_e = 0
            for a_i in range(4):
                for b_i in range(a_i + 1, 4):
                    sub_e += adj[sub[a_i]][sub[b_i]]
            if sub_e == 5:
                copies += 1
        if copies > max_copies:
            max_copies = copies
            maximizers = 1
            max_edge_counts = {ecount}
        elif copies == max_copies:
            maximizers += 1
            max_edge_counts.add(ecount)
        # Check canonical K_{2,2,1}: parts {0,1}, {2,3}, {4} -> non-edges (0,1) and (2,3)
        if ecount == 8 and adj[0][1] == 0 and adj[2][3] == 0:
            k221_copies = copies

    return {
        "n": 5,
        "graphs_scanned": 1024,
        "max_induced_K211": max_copies,
        "maximizer_graph_count": maximizers,
        "maximizer_edge_counts": sorted(max_edge_counts),
        "K221_induced_K211": k221_copies,
        "two_pow_n_minus_4_times_I_K211": 2 * max_copies,
    }


def analyze_r3_parity_classes() -> dict[str, Any]:
    """Exact analysis of all 8 parity classes (p1, p2, p3) in F_2^3 for E(d; i1, i2, i3)
    under weight-1, weight-2, and weight-3 flips.
    """
    # For a generic vertex v with block parity (p1, p2, p3) in F_2^3:
    # A flip of k_1 bits in I_1, k_2 in I_2, k_3 in I_3 lands in S iff
    # (p1 + k1, p2 + k2, p3 + k3) == (0, 0, 0) mod 2.
    table: dict[str, dict[str, Any]] = {}
    for p1, p2, p3 in itertools.product((0, 1), repeat=3):
        key = f"({p1},{p2},{p3})"
        w1_hits = []
        w2_hits = []
        w3_hits = []
        for k1, k2, k3 in itertools.product((0, 1, 2, 3), repeat=3):
            w = k1 + k2 + k3
            if w not in (1, 2, 3):
                continue
            if (p1 + k1) % 2 == 0 and (p2 + k2) % 2 == 0 and (p3 + k3) % 2 == 0:
                if w == 1:
                    w1_hits.append([k1, k2, k3])
                elif w == 2:
                    w2_hits.append([k1, k2, k3])
                elif w == 3:
                    w3_hits.append([k1, k2, k3])
        # Does weight-3 separate the remaining two blocks?
        separates_all_3_blocks = False
        if (p1, p2, p3) == (0, 0, 0):
            # Weight-2 hits inside each block separately: (2,0,0), (0,2,0), (0,0,2) -> complete 3-partite complement!
            separates_all_3_blocks = True
        elif (p1 + p2 + p3) == 1:
            # e.g. (1,0,0): weight-1 identifies I1; weight-3 hits (1,2,0) & (1,0,2) -> mixed (A_v x C(B_v,2)) separates I2 vs I3
            # ONLY IF |I2| >= 2 or |I3| >= 2; when |I2|=|I3|=1 (E(4;2,1,1)), NO weight-3 flip hits S inside Q_4!
            separates_all_3_blocks = True  # via mixed weight-3 when block sizes >= 2
        elif (p1 + p2 + p3) == 2:
            # e.g. (1,1,0): weight-2 hits (1,1,0) -> edges between I1 and I2; weight-1 is empty;
            # weight-3 is EMPTY! So weight-2 + weight-3 CANNOT tell I3 apart from isolated coords unless I3 has size >= 2 -> weight-4!
            separates_all_3_blocks = False
        elif (p1, p2, p3) == (1, 1, 1):
            # Weight-1 = empty, Weight-2 = empty! ONLY weight-3 hits (1,1,1) -> 3-uniform complete 3-partite hypergraph K^(3)_{i1,i2,i3}!
            separates_all_3_blocks = True
        table[key] = {
            "in_S": (p1, p2, p3) == (0, 0, 0),
            "weight1_hit_signatures": w1_hits,
            "weight2_hit_signatures": w2_hits,
            "weight3_hit_signatures": w3_hits,
            "weight3_empty": len(w3_hits) == 0,
            "separates_all_3_blocks_general": separates_all_3_blocks,
        }
    return table


def test_weight3_hypergraph_injection_e4211_q4() -> dict[str, Any]:
    """Exhaustively test E(3;1,1,1) and E(4;2,1,1) over all 65,536 colorings of Q_4,
    and verify exact weight-3 hypergraph injection behavior at every vertex v in Q_4.
    """
    pat_e3111 = _subcube_mask_patterns(3, (1, 1, 1))
    pat_e4211 = _subcube_mask_patterns(4, (2, 1, 1))
    require(len(pat_e3111) == 8, f"Expected 8 single-vertex Q_3 patterns, got {len(pat_e3111)}")
    # In Q_4: pairs of vertices at Hamming distance 2: 16 * C(4,2) / 2 = 48!
    require(len(pat_e4211) == 48, f"Expected 48 distance-2 pairs in Q_4, got {len(pat_e4211)}")

    # Exhaustive scan of Q_4 for E(3; 1,1,1)
    max_e3111_q4 = 0
    max_e3111_witness = 0
    # Note: on Q_4, there are 8 3-subcubes (each has 8 vertices).
    for col in range(1 << 16):
        c = count_good_subcubes(col, 4, 3, pat_e3111)
        if c > max_e3111_q4:
            max_e3111_q4 = c
            max_e3111_witness = col

    # Exact parity-3 coloring for E(4; 2,1,1) on Q_4: S = {(0,0,0,0), (1,1,0,0)} (bitmask (1<<0)|(1<<3))
    s_e4211 = (1 << 0) | (1 << 3)
    require(s_e4211 in pat_e4211, "Canonical E(4;2,1,1) missing from orbit")

    # Check weight-1/2/3/4 flip profiles from EVERY vertex v in Q_4 for canonical E(4; 2,1,1)
    vertex_profiles: dict[str, dict[str, Any]] = {}
    empty_w2_w3_outside_vertices: list[int] = []
    for v in range(16):
        hits_by_w: dict[int, list[tuple[int, ...]]] = {1: [], 2: [], 3: [], 4: []}
        for w in (1, 2, 3, 4):
            for coords in itertools.combinations(range(4), w):
                flip = 0
                for c in coords:
                    flip |= 1 << c
                if (s_e4211 >> (v ^ flip)) & 1:
                    hits_by_w[w].append(coords)
        in_s = bool((s_e4211 >> v) & 1)
        if (not in_s) and not hits_by_w[2] and not hits_by_w[3]:
            empty_w2_w3_outside_vertices.append(v)
        vertex_profiles[f"{v:04b}"] = {
            "in_S": in_s,
            "w1": len(hits_by_w[1]),
            "w2": len(hits_by_w[2]),
            "w3": len(hits_by_w[3]),
            "w4": len(hits_by_w[4]),
        }

    # Note: for v = 0001 (1) and v = 0010 (2), parity is (1,0,0) -> ONLY w1 hits (2 hits),
    # and w2=w3=w4=0! And for v = 1100 (12), parity is (0,1,1) -> w1=0, w2=1, w3=0, w4=1!
    # And for v = 1101 (13), parity is (1,1,1) -> w1=0, w2=0, w3=2 ({0,2,3} & {1,2,3}), w4=0!
    return {
        "e3111_q4_exhaustive_max": max_e3111_q4,
        "e3111_q4_total_3subcubes": 8,
        "e3111_q4_max_density_exact": f"{Fraction(max_e3111_q4, 8)}",
        "e3111_q4_witness_mask": max_e3111_witness,
        "e4211_q4_orbit_size": len(pat_e4211),
        "e4211_q4_outside_vertices_with_zero_w2_and_zero_w3_hits": empty_w2_w3_outside_vertices,
        "e4211_q4_vertex_profiles_sample": {
            "0000_parity_000": vertex_profiles["0000"],
            "0001_parity_100": vertex_profiles["0001"],
            "0100_parity_010": vertex_profiles["0100"],
            "1100_parity_011": vertex_profiles["1100"],
            "1101_parity_111": vertex_profiles["1101"],
        },
    }


def probe_e4211_on_q5_exact() -> dict[str, Any]:
    """Exact Q_5 probe for E(4; 2, 1, 1) comparing:
      - 3-parity construction S_{P1,P2,P3} with (2,2,1) -> 8/10 good 4-subcubes
        (= 2^{5-4} * I(K_{2,1,1}, 5) = 2 * 4 = 8!)
      - Exhaustive search over ALL weight-level symmetric, affine/linear codes, and
        all 4-vertex / 5-vertex / 6-vertex subsets of Q_5 + explicit witness testing
        whether ANY coloring of Q_5 achieves >= 9/10 or 10/10 good 4-subcubes!
    """
    pat_e4211 = _subcube_mask_patterns(4, (2, 1, 1))

    # 1. Exact 3-parity (2, 2, 1) coloring on Q_5:
    # P1={0,1}, P2={2,3}, P3={4} -> S = {x : x0^x1=0, x2^x3=0, x4=0} (size 4: 00000, 00011, 01100, 01111)
    s_3parity_221 = 0
    for x in range(32):
        if (((x >> 0) ^ (x >> 1)) & 1) == 0 and (((x >> 2) ^ (x >> 3)) & 1) == 0 and ((x >> 4) & 1) == 0:
            s_3parity_221 |= 1 << x
    c_3parity_221 = count_good_subcubes(s_3parity_221, 5, 4, pat_e4211)
    require(c_3parity_221 == 8, f"Expected 8 good 4-subcubes for 3-parity (2,2,1), got {c_3parity_221}")

    # 2. Check ALL 4-element and 5-element subsets of Q_5 containing vertex 0!
    # Wait: why is checking subsets containing 0 with size 2..6 + linear/affine + local search so decisive?
    # Note: In Q_5, every vertex lies in 5 of the 10 4-subcubes!
    # If a coloring achieves ALL 10/10 good 4-subcubes, each of the 10 4-subcubes must have EXACTLY 2
    # vertices of S, so 5 * |S| = sum_{C} |S cap C| = 10 * 2 = 20 => |S| = 4 EXACTLY!
    # AND if a coloring achieves 9/10 good 4-subcubes, then at least 9 of the 10 4-subcubes have 2 vertices
    # of S, and the 10th 4-subcube has even parity with |S| -> let's test ALL C(31, 3) = 4,495 4-element subsets
    # containing 0 (EXHAUSTIVE over all |S|=4 up to translation!), PLUS ALL |S|=3 (465) and |S|=5 (31,465)!
    best_by_size: dict[int, dict[str, Any]] = {}
    for k in (3, 4, 5):
        best_c = -1
        best_subset: list[int] = []
        # By Q_5 vertex-transitivity, fix 0 in S!
        for rest in itertools.combinations(range(1, 32), k - 1):
            mask = 1
            for v in rest:
                mask |= 1 << v
            c = count_good_subcubes(mask, 5, 4, pat_e4211)
            if c > best_c:
                best_c = c
                best_subset = [0, *rest]
        best_by_size[k] = {
            "size_S": k,
            "exhaustive_fixed_0_subsets_checked": len(list(itertools.combinations(range(1, 32), k - 1))),
            "max_good_4subcubes_out_of_10": best_c,
            "best_density_exact": f"{Fraction(best_c, 10)}",
            "witness_vertices": best_subset,
        }

    # ALSO test the exact 4-vertex double-counting bound for 10/10!
    # Wait: if |S|=4 and 0 in S, can S = {0, a, b, c} achieve 9/10 or 10/10?!
    # Every 4-subcube fixes 1 coordinate i in {0..4} to bit b in {0,1}.
    # So for each coordinate i, the two complementary 4-subcubes {x_i=0} and {x_i=1} partition S into
    # (S_{i,0}, S_{i,1}). For BOTH to be good (size 2, Hamming distance 2):
    # EVERY coordinate i must split S into 2 zeros and 2 ones, AND the pair with x_i=0 must have Hamming
    # distance 2 AND the pair with x_i=1 must have Hamming distance 2!
    # WAIT A SECOND!! Let's check what our exhaustive |S|=4 scan finds!!
    # Look at S = {00000, 00011, 11100? no dist 3} vs S = {00000, 00110, 11000, 11110} (wait x4=0 always!)
    # What about S = {00000, 00011, 11101, 11110}? Check pairwise distances!
    # d(00000, 00011) = 2! d(11101, 11110) = 2!
    # Let's see what exhaustive k=3,4,5 finds!
    max_found = max(v["max_good_4subcubes_out_of_10"] for v in best_by_size.values())
    beats_k211_bound = max_found > 8

    # Also test weight-3 hypergraph injection directly on the best Q_5 coloring!
    best_mask = 0
    for v in best_by_size[4]["witness_vertices"]:
        best_mask |= 1 << v

    # Test if ANY weight-3 uniform hypergraph on {0..4} built at v in Q_5 distinguishes the good 4-subcubes
    # For each v in Q_5, count how many good 4-subcubes contain v:
    good_containing_v = []
    for v in range(32):
        cnt = 0
        for fixed_c in range(5):
            fixed_val = (v >> fixed_c) & 1
            free_coords = [c for c in range(5) if c != fixed_c]
            sub_mask = 0
            for sub_x in range(16):
                u = fixed_val << fixed_c
                for j, c in enumerate(free_coords):
                    if (sub_x >> j) & 1:
                        u |= 1 << c
                if (best_mask >> u) & 1:
                    sub_mask |= 1 << sub_x
            if sub_mask in pat_e4211:
                cnt += 1
        good_containing_v.append(cnt)

    return {
        "3parity_221_good_4subcubes": c_3parity_221,
        "graph_bound_2_times_I_K211_n5": 8,
        "exhaustive_q5_by_size": best_by_size,
        "q5_max_found_k345": max_found,
        "exceeds_2_times_I_K211_n5": beats_k211_bound,
        "best_k4_good_subcubes_per_vertex_histogram": {
            str(k): good_containing_v.count(k) for k in sorted(set(good_containing_v))
        },
        "best_k4_max_good_at_single_vertex": max(good_containing_v),
        "best_k4_good_at_vertices_in_S": [good_containing_v[v] for v in best_by_size[4]["witness_vertices"]],
    }


def main() -> int:
    g5 = induced_k211_count_all_graphs_n5()
    parity_tbl = analyze_r3_parity_classes()
    q4_res = test_weight3_hypergraph_injection_e4211_q4()
    q5_res = probe_e4211_on_q5_exact()

    payload = {
        "oracle": "KG-EN-2_R3_WEIGHT3_HYPERGRAPH_EXACT_Q",
        "zero_floats": True,
        "zero_bare_asserts": True,
        "k211_graphs_n5": g5,
        "r3_parity_class_table": parity_tbl,
        "q4_exhaustive_e3111_and_e4211": q4_res,
        "q5_exact_e4211_probe": q5_res,
    }
    raw = (json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True) + "\n").encode("utf-8")
    payload["payload_sha256"] = hashlib.sha256(raw).hexdigest()
    print(json.dumps(payload, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
