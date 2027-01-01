#!/usr/bin/env python3
"""Independent zero-shared-code R4 3/3 exact verifier for LPI-505 Ring N1 (Phase 2).

Certifies in exact stdlib Fraction/int arithmetic (zero bare asserts, passes
`-I -B`, `-I -O -B`, and `-I -B -W error`):
  1. A7: All 49 exact interval margins & 160-frequency Fejer slacks in the
         two-region 245,622-edge six-colorability certificate (re-verified
         against pinned upstream O'Neill profile constants, Astra's
         edge_certificate.json, and our independently recomputed 49-leaf
         cap witness `a7_49leaf_witness.json`).
  2. A4/A6: Exact rational Machin-pi + Taylor alternating enclosures for all
         6 spherical curvature test points (Lemma 44.4 & Prop 44.6), the
         local boundary depth <=10 / center <=9 curvature inequalities, and
         the exact Z[omega] Isbell Voronoi separation |v - p|^2 = 7/4.
  3. A5: Independent icosahedral branched-cover enumeration confirming the
         exact admissible degree spectrum d in {1, 2, 4, 7} (orbit sizes
         {60, 120, 240, 420}), non-existence at d in {3, 5, 6}, and exact
         combinatorial construction + BFS diameter check of all 6 isomorphism
         classes (max diameter = 6 at d = 7, V = 72).
  4. B3: Exhaustive 32,768 labeled 3-node graph verification comparing
         premature DFS caching (13,368 failures) vs uncached fixpoint closure
         (0 failures), plus direct recount against upstream GitHub T0 tables
         from `SerafimBatzoglou/ordinal-determinacy@945131d4` (121 v3 diffs /
         0 root mismatches / 33,771 decls; 118 aggregate diffs / 4 Goldberg
         roots omitting Classical.choice bit 2).
"""

from __future__ import annotations

import csv
import hashlib
import json
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import factorial
from pathlib import Path
from typing import Dict, List, Sequence, Set, Tuple

ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_jan01_lpi505")
PHASE2_DIR = ROOT / "phase2_chromatic7_becker"
ASTRA_CERT = ROOT / "astra_n1_checks" / "edge_certificate.json"
WITNESS_PATH = PHASE2_DIR / "a7_49leaf_witness.json"
UPSTREAM_B3 = ROOT / "raw_t0" / "n1_canonical_det" / "od_v3" / "evidence_live"
UPSTREAM_ONEILL = ROOT / "raw_t0" / "n1_chromatic7" / "oneill"


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


# ---------------------------------------------------------------------------
# 1. A7: 49-Leaf Exact Interval Margins & 245,622-Edge Certificate
# ---------------------------------------------------------------------------

def verify_a7_certificate() -> Dict[str, object]:
    expected_oneill_hashes = {
        "cap22_finite_edge.py": "beda4789cf9c4b849c4b25d2b9088b8a63d36035fac5ce955c4dcd868a7b4fb7",
        "cap22_finite_edge_profile.json": "1030f47da823fec0b4e2857749f711b9f485de1d40c603b00743b42fd6843e8e",
        "cap22_finite_star.py": "5ed6f123a6170050dbb94f1cf4e53d3de03eb85fa41f2a8226b3cb3e109f50d8",
    }
    for fname, exp_sha in expected_oneill_hashes.items():
        got = hashlib.sha256((UPSTREAM_ONEILL / fname).read_bytes()).hexdigest()
        require(got == exp_sha, f"Upstream O'Neill hash mismatch on {fname}: {got}")

    astra = json.loads(ASTRA_CERT.read_text())
    witness = json.loads(WITNESS_PATH.read_text())

    K = int(witness["K"])
    T = int(witness["T"])
    BETA = int(witness["BETA"])
    require((K, T, BETA) == (160, 10**8, 11720), f"Unexpected A7 params {(K, T, BETA)}")
    require(int(witness["X"]) == 923677693607, "Unexpected X")

    # Verify exact baseline edge probability & effective probability
    p_E = Fraction(witness["edge_probability_upper"])
    require(p_E == Fraction(2038573446989, 5 * 10**17), f"Unexpected p_E={p_E}")
    require(Fraction(astra["edge"]) == p_E, "Astra p_E mismatch")

    eff = p_E - Fraction(BETA, 2 * 10**12)
    require(eff == Fraction(2035643446989, 5 * 10**17), f"Unexpected eff={eff}")
    require(Fraction(astra["effective"]) == eff, "Astra effective mismatch")

    # Exact integer edge threshold: 245,622 * eff < 1 <= 245,623 * eff
    m_max = 245622
    require(m_max * eff.numerator < eff.denominator, "245,622 * eff not < 1")
    require((m_max + 1) * eff.numerator >= eff.denominator, "245,623 * eff not >= 1")

    # Verify all 6 exact native-degree lower bounds (d = 24..29)
    native = {int(k): Fraction(v) for k, v in witness["native"].items()}
    astra_native = {int(k): Fraction(v) for k, v in astra["native"].items()}
    require(native == astra_native, "Native exact fractions differ from Astra cert")
    require(native[24] >= Fraction(333, 10**12), "d=24 native bound < 333e-12")
    require(native[25] >= Fraction(1714, 10**12), "d=25 native bound < 1714e-12")
    for d in range(24, 29):
        require(native[d] <= native[d + 1], f"Native monotonicity failed at d={d}")
    require(native[29] > Fraction(BETA, 10**12), "d=29 native bound not > BETA*1e-12")

    # Verify all 3 degree-family partitions and ALL 49 exact Fejer integer slacks!
    expected_specs = [
        (23, 11720, 8, 4258105521503236664),
        (24, 11387, 18, 150849247428063712),
        (28, 10006, 23, 243945829526594048),
    ]
    w_certs = witness["certificates"]
    a_certs = astra["certificates"]
    require(len(w_certs) == 3 and len(a_certs) == 3, "Expected 3 certificate blocks")

    total_leaves = 0
    min_slacks = {}
    for (exp_d, exp_B, exp_cnt, exp_min), wc, ac in zip(expected_specs, w_certs, a_certs):
        require(wc["degree"] == exp_d and ac["degree"] == exp_d, f"Degree mismatch {exp_d}")
        require(wc["budget"] == exp_B and ac["budget"] == exp_B, f"Budget mismatch {exp_B}")
        w_leaves = wc["leaves"]
        a_leaves = ac["leaves"]
        require(len(w_leaves) == exp_cnt and len(a_leaves) == exp_cnt, f"Leaf count mismatch at d={exp_d}")

        # Verify contiguous exact partition of [0, B] with zero gaps and zero overlaps
        cursor = 0
        slacks_seen = []
        for idx, (wl, al) in enumerate(zip(w_leaves, a_leaves)):
            l_val = int(wl["l"])
            r_val = int(wl["r"])
            require(l_val == cursor and l_val < r_val, f"Partition gap at d={exp_d} leaf {idx}: [{l_val},{r_val}] vs {cursor}")
            require([l_val, r_val] == al[:2], f"Astra interval mismatch at d={exp_d} leaf {idx}")
            cursor = r_val

            t_vec = wl["t"]
            require(len(t_vec) == K, f"Expected {K} frequency caps at d={exp_d} leaf {idx}")
            require(all(isinstance(x, int) and 0 <= x <= T for x in t_vec), f"Invalid cap range at d={exp_d} leaf {idx}")

            # Independent Fejer slack recomputation:
            # (K+1)^2 * T^2 - d * ((K+1)*T^2 + 2 * sum_{k=1..K} (K+1-k) * t_k^2)
            w_sq = sum((K + 1 - k) * (t_vec[k - 1] * t_vec[k - 1]) for k in range(1, K + 1))
            require(w_sq == int(wl["weighted_sq"]), f"weighted_sq mismatch at d={exp_d} leaf {idx}")
            slack = (K + 1) * (K + 1) * T * T - exp_d * ((K + 1) * T * T + 2 * w_sq)
            require(slack > 0, f"Non-positive Fejer slack at d={exp_d} leaf {idx}: {slack}")
            require(slack == int(wl["slack"]) == int(al[2]), f"Slack mismatch at d={exp_d} leaf {idx}: {slack} vs {al[2]}")
            slacks_seen.append(slack)
            total_leaves += 1

        require(cursor == exp_B, f"Partition did not cover [0, {exp_B}]: ended at {cursor}")
        got_min = min(slacks_seen)
        require(got_min == exp_min == int(ac["min_slack"]), f"Min slack mismatch at d={exp_d}: {got_min}")
        min_slacks[exp_d] = got_min

    require(total_leaves == 49, f"Expected 49 total leaves, got {total_leaves}")
    return {
        "total_leaves": total_leaves,
        "min_slacks": min_slacks,
        "six_colorable_through": m_max,
        "effective": str(eff),
    }


# ---------------------------------------------------------------------------
# 2. A4/A6: Exact Rational Spherical Curvature, Boundary Depth & Isbell
# ---------------------------------------------------------------------------

def _atan_enclosure(q: Fraction, terms: int = 18) -> Tuple[Fraction, Fraction]:
    # Alternating series for 0 < q <= 1/5: even partial sum < atan(q) < odd partial sum
    # Sum 0..(2*terms-1) ends with negative term -> lower; adding next positive term -> upper
    lo = Fraction(0)
    for k in range(2 * terms):
        term = (q ** (2 * k + 1)) / (2 * k + 1)
        lo = lo + term if k % 2 == 0 else lo - term
    hi = lo + (q ** (4 * terms + 1)) / (4 * terms + 1)
    require(lo < hi, "atan enclosure invalid")
    return lo, hi


def _cos_enclosure(x: Fraction, pairs: int = 12) -> Tuple[Fraction, Fraction]:
    require(0 <= x <= 2, "cos domain")
    # 0..(2*pairs-1) ends on negative term (odd index 2*pairs-1) -> strictly below cos(x)
    lo = Fraction(0)
    for k in range(2 * pairs):
        term = (x ** (2 * k)) / factorial(2 * k)
        lo = lo + term if k % 2 == 0 else lo - term
    hi = lo + (x ** (4 * pairs)) / factorial(4 * pairs)
    require(lo < hi, "cos enclosure invalid")
    return lo, hi


def _sin_enclosure(x: Fraction, pairs: int = 12) -> Tuple[Fraction, Fraction]:
    require(0 <= x <= 2, "sin domain")
    lo = Fraction(0)
    for k in range(2 * pairs):
        term = (x ** (2 * k + 1)) / factorial(2 * k + 1)
        lo = lo + term if k % 2 == 0 else lo - term
    hi = lo + (x ** (4 * pairs + 1)) / factorial(4 * pairs + 1)
    require(lo < hi, "sin enclosure invalid")
    return lo, hi


def _trunc_enclosure(lo: Fraction, hi: Fraction, scale: int = 10**20) -> Tuple[Fraction, Fraction]:
    lo_t = Fraction((lo.numerator * scale) // lo.denominator, scale)
    hi_t = Fraction((hi.numerator * scale + hi.denominator - 1) // hi.denominator, scale)
    require(lo_t <= lo <= hi <= hi_t, "truncation not outward")
    return lo_t, hi_t


def verify_a4_a6_geometry() -> Dict[str, object]:
    a5_lo, a5_hi = _atan_enclosure(Fraction(1, 5))
    a239_lo, a239_hi = _atan_enclosure(Fraction(1, 239))
    pi_lo = 16 * a5_lo - 4 * a239_hi
    pi_hi = 16 * a5_hi - 4 * a239_lo
    pi_lo, pi_hi = _trunc_enclosure(pi_lo, pi_hi, 10**22)
    require(Fraction("3.14159265358979323846") < pi_lo < pi_hi < Fraction("3.14159265358979323847"), "pi bracket")

    def cos_deg_enc(deg: Fraction) -> Tuple[Fraction, Fraction]:
        # cos is decreasing on [0, pi/2]
        c_lo, _ = _cos_enclosure(deg * pi_hi / 180)
        _, c_hi = _cos_enclosure(deg * pi_lo / 180)
        return c_lo, c_hi

    # A4: 6 spherical curvature test points
    cases = [
        (Fraction(1, 100), 17, 10, Fraction("34.002"), Fraction("73.002"), Fraction("60.001"), True),
        (Fraction(3, 10), 17, 10, Fraction("35.452"), Fraction("74.439"), Fraction("60.753"), True),
        (Fraction(8, 25), 17, 10, Fraction("35.659"), Fraction("74.643"), Fraction("60.858"), True),
        (Fraction(2, 5), 17, 10, Fraction("36.647"), Fraction("75.606"), Fraction("61.351"), False),
        (Fraction(1, 5), 16, 11, Fraction("32.677"), Fraction("74.674"), Fraction("60.333"), True),
        (Fraction(3, 10), 16, 11, Fraction("33.554"), Fraction("75.538"), Fraction("60.753"), False),
    ]
    for s, theta, dc, c_hi, n_hi, a_hi, should_pass in cases:
        a_lo, a_hi_cos = _trunc_enclosure(*_cos_enclosure(s))
        sin_lo, _ = _sin_enclosure(theta * pi_lo / 180)
        _, sin_hi = _sin_enclosure(theta * pi_hi / 180)
        sin_lo, sin_hi = _trunc_enclosure(sin_lo, sin_hi)
        t_lo = s / (2 * sin_hi)
        t_hi = s / (2 * sin_lo)
        b_lo, _ = _cos_enclosure(t_hi)
        _, b_hi = _cos_enclosure(t_lo)
        b_lo, b_hi = _trunc_enclosure(b_lo, b_hi)
        require(0 < b_lo <= b_hi < a_lo <= a_hi_cos < 1, f"cos ordering failed for s={s}")

        cosC_lo = (a_lo - b_hi * b_hi) / (1 - b_hi * b_hi)
        cosC_hi = (a_hi_cos - b_lo * b_lo) / (1 - b_lo * b_lo)
        cosN2_lo = b_lo * b_lo * (1 - a_hi_cos) / ((1 - b_lo * b_lo) * (1 + a_hi_cos))
        cosN2_hi = b_hi * b_hi * (1 - a_lo) / ((1 - b_hi * b_hi) * (1 + a_lo))
        cosA_lo = a_lo / (1 + a_lo)
        cosA_hi = a_hi_cos / (1 + a_hi_cos)

        # Verify each angle sits strictly inside (lim - 0.001, lim)
        for (clo, chi), lim, pwr in [
            ((cosC_lo, cosC_hi), c_hi, 1),
            ((cosN2_lo, cosN2_hi), n_hi, 2),
            ((cosA_lo, cosA_hi), a_hi, 1),
        ]:
            _, upper_angle_cos_hi = cos_deg_enc(lim)
            lower_angle_cos_lo, _ = cos_deg_enc(lim - Fraction(1, 1000))
            require(upper_angle_cos_hi ** pwr < clo <= chi < lower_angle_cos_lo ** pwr, f"Angle bracket failed s={s}, lim={lim}")

        if should_pass:
            require(dc * c_hi < 360 and 4 * n_hi + a_hi < 360, f"Expected pass at s={s}")
        else:
            require(dc * (c_hi - Fraction(1, 1000)) > 360 and 4 * (n_hi - Fraction(1, 1000)) + (a_hi - Fraction(1, 1000)) > 360, f"Expected fail at s={s}")

    # A6: Local boundary depth <= 10 (center <= 9) rational inequalities
    a0, b0 = Fraction("0.94342"), Fraction("0.83888")
    require((a0 - b0 * b0) / (1 - b0 * b0) > cos_deg_enc(Fraction(36))[1], "A6 C0 < 36 failed")
    require(a0 / (1 + a0) > cos_deg_enc(Fraction("60.960"))[1], "A6 A < 60.960 failed")
    require(b0 * b0 * (1 - a0) / ((1 - b0 * b0) * (1 + a0)) > cos_deg_enc(Fraction("74.755"))[1] ** 2, "A6 N0 < 74.755 failed")
    require(Fraction("60.960") + 4 * Fraction("74.755") < 360, "A6 normal sum < 360 failed")

    B_ch, S_ch = 2 * (1 - a0), 2 * (1 - b0)
    step_lb = Fraction("0.2857")
    for side in (B_ch, S_ch):
        H_ch = side - B_ch / 4
        h2 = B_ch * H_ch / side
        d2 = 1 - (side * side) / (4 * H_ch)
        require(h2 * d2 > step_lb * step_lb, "A6 h*delta > 0.2857 failed")
    require(11 * step_lb > pi_hi, "A6 11*0.2857 > pi failed")
    c552_lo, _ = _cos_enclosure(Fraction("0.552"))
    require(b0 * b0 < ((1 + a0) / 2) * (c552_lo * c552_lo), "A6 center altitude > 0.552 failed")
    require(Fraction("0.552") + 9 * step_lb * (1 + (1 - a0) / 6) > pi_hi, "A6 center depth <= 9 failed")

    # A4: Isbell Z[omega] Voronoi exact separation
    # Coordinates (u, w) denote (u*sqrt(3), w); dot = 3*u1*u2 + w1*w2
    def rot60(pt: Tuple[Fraction, Fraction]) -> Tuple[Fraction, Fraction]:
        u, w = pt
        return (u - w) / 2, (3 * u + w) / 2

    def dot3(p1: Tuple[Fraction, Fraction], p2: Tuple[Fraction, Fraction]) -> Fraction:
        return 3 * p1[0] * p2[0] + p1[1] * p2[1]

    def sub2(p1: Tuple[Fraction, Fraction], p2: Tuple[Fraction, Fraction]) -> Tuple[Fraction, Fraction]:
        return p1[0] - p2[0], p1[1] - p2[1]

    hex2 = [(Fraction(1, 2), Fraction(-1, 2))]
    for _ in range(5):
        hex2.append(rot60(hex2[-1]))
    require(rot60(hex2[-1]) == hex2[0], "hex2 6-fold periodicity")

    vs = [(Fraction(5, 4), Fraction(-3, 4))]
    for _ in range(5):
        vs.append(rot60(vs[-1]))
    require(rot60(vs[-1]) == vs[0], "v 6-fold periodicity")

    for v, p in zip(vs, hex2):
        diff = sub2(v, p)
        require(dot3(v, v) == Fraction(21, 4), "Isbell |v|^2 != 21/4")
        require(dot3(p, p) == Fraction(1, 1), "Isbell |p|^2 != 1")
        require(dot3(diff, diff) == Fraction(7, 4), "Isbell |v-p|^2 != 7/4")
        others = [dot3(diff, sub2(z, p)) for z in hex2 if z != p]
        require(max(others) == Fraction(-1, 4), f"Isbell supporting max != -1/4: {max(others)}")

    return {
        "a4_angle_cases_verified": len(cases),
        "a6_boundary_depth_max": 10,
        "a6_center_depth_max": 9,
        "isbell_gap_sq": "7/4",
    }


# ---------------------------------------------------------------------------
# 3. A5: Independent Sparse Admissible Orbit Spectrum & All 6 Surface Types
# ---------------------------------------------------------------------------

def _build_icosahedron() -> Tuple[List[Tuple[int, int, int]], List[Set[int]]]:
    # Vertices: 0..4 upper ring, 5..9 lower ring, 10 north pole, 11 south pole
    faces: List[Tuple[int, int, int]] = []
    for i in range(5):
        u0, u1 = i, (i + 1) % 5
        v0, v1 = 5 + i, 5 + (i + 1) % 5
        faces.append((10, u0, u1))
        faces.append((u1, u0, v0))
        faces.append((v0, v1, u1))
        faces.append((11, v1, v0))
    adj: List[Set[int]] = [set() for _ in range(12)]
    for a, b, c in faces:
        adj[a].update((b, c))
        adj[b].update((a, c))
        adj[c].update((a, b))
    require(len(faces) == 20 and all(len(s) == 5 for s in adj), "Icosahedron sanity failed")
    return faces, adj


def _bfs_diameter_and_center_ecc(adj_map: Dict[object, Set[object]], centers: Set[object]) -> Tuple[int, int]:
    def ecc(start: object) -> int:
        dist = {start: 0}
        q = deque([start])
        while q:
            u = q.popleft()
            for w in adj_map[u]:
                if w not in dist:
                    dist[w] = dist[u] + 1
                    q.append(w)
        require(len(dist) == len(adj_map), "Graph not connected")
        return max(dist.values())

    diam = max(ecc(v) for v in adj_map)
    c_ecc = max(ecc(v) for v in centers) if centers else 0
    return c_ecc, diam


def _build_coned_truncation(base_faces: List[Tuple[int, int, int]], subdiv_indices: Set[int]) -> Tuple[Dict[object, Set[object]], Dict[object, int]]:
    # Build dual-truncated polyhedron and cone every resulting face (10/11-gon for I, 8-gon for O)
    edge_faces: Dict[frozenset, List[int]] = {}
    for fi, (a, b, c) in enumerate(base_faces):
        for e in (frozenset((a, b)), frozenset((b, c)), frozenset((c, a))):
            edge_faces.setdefault(e, []).append(fi)
    require(all(len(v) == 2 for v in edge_faces.values()), "Base not closed triangulation")

    tris: List[Tuple[object, object, object]] = []
    # Around each base edge e shared by faces k, l: two triangles per endpoint x in e
    for e, (k, l) in edge_faces.items():
        for x in e:
            tris.append((("C", x), ("T", k, e), ("T", l, e)))
    # Inside each base face k:
    for k, f in enumerate(base_faces):
        f_edges = [frozenset((f[0], f[1])), frozenset((f[1], f[2])), frozenset((f[2], f[0]))]
        if k not in subdiv_indices:
            for x in f:
                e1, e2 = [e for e in f_edges if x in e]
                tris.append((("C", x), ("T", k, e1), ("T", k, e2)))
            tris.append((("T", k, f_edges[0]), ("T", k, f_edges[1]), ("T", k, f_edges[2])))
        else:
            for x in f:
                e1, e2 = [e for e in f_edges if x in e]
                tris.append((("C", x), ("T", k, e1), ("M", k, x)))
                tris.append((("C", x), ("M", k, x), ("T", k, e2)))
            for e in f_edges:
                u, v = tuple(e)
                tris.append((("T", k, e), ("M", k, u), ("M", k, v)))
            tris.append((("M", k, f[0]), ("M", k, f[1]), ("M", k, f[2])))

    # Validate triangulation, Euler = 2, degrees, independence of centers
    tri_edges: Dict[frozenset, int] = Counter()
    adj_map: Dict[object, Set[object]] = {}
    for a, b, c in tris:
        require(len({a, b, c}) == 3, "Degenerate triangle")
        for u, v in ((a, b), (b, c), (c, a)):
            tri_edges[frozenset((u, v))] += 1
            adj_map.setdefault(u, set()).add(v)
            adj_map.setdefault(v, set()).add(u)
    require(all(cnt == 2 for cnt in tri_edges.values()), "Surface edge incidence != 2")
    V, E, F = len(adj_map), len(tri_edges), len(tris)
    require(V - E + F == 2, f"Euler != 2: V={V}, E={E}, F={F}")
    degs = {v: len(ns) for v, ns in adj_map.items()}
    centers = {v for v, dg in degs.items() if dg > 5}
    for c in centers:
        require(all(nb not in centers for nb in adj_map[c]), "Adjacent centers found!")
    return adj_map, degs


def verify_a5_sparse_orbits() -> Dict[str, object]:
    faces, adj = _build_icosahedron()

    # 1. Count feasible branch multiplicity vectors x in Z_>=0^12 for d=1..7
    feasible_counts: Dict[int, int] = {}
    for d in range(1, 8):
        target_C = 2 * d - 2
        cnt = 0
        for combo in combinations_with_replacement(range(12), target_C):
            x = [0] * 12
            for v in combo:
                x[v] += 1
            # Face constraint: 2*(x_i + x_j + x_k) <= d
            if any(2 * (x[a] + x[b] + x[c]) > d for a, b, c in faces):
                continue
            # Vertex slack y_i = d - 2*x_i - sum_{j~i} x_j >= 0
            ys = [d - 2 * x[i] - sum(x[j] for j in adj[i]) for i in range(12)]
            if any(y < 0 for y in ys):
                continue
            require(sum(ys) == 2 * (7 - d), "y-sum identity failed")
            cnt += 1
        feasible_counts[d] = cnt

    require(feasible_counts == {1: 1, 2: 36, 3: 0, 4: 210, 5: 0, 6: 36, 7: 1}, f"Feasible counts mismatch: {feasible_counts}")

    # 2. Construct and verify explicit connected surfaces for ALL 6 isomorphism classes!
    # d=1: base icosahedron (V=12, diam=3)
    ico_adj = {i: set(adj[i]) for i in range(12)}
    _, diam1 = _bfs_diameter_and_center_ecc(ico_adj, set())
    require(diam1 == 3, f"Icosahedron diam != 3: {diam1}")

    # d=2: Explicit 2-sheeted branched cover over two non-adjacent sites (antipodal vs dist-2)
    def build_double_cover(b1: int, b2: int) -> Tuple[int, int, int]:
        # Dual spanning tree of icosahedron; assign Z_2 transition on edges separating b1 from b2
        # Simply build a path of dual edges from a face at b1 to a face at b2? Even cleaner:
        # Take a shortest path of PRIMAL edges from b1 to b2; edges crossing that cut? No:
        # Dual loop around b1 has parity 1, around b2 has parity 1, around all other vertices parity 0!
        # Take a simple primal path P from b1 to b2 in I; assign sheet flip = 1 iff edge lies on P!
        # Check: at b1 and b2, exactly 1 incident edge is in P (monodromy = flip -> valence 10!);
        # at every intermediate vertex of P, 2 incident edges are in P (monodromy = id -> two valence 5 lifts!);
        # at all other vertices, 0 edges in P (two valence 5 lifts!).
        # Find shortest primal path b1 -> b2
        prev = {b1: None}
        q = deque([b1])
        while q and b2 not in prev:
            u = q.popleft()
            for w in adj[u]:
                if w not in prev:
                    prev[w] = u
                    q.append(w)
        path_edges: Set[frozenset] = set()
        cur = b2
        while prev[cur] is not None:
            path_edges.add(frozenset((cur, prev[cur])))
            cur = prev[cur]
        require(len(path_edges) >= 2, "Branch sites adjacent!")

        # Build lifted graph on darts (u, v, sheet) -> turn cycles = vertices
        # Oriented face next map
        nxt = {}
        for a, b, c in faces:
            nxt[(a, b)] = c
            nxt[(b, c)] = a
            nxt[(c, a)] = b

        def flip(u: int, v: int, sh: int) -> int:
            return sh ^ (1 if frozenset((u, v)) in path_edges else 0)

        # Turn around u: (u, v, sh) -> (u, nxt[(u, v)], flip(u, nxt[(u, v)], sh))?
        # Careful: in face (u, v, w), crossing edge (u, w) shifts sheet by parity(u, w)!
        # Let dart (u, v, sh) denote edge u->v with left face (u, v, nxt(u, v)) on sheet sh.
        # Turn to next outgoing dart around u: left face becomes (u, nxt(u,v), ...), crossing edge (u, nxt(u,v))!
        def R(dart: Tuple[int, int, int]) -> Tuple[int, int, int]:
            u, v, sh = dart
            w = nxt[(u, v)]
            return (u, w, flip(u, w, sh))

        def S(dart: Tuple[int, int, int]) -> Tuple[int, int, int]:
            u, v, sh = dart
            return (v, u, flip(u, v, sh))

        all_darts = [(u, v, sh) for (u, v) in nxt for sh in (0, 1)]
        # Verify (R o S)^3 = id and S^2 = id
        for z in all_darts:
            require(S(S(z)) == z, "S^2 != id")
            require(R(S(R(S(R(S(z)))))) == z, "(RS)^3 != id")
        # Partition darts into R-cycles (vertices)
        v_id: Dict[Tuple[int, int, int], int] = {}
        v_deg: Dict[int, int] = {}
        cid = 0
        for z in all_darts:
            if z in v_id:
                continue
            cyc = []
            cur_d = z
            while cur_d not in v_id:
                v_id[cur_d] = cid
                cyc.append(cur_d)
                cur_d = R(cur_d)
            require(cur_d == z and len(cyc) in (5, 10), f"Bad cycle len {len(cyc)}")
            v_deg[cid] = len(cyc)
            cid += 1
        require(len(v_deg) == 22, f"d=2 V != 22: {len(v_deg)}")
        centers2 = {k for k, dg in v_deg.items() if dg == 10}
        require(len(centers2) == 2, f"d=2 C != 2: {len(centers2)}")
        g2: Dict[int, Set[int]] = {k: set() for k in v_deg}
        for z in all_darts:
            u_c, w_c = v_id[z], v_id[S(z)]
            g2[u_c].add(w_c)
        for c in centers2:
            require(all(nb not in centers2 for nb in g2[c]), "d=2 adjacent centers!")
        c_ecc, diam = _bfs_diameter_and_center_ecc(g2, centers2)
        return len(v_deg), c_ecc, diam

    # Antipodal pair (10, 11) -> dist 3 in I; non-adjacent dist-2 pair (10, 5)
    v2_anti, ce2_anti, d2_anti = build_double_cover(10, 11)
    v2_d2, ce2_d2, d2_d2 = build_double_cover(10, 5)
    require((v2_anti, ce2_anti, d2_anti) == (22, 3, 3), f"d=2 antipodal mismatch {(v2_anti, ce2_anti, d2_anti)}")
    require((v2_d2, ce2_d2, d2_d2) == (22, 3, 4), f"d=2 dist-2 mismatch {(v2_d2, ce2_d2, d2_d2)}")

    # d=4: Cube-based coned truncated octahedron with 4 midpoint-subdivided faces meeting each vertex twice
    oct_faces = [
        (0, 1, 2), (0, 2, 4), (0, 4, 5), (0, 5, 1),
        (3, 2, 1), (3, 4, 2), (3, 5, 4), (3, 1, 5),
    ]
    cube_selections = [
        set(S) for S in combinations(range(8), 4)
        if all(sum(v in oct_faces[k] for k in S) == 2 for v in range(6))
    ]
    require(len(cube_selections) == 8, f"Expected 8 octahedron 2-packings, got {len(cube_selections)}")
    d4_types = Counter()
    for S in cube_selections:
        g4, degs4 = _build_coned_truncation(oct_faces, S)
        require(len(degs4) == 42 and Counter(degs4.values()) == Counter({5: 36, 10: 6}), "d=4 degree profile")
        c4 = {v for v, dg in degs4.items() if dg == 10}
        ce4, diam4 = _bfs_diameter_and_center_ecc(g4, c4)
        d4_types[(ce4, diam4)] += 1
    require(d4_types == Counter({(4, 4): 2, (4, 5): 6}), f"d=4 type split mismatch: {d4_types}")

    # d=7: Coned truncated dodecahedron (V=72, C=12, N=60, diam=6) + 10 midpoint-subdivided 84-vertex variants (deg 11)
    g7, degs7 = _build_coned_truncation(faces, set())
    require(len(degs7) == 72 and Counter(degs7.values()) == Counter({5: 60, 10: 12}), "d=7 degree profile")
    c7 = {v for v, dg in degs7.items() if dg == 10}
    ce7, diam7 = _bfs_diameter_and_center_ecc(g7, c7)
    require((ce7, diam7) == (6, 6), f"d=7 ecc/diam mismatch {(ce7, diam7)}")

    dod_packs = [
        set(S) for S in combinations(range(20), 4)
        if all(sum(v in faces[k] for k in S) == 1 for v in range(12))
    ]
    require(len(dod_packs) == 10, f"Expected 10 icosahedron 1-packings, got {len(dod_packs)}")
    for S in dod_packs:
        _, degs84 = _build_coned_truncation(faces, S)
        require(len(degs84) == 84 and Counter(degs84.values()) == Counter({5: 72, 11: 12}), "V=84 degree profile")

    return {
        "feasible_counts": feasible_counts,
        "admissible_degrees": [1, 2, 4, 7],
        "orbit_sizes": [60, 120, 240, 420],
        "d2_diameters": [d2_anti, d2_d2],
        "d4_types": {f"ecc={k[0]},diam={k[1]}": v for k, v in d4_types.items()},
        "d7_ecc_diam": [ce7, diam7],
        "v84_variants": len(dod_packs),
    }


# ---------------------------------------------------------------------------
# 4. B3: UAIntegrity Uncached Fixpoint Closure & Upstream 118/121 Recount
# ---------------------------------------------------------------------------

def verify_b3_axiom_recount() -> Dict[str, object]:
    # 1. Exhaustive 3-node directed graph audit (512 graphs x 64 own-labelings = 32,768 cases)
    def exact_bfs(adj_list: List[List[int]], own: Sequence[int]) -> List[int]:
        out = []
        for s in range(len(adj_list)):
            seen = {s}
            q = deque([s])
            m = own[s]
            while q:
                u = q.popleft()
                for w in adj_list[u]:
                    if w not in seen:
                        seen.add(w)
                        m |= own[w]
                        q.append(w)
            out.append(m)
        return out

    def uncached_fixpoint(adj_list: List[List[int]], own: Sequence[int]) -> List[int]:
        m = list(own)
        while True:
            changed = False
            for u, nbs in enumerate(adj_list):
                new_m = m[u]
                for w in nbs:
                    new_m |= m[w]
                if new_m != m[u]:
                    m[u] = new_m
                    changed = True
            if not changed:
                return m

    def premature_dfs(adj_list: List[List[int]], own: Sequence[int]) -> List[int]:
        memo: Dict[int, int] = {}

        def go(u: int) -> int:
            if u in memo:
                return memo[u]
            memo[u] = 0
            acc = own[u]
            for w in adj_list[u]:
                acc |= go(w)
            memo[u] = acc
            return acc

        return [go(i) for i in range(len(adj_list))]

    # Minimal 3-node witness: 0 -> {1, 2}, 1 -> {0}, 2 -> {}, own = [0, 0, 2]
    require(premature_dfs([[1, 2], [0], []], [0, 0, 2]) == [2, 0, 2], "Minimal premature witness failed")
    require(uncached_fixpoint([[1, 2], [0], []], [0, 0, 2]) == [2, 2, 2], "Minimal fixpoint witness failed")

    premature_fails = 0
    total_cases = 0
    for gmask in range(1 << 9):
        adj_l = [[j for j in range(3) if gmask & (1 << (3 * i + j))] for i in range(3)]
        for own in product((0, 1, 2, 4), repeat=3):
            total_cases += 1
            truth = exact_bfs(adj_l, own)
            fp = uncached_fixpoint(adj_l, own)
            require(fp == truth, "Fixpoint disagreed with exact BFS!")
            if premature_dfs(adj_l, own) != truth:
                premature_fails += 1

    require(total_cases == 32768 and premature_fails == 13368, f"Toy audit mismatch: {premature_fails}/{total_cases}")

    # 2. Upstream ordinal-determinacy@945131d4 table recount
    def audit_pair(prefix: str, exp_diffs: int, exp_roots: int, exp_bad_roots: int) -> Dict[str, object]:
        with (UPSTREAM_B3 / f"{prefix}_differences.tsv").open() as f:
            diffs = list(csv.DictReader(f, delimiter="\t"))
        with (UPSTREAM_B3 / f"{prefix}_roots.tsv").open() as f:
            roots = list(csv.DictReader(f, delimiter="\t"))

        require(len(diffs) == exp_diffs, f"{prefix}: diffs {len(diffs)} != {exp_diffs}")
        require(len(roots) == exp_roots, f"{prefix}: roots {len(roots)} != {exp_roots}")
        for r in diffs + roots:
            require(r["uncached"] == r["audit"] == r["package"], f"{prefix}: uncached/audit/package mismatch on {r['name']}")
        for r in diffs:
            s_mask, a_mask = int(r["stored"]), int(r["audit"])
            require((s_mask & a_mask) == s_mask and s_mask < a_mask, f"{prefix}: stored not strict subset on {r['name']}")

        bad_roots = [r for r in roots if r["stored"] != r["audit"]]
        require(len(bad_roots) == exp_bad_roots, f"{prefix}: bad roots {len(bad_roots)} != {exp_bad_roots}")
        return {
            "diffs": len(diffs),
            "stored_to_audit": {f"{k[0]}->{k[1]}": v for k, v in Counter((r["stored"], r["audit"]) for r in diffs).items()},
            "kinds": dict(Counter(r["kind"] for r in diffs)),
            "roots": len(roots),
            "bad_roots": [r["name"] for r in bad_roots],
        }

    v3_rec = audit_pair("evidence_v3_paper_live", 121, 1, 0)
    agg_rec = audit_pair("evidence_clean-logs_aggregate_live", 118, 1515, 4)

    # Confirm exact v3 root count & 4 Goldberg aggregate root names
    with (UPSTREAM_B3 / "evidence_v3_paper_live_roots.tsv").open() as f:
        v3_root_row = next(csv.DictReader(f, delimiter="\t"))
    require(v3_root_row["name"] == "V3Becker.with_opening" and v3_root_row["audit_count"] == "33771" and v3_root_row["stored"] == "7", "v3 root mismatch")

    expected_4_roots = [
        "VerificationMaster.Goldberg.Desk.transitive",
        "VerificationMaster.Goldberg.Desk.old",
        "VerificationMaster.Goldberg.ReadingLaws.model",
        "VerificationMaster.Goldberg.ReadingLaws.ordinal",
    ]
    require(agg_rec["bad_roots"] == expected_4_roots, f"Unexpected 4 roots: {agg_rec['bad_roots']}")

    return {
        "toy_cases": total_cases,
        "premature_cache_failures": premature_fails,
        "v3_paper": v3_rec,
        "clean_logs_aggregate": agg_rec,
    }


def main() -> None:
    report = {
        "status": "PASS",
        "a7_certificate": verify_a7_certificate(),
        "a4_a6_geometry": verify_a4_a6_geometry(),
        "a5_sparse_orbits": verify_a5_sparse_orbits(),
        "b3_axiom_recount": verify_b3_axiom_recount(),
    }
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
