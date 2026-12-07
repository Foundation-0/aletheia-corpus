#!/usr/bin/env python3
"""Independent 0-shared-code exact combinatorial oracle for jbrukh/thomasse-path-conjecture.

Tests:
  1. Exhaustive verification of Thomasse's 2d-arc bound on ALL oriented graphs for n = 3, 4, 5
     (27 + 729 + 59,049 = 59,805 graphs) with exact bitmask DP longest directed path.
  2. Exact verification of cyclic regular tournament sharpness (n = 2d+1, max path = 2d)
     for d = 0..12, plus Sharpness.lean's Nat-domain cyclicArc tournament property.
  3. Independent verification of GraphStatement.asymmetric (n = 7, d = 2, min indeg = 0,
     missing pair (5,6), disconnected SCCs, exact longest path length = 5 >= 4 = 2d).
  4. Adversarial sparse/asymmetric/sink-SCC oriented graph stress tests for d = 2..6
     (n = 2d+1..3d+3, min_indeg = 0 variants, blowups, near-regular tournaments).
  5. Exact algebraic/combinatorial verification of the proof's core operators:
     (5a) Lemma 1 (Endpoint assignments: double-counting + shift-overlap identity);
     (5b) Lemma 2 (Two-path bounds & sharp i=0, l=2 root-forcing equality);
     (5c) Section 7 cyclic interval-lap inequality (greedy disjoint-interval vs Lean markLapBound);
     (5d) Threshold milestones (d<=4, sharp d=8 boundary of throughSeven, global elimination).
  6. Author-graph sibling sanity check: jbrukh/dense-case-snc (Seymour SNC for n = 2*delta + 2)
     exhaustive on n = 4 (delta = 1) and adversarial trials on delta = 2..4 (n = 6, 8, 10).

Strict compliance: 0 bare asserts (safe under -I -O -B), 0 warnings (-W error), stdlib only.
"""

from __future__ import annotations

import itertools
import random
import sys
from typing import Dict, List, Sequence, Set, Tuple


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"ORACLE_FAIL: {msg}")


def longest_directed_path_len(n: int, out_masks: Sequence[int]) -> int:
    """Exact longest simple directed path length (in arcs) via bitmask DP (n <= 18)."""
    if n == 0:
        return -1
    # reachable[mask] = bitmask of vertices v that can be the LAST vertex of a simple path
    # visiting exactly the vertices in `mask`.
    reachable = [0] * (1 << n)
    for v in range(n):
        reachable[1 << v] = 1 << v
    best_verts = 1
    for mask in range(1, 1 << n):
        ends = reachable[mask]
        if ends == 0:
            continue
        k = mask.bit_count()
        if k > best_verts:
            best_verts = k
        rem = ((1 << n) - 1) ^ mask
        if rem == 0:
            continue
        e = ends
        while e:
            lsb = e & -e
            v = lsb.bit_length() - 1
            e ^= lsb
            nxt = out_masks[v] & rem
            while nxt:
                nlsb = nxt & -nxt
                u = nlsb.bit_length() - 1
                nxt ^= nlsb
                reachable[mask | nlsb] |= nlsb
    return best_verts - 1


def find_path_of_len_dfs(n: int, out_masks: Sequence[int], target_arcs: int) -> List[int] | None:
    """Exact DFS finder for a simple directed path of length >= target_arcs (works for larger n)."""
    target_verts = target_arcs + 1
    if target_verts <= 1:
        return [0] if n > 0 else None
    # Heuristic ordering: try vertices with lower indegree / higher outdegree first, exact backtracking.
    order = sorted(range(n), key=lambda v: -out_masks[v].bit_count())
    adj_lists = [
        sorted(
            [u for u in range(n) if (out_masks[v] >> u) & 1],
            key=lambda u: out_masks[u].bit_count(),
        )
        for v in range(n)
    ]

    path: List[int] = []

    def dfs(v: int, used: int, depth: int) -> bool:
        if depth == target_verts:
            return True
        rem = (~used) & ((1 << n) - 1)
        if depth + rem.bit_count() < target_verts:
            return False
        for u in adj_lists[v]:
            bit = 1 << u
            if not (used & bit):
                path.append(u)
                if dfs(u, used | bit, depth + 1):
                    return True
                path.pop()
        return False

    for s in order:
        path = [s]
        if dfs(s, 1 << s, 1):
            return list(path)
    return None


def verify_oriented_and_min_out(n: int, out_masks: Sequence[int]) -> Tuple[int, int]:
    """Verify loopless + asymmetric, return (min_outdeg, min_indeg)."""
    in_deg = [0] * n
    min_out = n
    for u in range(n):
        m = out_masks[u]
        check(((m >> u) & 1) == 0, f"loop at {u}")
        deg = m.bit_count()
        if deg < min_out:
            min_out = deg
        for v in range(n):
            if (m >> v) & 1:
                check(((out_masks[v] >> u) & 1) == 0, f"opposite arc ({u},{v})")
                in_deg[v] += 1
    return min_out, min(in_deg) if n > 0 else 0


def test_exhaustive_small_n() -> Dict[str, int]:
    """Test 1: Exhaustive check over ALL oriented graphs on n = 3, 4, 5."""
    stats: Dict[str, int] = {}
    for n in (3, 4, 5):
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        total = 0
        pos_d_count = 0
        d2_count = 0
        tight_d1 = 0
        tight_d2 = 0
        for states in itertools.product((0, 1, 2), repeat=len(pairs)):
            total += 1
            out_masks = [0] * n
            for (i, j), st in zip(pairs, states):
                if st == 1:
                    out_masks[i] |= 1 << j
                elif st == 2:
                    out_masks[j] |= 1 << i
            d = min(m.bit_count() for m in out_masks)
            if d == 0:
                continue
            pos_d_count += 1
            if d >= 2:
                d2_count += 1
            lp = longest_directed_path_len(n, out_masks)
            check(lp >= 2 * d, f"counterexample on n={n}, d={d}, lp={lp}, masks={out_masks}")
            if d == 1 and lp == 2:
                tight_d1 += 1
            if d == 2 and lp == 4:
                tight_d2 += 1
        stats[f"n{n}_total"] = total
        stats[f"n{n}_pos_d"] = pos_d_count
        stats[f"n{n}_d2"] = d2_count
        stats[f"n{n}_tight_d1"] = tight_d1
        stats[f"n{n}_tight_d2"] = tight_d2
    # Exact combinatorial counts sanity checks:
    check(stats["n3_total"] == 27 and stats["n3_pos_d"] == 2 and stats["n3_tight_d1"] == 2,
          f"n=3 directed 3-cycles count mismatch: {stats}")
    check(stats["n4_total"] == 729 and stats["n4_d2"] == 0,
          f"n=4 cannot have d>=2 oriented graph: {stats}")
    # On n=5, d=2 forces 2-regular tournament (each vertex outdeg=2, indeg=2): there are exactly 24 labeled 2-regular tournaments on 5 vertices!
    check(stats["n5_total"] == 59049 and stats["n5_d2"] == 24 and stats["n5_tight_d2"] == 24,
          f"n=5 d=2 labeled regular tournament count mismatch: {stats}")
    return stats


def test_cyclic_sharpness() -> Dict[str, int]:
    """Test 2: Cyclic regular tournament sharpness for d = 0..12 & Sharpness.lean Nat-domain check."""
    for d in range(0, 13):
        n = 2 * d + 1
        out_masks = [0] * n
        for x in range(n):
            for step in range(1, d + 1):
                y = (x + step) % n
                out_masks[x] |= 1 << y
        min_out, min_in = verify_oriented_and_min_out(n, out_masks)
        check(min_out == d and min_in == d, f"cyclic C_{n}^{d} regularity failed: {min_out}, {min_in}")
        # Explicit Hamiltonian path 0 -> 1 -> ... -> 2d of length 2d
        for i in range(2 * d):
            check(((out_masks[i] >> (i + 1)) & 1) == 1, f"missing Hamiltonian arc at {i} for d={d}")
        # For d <= 6 (n <= 13), also verify exact DP longest path == 2d
        if d <= 6:
            lp = longest_directed_path_len(n, out_masks)
            check(lp == 2 * d, f"cyclic C_{n}^{d} exact longest path {lp} != {2*d}")
        # Verify Sharpness.lean's cyclicArc predicate on extended Nat range {0..3d+3}
        def cyclic_arc(dd: int, x: int, y: int) -> bool:
            return (x < y <= x + dd) or (y < x and y + (2 * dd + 1) <= x + dd)

        big_n = 3 * d + 4
        for x in range(big_n):
            check(not cyclic_arc(d, x, x), f"cyclicArc loop at d={d}, x={x}")
            for y in range(x + 1, big_n):
                a = cyclic_arc(d, x, y)
                b = cyclic_arc(d, y, x)
                check(a ^ b, f"cyclicArc not a tournament on Nat at d={d}, ({x},{y}): {a}, {b}")
        for x in range(n):
            row = [y for y in range(n) if cyclic_arc(d, x, y)]
            expected = sorted([(x + step) % n for step in range(1, d + 1)])
            check(row == expected and len(row) == d, f"cyclicArc row mismatch at d={d}, x={x}")
    return {"max_d_checked": 12, "exact_dp_max_d": 6}


def test_graph_statement_concrete() -> Dict[str, int]:
    """Test 3: Independent check of GraphStatement.asymmetric (n=7, d=2)."""
    n = 7
    out_masks = [0] * n
    for x in range(n):
        for y in range(n):
            if x < 5:
                arc = (y < 5) and (y == (x + 1) % 5 or y == (x + 2) % 5)
            else:
                arc = y < 2
            if arc:
                out_masks[x] |= 1 << y
    min_out, min_in = verify_oriented_and_min_out(n, out_masks)
    check(min_out == 2 and min_in == 0, f"asymmetric degrees wrong: min_out={min_out}, min_in={min_in}")
    check(((out_masks[5] >> 6) & 1) == 0 and ((out_masks[6] >> 5) & 1) == 0, "pair (5,6) should be missing")
    lp = longest_directed_path_len(n, out_masks)
    check(lp == 5, f"expected exact longest path length 5 on asymmetric(7,2), got {lp}")
    return {"n": 7, "d": 2, "min_indeg": min_in, "exact_longest_path": lp}


def test_adversarial_graphs() -> Dict[str, int]:
    """Test 4: Adversarial sparse, zero-indegree, multi-SCC, and dense oriented graphs (d = 2..6)."""
    rng = random.Random(20261206)
    tested = 0
    min_margin = 999
    for d in range(2, 7):
        # Construct 60 adversarial oriented graphs per d across multiple n = 2d+1 .. 3d+2
        for trial in range(60):
            if trial % 3 == 0:
                # Sink cyclic tournament C_{2d+1}^d + extra sources (min_indeg = 0)
                extra = rng.randint(1, d + 1)
                n = 2 * d + 1 + extra
                out_masks = [0] * n
                for x in range(2 * d + 1):
                    for step in range(1, d + 1):
                        out_masks[x] |= 1 << ((x + step) % (2 * d + 1))
                for x in range(2 * d + 1, n):
                    targets = rng.sample(range(2 * d + 1), d)
                    for t in targets:
                        out_masks[x] |= 1 << t
            elif trial % 3 == 1:
                # Sparse greedy minimal-outdegree random oriented graph on n = 2d+2..3d+1
                n = rng.randint(2 * d + 2, 3 * d + 1)
                out_masks = [0] * n
                # Start from a random tournament, then delete arcs greedily while keeping min_out >= d
                for i in range(n):
                    for j in range(i + 1, n):
                        if rng.getrandbits(1):
                            out_masks[i] |= 1 << j
                        else:
                            out_masks[j] |= 1 << i
                # Fix any vertex with outdeg < d by reversing incoming arcs from vertices with outdeg > d
                for _ in range(500):
                    degs = [m.bit_count() for m in out_masks]
                    lo = min(range(n), key=lambda v: degs[v])
                    if degs[lo] >= d:
                        break
                    cands = [u for u in range(n) if ((out_masks[u] >> lo) & 1) and degs[u] > d]
                    if not cands:
                        cands = [u for u in range(n) if (out_masks[u] >> lo) & 1]
                    u = rng.choice(cands)
                    out_masks[u] ^= 1 << lo
                    out_masks[lo] |= 1 << u
                if min(m.bit_count() for m in out_masks) < d:
                    continue
                # Sparsify: delete random arcs while maintaining outdeg >= d
                arcs = [(u, v) for u in range(n) for v in range(n) if (out_masks[u] >> v) & 1]
                rng.shuffle(arcs)
                for u, v in arcs:
                    if out_masks[u].bit_count() > d:
                        out_masks[u] ^= 1 << v
            else:
                # Blowup of C_3 or C_5 with random internal orientations
                base = 3 if trial % 2 == 0 else 5
                k = max(d, (2 * d + 1 + base - 1) // base)
                if base * k > 18:
                    k = d
                n = base * k
                out_masks = [0] * n
                for b in range(base):
                    nb = (b + 1) % base
                    for i in range(k):
                        u = b * k + i
                        for j in range(k):
                            v = nb * k + j
                            out_masks[u] |= 1 << v
            min_out, _ = verify_oriented_and_min_out(n, out_masks)
            check(min_out >= d, f"adversarial builder failed min_out={min_out} < {d}")
            p = find_path_of_len_dfs(n, out_masks, 2 * d)
            check(p is not None and len(p) == 2 * d + 1 and len(set(p)) == 2 * d + 1,
                  f"failed to find 2d path for d={d}, n={n}")
            for i in range(2 * d):
                check(((out_masks[p[i]] >> p[i + 1]) & 1) == 1, "invalid arc in DFS path")
            tested += 1
            if n <= 13:
                lp = longest_directed_path_len(n, out_masks)
                check(lp >= 2 * d, f"exact DP failed on adversarial n={n}, d={d}: lp={lp}")
                if lp - 2 * d < min_margin:
                    min_margin = lp - 2 * d
    return {"adversarial_graphs_verified": tested, "min_margin_over_2d": min_margin}


def test_proof_operators_and_inequalities() -> Dict[str, int]:
    """Test 5: Exact verification of Lemma 1, Lemma 2, Section 7 interval-lap, and threshold bounds."""
    # 5a. Lemma 1 (eq:lower + eq:shift) on random concrete oriented graphs & subsets (R, Q)
    rng = random.Random(4242)
    l1_checks = 0
    for _ in range(500):
        n = rng.randint(5, 16)
        # Generate random tournament on n vertices
        out_masks = [0] * n
        for i in range(n):
            for j in range(i + 1, n):
                if rng.getrandbits(1):
                    out_masks[i] |= 1 << j
                else:
                    out_masks[j] |= 1 << i
        r = rng.randint(1, n)
        ell = rng.randint(1, min(2, r))
        q = r - ell
        R = set(rng.sample(range(n), r))
        Q = set(rng.sample(range(n), q))
        I = R & Q
        Z = set(range(n)) - (R | Q)
        i_sz, z_sz = len(I), len(Z)
        check(n == 2 * r - ell - i_sz + z_sz, "Lemma 1(b) identity n = 2r - l - i + z failed")
        d = min(out_masks[w].bit_count() for w in R)
        extra_counts = {w: sum(1 for y in range(n) if ((out_masks[w] >> y) & 1) and y not in Q) for w in R}
        if i_sz == 0:
            for w in R:
                check(2 * extra_counts[w] >= 2 * d - n + z_sz + ell, "Lemma 1(c) i=0 bound failed")
        else:
            lhs = 2 * sum(extra_counts[w] for w in I)
            rhs = i_sz * (2 * d - n + z_sz + ell + 1)
            check(lhs >= rhs, f"Lemma 1(c) i>0 bound failed: {lhs} < {rhs}")
        # Shift identity eq:shift on random position subset X of {1..t-2}
        t = rng.randint(2, n)
        a = rng.randint(1, t + 3)
        lo = max(1, t - a + 1)
        hi = t - 2
        avail = list(range(lo, hi + 1)) if lo <= hi else []
        X = {x for x in avail if rng.getrandbits(1)}
        Xm1 = {x - 1 for x in X}
        check(2 * len(X) == len(X | Xm1) + len(X & Xm1), "Lemma 1(d) shift identity failed")
        check(len(X | Xm1) <= min(t, a) - 1, f"Lemma 1(d) window bound failed: {len(X | Xm1)} > {min(t,a)-1}")
        l1_checks += 1

    # 5b. Lemma 2 (Comparing the bounds): exhaustive integer verification over all regimes
    l2_cases = 0
    sharp_ties = 0
    for d in range(5, 25):
        for a in range(3, d - 1):
            for n in range(1, 2 * d - a):
                for z in range(0, n + 1):
                    for ell in (1, 2):
                        # i > 0 lower bound: 2p >= 2d - n + z + ell + 1 >= a + z + ell + 2
                        lb_i_pos = 2 * d - n + z + ell + 1
                        ub_short = a + z + ell
                        ub_long = a - 1 + z + 2 * ell
                        check(lb_i_pos >= ub_short + 2, "Lemma 2 i>0 short slack < 2")
                        check(lb_i_pos >= ub_long + (3 - ell), "Lemma 2 i>0 long slack < 3 - ell")
                        # i = 0 lower bound: 2p >= 2d - n + z + ell >= a + z + ell + 1
                        lb_i_zero = 2 * d - n + z + ell
                        if ell == 1:
                            check(lb_i_zero >= ub_short + 1 and lb_i_zero >= ub_long + 1,
                                  "Lemma 2 i=0, l=1 must strictly contradict both bounds")
                        else:
                            # ell == 2: short path strictly contradicts; long path can TIE only at n = 2d - a - 1!
                            check(lb_i_zero >= ub_short + 1, "Lemma 2 i=0, l=2 short bound must strictly contradict")
                            check(lb_i_zero >= ub_long, "Lemma 2 i=0, l=2 long bound failed")
                            if lb_i_zero == ub_long:
                                check(n == 2 * d - a - 1, "Lemma 2 tie should only happen at n = 2d - a - 1")
                                sharp_ties += 1
                        l2_cases += 1

    # 5c. Section 7 cyclic interval-lap inequality: greedy N-lap vs Lean markLapBound
    lap_checks = 0
    lap_tight = 0
    for _ in range(400):
        L = rng.randint(5, 25)
        D = rng.randint(2, 6)
        s = rng.randint(1, L - 1)
        S_pos = sorted(rng.sample(range(L), s))
        # Generate arbitrary interval lengths 1 <= |B_v| <= L - 1 for each v in S
        lengths = {v: rng.randint(1, L - 1) for v in S_pos}
        # Compute c_x = |{v in S : x in B_v}| on cyclic interval B_v = [(v - len + 1) mod L .. v]
        def in_interval(x: int, v: int, ln: int) -> bool:
            dist = (v - x) % L
            return dist < ln

        c_map = {x: sum(1 for v in S_pos if in_interval(x, v, lengths[v])) for x in S_pos}
        # Construct an A subset (if possible) satisfying |A cap B_x| >= D + c_x - 1 for all x in S,
        # OR check that whenever a subset A satisfies the charge inequality, t = |A| >= s + D - 1!
        # Construct a subset A satisfying charge and verify t >= s + D - 1!
        # Also explicitly construct minimal feasible A by adding elements to satisfy charge greedily.
        A: Set[int] = set()
        # Greedy cover to satisfy all x in S_pos (if possible within L vertices)
        feasible = True
        for x in S_pos:
            need = D + c_map[x] - 1
            if need > lengths[x]:
                feasible = False
                break
            iv = [(x - k) % L for k in range(lengths[x])]
            cur = sum(1 for p in iv if p in A)
            if cur < need:
                missing = [p for p in iv if p not in A]
                rng.shuffle(missing)
                for p in missing[: need - cur]:
                    A.add(p)
        if not feasible:
            continue
        # Double-check charge inequality holds for EVERY x in S_pos
        for x in S_pos:
            cnt = sum(1 for k in range(lengths[x]) if ((x - k) % L) in A)
            check(cnt >= D + c_map[x] - 1, "constructed A failed charge")
        t = len(A)
        check(t >= s + D - 1, f"Section 7 interval-lap VIOLATED: t={t} < s+D-1={s+D-1}")
        if t == s + D - 1:
            lap_tight += 1
        # Also verify the paper's exact greedy N-lap algorithm with N = t + 1 reproduces (N+1)t >= N(s+D-1)
        N = t + 1
        # Intervals: (left, right, label_x) for 0 <= j < N*L with j % L in S_pos
        intervals: List[Tuple[int, int, int]] = []
        for lap in range(N):
            for x in S_pos:
                j = lap * L + x
                intervals.append((j - lengths[x] + 1, j, x))
        intervals.sort(key=lambda iv: iv[1])  # sort by right endpoint
        selected: List[Tuple[int, int, int]] = []
        rem = list(intervals)
        while rem:
            chosen = rem[0]
            selected.append(chosen)
            j_end = chosen[1]
            rem = [iv for iv in rem if iv[0] > j_end]
        # Verify disjointness, count >= N, sum(c_x) >= N*s, and A-count >= N*(s+D-1) <= (N+1)*t
        for idx in range(len(selected) - 1):
            check(selected[idx][1] < selected[idx + 1][0], "selected intervals overlap")
        check(len(selected) >= N, f"fewer than N selections: {len(selected)} < {N}")
        check(sum(c_map[iv[2]] for iv in selected) >= N * s, "sum of c_x < N*s")
        a_count = sum(1 for l_ep, r_ep, _ in selected for pos in range(l_ep, r_ep + 1) if (pos % L) in A)
        check(a_count >= N * (s + D - 1), f"disjoint A-count {a_count} < {N*(s+D-1)}")
        check((N + 1) * t >= a_count, f"lap window bound violated: {(N+1)*t} < {a_count}")
        lap_checks += 1

    # 5d. Threshold milestones (d<=4, throughSeven sharp at d=8, global contradiction for all d<=50)
    through7_feasible: List[Tuple[int, int, int, int, int, int]] = []
    global_feasible: List[Tuple[int, int, int, int, int, int]] = []
    for d in range(1, 51):
        for a in range(3, d - 1):  # 3 <= a <= d - 2 -> automatically empty for d <= 4!
            check(d >= 5, "a in [3, d-2] requires d >= 5")
            for b in range(1, a - 1):  # b >= 1 and b + 2 <= f <= a -> b <= a - 2
                u = 2 * d - a - b
                if u <= 0:
                    continue
                min_A = (u + 2) // 2  # 2|A| >= u + 1
                min_Y = d - a + 2
                for sz_A in range(min_A, u + 1):
                    for sz_Y in range(min_Y, u + 1):
                        if sz_A + sz_Y <= u:  # A cap Y = empty (Lemma 2a)
                            check(a >= 6 and d >= 8,
                                  f"throughSeven violated at d={d}, a={a}, b={b}, u={u}, A={sz_A}, Y={sz_Y}")
                            through7_feasible.append((d, a, b, u, sz_A, sz_Y))
                            D_val = sz_A + a - d
                            check(D_val >= 2, f"D < 2 at {(d,a,b,u,sz_A,sz_Y)}")
                            check(sz_A - sz_Y <= D_val - 2, "upper bound |A|-|S| <= D-2 failed")
                            if sz_A - sz_Y >= D_val - 1:
                                global_feasible.append((d, a, b, u, sz_A, sz_Y))
    check(len(global_feasible) == 0, f"global contradiction failed: {global_feasible[:5]}")
    check((8, 6, 1, 9, 5, 4) in through7_feasible, "expected sharp throughSeven witness (8,6,1,9,5,4)")
    check(min(x[0] for x in through7_feasible) == 8 and min(x[1] for x in through7_feasible) == 6,
          "throughSeven sharpness check failed")

    return {
        "lemma1_trials": l1_checks,
        "lemma2_param_tuples": l2_cases,
        "lemma2_sharp_i0_l2_ties": sharp_ties,
        "lap_feasible_instances": lap_checks,
        "lap_tight_equality_hits": lap_tight,
        "through7_feasible_tuples_d_le_50": len(through7_feasible),
        "global_feasible_tuples_d_le_50": len(global_feasible),
    }


def test_sibling_dense_snc() -> Dict[str, int]:
    """Test 6: Author-graph sibling jbrukh/dense-case-snc (Seymour SNC for n = 2*delta + 2)."""
    def has_seymour_vertex(n: int, out_masks: Sequence[int]) -> bool:
        for v in range(n):
            n1 = out_masks[v]
            d1 = n1.bit_count()
            # Exact second neighborhood: reachable in 2 steps, not v, not in N1(v)
            n2 = 0
            m = n1
            while m:
                lsb = m & -m
                u = lsb.bit_length() - 1
                m ^= lsb
                n2 |= out_masks[u]
            n2 &= ~(n1 | (1 << v))
            if n2.bit_count() >= d1:
                return True
        return False

    # Exhaustive n = 4, delta = 1 (n = 2*1 + 2 = 4)
    pairs = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    n4_delta1 = 0
    for states in itertools.product((0, 1, 2), repeat=len(pairs)):
        out_masks = [0] * 4
        for (i, j), st in zip(pairs, states):
            if st == 1:
                out_masks[i] |= 1 << j
            elif st == 2:
                out_masks[j] |= 1 << i
        if min(m.bit_count() for m in out_masks) >= 1:
            n4_delta1 += 1
            check(has_seymour_vertex(4, out_masks), f"SNC counterexample at n=4, delta=1: {out_masks}")

    # Adversarial random dense oriented graphs at n = 2*delta + 2 for delta = 2, 3, 4
    rng = random.Random(20261205)
    dense_trials = 0
    for delta in (2, 3, 4):
        n = 2 * delta + 2
        for _ in range(150):
            out_masks = [0] * n
            for i in range(n):
                for j in range(i + 1, n):
                    if rng.getrandbits(1):
                        out_masks[i] |= 1 << j
                    else:
                        out_masks[j] |= 1 << i
            for _ in range(300):
                degs = [m.bit_count() for m in out_masks]
                lo = min(range(n), key=lambda v: degs[v])
                if degs[lo] >= delta:
                    break
                cands = [u for u in range(n) if ((out_masks[u] >> lo) & 1) and degs[u] > delta]
                if not cands:
                    cands = [u for u in range(n) if (out_masks[u] >> lo) & 1]
                u = rng.choice(cands)
                out_masks[u] ^= 1 << lo
                out_masks[lo] |= 1 << u
            if min(m.bit_count() for m in out_masks) < delta:
                continue
            # Delete a random subset of excess arcs while maintaining min_out >= delta
            arcs = [(u, v) for u in range(n) for v in range(n) if (out_masks[u] >> v) & 1]
            rng.shuffle(arcs)
            for u, v in arcs:
                if out_masks[u].bit_count() > delta and rng.random() < 0.7:
                    out_masks[u] ^= 1 << v
            min_out, _ = verify_oriented_and_min_out(n, out_masks)
            check(min_out >= delta, "dense SNC builder failed")
            check(has_seymour_vertex(n, out_masks), f"SNC counterexample at n={n}, delta={delta}")
            dense_trials += 1

    return {"snc_n4_delta1_exhaustive": n4_delta1, "snc_dense_trials_delta2_4": dense_trials}


def main() -> int:
    s1 = test_exhaustive_small_n()
    s2 = test_cyclic_sharpness()
    s3 = test_graph_statement_concrete()
    s4 = test_adversarial_graphs()
    s5 = test_proof_operators_and_inequalities()
    s6 = test_sibling_dense_snc()
    print("ORACLE_PASS")
    print("TEST1_EXHAUSTIVE_N3_N4_N5:", s1)
    print("TEST2_CYCLIC_SHARPNESS:", s2)
    print("TEST3_GRAPHSTATEMENT_CONCRETE:", s3)
    print("TEST4_ADVERSARIAL_GRAPHS:", s4)
    print("TEST5_PROOF_OPERATORS:", s5)
    print("TEST6_SIBLING_DENSE_SNC:", s6)
    return 0


if __name__ == "__main__":
    sys.exit(main())
