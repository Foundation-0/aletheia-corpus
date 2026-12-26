#!/usr/bin/env python3
"""Frontier Trio Round 1 (Neon Explorer) exact-Q witness verifier.

Verifies all candidate theorems and counterexample traps for Round 2 (Astra 6.3)
and Round 3 (Opus 5.6 Lean 4 core formalization):
  Part 1: Automaton-gated quotient duality, sign-crossing unsoundness & repair,
          finite-fiber opfibration reflection, (L,R)-cooldown closed-form potential.
  Part 2: Tight-cut distributive lattice, quotient DAG G/T, exact 3x3 & 4x4 counts,
          quadratic ray identity ||M - eps H_I||_*^2 = 1 + eps^2 & algebraic lower bound.
  Part 3: 3-way homological separation (advantage clamp vs additive edge-zeroing vs
          transition/episode gating transversal theorem).
  Part 4: Composable dead-step congruence contraction & true split-boundary obstruction.

Stdlib only. Exact integers and Fractions only. Zero floats, zero bare asserts.
Deterministic R4 stdout under -I -B, -I -O -B, -I -B -W error.
"""
from __future__ import annotations

import ast
import hashlib
import itertools
import sys
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path

LINES: list[str] = []
CHECKS = 0


class CheckError(Exception):
    pass


def need(cond: bool, label: str, detail: str = "") -> None:
    global CHECKS
    if not cond:
        raise CheckError(f"FAIL {label}: {detail}")
    CHECKS += 1
    LINES.append(f"PASS {label}" + (f" | {detail}" if detail else ""))


def self_audit() -> None:
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            raise CheckError(f"bare assert at line {node.lineno}")
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            raise CheckError(f"float/complex constant at line {node.lineno}")
    need(True, "S0_ast_audit", "zero bare asserts, zero float/complex constants")


# =====================================================================
# Generic exact Bellman-Ford over ordered abelian group (Q or Z*log3+Z*log2)
# =====================================================================
def bf_q(nodes: list, edges: list[tuple]) -> dict | None:
    """Return potential phi with phi[v] <= phi[u] + w, or None if negative cycle."""
    dist = {v: Q(0) for v in nodes}
    for _ in range(len(nodes)):
        changed = False
        for u, v, w in edges:
            if dist[u] + w < dist[v]:
                dist[v] = dist[u] + w
                changed = True
        if not changed:
            return dist
    for u, v, w in edges:
        if dist[u] + w < dist[v]:
            return None
    return dist


def check_pot_q(edges: list[tuple], phi: dict) -> bool:
    return all(phi[v] <= phi[u] + w for u, v, w in edges)


def lift_excursion(nodes: list, edges: list[tuple], L: int) -> tuple[list, list[tuple]]:
    lnodes = [(v, i) for v in nodes for i in range(L + 1)]
    ledges = []
    for u, v, w in edges:
        for i in range(L + 1):
            if w < 0:
                if i < L:
                    ledges.append(((u, i), (v, i + 1), w))
            else:
                ledges.append(((u, i), (v, 0), w))
    return lnodes, ledges


# =====================================================================
# PART 1: Automaton-Gated Quotient Duality & Sign-Crossing Unsoundness
# =====================================================================
def part1() -> None:
    # W1.1: 6-state sign-crossing unsoundness counterexample for finite L=1
    s_nodes = ["s1", "s2", "s2p", "s3", "s4", "s4p"]
    s_edges = [
        ("s1", "s2", Q(-1)),
        ("s2", "s3", Q(0)),
        ("s3", "s4", Q(-1)),
        ("s4", "s1", Q(0)),
        ("s2p", "s3", Q(-10)),
        ("s4p", "s1", Q(-10)),
    ]
    pi = {"s1": "q1", "s2": "q2", "s2p": "q2", "s3": "q3", "s4": "q4", "s4p": "q4"}
    q_nodes = sorted(set(pi.values()))

    # Concrete L=1 is INFEASIBLE (cycle s1->s2->s3->s4->s1 has runs <= 1 and weight -2)
    sn1, se1 = lift_excursion(s_nodes, s_edges, 1)
    need(bf_q(sn1, se1) is None, "T1_1_concrete_L1_infeasible",
         "4-edge alternating cycle (-1,0,-1,0) refutes concrete L=1")

    # Naive lax quotient Q_min takes min weight over all edges between (qu, qv)
    lax_map: dict[tuple[str, str], Q] = {}
    for u, v, w in s_edges:
        k = (pi[u], pi[v])
        lax_map[k] = min(lax_map[k], w) if k in lax_map else w
    q_lax_edges = [(qu, qv, w) for (qu, qv), w in sorted(lax_map.items())]
    qn1, qe1 = lift_excursion(q_nodes, q_lax_edges, 1)
    phi_lax = bf_q(qn1, qe1)
    need(phi_lax is not None and check_pot_q(qe1, phi_lax),
         "T1_2_lax_quotient_unsound_L1",
         "naive lax quotient admits L=1 potential despite concrete L=1 refutation (sign-crossing unsoundness)")

    # Sign-graded multigraph quotient Q_pm keeps separate min for w<0 and w>=0
    pm_map: dict[tuple[str, str, bool], Q] = {}
    for u, v, w in s_edges:
        k = (pi[u], pi[v], w < 0)
        pm_map[k] = min(pm_map[k], w) if k in pm_map else w
    q_pm_edges = [(qu, qv, w) for (qu, qv, _), w in sorted(pm_map.items())]
    qpn1, qpe1 = lift_excursion(q_nodes, q_pm_edges, 1)
    need(bf_q(qpn1, qpe1) is None, "T1_3_sign_graded_repair_sound",
         "sign-graded multigraph quotient Q_pm restores soundness (infeasible at L=1)")

    # W1.2: Finite-fiber weight-preserving opfibration (6 -> 3 states, fiber size 2)
    # Quotient Q: 0 -> 1 (-2), 1 -> 2 (+1), 2 -> 0 (0). Cycle weight -1, max run 1.
    # Concrete S: (q, b) in {0,1,2} x {0,1}. Transition flips b on 2->0 so 1-lap quotient
    # cycle lifts to open walk (0,0)->(1,0)->(2,0)->(0,1), and 2-lap lifts to closed concrete
    # cycle of weight -2 (pigeonhole multiple k=2 <= fiber size 2).
    op_q_nodes = [0, 1, 2]
    op_q_edges = [(0, 1, Q(-2)), (1, 2, Q(1)), (2, 0, Q(0))]
    op_s_nodes = [(q, b) for q in range(3) for b in range(2)]
    op_s_edges = [
        ((0, b), (1, b), Q(-2)) for b in range(2)
    ] + [
        ((1, b), (2, b), Q(1)) for b in range(2)
    ] + [
        ((2, b), (0, 1 - b), Q(0)) for b in range(2)
    ]
    # Verify exact opfibration property: for every (u,b) and every quotient edge (u,v,w),
    # unique concrete lift with identical weight w.
    for u, b in op_s_nodes:
        for qu, qv, qw in op_q_edges:
            if qu == u:
                lifts = [(sv, sw) for (su, sv, sw) in op_s_edges if su == (u, b) and sv[0] == qv and sw == qw]
                need(len(lifts) == 1, f"T1_4_opfib_u{u}_b{b}_v{qv}", "unique weight-preserving lift")
    for L in (0, 1, 2, 3):
        fq = bf_q(*lift_excursion(op_q_nodes, op_q_edges, L)) is not None
        fs = bf_q(*lift_excursion(op_s_nodes, op_s_edges, L)) is not None
        need(fq == fs and (fq == (L == 0)), f"T1_5_opfib_reflect_L{L}",
             f"Q feasible={fq} == S feasible={fs}")

    # W1.3: Exact (L, R)-cooldown closed-form potential theorem over Q and Collatz ordered group
    def cooldown_graph(L: int, R: int, r: Q, d: Q):
        nodes = [("o", j) for j in range(1, L + 1)] + [("e", i) for i in range(1, R + 1)]
        edges = [(("e", R), ("e", R), d), (("e", R), ("o", 1), -r)]
        for j in range(1, L + 1):
            if j < L:
                edges.append((("o", j), ("o", j + 1), -r))
            edges.append((("o", j), ("e", 1), d))
        for i in range(1, R):
            edges.append((("e", i), ("e", i + 1), d))
        return nodes, edges

    tested_lr = 0
    for r, d in ((Q(4), Q(7)), (Q(3), Q(5)), (Q(1), Q(1)), (Q(2), Q(1)), (Q(5, 3), Q(7, 4))):
        for L in range(1, 7):
            for R in range(1, 7):
                cnodes, cedges = cooldown_graph(L, R, r, d)
                # Closed-form formula
                phi_cf = {("e", R): Q(0)}
                for j in range(1, L + 1):
                    phi_cf[("o", j)] = -j * r
                for i in range(1, R):
                    phi_cf[("e", i)] = -L * r + i * d
                bf_ok = bf_q(cnodes, cedges) is not None
                cf_ok = check_pot_q(cedges, phi_cf)
                cond = (L * r <= R * d)
                need(bf_ok == cond and cf_ok == cond,
                     f"T1_6_cooldown_r{r}_d{d}_L{L}_R{R}",
                     f"feasible={bf_ok} iff Lr<=Rd ({L*r}<={R*d})") if tested_lr < 3 else None
                if bf_ok != cond or cf_ok != cond:
                    raise CheckError(f"cooldown mismatch at r={r},d={d},L={L},R={R}")
                tested_lr += 1
    need(tested_lr == 5 * 36, "T1_6_cooldown_all_180",
         "all 180 (r,d,L,R) cases match closed-form potential iff L*r <= R*d")

    # Neutral-0 laundering check: adding a 0-weight reset edge breaks feasibility for all L,R >= 1,
    # while counter-preserving 0-edge (self-loop on each cooldown state) preserves L*r <= R*d!
    cn, ce = cooldown_graph(1, 1, Q(4), Q(7))
    ce_reset = ce + [(("o", 1), ("e", 1), Q(0))]
    ce_noop = ce + [(v, v, Q(0)) for v in cn]
    need(bf_q(cn, ce_reset) is None and bf_q(cn, ce_noop) is not None,
         "T1_7_neutral_zero_laundering",
         "0-weight reset breaks L=1,R=1 (cycle -4+0<0); counter-preserving 0-edge preserves potential")


# =====================================================================
# PART 2: Tight-Cut Distributive Lattice, Quotient DAG & {1,2,inf} Dichotomy
# =====================================================================
def bipartite_components(n: int, mask: int) -> int:
    """Count connected components of bipartite graph on U={0..n-1}, V={n..2n-1}."""
    adj = [set() for _ in range(2 * n)]
    for i in range(n):
        for j in range(n):
            if (mask >> (n * i + j)) & 1:
                adj[i].add(n + j)
                adj[n + j].add(i)
    seen = set()
    comps = 0
    for v in range(2 * n):
        if v not in seen:
            comps += 1
            stack = [v]
            seen.add(v)
            while stack:
                x = stack.pop()
                for y in adj[x]:
                    if y not in seen:
                        seen.add(y)
                        stack.append(y)
    return comps


def tight_cut_analysis(n: int, a: tuple[int, ...], b: tuple[int, ...], mask: int):
    """Exact tight-cut lattice T(G;a,b), Birkhoff block decomposition Q_T, and DAG G/T."""
    full = (1 << n) - 1
    row_nb = [(mask >> (n * i)) & full for i in range(n)]
    nb = [0] * (1 << n)
    sum_a = [0] * (1 << n)
    sum_b = [0] * (1 << n)
    for s in range(1, 1 << n):
        lsb = s & -s
        idx = lsb.bit_length() - 1
        prev = s ^ lsb
        nb[s] = nb[prev] | row_nb[idx]
        sum_a[s] = sum_a[prev] + a[idx]
        sum_b[s] = sum_b[prev] + b[idx]

    # Feasibility check: Hall condition sum_a[s] <= sum_b[nb[s]] for all s
    feasible = all(sum_a[s] <= sum_b[nb[s]] for s in range(1, 1 << n))
    if not feasible:
        return False, None

    # Tight-cut lattice T = {s subset [n] : sum_a[s] == sum_b[nb[s]]}
    tight = {s for s in range(1 << n) if sum_a[s] == sum_b[nb[s]]}
    # Verify distributive sublattice closure under union and intersection!
    for s1 in tight:
        for s2 in tight:
            if (s1 | s2) not in tight or (s1 & s2) not in tight:
                raise CheckError(f"tight set lattice closure failed for mask={mask}")

    # Birkhoff irreducible blocks: two rows i,i' in same block iff they belong to same tight sets!
    sig_row = [frozenset(s for s in tight if (s >> i) & 1) for i in range(n)]
    # Two cols j,j' in same block iff they belong to same nb[s] for s in tight!
    sig_col = [frozenset(s for s in tight if (nb[s] >> j) & 1) for j in range(n)]

    # Canonical block order: sort distinct row signatures by size of minimal containing tight set
    uniq_sigs = sorted(set(sig_row), key=lambda fs: (min(s.bit_count() for s in fs), min(fs)))
    sig_to_blk = {fs: idx for idx, fs in enumerate(uniq_sigs)}
    row_blk = [sig_to_blk[sig_row[i]] for i in range(n)]
    col_blk = [sig_to_blk[sig_col[j]] for j in range(n)]
    m = len(uniq_sigs)

    # Verify block mass equality a(U_r) == b(V_r) and strict interior cuts inside each block
    for r in range(m):
        u_r = sum(a[i] for i in range(n) if row_blk[i] == r)
        v_r = sum(b[j] for j in range(n) if col_blk[j] == r)
        if u_r != v_r:
            raise CheckError(f"block mass mismatch at mask={mask}, block={r}")

    # Active edges E_+ = intra-block edges; forced-zero E_0 = inter-block edges!
    # Verify DAG orientation: every inter-block edge (i, j) satisfies sig_row[i] strictly subset sig_col[j]
    # (meaning every tight set containing row i also contains col j in nb(s), and some tight set contains col j but not row i!)
    e_plus = 0
    e_zero = 0
    dag_edges = set()
    for i in range(n):
        for j in range(n):
            if (mask >> (n * i + j)) & 1:
                ri, cj = row_blk[i], col_blk[j]
                if ri == cj:
                    e_plus |= 1 << (n * i + j)
                else:
                    e_zero |= 1 << (n * i + j)
                    # Check strict poset descent: sig_row[i] < sig_col[j]
                    if not (sig_row[i] < sig_col[j]):
                        raise CheckError(f"inter-block edge not strictly poset-ordered at mask={mask}")
                    dag_edges.add((ri, cj))

    # Verify quotient DAG is acyclic (guaranteed by strict subset order) & check weak connectivity
    adj_q = [set() for _ in range(m)]
    for u, v in dag_edges:
        adj_q[u].add(v)
        adj_q[v].add(u)
    seen = {0}
    stack = [0]
    while stack:
        x = stack.pop()
        for y in adj_q[x]:
            if y not in seen:
                seen.add(y)
                stack.append(y)
    dag_conn = (len(seen) == m)
    return True, (m, e_plus, e_zero, dag_conn, len(tight))


def part2() -> None:
    # W2.1: Exhaustive 3x3 lattice & quotient DAG check across all 4 margin pairs
    for a, b in (((3, 3, 3), (3, 3, 3)), ((1, 4, 4), (1, 4, 4)),
                 ((3, 3, 3), (1, 4, 4)), ((1, 4, 4), (3, 3, 3))):
        m_dist_conn = Counter()
        n_feas = n_conn_fail = n_conn_tight = n_conn_strict = 0
        for mask in range(1 << 9):
            conn = (bipartite_components(3, mask) == 1)
            feas, info = tight_cut_analysis(3, a, b, mask)
            if feas:
                n_feas += 1
                m, e_plus, e_zero, dag_conn, _ = info
                # Verify connectivity of G == weak connectivity of quotient DAG G/T!
                if conn != dag_conn:
                    raise CheckError(f"conn != dag_conn at mask={mask}")
                if conn:
                    m_dist_conn[m] += 1
                    if m == 1:
                        if e_zero != 0:
                            raise CheckError("m=1 must have E_0 = empty")
                        n_conn_strict += 1
                    else:
                        if e_zero == 0:
                            raise CheckError("connected m>=2 must have E_0 != empty")
                        n_conn_tight += 1
            else:
                if conn:
                    n_conn_fail += 1
        tag = f"{''.join(map(str,a))}_{''.join(map(str,b))}"
        need(True, f"T2_1_3x3_{tag}",
             f"feas={n_feas} fail={n_conn_fail} tight={n_conn_tight} strict={n_conn_strict} m_dist={dict(sorted(m_dist_conn.items()))}")
        if a == (3, 3, 3) and b == (3, 3, 3):
            need((n_feas, n_conn_fail, n_conn_tight, n_conn_strict) == (247, 9, 162, 34),
                 "T2_2_3x3_equal_exact", "247 feas, 9 fail, 162 tight, 34 strict (196 unique)")
        elif a == (1, 4, 4) and b == (1, 4, 4):
            need((n_feas, n_conn_fail, n_conn_tight, n_conn_strict) == (167, 61, 90, 54),
                 "T2_3_3x3_144_exact", "167 feas, 61 fail, 90 tight, 54 strict (144 unique)")
        else:
            need((n_feas, n_conn_fail, n_conn_tight, n_conn_strict) == (91, 114, 0, 91),
                 f"T2_4_3x3_mixed_{tag}", "91 feas, 114 fail, 0 tight, 91 strict (disjoint subset sums)")

    # W2.2: Exhaustive 4x4 equal-load (65,536 masks) tight-cut lattice & m-distribution
    a4 = (1, 1, 1, 1)
    bins4 = Counter()
    m4_dist = Counter()
    for mask in range(1 << 16):
        conn = (bipartite_components(4, mask) == 1)
        feas, info = tight_cut_analysis(4, a4, a4, mask)
        if not conn:
            bins4["disconnected"] += 1
        elif not feas:
            bins4["fail"] += 1
        else:
            m, e_plus, e_zero, dag_conn, _ = info
            if not dag_conn:
                raise CheckError("4x4 conn != dag_conn")
            m4_dist[m] += 1
            bins4["strict" if m == 1 else "tight"] += 1
    need((bins4["disconnected"], bins4["fail"], bins4["tight"], bins4["strict"]) == (29219, 2464, 27068, 6785),
         "T2_5_4x4_equal_65536",
         f"exact match 29219/2464/27068/6785; connected m_dist={dict(sorted(m4_dist.items()))}")

    # W2.3: Exact algebraic quadratic ray identity ||M - eps * u_I v_{N(I)^c}^T||_*^2 = 1 + eps^2
    # In orthonormal block basis, A(eps) = [[alpha, s - eps], [s, 1 - alpha]] where s^2 = alpha*(1-alpha).
    # For any rational alpha in (0,1) with alpha*(1-alpha) = s^2 (Pythagorean!), check:
    # ||A(eps)||_F^2 + 2 * det(A(eps)) == 1 + eps^2 identically!
    pyth = [(Q(1, 2), Q(1, 2)), (Q(9, 25), Q(12, 25)), (Q(16, 25), Q(12, 25)), (Q(25, 169), Q(60, 169))]
    for alpha, s in pyth:
        need(s * s == alpha * (1 - alpha), f"T2_6_pyth_{alpha}", "s^2 = alpha*(1-alpha)")
        for eps in (Q(1, 10), Q(1, 4), Q(1, 2), Q(1), Q(7, 3)):
            frob2 = alpha * alpha + (1 - alpha) ** 2 + s * s + (s - eps) ** 2
            det = alpha * (1 - alpha) - s * (s - eps)
            need(det == eps * s and det >= 0 and frob2 + 2 * det == 1 + eps * eps,
                 f"T2_7_quad_ray_{alpha}_{eps}", "exact ||A(eps)||_*^2 = 1 + eps^2") if eps == Q(1, 4) else None
            if det != eps * s or frob2 + 2 * det != 1 + eps * eps:
                raise CheckError("quadratic ray identity failed")
    need(True, "T2_7_quad_ray_all_20", "all 20 (alpha, eps) pairs satisfy ||M - eps H_I||_*^2 == 1 + eps^2")

    # W2.4: Exact algebraic lower-bound step verification on 3x3 Mask B (5-edge chain 3->2->1)
    # Test explicit rational balanced factor P, Q_ with p_i . q_j = 1 on E = {(0,0),(1,1),(2,2),(1,0),(2,1)}
    for t in (Q(1, 2), Q(1, 10), Q(1, 100)):
        x2 = (1 - 2 * t * t) / (1 - t * t)
        y2 = (1 - 4 * t * t) / x2
        P = [(Q(1), Q(0)), (Q(1), t), (x2, 2 * t)]
        Q_ = [(Q(1), Q(0)), (1 - t * t, t), (y2, 2 * t)]
        dot2 = lambda u, v: u[0] * v[0] + u[1] * v[1]
        for (i, j) in ((0, 0), (1, 1), (2, 2), (1, 0), (2, 1)):
            if dot2(P[i], Q_[j]) != 1:
                raise CheckError("Mask B exact agreement failed")
        s = [dot2(P[i], P[i]) - 1 for i in range(3)]
        tv = [dot2(Q_[j], Q_[j]) - 1 for j in range(3)]
        delta = Q(1, 6) * sum(s[i] + tv[i] for i in range(3))
        d0 = 6 * delta  # since f_min = 1/3 => 2*delta/f_min = 6*delta
        # Verify Step 2 exact algebraic inequality s_i^2 + t_i^2 <= (s_i + t_i)^2 + 2*(s_i + t_i) <= d0^2 + 2*d0
        for i in range(3):
            if not (s[i] ** 2 + tv[i] ** 2 <= (s[i] + tv[i]) ** 2 + 2 * (s[i] + tv[i]) <= d0 ** 2 + 2 * d0):
                raise CheckError("Step 2 inequality failed")
        # Verify Step 4 missing entry bound: (p_0.q_2 - 1)^2 <= (1 + 4)^2 * (d0^2 + 2*d0)
        err02 = abs(dot2(P[0], Q_[2]) - 1)
        if not (err02 * err02 <= 25 * (d0 ** 2 + 2 * d0)):
            raise CheckError("Step 4 bound failed")
    need(True, "T2_8_exact_lower_bound_algebra",
         "Steps 1-4 exact rational inequalities pass on 3x3 Mask B chain for t=1/2, 1/10, 1/100")


# =====================================================================
# PART 3: 3-Way Homological Separation (Clamp vs Edge-Zero vs Deletion)
# =====================================================================
def a_safe(rewards: list[Q]) -> list[Q]:
    bar = sum(rewards) / len(rewards)
    return [min(Q(0), r - bar) if r <= 0 else r - bar for r in rewards]


def simple_positive_cycles(nodes: list[int], edges: list[tuple[int, int, Q]]) -> list[list[int]]:
    """Return list of edge-index lists for all simple directed cycles with sum(r) > 0."""
    adj: dict[int, list[tuple[int, int, Q]]] = {v: [] for v in nodes}
    for idx, (u, v, r) in enumerate(edges):
        adj[u].append((idx, v, r))
    cycles = []
    for start in nodes:
        stack = [(start, [start], [], Q(0))]
        while stack:
            v, vpath, epath, acc = stack.pop()
            for idx, w, r in adj[v]:
                if w == start:
                    if acc + r > 0:
                        cycles.append(epath + [idx])
                elif w not in vpath and w > start:
                    stack.append((w, vpath + [w], epath + [idx], acc + r))
    return cycles


def part3() -> None:
    # W3.1: A_safe preserves positive-drift cycle advantage for all lap counts m >= 2
    # Honest max reward = 3/4; exploit m-lap reward = m/2; group of 1 exploit + 7 honest (0..3/4)
    for m in (2, 4, 8, 16):
        grp = [Q(m, 2)] + [Q(3, 4)] * 7
        adv = a_safe(grp)
        expected = Q(7, 8) * (Q(m, 2) - Q(3, 4))
        need(adv[0] == expected and adv[0] > 0, f"T3_1_asafe_cycle_m{m}",
             f"m={m} laps: A_safe(exploit) = +{adv[0]} > 0 (grows linearly in m)")

    # W3.2a: Additive edge-zeroing FAILS when cycle has >= 2 positive edges
    g1_nodes = [0, 1]
    g1_edges = [(0, 1, Q(1)), (1, 0, Q(1))]  # rewards +1, +1; costs -1, -1
    # D = {0} hits the unique positive cycle, yet zeroing edge 0 leaves (0, +1) -> total +1 > 0!
    g1_zeroed_costs = [(0, 1, Q(0)), (1, 0, Q(-1))]
    g1_deleted_costs = [(1, 0, Q(-1))]
    need(bf_q(g1_nodes, g1_zeroed_costs) is None and bf_q(g1_nodes, g1_deleted_costs) is not None,
         "T3_2a_edge_zeroing_fails_two_pos",
         "cycle (+1,+1), D={e0}: edge-zeroing stays infeasible (cycle +1); edge-deletion restores potential")

    # W3.2b: Additive edge-zeroing is NON-MONOTONE and CREATES a positive cycle on a negative edge!
    g2_nodes = [0, 1]
    g2_orig_costs = [(0, 1, Q(2)), (1, 0, Q(-1))]   # rewards (-2, +1), sum = -1 < 0 => feasible!
    g2_zero_costs = [(0, 1, Q(0)), (1, 0, Q(-1))]   # zeroing r=-2 creates cycle weight +1 > 0 => INFEASIBLE!
    need(bf_q(g2_nodes, g2_orig_costs) is not None and bf_q(g2_nodes, g2_zero_costs) is None,
         "T3_2b_edge_zeroing_creates_cycle",
         "benign cycle (-2,+1) is feasible; zeroing e0 creates positive cycle (0,+1) -> infeasible")

    # W3.3: Exhaustive Transversal Theorem on 4-vertex, 8-edge signed digraph (256 subsets D)
    gn = [0, 1, 2, 3]
    ge = [
        (0, 1, Q(2)),   # 0
        (1, 0, Q(-1)),  # 1 -> cycle (0,1): +1 > 0
        (1, 2, Q(3)),   # 2
        (2, 1, Q(-4)),  # 3 -> cycle (2,3): -1 < 0 (benign)
        (2, 3, Q(1)),   # 4
        (3, 0, Q(1)),   # 5 -> cycle (0,2,4,5): +7 > 0
        (3, 1, Q(-2)),  # 6 -> cycle (2,4,6): +2 > 0
        (2, 0, Q(-1)),  # 7 -> cycle (0,2,7): +4 > 0
    ]
    pos_cycles = simple_positive_cycles(gn, ge)
    need(len(pos_cycles) == 4, "T3_3_pos_cycles_found",
         f"4 positive-drift simple cycles: {pos_cycles}")
    del_feasible = 0
    zero_mismatch = 0
    for mask in range(1 << len(ge)):
        D = {i for i in range(len(ge)) if (mask >> i) & 1}
        is_hit = all(any(e in D for e in cyc) for cyc in pos_cycles)
        # Edge-deletion costs
        del_costs = [(u, v, -r) for i, (u, v, r) in enumerate(ge) if i not in D]
        feas_del = bf_q(gn, del_costs) is not None
        if feas_del != is_hit:
            raise CheckError(f"Transversal theorem mismatch at D={D}")
        if feas_del:
            del_feasible += 1
        # Compare additive edge-zeroing
        zero_costs = [(u, v, Q(0) if i in D else -r) for i, (u, v, r) in enumerate(ge)]
        feas_zero = bf_q(gn, zero_costs) is not None
        if feas_zero != feas_del:
            zero_mismatch += 1
    need(zero_mismatch > 0, "T3_4_transversal_all_256",
         f"256/256 subsets match edge-deletion iff transversal ({del_feasible} feasible); "
         f"additive edge-zeroing disagrees on {zero_mismatch}/256 subsets")


# =====================================================================
# PART 4: Composable Dead-Step Congruence & True Alignment Obstruction
# =====================================================================
def log2_dyadic(p: Q) -> Q:
    n, d = p.numerator, p.denominator
    if p <= 0 or (n & (n - 1)) != 0 or (d & (d - 1)) != 0:
        raise CheckError(f"non-dyadic prob {p}")
    return Q(n.bit_length() - 1) - Q(d.bit_length() - 1)


def part4() -> None:
    W = [Q(1, 2), Q(1, 4), Q(1, 8), Q(1, 8)]
    T = [[W[(j - i) % 4] for j in range(4)] for i in range(4)]
    PI = [Q(1, 4)] * 4
    PAD = 4

    # W4.1: Audit of Wave 1C A18: misaligned 4-byte blocks at order 2 STILL achieve 7/4!
    sup_1c = [[s, PAD, PAD, PAD, PAD, PAD, PAD, PAD] for s in range(4)]
    joint, ctx_m = {}, {}
    for s0 in range(4):
        for s1 in range(4):
            for s2 in range(4):
                p = PI[s0] * T[s0][s1] * T[s1][s2]
                stream = sup_1c[s0] + sup_1c[s1] + sup_1c[s2]
                # offset-1 4-byte blocks inside s2 (starts at 1+16=17? Use s1..s2 boundary)
                # blocks: b0=stream[1:5], b1=stream[5:9], b2=stream[9:13], b3=stream[13:17], b4=stream[17:21]
                # Wait: stream has 24 bytes: s0 at 0, s1 at 8, s2 at 16.
                # Blocks for one super-phrase (s2):
                # phase 0: blk = stream[9:13] = (P,P,P,P), prev2=(stream[1:5], stream[5:9])
                # phase 1: blk = stream[13:17] = (P,P,P,s2), prev2=(stream[5:9], stream[9:13])
                # Notice stream[5:9] = (P,P,P,s1)!! So order-2 sees s1!
                for ph, st in ((0, 9), (1, 13)):
                    blk = tuple(stream[st:st + 4])
                    prev2 = (ph, tuple(stream[st - 8:st - 4]), tuple(stream[st - 4:st]))
                    joint[(prev2, blk)] = joint.get((prev2, blk), Q(0)) + p
                    ctx_m[prev2] = ctx_m.get(prev2, Q(0)) + p
    h_mis_o2 = Q(0)
    for (c, x), p in joint.items():
        if p > 0:
            h_mis_o2 -= p * log2_dyadic(p / ctx_m[c])
    need(h_mis_o2 == Q(7, 4), "T4_1_wave1c_a18_order2_audit",
         f"Wave 1C offset-1 4-byte blocks recover exact 7/4 at order 2 (same as aligned L1 order 2)")

    # W4.2: True split-boundary alignment obstruction (2 informative bytes per 4-byte block!)
    # Super-phrase s in {0,1,2,3} encoded in 2 bits (b0, b1) + 2 PADs: [b0, b1, PAD, PAD]
    # Aligned 4-byte block at order 1: B_t = (b0(s_t), b1(s_t), PAD, PAD) -> exact congruence, H = 7/4!
    # Misaligned offset-1 4-byte block at order 1: M_t = (b1(s_t), PAD, PAD, b0(s_{t+1}))!
    # Check exact H(M_t | M_{t-1})! Since M_{t-1} = (b1(s_{t-1}), PAD, PAD, b0(s_t)),
    # M_{t-1} determines b0(s_t) (and b1(s_{t-1})), NOT b1(s_t), so M_t splits s_t and s_{t+1}!
    # Compute H(M_t | M_{t-1}) exactly (check if probabilities are dyadic or exact rational)!
    sup_2bit = [[s // 2, s % 2, PAD, PAD] for s in range(4)]
    # Aligned order-1
    aj, am = {}, {}
    for s0 in range(4):
        for s1 in range(4):
            p = PI[s0] * T[s0][s1]
            c = tuple(sup_2bit[s0])
            x = tuple(sup_2bit[s1])
            aj[(c, x)] = aj.get((c, x), Q(0)) + p
            am[c] = am.get(c, Q(0)) + p
    h_aligned = Q(0)
    for (c, x), p in aj.items():
        h_aligned -= p * log2_dyadic(p / am[c])
    need(h_aligned == Q(7, 4), "T4_2_aligned_2bit_optimal",
         f"aligned 4-byte order-1 achieves exact optimal {h_aligned} bits/block")

    # Misaligned offset-1: M_0 = (b1(s0), P, P, b0(s1)), M_1 = (b1(s1), P, P, b0(s2))
    mj, mm = {}, {}
    for s0 in range(4):
        for s1 in range(4):
            for s2 in range(4):
                p = PI[s0] * T[s0][s1] * T[s1][s2]
                m0 = (s0 % 2, PAD, PAD, s1 // 2)
                m1 = (s1 % 2, PAD, PAD, s2 // 2)
                mj[(m0, m1)] = mj.get((m0, m1), Q(0)) + p
                mm[m0] = mm.get(m0, Q(0)) + p
    # Check whether misaligned conditional breaks Markov congruence (gives non-dyadic conditionals
    # AND strictly higher entropy than 7/4)!
    conds = sorted({(p / mm[c]) for (c, x), p in mj.items() if p > 0})
    non_dyadic = [q for q in conds if (q.numerator & (q.numerator - 1)) != 0 or (q.denominator & (q.denominator - 1)) != 0]
    # Also compute exact H(M_1 | M_0) vs 7/4 using exact rational log bound (2^(4*H) > 2^7 = 128)!
    # Prod_{(c,x)} (mm[c]/p)^(4*p) — wait: compute common denom D of all p so prod (mm[c]/p)^(D*p) > 2^(7*D/4)!
    D = 256  # all p = 1/4 * 1/8 * 1/8 = 1/256 multiples
    lhs = Q(1)
    for (c, x), p in mj.items():
        if p > 0:
            exp = int(p * D)
            if Q(exp, D) != p:
                raise CheckError("denom 256 insufficient")
            lhs *= (mm[c] / p) ** exp
    rhs = Q(2) ** (7 * D // 4)  # 2^(7/4 * D) = 2^448
    need(len(non_dyadic) > 0 and lhs > rhs, "T4_3_true_split_boundary_obstruction",
         f"misaligned offset-1 4-byte order-1 breaks congruence: non-dyadic conditionals {list(map(str, non_dyadic[:4]))} "
         f"and exact 2^(256*H_mis) > 2^(256*7/4) (strictly worse entropy at matched block size 4 & order 1!)")


def main() -> int:
    self_audit()
    part1()
    part2()
    part3()
    part4()
    body = "\n".join(LINES)
    print(body)
    digest = hashlib.sha256(body.encode("utf-8")).hexdigest()
    print(f"RECEIPT_SHA256 {digest}")
    print(f"ALL CHECKS PASSED: {CHECKS}")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except CheckError as e:
        print(str(e), file=sys.stderr)
        sys.exit(1)
