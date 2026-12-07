#!/usr/bin/env python3
"""
Symbiosis Arm 2 — Instrument 1:
Iterative Multi-Quotient 1-Cochain Farkas Peeling + Q[q] Maslov-Doob Homotopy
on Real Canonical `ahrazzle/soko` Rooms (with Live Unmodified `soko` TCB Replay).

Proves four exact, zero-float, machine-checked results directly on real PuzzleScript
Trilogy rooms from `ahrazzle/soko`:
  1. Dual-oracle parity (`PuzzleScriptOracle` vs. zero-shared-code `FlatBitmaskOracle`)
     on exact optimal routes across 9 complete canonical rooms (`I-1`..`III-3`).
  2. Exact Separation Theorem vs. ALL Non-Negative Cost Partitions (`wf >= 0`):
     For any finite set of quotients {pi_m}, if E_m is any lifted simple walk from
     pi_m(s0) to pi_m(G) in Q_m and U = union_m E_m, then EVERY non-negative cost
     partition {w_m >= 0 : sum_m w_m(e) <= c(e)} satisfies:
         sum_m h_m*(s0; w_m) <= sum_m sum_{e in E_m} w_m(e)
                             <= sum_m sum_{e in U} w_m(e)
                             <= sum_{e in U} c(e) = |U|.
     Our 1-Cochain Farkas Peeling Tower (discrete 1-cochain gauge-peeling realization of
     classical planning's Saturated / General Cost Partitioning, Seipp-Keller-Helmert 2017/2020)
     induces signed (negative) edge weights w_j(e) = h_j*(pi_j(s)) - h_j*(pi_j(s')) while
     keeping every intermediate reduced cost c^(j)(e) >= 0 (Dijkstra-compatible, zero
     negative-weight Bellman-Ford), PROVABLY strictly exceeding |U| (hence EVERY non-negative
     partition accepted by `soko`'s `cost_partitioned_quotients` mode!) on real rooms `II-8`
     (15 > 11, OPT=19) and `II-5` (15 > 14, OPT=21), with strict order non-commutativity.
  3. Live Replay on `ahrazzle/soko`'s UNMODIFIED `soko_mcp/formal_kernel.py` TCB:
     Registers real room `II-8` (79 states) with two alpha-distinct checkers (tuple SPEC
     vs. integer-packed IMPL), proves single-quotient ceiling 8 (`PROVEN 8`, `9` rejected),
     confirms peeling-induced negative weights trigger `REJECTED_NEGATIVE_PARTITION_WEIGHT`
     in `cost_partitioned_quotients`, compiles the peeled tower into `inductive_potential`
     obtaining `PROVEN 15` on the unmodified TCB, and verifies must-fail tamper rejection.
  4. Exact Q[q] Maslov-Doob Homotopy (`AUDIT-008R`) on real rooms `I-10` and `II-8`:
     Verifies K_q' = D_H^{-1} K_q D_H identically in Fraction at q in {1/2, 1/4, 1/8},
     exact cycle trace invariance Tr((K_q')^k) == Tr(K_q^k) for k = 1, 2, 3, strict
     <= q^1 damping of non-tight detours, and must-fail rejection of a +1 potential tamper.

Zero floating-point arithmetic in verification; zero bare `assert`s; R4-clean under
`python3 -I -B -W error` and `python3 -I -O -B -W error`.
"""
from __future__ import annotations

import argparse
from collections import deque
from fractions import Fraction
import heapq
from itertools import permutations
import json
from pathlib import Path
import sys
from typing import Any, Callable, Dict, List, Optional, Sequence, Set, Tuple

# Locate local `ahrazzle/soko` clone robustly even under `python3 -I` (isolated mode)
SCRIPT_DIR = Path(__file__).resolve().parent
SOKO_REPO = SCRIPT_DIR.parent / "repos" / "soko"
if not SOKO_REPO.is_dir():
    raise RuntimeError(f"SOKO_REPO_NOT_FOUND: expected clone at {SOKO_REPO}")
if str(SOKO_REPO) not in sys.path:
    sys.path.insert(0, str(SOKO_REPO))

from soko_mcp.catalog import load_catalog  # noqa: E402
from soko_mcp.flat_oracle import replay_flat_oracle  # noqa: E402
from soko_mcp.formal_kernel import (  # noqa: E402
    certify_formal_lower_bound,
    define_formal_system,
)
from soko_mcp.oracle import PuzzleScriptOracle, replay_oracle  # noqa: E402


BENCHMARK_ROOMS: Tuple[str, ...] = (
    "I-1",
    "I-10",
    "II-8",
    "III-3",
    "I-7",
    "I-5",
    "I-2",
    "II-5",
    "III-2",
)

ACTIONS: Tuple[str, ...] = ("U", "D", "L", "R", "A")
ACTIVE_HERO_CHARS = frozenset(("F", "T", "W", "P", "B", "D"))
MOVEABLE_CHARS = frozenset(("*", "O", "L", "R", "1", "2", "3", "4", "5", "6"))


def require_cond(cond: bool, code: str, detail: str) -> None:
    """R4-safe fail-closed guard (never stripped under `python3 -O`)."""
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILED[{code}]: {detail}")


def build_room_graph(room: Dict[str, Any]) -> Dict[str, Any]:
    """Exhaustively enumerate the exact concrete state graph of a canonical soko room."""
    part = int(room["part"])
    grid = list(room["grid"])
    eng0 = PuzzleScriptOracle(part, grid)
    s0 = eng0.state_signature()

    queue: deque[Tuple[Any, PuzzleScriptOracle]] = deque([(s0, eng0)])
    seen: Set[Any] = {s0}
    state_list: List[Any] = [s0]
    edges: List[Tuple[Any, str, Any]] = []
    goals: Set[Any] = set()
    goal_list: List[Any] = []
    if eng0.check_win():
        goals.add(s0)
        goal_list.append(s0)

    while queue:
        s, eng = queue.popleft()
        if eng.check_win():
            if s not in goals:
                goals.add(s)
                goal_list.append(s)
            continue
        for act in ACTIONS:
            cp = eng.clone()
            alive, won = cp.step(act)
            if not alive:
                continue
            ns = cp.state_signature()
            if ns == s:
                continue
            edges.append((s, act, ns))
            if ns not in seen:
                seen.add(ns)
                state_list.append(ns)
                queue.append((ns, cp))
                if won and ns not in goals:
                    goals.add(ns)
                    goal_list.append(ns)

    # Exact backward BFS for ground-truth OPT and deterministic shortest route reconstruction
    rev: Dict[Any, List[Tuple[Any, str]]] = {}
    for s, act, ns in edges:
        rev.setdefault(ns, []).append((s, act))

    dist: Dict[Any, int] = {g: 0 for g in goal_list}
    nxt_step: Dict[Any, Tuple[str, Any]] = {}
    dq: deque[Any] = deque(goal_list)
    while dq:
        v = dq.popleft()
        dv = dist[v]
        for u, act in rev.get(v, ()):
            if u not in dist:
                dist[u] = dv + 1
                nxt_step[u] = (act, v)
                dq.append(u)

    require_cond(s0 in dist, "ROOM_UNSOLVABLE", f"room {room['id']} has no goal path from s0")

    # Reconstruct one exact optimal route from s0 to goal
    route_chars: List[str] = []
    cur = s0
    while cur not in goals:
        act, nxt = nxt_step[cur]
        route_chars.append(act)
        cur = nxt
    opt_route = "".join(route_chars)
    require_cond(len(opt_route) == dist[s0], "OPT_ROUTE_LEN_MISMATCH", f"route len mismatch on {room['id']}")

    # Independent dual-oracle replay parity check (`PuzzleScriptOracle` vs `FlatBitmaskOracle`)
    ps_rep = replay_oracle(part, grid, opt_route)
    fl_rep = replay_flat_oracle(part, grid, opt_route)
    require_cond(
        ps_rep["alive"]
        and ps_rep["exact_win"]
        and fl_rep["alive"]
        and fl_rep["exact_win"]
        and ps_rep["traj_fnv64"] == fl_rep["traj_fnv64"]
        and ps_rep["final_ascii"] == fl_rep["final_ascii"],
        "DUAL_ORACLE_PARITY_FAILED",
        f"dual oracle mismatch on {room['id']}",
    )

    return {
        "room_id": room["id"],
        "part": part,
        "grid": grid,
        "s0": s0,
        "states": state_list,
        "goals": goals,
        "goal_list": goal_list,
        "edges": edges,
        "dist": dist,
        "opt": dist[s0],
        "opt_route": opt_route,
        "dual_oracle_traj_fnv64": ps_rep["traj_fnv64"],
    }


def extract_structural_features(sig: Any) -> Tuple[Any, Tuple[Any, ...], Tuple[Any, ...]]:
    """Extract zero-domain-weight structural features from a PuzzleScriptOracle state signature."""
    obj, floor, _notes = sig
    hero = None
    crates_monsters: List[Tuple[int, int, str]] = []
    doors_open: List[Tuple[int, int, str]] = []
    for y, row in enumerate(obj):
        for x, o in enumerate(row):
            if o in ACTIVE_HERO_CHARS:
                hero = (x, y, o)
            elif o in MOVEABLE_CHARS:
                crates_monsters.append((x, y, o))
    for y, row in enumerate(floor):
        for x, f in enumerate(row):
            if f in ("YO", "PO"):
                doors_open.append((x, y, f))
    return hero, tuple(crates_monsters), tuple(doors_open)


def make_four_quotients(states: Sequence[Any]) -> Dict[str, Callable[[Any], Any]]:
    """Build 4 deterministic structural quotient projections (zero hand-tuned weights)."""
    fcache = {s: extract_structural_features(s) for s in states}
    return {
        "hero": lambda s: fcache[s][0],
        "crates_monsters": lambda s: fcache[s][1],
        "doors_active": lambda s: (fcache[s][2], fcache[s][0][2] if fcache[s][0] is not None else None),
        "hero_x_crates_cnt": lambda s: (fcache[s][0], len(fcache[s][1])),
    }


def solve_quotient_exact(
    s0: Any,
    goals: Sequence[Any],
    edges: Sequence[Tuple[Any, str, Any]],
    costs: Sequence[Fraction],
    proj_fn: Callable[[Any], Any],
) -> Tuple[Dict[Any, Fraction], List[int]]:
    """
    Exact Fraction backward Dijkstra on quotient Q_pi with non-negative edge costs `costs`.
    Also returns a concrete edge-index witness walk `walk_edge_idxs` whose projection is a
    simple shortest path from proj_fn(s0) to abs_goals, and independently verifies
    primal-dual Farkas equality: sum_{idx in walk} costs[idx] == h[proj_fn(s0)].
    """
    for idx, c in enumerate(costs):
        require_cond(type(c) is Fraction and c >= 0, "NONNEG_COST_VIOLATION", f"negative/non-Fraction cost at edge {idx}: {c!r}")

    abs_goals: Set[Any] = set()
    abs_goal_list: List[Any] = []
    for g in goals:
        ag = proj_fn(g)
        if ag not in abs_goals:
            abs_goals.add(ag)
            abs_goal_list.append(ag)
    rev: Dict[Any, List[Tuple[Any, Fraction, int]]] = {}
    for idx, (s, _a, ns) in enumerate(edges):
        u_a = proj_fn(s)
        v_a = proj_fn(ns)
        rev.setdefault(v_a, []).append((u_a, costs[idx], idx))

    h: Dict[Any, Fraction] = {g: Fraction(0, 1) for g in abs_goal_list}
    parent: Dict[Any, Tuple[Any, int]] = {}
    pq: List[Tuple[Fraction, int, Any]] = []
    ctr = 0
    for g in abs_goal_list:
        ctr += 1
        heapq.heappush(pq, (Fraction(0, 1), ctr, g))

    while pq:
        d, _, v_a = heapq.heappop(pq)
        if d > h[v_a]:
            continue
        for u_a, c, idx in rev.get(v_a, ()):
            nd = d + c
            if u_a not in h or nd < h[u_a]:
                h[u_a] = nd
                parent[u_a] = (v_a, idx)
                ctr += 1
                heapq.heappush(pq, (nd, ctr, u_a))

    # Independent step-consistency check on ALL concrete edges
    for idx, (s, _a, ns) in enumerate(edges):
        hs = h.get(proj_fn(s))
        hns = h.get(proj_fn(ns))
        if hns is not None:
            require_cond(
                hs is not None and hs <= costs[idx] + hns,
                "QUOTIENT_DUAL_INCONSISTENT",
                f"edge {idx} violates h(u) <= c + h(v)",
            )

    # Reconstruct & independently check primal walk certificate
    u_cur = proj_fn(s0)
    walk_idxs: List[int] = []
    if u_cur in h:
        visited_abs: Set[Any] = {u_cur}
        while u_cur not in abs_goals:
            v_nxt, e_idx = parent[u_cur]
            s_e, _a_e, ns_e = edges[e_idx]
            require_cond(
                proj_fn(s_e) == u_cur and proj_fn(ns_e) == v_nxt,
                "WALK_PROJECTION_MISMATCH",
                f"lifted edge {e_idx} does not project to ({u_cur} -> {v_nxt})",
            )
            require_cond(v_nxt not in visited_abs, "WALK_CYCLE_DETECTED", "cycle in lifted shortest path")
            visited_abs.add(v_nxt)
            walk_idxs.append(e_idx)
            u_cur = v_nxt
        primal_cost = sum((costs[i] for i in walk_idxs), Fraction(0, 1))
        require_cond(
            primal_cost == h[proj_fn(s0)],
            "PRIMAL_DUAL_GAP",
            f"primal walk cost {primal_cost} != dual h0 {h[proj_fn(s0)]}",
        )

    return h, walk_idxs


def verify_nonneg_cp_union_upper_bound(
    s0: Any,
    goals: Set[Any],
    edges: Sequence[Tuple[Any, str, Any]],
    projs: Dict[str, Callable[[Any], Any]],
    walks_by_key: Dict[str, List[int]],
) -> int:
    """
    Independently machine-check the exact combinatorial upper bound |U| for EVERY
    possible non-negative cost partition {w_m(e) >= 0 : sum_m w_m(e) <= 1}.

    Proof: Each E_m = set(walks_by_key[m]) projects to a valid simple walk from
    pi_m(s0) to pi_m(G) in Q_m, so h_m*(s0; w_m) <= sum_{e in E_m} w_m(e).
    Since w_m(e) >= 0, summing over U = union_m E_m only increases each term:
        sum_m h_m*(s0; w_m) <= sum_m sum_{e in U} w_m(e) = sum_{e in U} sum_m w_m(e) <= |U|.
    """
    union_edges: Set[int] = set()
    for name, fn in projs.items():
        walk = walks_by_key[name]
        abs_goals = {fn(g) for g in goals}
        cur = fn(s0)
        seen_edges: Set[int] = set()
        for e_idx in walk:
            require_cond(0 <= e_idx < len(edges), "EDGE_IDX_OOB", f"invalid edge index {e_idx}")
            require_cond(e_idx not in seen_edges, "DUPLICATE_WALK_EDGE", f"walk for {name} repeats edge {e_idx}")
            seen_edges.add(e_idx)
            s_e, _a_e, ns_e = edges[e_idx]
            require_cond(fn(s_e) == cur, "WALK_CHAIN_BROKEN", f"walk {name} broken at edge {e_idx}")
            cur = fn(ns_e)
            union_edges.add(e_idx)
        require_cond(cur in abs_goals, "WALK_END_NOT_GOAL", f"walk {name} does not reach abstract goal")
    return len(union_edges)


def run_peeling_tower(
    s0: Any,
    states: Sequence[Any],
    goals: Sequence[Any],
    edges: Sequence[Tuple[Any, str, Any]],
    projs: Dict[str, Callable[[Any], Any]],
    order: Sequence[str],
) -> Dict[str, Any]:
    """
    Run Iterative Multi-Quotient 1-Cochain Farkas Peeling along `order` over exact Fraction.
    Verifies every intermediate reduced cost >= 0, induced signed weights sum <= 1, and
    compiled concrete potential H(s) = sum_j h_j*(pi_j(s)) is globally 1-Lipschitz with H(g)=0.
    """
    n_edges = len(edges)
    rc: List[Fraction] = [Fraction(1, 1)] * n_edges
    layer_h: List[Tuple[str, Dict[Any, Fraction]]] = []
    layer_deltas: List[Fraction] = []
    layer_weights: List[List[Fraction]] = []
    neg_weight_edges_total = 0
    max_reduced_cost = Fraction(1, 1)

    for k in order:
        fn = projs[k]
        h_k, _walk = solve_quotient_exact(s0, goals, edges, rc, fn)
        h0 = h_k.get(fn(s0))
        require_cond(h0 is not None, "PEEL_UNREACHABLE_QUOTIENT", f"quotient {k} unreachable from s0")
        layer_h.append((k, h_k))
        layer_deltas.append(h0)

        w_k: List[Fraction] = []
        new_rc: List[Fraction] = []
        for idx, (s, _a, ns) in enumerate(edges):
            hs = h_k.get(fn(s))
            hns = h_k.get(fn(ns))
            if hs is not None and hns is not None:
                # 1-cochain edge weight induced by layer k: w_k(s,a,ns) = h_k(s) - h_k(ns)
                wk_e = hs - hns
                rc_next = rc[idx] - wk_e
            else:
                wk_e = Fraction(0, 1)
                rc_next = rc[idx]
            require_cond(rc_next >= 0, "NEGATIVE_REDUCED_COST", f"layer {k} produced rc < 0 on edge {idx}")
            if wk_e < 0:
                neg_weight_edges_total += 1
            if rc_next > max_reduced_cost:
                max_reduced_cost = rc_next
            w_k.append(wk_e)
            new_rc.append(rc_next)
        layer_weights.append(w_k)
        rc = new_rc

    # Compile global concrete potential H(s) = sum_j h_j*(pi_j(s)) for states where all layers are finite
    compiled_h: Dict[Any, Fraction] = {}
    for s in states:
        total_s = Fraction(0, 1)
        finite = True
        for k, h_k in layer_h:
            v = h_k.get(projs[k](s))
            if v is None:
                finite = False
                break
            total_s += v
        if finite:
            compiled_h[s] = total_s

    # Independently machine-check global 1-Lipschitz feasibility and H(g) == 0 on ALL concrete edges!
    for g in goals:
        require_cond(compiled_h.get(g) == Fraction(0, 1), "GOAL_POTENTIAL_NONZERO", "H(g) != 0 on goal")
    for idx, (s, _a, ns) in enumerate(edges):
        # Verify signed cost partition sum_j w_j(e) + final_rc(e) == 1 identically
        w_sum = sum((w_layer[idx] for w_layer in layer_weights), Fraction(0, 1))
        require_cond(
            w_sum + rc[idx] == Fraction(1, 1),
            "SIGNED_PARTITION_IDENTITY_BROKEN",
            f"edge {idx}: sum_j w_j + rc_final != 1",
        )
        hs = compiled_h.get(s)
        hns = compiled_h.get(ns)
        if hs is not None and hns is not None:
            require_cond(
                hs - hns <= Fraction(1, 1),
                "COMPILED_POTENTIAL_NOT_1LIPSCHITZ",
                f"edge {idx}: H(s) - H(ns) = {hs - hns} > 1",
            )

    bound = compiled_h[s0]
    require_cond(bound == sum(layer_deltas, Fraction(0, 1)), "TOWER_SUM_MISMATCH", "H(s0) != sum layer_deltas")
    require_cond(bound.denominator == 1, "NON_INTEGER_UNIT_BOUND", f"expected integer bound, got {bound}")

    return {
        "order": list(order),
        "bound": int(bound.numerator),
        "layer_deltas": [int(x.numerator) for x in layer_deltas],
        "neg_weight_edges_total": neg_weight_edges_total,
        "max_reduced_cost": str(max_reduced_cost),
        "compiled_h": compiled_h,
        "layer_weights": layer_weights,
        "final_rc": rc,
    }


def benchmark_room(room: Dict[str, Any]) -> Dict[str, Any]:
    """Run full-graph and co-reachable peeling vs. all-nonneg CP upper bound on one real soko room."""
    g = build_room_graph(room)
    s0 = g["s0"]
    states = g["states"]
    goals = g["goals"]
    goal_list = g["goal_list"]
    edges = g["edges"]
    dist = g["dist"]
    projs = make_four_quotients(states)
    keys = list(projs.keys())

    def eval_graph(sub_states: Sequence[Any], sub_edges: Sequence[Tuple[Any, str, Any]]) -> Dict[str, Any]:
        unit = [Fraction(1, 1)] * len(sub_edges)
        h1_map: Dict[str, int] = {}
        walks: Dict[str, List[int]] = {}
        for k in keys:
            h_k, w_k = solve_quotient_exact(s0, goal_list, sub_edges, unit, projs[k])
            h0 = h_k[projs[k](s0)]
            require_cond(h0.denominator == 1, "NON_INT_H1", f"non-int h1 on {room['id']}:{k}")
            h1_map[k] = int(h0.numerator)
            walks[k] = w_k

        nonneg_cp_upper_bound = verify_nonneg_cp_union_upper_bound(s0, goals, sub_edges, projs, walks)
        best_1q = max(h1_map.values())

        best_res: Optional[Dict[str, Any]] = None
        worst_bound: Optional[int] = None
        for perm in permutations(keys):
            res = run_peeling_tower(s0, sub_states, goal_list, sub_edges, projs, perm)
            b = res["bound"]
            require_cond(b <= g["opt"], "SOUNDNESS_VIOLATION_EXCEEDS_OPT", f"{room['id']}: {b} > {g['opt']}")
            if worst_bound is None or b < worst_bound:
                worst_bound = b
            if best_res is None or b > best_res["bound"]:
                best_res = res

        require_cond(best_res is not None and worst_bound is not None, "NO_PERMS", "no permutations evaluated")
        assert_free_best = best_res
        return {
            "states": len(sub_states),
            "edges": len(sub_edges),
            "single_quotients": h1_map,
            "best_1q": best_1q,
            "nonneg_cp_primal_upper_bound": nonneg_cp_upper_bound,
            "peel_min": worst_bound,
            "peel_max": assert_free_best["bound"],
            "best_order": assert_free_best["order"],
            "best_layer_deltas": assert_free_best["layer_deltas"],
            "neg_weight_edges_total": assert_free_best["neg_weight_edges_total"],
            "max_reduced_cost": assert_free_best["max_reduced_cost"],
            "non_commutative": bool(worst_bound < assert_free_best["bound"]),
            "strict_gain_over_1q": assert_free_best["bound"] - best_1q,
            "strictly_beats_all_nonneg_cp": bool(assert_free_best["bound"] > nonneg_cp_upper_bound),
            "_best_res": assert_free_best,
        }

    full_eval = eval_graph(states, edges)
    coreach_set = set(dist.keys())
    cr_states = [s for s in states if s in coreach_set]
    cr_edges = [(s, a, ns) for (s, a, ns) in edges if s in coreach_set and ns in coreach_set]
    cr_eval = eval_graph(cr_states, cr_edges)

    return {
        "room_id": g["room_id"],
        "part": g["part"],
        "opt": g["opt"],
        "dual_oracle_traj_fnv64": g["dual_oracle_traj_fnv64"],
        "full": {k: v for k, v in full_eval.items() if k != "_best_res"},
        "coreach": {k: v for k, v in cr_eval.items() if k != "_best_res"},
        "_graph": g,
        "_projs": projs,
        "_full_best": full_eval["_best_res"],
        "_cr_best": cr_eval["_best_res"],
    }


def run_live_soko_tcb_replay(ii8_entry: Dict[str, Any]) -> Dict[str, Any]:
    """
    Replay real room `II-8` (79 states, OPT=19) directly inside `ahrazzle/soko`'s
    UNMODIFIED `soko_mcp/formal_kernel.py` TCB:
      - Dual alpha-distinct checkers (tuple SPEC vs. bit-packed integer IMPL);
      - `quotient_homomorphism` certifies best single quotient = 8 (and rejects 9);
      - `cost_partitioned_quotients` REJECTS peeling's signed negative edge weights
        with `REJECTED_NEGATIVE_PARTITION_WEIGHT` (live proof of TCB barrier!);
      - `inductive_potential` certifies compiled 1-Cochain Peeled Tower = `PROVEN 15`;
      - Must-fail tamper controls: over-claimed bound 16 and +1 tampered potential rejected!
    """
    g = ii8_entry["_graph"]
    projs = ii8_entry["_projs"]
    best_full = ii8_entry["_full_best"]
    states = g["states"]
    goals = g["goals"]
    edges = g["edges"]
    s0 = g["s0"]

    s_to_id = {s: i for i, s in enumerate(states)}
    s0_id = s_to_id[s0]
    goal_ids = sorted(s_to_id[x] for x in goals)
    compiled_h: Dict[Any, Fraction] = best_full["compiled_h"]

    # Build exact transition table indexed by integer state ID
    trans_by_id: Dict[int, Dict[str, int]] = {i: {} for i in range(len(states))}
    for s, act, ns in edges:
        trans_by_id[s_to_id[s]][act] = s_to_id[ns]

    # Map crates_monsters projection to compact integers for `quotient_homomorphism`
    cm_vals: Dict[Any, int] = {}
    cm_by_id: List[int] = []
    for s in states:
        key = projs["crates_monsters"](s)
        if key not in cm_vals:
            cm_vals[key] = len(cm_vals)
        cm_by_id.append(cm_vals[key])

    # Compiled integer potential table H(id):
    # Quotient-deadlocked states (s not in compiled_h) form a transition-closed trap
    # (zero edges from deadlocked -> finite), so assigning M = max(compiled_h) preserves
    # global 1-Lipschitz feasibility H(u) - H(v) <= 1 on ALL 79 concrete states!
    max_finite_h = max(int(v.numerator) for v in compiled_h.values())
    for s_e, _act_e, ns_e in edges:
        require_cond(
            not (s_e not in compiled_h and ns_e in compiled_h),
            "DEADLOCK_ESCAPE_EDGE",
            "unexpected edge from quotient-deadlocked state to finite state",
        )
    h_by_id: List[int] = [
        int(compiled_h[s].numerator) if s in compiled_h else max_finite_h
        for s in states
    ]
    # Also prepare one edge-weight table for layer 0 & layer 1 from peeling to prove TCB negative rejection
    # Pick the exact edge weights w_0(s,a,ns), w_1(s,a,ns), w_2(s,a,ns), w_3(s,a,ns)
    w_tables: List[Dict[Tuple[int, str, int], int]] = [{} for _ in range(4)]
    for layer_idx in range(4):
        for e_idx, (s, act, ns) in enumerate(edges):
            w_val = best_full["layer_weights"][layer_idx][e_idx]
            require_cond(w_val.denominator == 1, "NON_INT_LAYER_W", "expected integer layer weight")
            w_tables[layer_idx][(s_to_id[s], act, s_to_id[ns])] = int(w_val.numerator)

    # SPEC: tuple-encoded state `(idx, is_goal_flag)` with dict lookup
    trans_spec_repr = repr(trans_by_id)
    goals_set_repr = repr(tuple(goal_ids))
    spec_code = f"""
_TRANS = {trans_spec_repr}
_GOALS = frozenset({goals_set_repr})

def initial_state():
    return ({s0_id}, {s0_id in goal_ids})

def actions(st):
    idx, won = st
    if won:
        return ()
    return tuple(sorted(_TRANS[idx].keys()))

def step(st, act):
    idx, won = st
    if won:
        return None
    nxt = _TRANS[idx].get(act)
    if nxt is None:
        return None
    return (nxt, nxt in _GOALS)

def step_cost(st, act, nst):
    return 1

def is_goal(st):
    return bool(st[1])

def project_obs(st):
    return st[0]
"""

    # IMPL: structurally independent packed-list state machine (distinct alpha-skeleton!)
    # Encode transition table as flat sorted tuple-of-tuples per state index
    act_order = ("A", "D", "L", "R", "U")
    packed_rows: List[Tuple[int, ...]] = []
    for i in range(len(states)):
        row = []
        d = trans_by_id[i]
        for a in act_order:
            row.append(d[a] if a in d else -1)
        packed_rows.append(tuple(row))
    goal_bitmask = 0
    for gid in goal_ids:
        goal_bitmask |= 1 << gid

    impl_code = f"""
_ROWS = {repr(tuple(packed_rows))}
_ACT_LIST = {repr(act_order)}
_GOAL_MASK = {goal_bitmask}

def initial_state():
    return {s0_id}

def actions(code):
    if (_GOAL_MASK >> code) & 1:
        return ()
    row = _ROWS[code]
    res = []
    pos = 0
    while pos < 5:
        if row[pos] >= 0:
            res.append(_ACT_LIST[pos])
        pos = pos + 1
    return tuple(res)

def step(code, op):
    if (_GOAL_MASK >> code) & 1:
        return None
    row = _ROWS[code]
    if op == "A":
        nxt = row[0]
    elif op == "D":
        nxt = row[1]
    elif op == "L":
        nxt = row[2]
    elif op == "R":
        nxt = row[3]
    elif op == "U":
        nxt = row[4]
    else:
        return None
    return None if nxt < 0 else nxt

def step_cost(code, op, nxt_code):
    return 1

def is_goal(code):
    return bool((_GOAL_MASK >> code) & 1)

def project_obs(code):
    return code
"""

    opt_trace = list(g["opt_route"])
    reg = define_formal_system(
        system_id="soko_ii8_symbiosis_peeling",
        description="Real canonical Heroes of Sokoban II-8 (79 states, OPT=19) for live peeling TCB replay.",
        spec_code=spec_code,
        impl_code=impl_code,
        positive_witnesses=[
            {"name": "ii8_opt_19", "trace": opt_trace, "expect_goal": True},
        ],
        must_fail_controls=[
            {"name": "ii8_truncated_18", "trace": opt_trace[:-1]},
            {"name": "ii8_prefix_5", "trace": opt_trace[:5]},
        ],
    )
    require_cond(reg["epistemic_status"] == "VERIFIED", "TCB_DEFINE_FAILED", f"define_formal_system failed: {reg}")
    require_cond(bool(reg["tcb_locked"]), "TCB_NOT_LOCKED", "TCB lock not verified")

    # 1. Single-quotient (`crates_monsters`) certification -> PROVEN 8, REJECTED 9
    q1_code = f"""
_CM = {repr(tuple(cm_by_id))}
def project(st):
    return _CM[st[0]]
"""
    q1_ok = certify_formal_lower_bound(
        system_id="soko_ii8_symbiosis_peeling",
        claimed_lower_bound=8,
        proof_mode="quotient_homomorphism",
        certificate_code=q1_code,
        max_concrete_states=256,
    )
    require_cond(q1_ok["epistemic_status"] == "PROVEN", "TCB_Q1_8_FAILED", f"expected PROVEN 8: {q1_ok}")

    q1_fail = certify_formal_lower_bound(
        system_id="soko_ii8_symbiosis_peeling",
        claimed_lower_bound=9,
        proof_mode="quotient_homomorphism",
        certificate_code=q1_code,
        max_concrete_states=256,
    )
    require_cond(
        q1_fail["epistemic_status"] == "REJECTED_QUOTIENT_BOUND_TOO_WEAK",
        "TCB_Q1_9_NOT_REJECTED",
        f"expected REJECTED_QUOTIENT_BOUND_TOO_WEAK: {q1_fail}",
    )

    # 2. Prove `cost_partitioned_quotients` rejects peeling's signed negative edge weights!
    # Build two-projection partition using peeling layer 0 and remaining layers (has negative weights!)
    w0_repr = repr(w_tables[0])
    w_rest_dict = {
        k: w_tables[1][k] + w_tables[2][k] + w_tables[3][k]
        for k in w_tables[0]
    }
    w_rest_repr = repr(w_rest_dict)
    cp_signed_code = f"""
_CM = {repr(tuple(cm_by_id))}
_W0 = {w0_repr}
_WR = {w_rest_repr}
def _p0(st):
    return _CM[st[0]]
def _w0(st, act, nst):
    return _W0[(st[0], act, nst[0])]
def _p1(st):
    return st[0]
def _w1(st, act, nst):
    return _WR[(st[0], act, nst[0])]
def projections():
    return (("peel_layer_0", _p0, _w0), ("peel_layers_1_to_3", _p1, _w1))
"""
    cp_neg_res = certify_formal_lower_bound(
        system_id="soko_ii8_symbiosis_peeling",
        claimed_lower_bound=15,
        proof_mode="cost_partitioned_quotients",
        certificate_code=cp_signed_code,
        max_concrete_states=256,
    )
    require_cond(
        cp_neg_res["epistemic_status"] == "REJECTED_NEGATIVE_PARTITION_WEIGHT",
        "TCB_CP_NEG_NOT_REJECTED",
        f"expected REJECTED_NEGATIVE_PARTITION_WEIGHT: {cp_neg_res}",
    )

    # 3. Compile 1-Cochain Peeled Quotient Tower potential -> `inductive_potential` PROVEN 15!
    peel_pot_code = f"""
_H = {repr(tuple(h_by_id))}
def potential(st):
    return _H[st[0]]
"""
    peel_ok = certify_formal_lower_bound(
        system_id="soko_ii8_symbiosis_peeling",
        claimed_lower_bound=15,
        proof_mode="inductive_potential",
        certificate_code=peel_pot_code,
        max_concrete_states=256,
    )
    require_cond(
        peel_ok["epistemic_status"] == "PROVEN" and peel_ok["certified_lower_bound"] == 15,
        "TCB_PEEL_15_FAILED",
        f"expected PROVEN 15: {peel_ok}",
    )

    # 4. Must-fail controls on unmodified TCB: over-claim 16 & tampered potential H(s0)+1
    peel_overclaim = certify_formal_lower_bound(
        system_id="soko_ii8_symbiosis_peeling",
        claimed_lower_bound=16,
        proof_mode="inductive_potential",
        certificate_code=peel_pot_code,
        max_concrete_states=256,
    )
    require_cond(
        peel_overclaim["epistemic_status"] != "PROVEN",
        "TCB_OVERCLAIM_16_ACCEPTED",
        f"overclaim 16 unexpectedly accepted: {peel_overclaim}",
    )

    h_tampered = list(h_by_id)
    h_tampered[s0_id] += 1
    tamper_pot_code = f"""
_H = {repr(tuple(h_tampered))}
def potential(st):
    return _H[st[0]]
"""
    peel_tampered = certify_formal_lower_bound(
        system_id="soko_ii8_symbiosis_peeling",
        claimed_lower_bound=16,
        proof_mode="inductive_potential",
        certificate_code=tamper_pot_code,
        max_concrete_states=256,
    )
    require_cond(
        peel_tampered["epistemic_status"] != "PROVEN",
        "TCB_TAMPERED_POTENTIAL_ACCEPTED",
        f"tampered H(s0)+1 unexpectedly accepted: {peel_tampered}",
    )

    return {
        "system_id": "soko_ii8_symbiosis_peeling",
        "define_status": reg["epistemic_status"],
        "tcb_locked": reg["tcb_locked"],
        "concrete_states_verified": peel_ok["states_checked"],
        "transitions_verified": peel_ok["edge_inequalities_checked"],
        "single_quotient_8_status": q1_ok["epistemic_status"],
        "single_quotient_9_status": q1_fail["epistemic_status"],
        "signed_cp_status": cp_neg_res["epistemic_status"],
        "peeled_tower_15_status": peel_ok["epistemic_status"],
        "peeled_tower_15_bound": peel_ok["certified_lower_bound"],
        "must_fail_overclaim_16_status": peel_overclaim["epistemic_status"],
        "must_fail_tamper_s0_plus1_status": peel_tampered["epistemic_status"],
        "formal_kernel_sha256": peel_ok["checker_pins"]["formal_kernel_sha256"],
    }


def _mat_mul_sparse(
    a_rows: List[Dict[int, Fraction]],
    b_rows: List[Dict[int, Fraction]],
) -> List[Dict[int, Fraction]]:
    """Exact sparse rational matrix multiplication over Q."""
    n = len(a_rows)
    out: List[Dict[int, Fraction]] = [{} for _ in range(n)]
    for i in range(n):
        ai = a_rows[i]
        if not ai:
            continue
        oi = out[i]
        for k, aik in ai.items():
            bk = b_rows[k]
            for j, bkj in bk.items():
                oi[j] = oi.get(j, Fraction(0, 1)) + aik * bkj
    return out


def _trace_sparse(rows: List[Dict[int, Fraction]]) -> Fraction:
    return sum((rows[i].get(i, Fraction(0, 1)) for i in range(len(rows))), Fraction(0, 1))


def run_maslov_doob_homotopy_check(room_entry: Dict[str, Any]) -> Dict[str, Any]:
    """
    Exact Q[q] Maslov-Doob similarity transform (`AUDIT-008R`) on a real `soko` room's
    co-reachable subgraph using our compiled Peeled Quotient Tower potential H:
        K_q(i, j) = q^{c(i,j)},   D_H(i, i) = q^{H(i)},
        K_q'(i, j) = D_H^{-1} K_q D_H = q^{c(i,j) + H(j) - H(i)}.
    Verifies over exact Fraction at q in {1/2, 1/4, 1/8}:
      - Exact entrywise range K_q'(i, j) in (0, 1] (tight edges == 1, detours <= q);
      - Exact cycle-trace similarity invariance Tr((K_q')^k) == Tr(K_q^k) for k=1,2,3;
      - Must-fail control: tampering H(s0) -> H(s0)+1 yields an entry q^{-1} > 1.
    """
    g = room_entry["_graph"]
    dist = g["dist"]
    cr_states = [s for s in g["states"] if s in dist]
    s_to_id = {s: i for i, s in enumerate(cr_states)}
    s0_id = s_to_id[g["s0"]]
    compiled_h: Dict[Any, Fraction] = room_entry["_cr_best"]["compiled_h"]
    h_int = [int(compiled_h[s].numerator) for s in cr_states]

    # Deduplicate directed edges (u, v) on co-reachable subgraph (unit cost 1)
    dir_edges: List[Tuple[int, int]] = sorted({
        (s_to_id[s], s_to_id[ns])
        for (s, _a, ns) in g["edges"]
        if s in s_to_id and ns in s_to_id
    })
    n = len(cr_states)

    q_values = (Fraction(1, 2), Fraction(1, 4), Fraction(1, 8))
    q_reports: List[Dict[str, Any]] = []
    tight_edges = 0
    damped_edges = 0

    for u, v in dir_edges:
        rc = 1 + h_int[v] - h_int[u]
        require_cond(rc >= 0, "HOMOTOPY_NEGATIVE_RC", f"rc < 0 on ({u},{v})")
        if rc == 0:
            tight_edges += 1
        else:
            damped_edges += 1

    for q in q_values:
        # Build exact K_q and K_q' = D_H^{-1} K_q D_H (verify both by direct formula and explicit conjugation!)
        kq: List[Dict[int, Fraction]] = [{} for _ in range(n)]
        kqp: List[Dict[int, Fraction]] = [{} for _ in range(n)]
        d_diag = [q ** h_int[i] for i in range(n)]
        d_inv = [Fraction(1, 1) / d_diag[i] for i in range(n)]
        max_damped = Fraction(0, 1)

        for u, v in dir_edges:
            kq[u][v] = q
            val_conj = d_inv[u] * q * d_diag[v]
            rc = 1 + h_int[v] - h_int[u]
            val_exp = q ** rc
            require_cond(val_conj == val_exp, "DOOB_CONJUGATION_MISMATCH", f"D^-1 K D != q^rc at ({u},{v})")
            require_cond(val_conj <= Fraction(1, 1), "DOOB_ENTRY_EXCEEDS_ONE", f"K_q'({u},{v})={val_conj} > 1")
            if rc > 0 and val_conj > max_damped:
                max_damped = val_conj
            kqp[u][v] = val_conj

        require_cond(
            damped_edges == 0 or max_damped <= q,
            "DETOUR_DAMPING_VIOLATION",
            f"max damped entry {max_damped} > q={q}",
        )

        # Exact cycle trace invariance for k = 1, 2, 3
        kq2 = _mat_mul_sparse(kq, kq)
        kqp2 = _mat_mul_sparse(kqp, kqp)
        kq3 = _mat_mul_sparse(kq2, kq)
        kqp3 = _mat_mul_sparse(kqp2, kqp)

        traces_orig = [_trace_sparse(kq), _trace_sparse(kq2), _trace_sparse(kq3)]
        traces_doob = [_trace_sparse(kqp), _trace_sparse(kqp2), _trace_sparse(kqp3)]
        require_cond(
            traces_orig == traces_doob,
            "CYCLE_TRACE_INVARIANCE_FAILED",
            f"trace mismatch at q={q}: {traces_orig} != {traces_doob}",
        )

        # Must-fail tamper control: bump H(s0) by +1 and confirm K_q' breaks > 1!
        h_bad = list(h_int)
        h_bad[s0_id] += 1
        tamper_caught = False
        max_tamper_val = Fraction(0, 1)
        for u, v in dir_edges:
            if u == s0_id:
                rc_bad = 1 + h_bad[v] - h_bad[u]
                val_bad = q ** rc_bad if rc_bad >= 0 else Fraction(1, 1) / (q ** (-rc_bad))
                if val_bad > max_tamper_val:
                    max_tamper_val = val_bad
                if val_bad > Fraction(1, 1):
                    tamper_caught = True
        require_cond(tamper_caught, "HOMOTOPY_TAMPER_NOT_CAUGHT", f"tamper H(s0)+1 not caught on {room_entry['room_id']}")

        q_reports.append({
            "q": str(q),
            "traces_k1_k2_k3": [str(t) for t in traces_orig],
            "trace_invariance_exact": True,
            "max_damped_detour_entry": str(max_damped),
            "tamper_max_entry": str(max_tamper_val),
            "tamper_rejected": tamper_caught,
        })

    return {
        "room_id": room_entry["room_id"],
        "coreach_states": n,
        "directed_edges": len(dir_edges),
        "tight_zero_residual_edges": tight_edges,
        "strictly_damped_detour_edges": damped_edges,
        "q_checks": q_reports,
    }


def run_all() -> Dict[str, Any]:
    catalog = load_catalog()
    room_entries: List[Dict[str, Any]] = []
    for rid in BENCHMARK_ROOMS:
        require_cond(rid in catalog, "ROOM_MISSING", f"catalog missing {rid}")
        room_entries.append(benchmark_room(catalog[rid]))

    ii8_entry = next(r for r in room_entries if r["room_id"] == "II-8")
    i10_entry = next(r for r in room_entries if r["room_id"] == "I-10")

    tcb_replay = run_live_soko_tcb_replay(ii8_entry)
    homotopy_i10 = run_maslov_doob_homotopy_check(i10_entry)
    homotopy_ii8 = run_maslov_doob_homotopy_check(ii8_entry)

    public_rooms = [
        {k: v for k, v in r.items() if not k.startswith("_")}
        for r in room_entries
    ]
    rooms_strictly_beating_all_nonneg = [
        r["room_id"] for r in public_rooms if r["full"]["strictly_beats_all_nonneg_cp"]
    ]
    rooms_with_peel_gain_full = [
        r["room_id"] for r in public_rooms if r["full"]["strict_gain_over_1q"] > 0
    ]
    rooms_non_commutative_full = [
        r["room_id"] for r in public_rooms if r["full"]["non_commutative"]
    ]

    require_cond(
        "II-8" in rooms_strictly_beating_all_nonneg and "II-5" in rooms_strictly_beating_all_nonneg,
        "EXPECTED_SEPARATION_MISSING",
        f"expected II-8 and II-5 to beat all non-negative CP, got {rooms_strictly_beating_all_nonneg}",
    )

    return {
        "instrument": "soko_farkas_peeling_benchmark",
        "epistemic_status": "VERIFIED",
        "soko_repo": str(SOKO_REPO),
        "rooms_tested": len(public_rooms),
        "rooms_with_peel_gain_over_1q_full": rooms_with_peel_gain_full,
        "rooms_non_commutative_full": rooms_non_commutative_full,
        "rooms_strictly_beating_all_nonneg_cp_full": rooms_strictly_beating_all_nonneg,
        "room_benchmarks": public_rooms,
        "live_soko_tcb_replay_ii8": tcb_replay,
        "maslov_doob_homotopy": [homotopy_i10, homotopy_ii8],
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Symbiosis Arm 2: Soko 1-Cochain Farkas Peeling & Homotopy Benchmark")
    parser.add_argument("--json", action="store_true", help="Emit canonical machine-readable JSON")
    args = parser.parse_args(argv)

    report = run_all()
    if args.json:
        print(json.dumps(report, indent=2, sort_keys=True))
    else:
        print("=== Symbiosis Arm 2: Soko 1-Cochain Farkas Peeling + Homotopy ===")
        print(f"Rooms tested: {report['rooms_tested']} | Dual-oracle parity: 100%")
        print(f"Peeling > Best 1Q (FULL): {report['rooms_with_peel_gain_over_1q_full']}")
        print(f"Non-commutative (FULL):   {report['rooms_non_commutative_full']}")
        print(f"PROVABLY > ALL Non-Neg CP (FULL): {report['rooms_strictly_beating_all_nonneg_cp_full']}")
        print("")
        print(f"{'Room':<6} {'N':>4} {'OPT':>4} {'1Q':>4} {'|U_nn|':>6} {'Peel':>8} {'Gain':>5} {'NegW':>6} {'CR_Peel':>8}")
        for r in report["room_benchmarks"]:
            f = r["full"]
            c = r["coreach"]
            peel_rng = f"{f['peel_min']}..{f['peel_max']}"
            mark = "*" if f["strictly_beats_all_nonneg_cp"] else " "
            print(
                f"{r['room_id']:<6} {f['states']:>4} {r['opt']:>4} {f['best_1q']:>4} "
                f"{f['nonneg_cp_primal_upper_bound']:>6} {peel_rng:>8}{mark} "
                f"+{f['strict_gain_over_1q']:<4} {f['neg_weight_edges_total']:>6} {c['peel_max']:>8}"
            )
        tcb = report["live_soko_tcb_replay_ii8"]
        print("")
        print("Live Unmodified `soko_mcp/formal_kernel.py` TCB Replay (Room II-8):")
        print(f"  define_formal_system:         {tcb['define_status']} (tcb_locked={tcb['tcb_locked']})")
        print(f"  quotient_homomorphism(8/9):   {tcb['single_quotient_8_status']} / {tcb['single_quotient_9_status']}")
        print(f"  cost_partitioned_quotients:   {tcb['signed_cp_status']} (confirms wf>=0 barrier!)")
        print(f"  inductive_potential(15):      {tcb['peeled_tower_15_status']} {tcb['peeled_tower_15_bound']} (79 states, {tcb['transitions_verified']} edges)")
        print(f"  must-fail overclaim/tamper:   {tcb['must_fail_overclaim_16_status']} / {tcb['must_fail_tamper_s0_plus1_status']}")
        print("")
        print("Exact Q[q] Maslov-Doob Homotopy (q in {1/2, 1/4, 1/8}):")
        for h in report["maslov_doob_homotopy"]:
            print(
                f"  {h['room_id']}: N_cr={h['coreach_states']} edges={h['directed_edges']} "
                f"(tight={h['tight_zero_residual_edges']}, damped={h['strictly_damped_detour_edges']}) "
                f"Tr(K^1..3) invariant=True tamper_rejected=True"
            )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
