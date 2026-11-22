"""Dual-mode (live_graph_recount + standalone_fixture_replay) audit runner for
Track S4 (AUDIT-100): Nature-Inspired Deterministic & Collective Mechanics.

Modes:
- Default / --standalone: offline replay of all synthetic pure-Q ODE/Kirchhoff/
  control/phyllotaxis proofs plus pinned live cross_pollination_graph.json
  measurements (mode='standalone_fixture_replay', live_graph_recounted=False).
- --live / --graph-path <path>: SHA-256 verifies cross_pollination_graph.json
  (and nature_catalog.json), recounts the 68-node giant component & 2-core live,
  computes exact 5-terminal Schur complement (0/1 residual), hub/edge ablations,
  and two-schedule quantized Physarum backbones live (mode='live_graph_recount',
  live_graph_recounted=True).

Pure Python 3 stdlib. Zero floats. Zero bare assert statements.
"""

import argparse
from collections import deque
from fractions import Fraction
import hashlib
import json
import os
import sys

_SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if _SCRIPT_DIR not in sys.path:
    sys.path.insert(0, _SCRIPT_DIR)

from nature_mechanics_oracle import (
    EXPECTED_PRIMARY_SOURCE_IDS,
    NatureMechanicsError,
    audit_colony_governance_exact,
    audit_deterministic_optimality_exact,
    audit_physarum_kirchhoff_schur_exact,
    build_weighted_laplacian,
    canonical_json_bytes,
    certify_nature_mechanics_audit_exact,
    frac_pair,
    run_physarum_network_exact,
    schur_complement_exact,
    solve_kirchhoff_exact,
    solve_linear_multi_exact,
)


OPERATOR_LABELS = (
    "seeley_cross_inhibition_pitchfork_bifurcation",
    "deneubourg_robinson_evaporation_no_entry_switching",
    "bonabeau_theraulaz_hill2_response_thresholds",
    "tero_bonifaci_kirchhoff_schur_physarum_router",
    "barkai_leibler_yi_doyle_discrete_integral_feedback",
    "douady_couder_vogel_hurwitz_three_distance_phyllotaxis",
)

EXPECTED_GRAPH_SHA256 = "512ea78c2f5c9043eec67ae9a9e1d2181e79b580628740f43598cc8760767159"
EXPECTED_CATALOG_SHA256 = "3a8ee13514008628998fc344b06cf23a62681739e773bc5cd0d83beda3869a5b"

FLAGSHIP_TERMINALS = (
    "Foundation-0/aletheia",
    "Moissanite-Labs/warp-drive",
    "Moissanite-Labs/siliquant",
    "Foundation-0/bayt-al-hikma",
    "Foundation-0/continuum",
)

SCHEDULE_A_NAMES = (
    ("Foundation-0/aletheia", "Moissanite-Labs/warp-drive"),
    ("Foundation-0/aletheia", "Foundation-0/bayt-al-hikma"),
)
SCHEDULE_B_NAMES = (
    ("Moissanite-Labs/warp-drive", "Foundation-0/bayt-al-hikma"),
    ("Moissanite-Labs/siliquant", "Foundation-0/continuum"),
)

STANDALONE_LIVE_GRAPH_FIXTURE = {
  "live_graph_metrics": {
    "aletheia_removal_components": 20,
    "aletheia_removal_residual_giant": 47,
    "connected_components": 6,
    "directed_edges": 116,
    "giant_component_edges": 93,
    "giant_component_nodes": 68,
    "reff_warp_bayt_after_direct_edge_cut": [
      1897467279,
      2841407870
    ],
    "reff_warp_bayt_intact": [
      1897467279,
      4738875149
    ],
    "sched_a_active_edges": 3,
    "sched_ab_inter_edges": 2,
    "sched_ab_union_edges": 10,
    "sched_b_active_edges": 9,
    "schur_max_residual": [
      0,
      1
    ],
    "schur_terminal_count": 5,
    "top_hub_degree": 39,
    "top_hub_id": "Foundation-0/aletheia",
    "total_nodes": 74,
    "two_core_edges": 52,
    "two_core_nodes": 27,
    "undirected_simple_edges_all": 94
  },
  "pinned_sha256s": {
    "symbiosis/cartography/cross_pollination_graph.json": "512ea78c2f5c9043eec67ae9a9e1d2181e79b580628740f43598cc8760767159",
    "symbiosis/stream/intake-nature-mechanics/nature_catalog.json": "3a8ee13514008628998fc344b06cf23a62681739e773bc5cd0d83beda3869a5b"
  }
}
def sha256_file(path):
    with open(path, "rb") as fh:
        return hashlib.sha256(fh.read()).hexdigest()


def _connected_components(node_set, edge_list):
    adj = {u: set() for u in node_set}
    for u, v in edge_list:
        if u in adj and v in adj:
            adj[u].add(v)
            adj[v].add(u)
    seen = set()
    comps = []
    for u in sorted(adj):
        if u not in seen:
            comp = []
            q = deque([u])
            seen.add(u)
            while q:
                cur = q.popleft()
                comp.append(cur)
                for nxt in sorted(adj[cur]):
                    if nxt not in seen:
                        seen.add(nxt)
                        q.append(nxt)
            comps.append(sorted(comp))
    comps.sort(key=lambda c: (-len(c), c[0]))
    return comps, adj


def _two_core(gc_nodes, gc_edges):
    core = {u: set() for u in gc_nodes}
    for u, v in gc_edges:
        core[u].add(v)
        core[v].add(u)
    changed = True
    while changed:
        changed = False
        for u in list(core.keys()):
            if len(core[u]) <= 1:
                for v in core[u]:
                    core[v].discard(u)
                del core[u]
                changed = True
    edge_cnt = sum(len(vs) for vs in core.values()) // 2
    return len(core), edge_cnt


def compute_live_graph_measurements(
    graph_path,
    catalog_path=None,
    expected_graph_sha=EXPECTED_GRAPH_SHA256,
    expected_catalog_sha=EXPECTED_CATALOG_SHA256,
    physarum_steps=10,
    physarum_denom=1000,
    active_threshold=Fraction(1, 20),
    flagship_terminals=FLAGSHIP_TERMINALS,
    schedule_a_names=SCHEDULE_A_NAMES,
    schedule_b_names=SCHEDULE_B_NAMES,
    hub_ablation_node="Foundation-0/aletheia",
    edge_cut_pair=("Foundation-0/bayt-al-hikma", "Moissanite-Labs/warp-drive"),
):
    """Parse cross_pollination_graph.json live, verify SHA-256, run exact Schur & Physarum."""
    if not os.path.isfile(graph_path):
        raise NatureMechanicsError("GRAPH_MISSING", f"missing graph file {graph_path}")
    actual_graph_sha = sha256_file(graph_path)
    if expected_graph_sha is not None and actual_graph_sha != expected_graph_sha:
        raise NatureMechanicsError("SHA256_MISMATCH", f"graph sha256 mismatch: {actual_graph_sha}")

    pins = {"symbiosis/cartography/cross_pollination_graph.json": actual_graph_sha}
    if catalog_path is not None:
        if not os.path.isfile(catalog_path):
            raise NatureMechanicsError("CATALOG_MISSING", f"missing catalog file {catalog_path}")
        actual_cat_sha = sha256_file(catalog_path)
        if expected_catalog_sha is not None and actual_cat_sha != expected_catalog_sha:
            raise NatureMechanicsError("SHA256_MISMATCH", f"catalog sha256 mismatch: {actual_cat_sha}")
        pins["symbiosis/stream/intake-nature-mechanics/nature_catalog.json"] = actual_cat_sha

    with open(graph_path, "r", encoding="utf-8") as fh:
        raw = json.load(fh)
    if not isinstance(raw, dict) or not isinstance(raw.get("nodes"), list) or not isinstance(raw.get("edges"), list):
        raise NatureMechanicsError("INVALID_GRAPH_JSON", "graph JSON must have nodes and edges lists")

    node_ids = [n["id"] for n in raw["nodes"]]
    node_set = set(node_ids)
    dir_edges = raw["edges"]
    undirected_all = sorted({
        (min(e["source"], e["target"]), max(e["source"], e["target"]))
        for e in dir_edges
        if e.get("source") != e.get("target") and e.get("source") in node_set and e.get("target") in node_set
    })

    comps, adj_all = _connected_components(node_set, undirected_all)
    gc_names = comps[0]
    gc_set = set(gc_names)
    gc_idx = {name: i for i, name in enumerate(gc_names)}
    gc_edges_named = [(u, v) for u, v in undirected_all if u in gc_set and v in gc_set]
    gc_edges = [(gc_idx[u], gc_idx[v]) for u, v in gc_edges_named]
    n_gc = len(gc_names)

    c2_nodes, c2_edges = _two_core(gc_set, gc_edges_named)
    top_hub_deg, top_hub_id = max((len(adj_all[u] & gc_set), u) for u in gc_names)

    # Exact 5-terminal Schur complement identity check on full giant component
    for name in flagship_terminals:
        if name not in gc_idx:
            raise NatureMechanicsError("MISSING_TERMINAL", f"terminal {name} not in giant component")
    term_idxs = [gc_idx[name] for name in flagship_terminals]
    d_unit = [Fraction(1, 1)] * len(gc_edges)
    lap = build_weighted_laplacian(n_gc, gc_edges, d_unit)

    # Solve full Kirchhoff for unit current from edge_cut_pair[0] -> edge_cut_pair[1] (ground = term_idxs[0])
    src_cut = gc_idx[edge_cut_pair[0]]
    dst_cut = gc_idx[edge_cut_pair[1]]
    flux = [Fraction(0, 1)] * n_gc
    flux[src_cut] = Fraction(1, 1)
    flux[dst_cut] = Fraction(-1, 1)
    pot_full, _ = solve_kirchhoff_exact(n_gc, gc_edges, d_unit, flux, ground=term_idxs[0])
    reff_intact = pot_full[src_cut] - pot_full[dst_cut]

    schur = schur_complement_exact(lap, term_idxs)
    k = len(term_idxs)
    s_red = [[schur[r][c] for c in range(1, k)] for r in range(1, k)]
    rhs_a = [flux[term_idxs[r]] for r in range(1, k)]
    pot_a_schur = [Fraction(0, 1)] + solve_linear_multi_exact(s_red, [rhs_a])[0]
    schur_max_res = max(abs(pot_a_schur[i] - pot_full[term_idxs[i]]) for i in range(k))

    # Direct edge cut resilience: remove direct edge between edge_cut_pair (if present) and recompute R_eff
    cut_key = (min(src_cut, dst_cut), max(src_cut, dst_cut))
    cut_edges = [e for e in gc_edges if e != cut_key]
    if len(cut_edges) == len(gc_edges):
        raise NatureMechanicsError("MISSING_CUT_EDGE", f"direct edge {edge_cut_pair} not present")
    pot_cut, _ = solve_kirchhoff_exact(n_gc, cut_edges, [Fraction(1, 1)] * len(cut_edges), flux, ground=term_idxs[0])
    reff_cut = pot_cut[src_cut] - pot_cut[dst_cut]

    # Hub removal fragmentation
    if hub_ablation_node not in gc_set:
        raise NatureMechanicsError("MISSING_HUB", f"hub {hub_ablation_node} not in giant component")
    rem_comps, _ = _connected_components(gc_set - {hub_ablation_node}, gc_edges_named)

    # Live two-schedule pure-Q quantized Physarum routing (disclosing source-pair sensitivity)
    sched_a = [(gc_idx[u], gc_idx[v]) for u, v in schedule_a_names]
    sched_b = [(gc_idx[u], gc_idx[v]) for u, v in schedule_b_names]
    lens_unit = [Fraction(1, 1)] * len(gc_edges)
    da = run_physarum_network_exact(
        n_gc, gc_edges, lens_unit, sched_a, steps=physarum_steps, dt=Fraction(1, 2), quantize_denom=physarum_denom
    )
    db = run_physarum_network_exact(
        n_gc, gc_edges, lens_unit, sched_b, steps=physarum_steps, dt=Fraction(1, 2), quantize_denom=physarum_denom
    )
    active_a = {gc_edges_named[i] for i, d in enumerate(da) if d >= active_threshold}
    active_b = {gc_edges_named[i] for i, d in enumerate(db) if d >= active_threshold}

    live_metrics = {
        "total_nodes": len(node_ids),
        "directed_edges": len(dir_edges),
        "undirected_simple_edges_all": len(undirected_all),
        "connected_components": len(comps),
        "giant_component_nodes": n_gc,
        "giant_component_edges": len(gc_edges),
        "two_core_nodes": c2_nodes,
        "two_core_edges": c2_edges,
        "top_hub_id": top_hub_id,
        "top_hub_degree": top_hub_deg,
        "schur_terminal_count": k,
        "schur_max_residual": frac_pair(schur_max_res),
        "reff_warp_bayt_intact": frac_pair(reff_intact),
        "reff_warp_bayt_after_direct_edge_cut": frac_pair(reff_cut),
        "aletheia_removal_components": len(rem_comps),
        "aletheia_removal_residual_giant": len(rem_comps[0]),
        "sched_a_active_edges": len(active_a),
        "sched_b_active_edges": len(active_b),
        "sched_ab_inter_edges": len(active_a & active_b),
        "sched_ab_union_edges": len(active_a | active_b),
    }
    return {"pinned_sha256s": pins, "live_graph_metrics": live_metrics}


def certify_from_measurements(mode, live_graph_recounted, measurements):
    p1 = audit_colony_governance_exact()
    p2 = audit_physarum_kirchhoff_schur_exact(measurements["live_graph_metrics"])
    p3 = audit_deterministic_optimality_exact()
    axes = {
        "colony_governance_bifurcation_and_switching": p1["passed"],
        "synthetic_kirchhoff_schur_and_rerouting": p2["synthetic_benchmarks"]["passed"],
        "live_cross_pollination_schur_and_sensitivity": p2["live_graph"]["passed"],
        "integral_control_vs_proportional_droop": p3["n3a_integral_vs_proportional_control"]["passed"],
        "phyllotaxis_three_distance_and_hurwitz": p3["n3b_phyllotaxis_hurwitz_three_distance"]["passed"],
    }
    return certify_nature_mechanics_audit_exact(
        mode=mode,
        live_graph_recounted=live_graph_recounted,
        pinned_sha256s=measurements["pinned_sha256s"],
        operator_labels=OPERATOR_LABELS,
        primary_source_ids=EXPECTED_PRIMARY_SOURCE_IDS,
        pillar1_result=p1,
        pillar2_result=p2,
        pillar3_result=p3,
        five_axis_checks=axes,
    )


def default_graph_path():
    return os.path.normpath(os.path.join(_SCRIPT_DIR, "..", "..", "cartography", "cross_pollination_graph.json"))


def default_catalog_path():
    return os.path.normpath(os.path.join(_SCRIPT_DIR, "..", "intake-nature-mechanics", "nature_catalog.json"))


def run_audit(live=False, graph_path=None, catalog_path=None):
    if not live and graph_path is None:
        return certify_from_measurements("standalone_fixture_replay", False, STANDALONE_LIVE_GRAPH_FIXTURE)
    gp = default_graph_path() if graph_path is None else graph_path
    cp = default_catalog_path() if catalog_path is None else catalog_path
    meas = compute_live_graph_measurements(gp, catalog_path=cp)
    return certify_from_measurements("live_graph_recount", True, meas)


def main(argv=None):
    parser = argparse.ArgumentParser(description="Track S4 (AUDIT-100) Nature-Inspired Deterministic Mechanics Audit")
    parser.add_argument("--standalone", action="store_true", help="Offline fixture replay (default)")
    parser.add_argument("--live", action="store_true", help="Live recount of cross_pollination_graph.json")
    parser.add_argument("--graph-path", default=None, help="Explicit path to cross_pollination_graph.json (implies live)")
    parser.add_argument("--catalog-path", default=None, help="Optional path to nature_catalog.json")
    parser.add_argument("--output", default=None, help="Optional path to write canonical JSON certificate")
    args = parser.parse_args(argv)

    use_live = args.live or (args.graph_path is not None)
    cert = run_audit(live=use_live, graph_path=args.graph_path, catalog_path=args.catalog_path)
    raw_bytes = canonical_json_bytes(cert)
    if args.output:
        with open(args.output, "wb") as fh:
            fh.write(raw_bytes)
            fh.write(b"\n")
    sys.stdout.write(raw_bytes.decode("utf-8") + "\n")
    return 0 if cert["all_gates_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
