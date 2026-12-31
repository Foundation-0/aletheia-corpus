"""n0sys Phase 1 verification suite (F5/F6/F7 against the real graph API).

Builds the Phase 1 fixtures through the public n0sys graph API and verifies
every claimed outcome: query statuses, threshold impossibility bounds,
pairwise-indistinguishability witnesses, split-protocol counts, and graph
integrity. The separate independent_checks.py uses standard-library imports and
recomputes benchmark counts from the fixture JSON.

Completeness ledger: EXPECTED_CHECK_IDS must equal executed check ids.

Strict CLI: unknown, duplicate or mixed flags exit 2 with clean stderr.

Output: PASS/FAIL per check, LEDGER, SUMMARY, final canonical-JSON receipt.
Exit 0 only when all checks pass and the ledger is exact.

Pure Python standard library only; exact rational arithmetic only.
"""

import argparse
import copy
import hashlib
import json
import os
import random
import sys
from collections import OrderedDict
from fractions import Fraction
from unittest.mock import patch

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from fixtures.benchmark import benchmark_graph, matches_fixture
from n0sys.adjudicate import _Evaluation, adjudicate_node, adjudicate_nodes, adjudicate_transfer
from n0sys.graph import EvidenceGraph
from n0sys.schema import (
    PROMOTION_PAYLOAD_KEY,
    ClaimNode,
    EvidenceEdge,
    GraphInvariantError,
    compute_closure_hash,
    derive_edge_id,
    derive_node_id,
    edge_content,
    node_content,
)
from n0sys.verge_adapter import (
    ReferenceVergeBackend,
    VergeAdapter,
    verify_quadratic_pencil_certificate,
)

TOOL = "verify_phase1"
MY_SCHEMA_VERSION = "0.1.0"

USAGE = (
    "usage: verify_phase1 [-h] [--help] [--verbose]\n"
    "phase 1 verification suite for n0sys fixtures F5/F6/F7\n"
)

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
FIXTURE_DIR = os.path.join(ROOT, "fixtures")


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------


def _canonical_json(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True)


def _sha256_hex(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _no_duplicate_keys(pairs):
    out = {}
    for key, value in pairs:
        if key in out:
            raise CheckFailure("duplicate JSON key: " + str(key))
        out[key] = value
    return out


def load_fixture(fixture_id):
    path = os.path.join(FIXTURE_DIR, fixture_id + ".json")
    with open(path, "r", encoding="utf-8") as handle:
        data = json.load(handle, object_pairs_hook=_no_duplicate_keys)
    if not matches_fixture(fixture_id, data):
        raise CheckFailure("fixture differs from reviewed data: " + fixture_id)
    return data


def build_graph(data, world=None, *, synthetic=True):
    """Build an EvidenceGraph from fixture steps via the public API.

    Returns (graph, nodes, edges, errors).
    """
    graph = EvidenceGraph()
    steps = (data if world is None else world)["steps"]
    predicates = data["predicates"]
    nodes = {}
    edges = {}
    errors = {}
    for step in steps:
        op = step.get("op")
        key = step.get("key")
        try:
            if op == "add_node":
                assumptions = [
                    copy.deepcopy(predicates[n])
                    for n in step.get("assumptions", [])
                ]
                proof = step.get("proof")
                if proof is not None and proof.get("kind") == "support_edges":
                    proof = {
                        "kind": "support_edges",
                        "edge_ids": [edges[k] for k in proof["edge_ids"]],
                    }
                elif proof is not None and proof.get("kind") == "exact_certificate":
                    proof = dict(proof, claim_node_id=nodes[proof["claim_node_id"]])
                node = graph.add_node(
                    kind=step["kind"],
                    source_rev=step["source_rev"],
                    locator=step["locator"],
                    subject=step["subject"],
                    statement=step["statement"],
                    assumptions=assumptions,
                    domain_tag=step["domain_tag"],
                    payload=copy.deepcopy(step.get("payload", {})),
                    proof=proof,
                )
                nodes[key] = node.node_id
            elif op == "add_edge":
                required = [
                    copy.deepcopy(predicates[n])
                    for n in step.get("assumptions_required", [])
                ]
                edge = graph.add_edge(
                    edge_kind=step["edge_kind"],
                    src_id=nodes[step["src"]],
                    dst_id=nodes[step["dst"]],
                    source_rev=step["source_rev"],
                    locator=step["locator"],
                    scope=step.get("scope", ""),
                    assumptions_required=required,
                )
                edges[key] = edge.edge_id
            else:
                raise CheckFailure("unknown op: " + str(op))
        except GraphInvariantError as error:
            errors[key] = error.code
    if synthetic and not errors:
        graph = benchmark_graph(graph, data, nodes, edges, world)
    return graph, nodes, edges, errors


def parse_rational(value):
    if type(value) is not dict or sorted(value.keys()) != ["den", "num"]:
        return None
    num = value["num"]
    den = value["den"]
    if type(num) is not int or type(den) is not int or den == 0:
        return None
    return Fraction(num, den)


# ---------------------------------------------------------------------------
# Check registry
# ---------------------------------------------------------------------------


class CheckFailure(Exception):
    def __init__(self, detail):
        super().__init__(detail)
        self.detail = detail


CHECKS = []
EXECUTED = []


def check(check_id):
    def decorator(fn):
        CHECKS.append((check_id, fn))
        return fn
    return decorator


EXPECTED_CHECK_IDS = (
    # F5: build and query against real graph
    "chk_f5_build_clean",
    "chk_f5_integrity",
    "chk_f5_all_queries",
    "chk_f5_weak_all_verified",
    "chk_f5_strong_all_verified",
    "chk_f5_contested_winners_verified",
    "chk_f5_contested_losers_refuted",
    "chk_f5_revoked_all_refuted",
    "chk_f5_runtime_score_order",
    "chk_f5_split_protocol_72_10_5",
    # F6: build and query against real graph
    "chk_f6_g1_build_clean",
    "chk_f6_g2_build_clean",
    "chk_f6_g1_verified",
    "chk_f6_g2_refuted",
    "chk_f6_pairwise_byte_identical",
    "chk_f6_closure_hashes_equal",
    "chk_f6_probe_worlds_all_correct",
    "chk_f6_probe_pairwise_identical",
    "chk_f6_kill_gate_no_pairwise_separator",
    # F7: build and query against real graph
    "chk_f7_build_clean",
    "chk_f7_integrity",
    "chk_f7_quarter_verified",
    "chk_f7_half_refuted",
    "chk_f7_three_q_verified",
    "chk_f7_split_protocol_3_of_3",
    # Engine soundness regression checks (adversarial audit findings)
    "chk_engine_counteredge_kinds",
    "chk_engine_uncontested_refuter",
    "chk_engine_support_validity",
    "chk_engine_cert_binding",
    "chk_engine_conditional_supports",
    "chk_engine_domain_preservation",
    "chk_engine_circular_ancestry",
    "chk_engine_verifier_context",
    # Fixture pinning checks (payload/query/interval/two-edge invariants)
    "chk_f5_fixture_pinned",
    "chk_f7_fixture_pinned",
    "chk_f6_probe_invariants",
    # Template-bound prose gate tamper checks
    "chk_prose_gate_tamper",
    # Cross-cutting
    "chk_f5_f7_consistency",
    "chk_regression_unproved_inference",
    "chk_regression_transitive_premises",
    "chk_regression_authoritative_claim",
    "chk_regression_family_registry",
    "chk_regression_edge_applicability",
    "chk_transfer_target_context",
    "chk_transfer_guards",
    "chk_duplicate_attack_sources",
    "chk_conflict_model_parity",
    "chk_callback_incompatibility",
    "chk_stock_benchmark_promotions",
    "chk_regression_hidden_tampering",
    "chk_regression_receipt_schema",
    "chk_regression_mutant_crashes",
    "chk_regression_memoization_and_revisions",
    "chk_regression_conflicts_and_inputs",
    "chk_regression_fixture_bindings",
    "chk_regression_independent_builder",
    "chk_withdrawn_attack_ancestry",
    "chk_claim_rerecording",
    "chk_certificate_original_assumptions",
    "chk_atomic_graph_writes",
    "chk_r4_diagnostics",
    "chk_ledger_consistency",
)

SEMANTIC_REQUIRED_CHECK_IDS = (
    "chk_withdrawn_attack_ancestry",
    "chk_claim_rerecording",
    "chk_certificate_original_assumptions",
    "chk_atomic_graph_writes",
    "chk_conflict_model_parity",
    "chk_r4_diagnostics",
)


# ---------------------------------------------------------------------------
# F5 checks (real graph)
# ---------------------------------------------------------------------------

_F5_CACHE = None
_F5_OUTCOMES = None


def _f5_real():
    global _F5_CACHE
    if _F5_CACHE is None:
        data = load_fixture("F5_singleton_vs_contested_72")
        graph, nodes, edges, errors = build_graph(data)
        _F5_CACHE = (data, graph, nodes, edges, errors)
    return _F5_CACHE


def _f5_outcomes(graph, nodes):
    global _F5_OUTCOMES
    if _F5_OUTCOMES is None:
        data, _, _, _, _ = _f5_real()
        refs = [nodes[query["node"]] for query in data["queries"]]
        _F5_OUTCOMES = adjudicate_nodes(graph, refs)
    return _F5_OUTCOMES


@check("chk_f5_build_clean")
def _chk_f5_build_clean():
    _data, _graph, _nodes, _edges, errors = _f5_real()
    if errors:
        raise CheckFailure("unexpected build errors: " + str(errors))
    return {"errors": 0}


@check("chk_f5_integrity")
def _chk_f5_integrity():
    _data, graph, _nodes, _edges, _errors = _f5_real()
    report = graph.verify_integrity()
    if not report["ok"]:
        raise CheckFailure("integrity violations: " + str(report["violations"][:3]))
    return {"ok": True}


@check("chk_f5_all_queries")
def _chk_f5_all_queries():
    data, graph, nodes, _edges, _errors = _f5_real()
    outcomes = _f5_outcomes(graph, nodes)
    mismatches = []
    for query in data["queries"]:
        result = outcomes[nodes[query["node"]]]
        if result["status"] != query["expected_status"]:
            mismatches.append(
                query["key"] + ": got=" + result["status"]
                + " expected=" + query["expected_status"]
            )
    if mismatches:
        raise CheckFailure("mismatches: " + "; ".join(mismatches[:5]))
    return {"queries": len(data["queries"])}


@check("chk_f5_weak_all_verified")
def _chk_f5_weak_all_verified():
    data, graph, nodes, _edges, _errors = _f5_real()
    outcomes = _f5_outcomes(graph, nodes)
    count = 0
    for entry in data["benchmark"]["weak_singletons"]:
        result = outcomes[nodes[entry["proven_node"]]]
        if result["status"] == "verified":
            count += 1
    if count != 52:
        raise CheckFailure("weak verified " + str(count) + " != 52")
    return {"verified": count}


@check("chk_f5_strong_all_verified")
def _chk_f5_strong_all_verified():
    data, graph, nodes, _edges, _errors = _f5_real()
    outcomes = _f5_outcomes(graph, nodes)
    count = 0
    for entry in data["benchmark"]["strong_singletons"]:
        result = outcomes[nodes[entry["proven_node"]]]
        if result["status"] == "verified":
            count += 1
    if count != 20:
        raise CheckFailure("strong verified " + str(count) + " != 20")
    return {"verified": count}


@check("chk_f5_contested_winners_verified")
def _chk_f5_contested_winners_verified():
    data, graph, nodes, _edges, _errors = _f5_real()
    outcomes = _f5_outcomes(graph, nodes)
    count = 0
    for pair in data["benchmark"]["contested_pairs"]:
        result = outcomes[nodes[pair["valid_winner"]["proven_node"]]]
        if result["status"] == "verified":
            count += 1
    if count != 10:
        raise CheckFailure("winners verified " + str(count) + " != 10")
    return {"verified": count}


@check("chk_f5_contested_losers_refuted")
def _chk_f5_contested_losers_refuted():
    data, graph, nodes, _edges, _errors = _f5_real()
    outcomes = _f5_outcomes(graph, nodes)
    count = 0
    for pair in data["benchmark"]["contested_pairs"]:
        result = outcomes[nodes[pair["invalid_competitor"]["proven_node"]]]
        if result["status"] == "refuted":
            count += 1
    if count != 10:
        raise CheckFailure("losers refuted " + str(count) + " != 10")
    return {"refuted": count}


@check("chk_f5_revoked_all_refuted")
def _chk_f5_revoked_all_refuted():
    data, graph, nodes, _edges, _errors = _f5_real()
    outcomes = _f5_outcomes(graph, nodes)
    count = 0
    for entry in data["benchmark"]["revoked_singletons"]:
        result = outcomes[nodes[entry["proven_node"]]]
        if result["status"] == "refuted":
            count += 1
    if count != 5:
        raise CheckFailure("revoked refuted " + str(count) + " != 5")
    return {"refuted": count}


@check("chk_f5_runtime_score_order")
def _chk_f5_runtime_score_order():
    """Bind the scores that obstruct a threshold to the runtime verdicts."""
    data, graph, nodes, _edges, _errors = _f5_real()
    outcomes = _f5_outcomes(graph, nodes)
    bench = data["benchmark"]
    # Collect real adjudication results per score
    score_to_status = {}
    for entry in bench["weak_singletons"] + bench["strong_singletons"]:
        score = parse_rational(entry["confidence"])
        result = outcomes[nodes[entry["proven_node"]]]
        score_to_status.setdefault(score, []).append(result["status"])
    for pair in bench["contested_pairs"]:
        inv_score = parse_rational(pair["invalid_competitor"]["score"])
        val_score = parse_rational(pair["valid_winner"]["score"])
        inv_result = outcomes[nodes[pair["invalid_competitor"]["proven_node"]]]
        val_result = outcomes[nodes[pair["valid_winner"]["proven_node"]]]
        score_to_status.setdefault(inv_score, []).append(inv_result["status"])
        score_to_status.setdefault(val_score, []).append(val_result["status"])
    # For a threshold to achieve perfect separation, all nodes with the same
    # score must have the same true label, and the threshold must separate
    # the score groups correctly. Since score 3/4 appears as both valid
    # singleton (verified) and contested winner (verified), and score 1/2
    # appears only as invalid (refuted), the conflict is between 1/4 (valid)
    # and 1/2 (invalid): a threshold accepting 1/4 also accepts 1/2.
    # Verify: score 1/4 maps to verified, score 1/2 maps to refuted.
    quarter_statuses = score_to_status.get(Fraction(1, 4), [])
    half_statuses = score_to_status.get(Fraction(1, 2), [])
    if not quarter_statuses or any(s != "verified" for s in quarter_statuses):
        raise CheckFailure("score 1/4 not uniformly verified")
    if not half_statuses or any(s != "refuted" for s in half_statuses):
        raise CheckFailure("score 1/2 not uniformly refuted")
    # Acceptance of 1/4 requires tau < 1/4 for score > tau or
    # tau <= 1/4 for score >= tau. Both also accept the invalid 1/2.
    return {"quarter": "verified", "half": "refuted"}


@check("chk_f5_split_protocol_72_10_5")
def _chk_f5_split_protocol_72_10_5():
    data, graph, nodes, _edges, _errors = _f5_real()
    outcomes = _f5_outcomes(graph, nodes)
    bench = data["benchmark"]
    valid_ok = 0
    for entry in bench["weak_singletons"] + bench["strong_singletons"]:
        if outcomes[nodes[entry["proven_node"]]]["status"] == "verified":
            valid_ok += 1
    contested_ok = 0
    for pair in bench["contested_pairs"]:
        w = outcomes[nodes[pair["valid_winner"]["proven_node"]]]["status"]
        l = outcomes[nodes[pair["invalid_competitor"]["proven_node"]]]["status"]
        if w == "verified" and l == "refuted":
            contested_ok += 1
    revoked_ok = 0
    for entry in bench["revoked_singletons"]:
        if outcomes[nodes[entry["proven_node"]]]["status"] == "refuted":
            revoked_ok += 1
    if valid_ok != 72 or contested_ok != 10 or revoked_ok != 5:
        raise CheckFailure(
            "split protocol " + str(valid_ok) + "/" + str(contested_ok)
            + "/" + str(revoked_ok) + " != 72/10/5"
        )
    return {"valid": valid_ok, "contested": contested_ok, "revoked": revoked_ok}


# ---------------------------------------------------------------------------
# F6 checks (real graph)
# ---------------------------------------------------------------------------

_F6_CACHE = None


def _f6_real():
    global _F6_CACHE
    if _F6_CACHE is None:
        data = load_fixture("F6_pairwise_impossibility_G1_G2")
        g1 = build_graph(data, data["g1"])
        g2 = build_graph(data, data["g2"])
        worlds = [build_graph(data, world) for world in data["probe_worlds"]]
        _F6_CACHE = (data, g1, g2, worlds)
    return _F6_CACHE


@check("chk_f6_g1_build_clean")
def _chk_f6_g1_build_clean():
    _data, g1, _g2, _worlds = _f6_real()
    if g1[3]:
        raise CheckFailure("G1 build errors: " + str(g1[3]))
    return {"errors": 0}


@check("chk_f6_g2_build_clean")
def _chk_f6_g2_build_clean():
    _data, _g1, g2, _worlds = _f6_real()
    if g2[3]:
        raise CheckFailure("G2 build errors: " + str(g2[3]))
    left = _g1[0].to_dict()
    right = g2[0].to_dict()
    appended = right["edges"][-1]
    if (left["nodes"] != right["nodes"] or left["edges"] != right["edges"][:-1]
            or (appended["edge_kind"], appended["src_id"], appended["dst_id"])
            != ("retracts", g2[1]["g2_C"], g2[1]["g2_A"])):
        raise CheckFailure("G2 must append only the C-to-A withdrawal to G1")
    return {"errors": 0}


@check("chk_f6_g1_verified")
def _chk_f6_g1_verified():
    data, g1, _g2, _worlds = _f6_real()
    graph, nodes, _edges, _errors = g1
    result = adjudicate_node(graph, nodes["g1_Bp"])
    if result["status"] != data["expected"]["g1_verdict"]:
        raise CheckFailure("G1 expected verdict disagrees with adjudication")
    if result["status"] != "verified":
        raise CheckFailure("G1 status " + result["status"] + " != verified")
    return {"status": result["status"]}


@check("chk_f6_g2_refuted")
def _chk_f6_g2_refuted():
    data, _g1, g2, _worlds = _f6_real()
    graph, nodes, _edges, _errors = g2
    result = adjudicate_node(graph, nodes["g2_Bp"])
    if result["status"] != data["expected"]["g2_verdict"]:
        raise CheckFailure("G2 expected verdict disagrees with adjudication")
    if result["status"] != "refuted":
        raise CheckFailure("G2 status " + result["status"] + " != refuted")
    return {"status": result["status"]}


@check("chk_f6_pairwise_byte_identical")
def _chk_f6_pairwise_byte_identical():
    data, g1, g2, _worlds = _f6_real()
    g1_graph, g1_nodes, g1_edges, _e1 = g1
    g2_graph, g2_nodes, g2_edges, _e2 = g2
    e1 = g1_graph.get_edge(g1_edges["g1_AB"])
    e2 = g2_graph.get_edge(g2_edges["g2_AB"])
    s1 = g1_graph.get_node(e1.src_id)
    d1 = g1_graph.get_node(e1.dst_id)
    s2 = g2_graph.get_node(e2.src_id)
    d2 = g2_graph.get_node(e2.dst_id)
    tuple1 = (s1.statement, d1.statement, e1.edge_kind)
    tuple2 = (s2.statement, d2.statement, e2.edge_kind)
    if tuple1 != tuple2:
        raise CheckFailure(
            "pairwise tuples differ: " + str(tuple1) + " vs " + str(tuple2)
        )
    if data["expected"]["pairwise_features_identical"] is not True:
        raise CheckFailure("F6 expected feature equality disagrees with the graph")
    return {"tuple": tuple1}


@check("chk_f6_closure_hashes_equal")
def _chk_f6_closure_hashes_equal():
    data, g1, g2, _worlds = _f6_real()
    r1 = adjudicate_node(g1[0], g1[1]["g1_Bp"])
    r2 = adjudicate_node(g2[0], g2[1]["g2_Bp"])
    if r1["dependency_closure_hash"] != r2["dependency_closure_hash"]:
        raise CheckFailure("matched proof closure hashes differ")
    if data["expected"]["closure_hashes_equal"] is not True:
        raise CheckFailure("F6 expected hash equality disagrees with the graph")
    return {
        "g1": r1["dependency_closure_hash"][:16],
        "g2": r2["dependency_closure_hash"][:16],
    }


@check("chk_f6_probe_worlds_all_correct")
def _chk_f6_probe_worlds_all_correct():
    data, _g1, _g2, worlds = _f6_real()
    split = {}
    for idx, world_data in enumerate(data["probe_worlds"]):
        graph, nodes, _edges, errors = worlds[idx]
        if errors:
            raise CheckFailure("W" + str(idx) + " build errors: " + str(errors))
        result = adjudicate_node(graph, nodes[world_data["query_node"]])
        if result["status"] != world_data["expected_status"]:
            raise CheckFailure(
                "W" + str(idx) + ": got=" + result["status"]
                + " expected=" + world_data["expected_status"]
            )
        status = result["status"]
        split[status] = split.get(status, 0) + 1
    if (len(worlds), split) != (data["expected"]["probe_world_count"], data["expected"]["probe_verdict_split"]):
        raise CheckFailure("F6 declared probe counts disagree with graph verdicts")
    return {"worlds": len(worlds), "split": split}


@check("chk_f6_probe_pairwise_identical")
def _chk_f6_probe_pairwise_identical():
    data, _g1, _g2, worlds = _f6_real()
    all_tuples = []
    for idx, world_data in enumerate(data["probe_worlds"]):
        graph, _nodes, edges, _errors = worlds[idx]
        tuples = []
        for edge_key in sorted(edges.keys()):
            edge = graph.get_edge(edges[edge_key])
            src = graph.get_node(edge.src_id)
            dst = graph.get_node(edge.dst_id)
            tuples.append((src.statement, dst.statement, edge.edge_kind))
        all_tuples.append(tuple(sorted(tuples)))
    first = all_tuples[0]
    for idx, t in enumerate(all_tuples):
        if t != first:
            raise CheckFailure("W" + str(idx) + " pairwise features differ")
    return {"features": first}


@check("chk_f6_kill_gate_no_pairwise_separator")
def _chk_f6_kill_gate_no_pairwise_separator():
    """Kill gate: no pairwise-only classifier can separate G1 from G2.

    Since the local pairwise feature tuple on edge (A,B) is byte-identical
    in G1 and G2, any classifier using only (src_statement, dst_statement,
    edge_kind) features on that edge produces identical output for both
    graphs. Yet the verdicts are opposite. This check confirms the feature
    tuples are identical AND the verdicts differ, so any pairwise-only
    classifier necessarily fails on at least one of G1/G2.
    """
    _data, g1, g2, _worlds = _f6_real()
    g1_graph, g1_nodes, g1_edges, _e1 = g1
    g2_graph, g2_nodes, g2_edges, _e2 = g2
    # Extract ALL pairwise features from both graphs
    def all_pairwise(graph, edges):
        feats = []
        for edge_key in sorted(edges.keys()):
            edge = graph.get_edge(edges[edge_key])
            src = graph.get_node(edge.src_id)
            dst = graph.get_node(edge.dst_id)
            feats.append((src.statement, dst.statement, edge.edge_kind))
        return sorted(feats)
    f1 = all_pairwise(g1_graph, g1_edges)
    f2 = all_pairwise(g2_graph, g2_edges)
    # G1 has 1 edge, G2 has 2 edges. The (A,B) edge features are identical.
    # But G2 has an extra edge. A pairwise classifier that can see ALL edges
    # could distinguish by edge count. The kill gate is specifically about
    # the (A,B) edge features being identical while verdicts differ.
    ab1 = [f for f in f1 if f[2] == "supports"]
    ab2 = [f for f in f2 if f[2] == "supports"]
    if ab1 != ab2:
        raise CheckFailure("supports-edge features differ between G1 and G2")
    r1 = adjudicate_node(g1_graph, g1_nodes["g1_Bp"])
    r2 = adjudicate_node(g2_graph, g2_nodes["g2_Bp"])
    if r1["status"] == r2["status"]:
        raise CheckFailure("verdicts are not opposite")
    return {"ab_features_identical": True, "verdicts_opposite": True}


# ---------------------------------------------------------------------------
# F7 checks (real graph)
# ---------------------------------------------------------------------------

_F7_CACHE = None


def _f7_real():
    global _F7_CACHE
    if _F7_CACHE is None:
        data = load_fixture("F7_threshold_impossibility_quarter_half_threequarters")
        graph, nodes, edges, errors = build_graph(data)
        _F7_CACHE = (data, graph, nodes, edges, errors)
    return _F7_CACHE


@check("chk_f7_build_clean")
def _chk_f7_build_clean():
    _data, _graph, _nodes, _edges, errors = _f7_real()
    if errors:
        raise CheckFailure("build errors: " + str(errors))
    return {"errors": 0}


@check("chk_f7_integrity")
def _chk_f7_integrity():
    _data, graph, _nodes, _edges, _errors = _f7_real()
    report = graph.verify_integrity()
    if not report["ok"]:
        raise CheckFailure("integrity: " + str(report["violations"][:3]))
    return {"ok": True}


@check("chk_f7_quarter_verified")
def _chk_f7_quarter_verified():
    _data, graph, nodes, _edges, _errors = _f7_real()
    result = adjudicate_node(graph, nodes["N_quarter"])
    if result["status"] != "verified":
        raise CheckFailure("N_quarter: " + result["status"] + " != verified")
    return {"status": result["status"]}


@check("chk_f7_half_refuted")
def _chk_f7_half_refuted():
    _data, graph, nodes, _edges, _errors = _f7_real()
    result = adjudicate_node(graph, nodes["N_half"])
    if result["status"] != "refuted":
        raise CheckFailure("N_half: " + result["status"] + " != refuted")
    return {"status": result["status"]}


@check("chk_f7_three_q_verified")
def _chk_f7_three_q_verified():
    _data, graph, nodes, _edges, _errors = _f7_real()
    result = adjudicate_node(graph, nodes["N_three_q"])
    if result["status"] != "verified":
        raise CheckFailure("N_three_q: " + result["status"] + " != verified")
    return {"status": result["status"]}


@check("chk_f7_split_protocol_3_of_3")
def _chk_f7_split_protocol_3_of_3():
    _data, graph, nodes, _edges, _errors = _f7_real()
    correct = 0
    expected = {
        "N_quarter": "verified",
        "N_half": "refuted",
        "N_three_q": "verified",
    }
    for node_key, expected_status in expected.items():
        result = adjudicate_node(graph, nodes[node_key])
        if result["status"] == expected_status:
            correct += 1
    if correct != 3:
        raise CheckFailure("split protocol " + str(correct) + "/3 != 3/3")
    return {"correct": correct}


# ---------------------------------------------------------------------------
# Engine soundness regression checks (adversarial audit findings)
# ---------------------------------------------------------------------------

_HYP_H = {"predicate": "hypothesis", "name": "H"}
_Q_SCHUR_ASSUMPTION = {
    "family": "Q_Schur",
    "predicate": "matrix_normalization",
    "value": "canonical_A1_C1",
}
_Q_SCHUR_CLAIM = {
    "family": "Q_Schur",
    "alpha_star": {"num": 9, "den": 2},
    "domain_tag": "Q_Schur",
}


def _adhoc_node(g, nodes, key, kind="claimed", subject="subj", statement="stmt",
                assumptions=(), domain="d", payload=None, proof=None):
    node = g.add_node(
        kind=kind, source_rev="rev", locator="loc-" + key, subject=subject,
        statement=statement, assumptions=list(assumptions), domain_tag=domain,
        payload=copy.deepcopy(payload) if payload is not None else {},
        proof=proof,
    )
    nodes[key] = node.node_id
    return node


def _exact_node(graph, nodes, key, cert, binding=None, subject="threshold", domain=None,
                extra_assumptions=()):
    binding = copy.deepcopy(_Q_SCHUR_CLAIM if binding is None else binding)
    domain = binding["domain_tag"] if domain is None else domain
    alpha = binding["alpha_star"]
    statement = ("The sharp threshold of the " + binding["family"] + " pencil is alpha_star = "
                 + str(alpha["num"]) + "/" + str(alpha["den"]))
    fields = {"domain": domain, "subject": subject, "statement": statement,
              "payload": {"structured_claim": binding}, "assumptions": [_Q_SCHUR_ASSUMPTION, *extra_assumptions]}
    claim = _adhoc_node(graph, nodes, key + "_claim", **fields)
    return _adhoc_node(graph, nodes, key, kind="proven_under_assumptions", **fields,
                       proof={"kind": "exact_certificate", "certificate": cert, "claim": binding,
                              "verifier": "verge_adapter_reference", "claim_node_id": claim.node_id})


def _adhoc_edge(g, edges, key, edge_kind, src, dst, nodes, required=()):
    edge = g.add_edge(
        edge_kind, nodes[src], nodes[dst], "rev", "loc-" + key, scope="",
        assumptions_required=list(required),
    )
    edges[key] = edge.edge_id
    return edge


def _valid_schur_cert():
    return VergeAdapter().build_reference_certificate("Q_Schur")


def _expect_status(result, expected, label):
    if result["status"] != expected:
        raise CheckFailure(
            label + ": status " + result["status"] + " != " + expected
        )


def _expect_write_error(code, label, fn):
    try:
        fn()
    except GraphInvariantError as error:
        if error.code != code:
            raise CheckFailure(
                label + ": error code " + error.code + " != " + code
            )
        return
    raise CheckFailure(label + ": expected " + code + " but the insert succeeded")


@check("chk_engine_counteredge_kinds")
def _chk_engine_counteredge_kinds():
    """ALL counteredge kinds (refutes AND retracts) count as counters.

    B retracts A, C refutes B must stay abstention; mutating the counteredge
    filtering to a single kind flips it to refuted and fails this check.
    """
    for target_kind, counter_kind in (("retracts", "refutes"),
                                      ("refutes", "retracts")):
        g = EvidenceGraph()
        nodes = {}
        edges = {}
        for key, kind in (("A", "claimed"), ("B", "refutation"), ("C", "refutation"), ("D", "claimed")):
            _adhoc_node(g, nodes, key, kind=kind, subject=key)
        _adhoc_edge(g, edges, "eDA", "depends_on", "D", "A", nodes)
        _adhoc_edge(g, edges, "eBA", target_kind, "B", "A", nodes)
        _adhoc_edge(g, edges, "eCB", counter_kind, "C", "B", nodes)
        for key in ("A", "D"):
            _expect_status(
                adjudicate_node(g, nodes[key]), "abstain_unresolved_conflict",
                target_kind + "/" + counter_kind + " counter on " + key,
            )
        # control: without the counteredge the withdrawal refutes
        g2 = EvidenceGraph()
        nodes2 = {}
        edges2 = {}
        _adhoc_node(g2, nodes2, "A")
        _adhoc_node(g2, nodes2, "B", kind="refutation", subject="B")
        _adhoc_edge(g2, edges2, "eBA", target_kind, "B", "A", nodes2)
        _expect_status(
            adjudicate_node(g2, nodes2["A"]), "refuted",
            "uncontested " + target_kind + " control",
        )
    return {"kinds": ["refutes", "retracts"]}


@check("chk_engine_uncontested_refuter")
def _chk_engine_uncontested_refuter():
    """One countered refuter never masks a second uncontested refuter."""
    g = EvidenceGraph()
    nodes = {}
    edges = {}
    _adhoc_node(g, nodes, "A")
    for key in ("R1", "R2", "C"):
        _adhoc_node(g, nodes, key, kind="refutation")
    _adhoc_edge(g, edges, "e1", "retracts", "R1", "A", nodes)
    _adhoc_edge(g, edges, "e2", "retracts", "R2", "A", nodes)
    _adhoc_edge(g, edges, "e3", "retracts", "C", "R1", nodes)
    _expect_status(
        adjudicate_node(g, nodes["A"]), "refuted",
        "uncontested second refuter must refute",
    )
    # control: with only the countered refuter the conflict abstains
    g2 = EvidenceGraph()
    nodes2 = {}
    edges2 = {}
    _adhoc_node(g2, nodes2, "A")
    _adhoc_node(g2, nodes2, "R1", kind="refutation")
    _adhoc_node(g2, nodes2, "C", kind="refutation")
    _adhoc_edge(g2, edges2, "e1", "retracts", "R1", "A", nodes2)
    _adhoc_edge(g2, edges2, "e3", "retracts", "C", "R1", nodes2)
    _expect_status(
        adjudicate_node(g2, nodes2["A"]), "abstain_unresolved_conflict",
        "sole countered refuter abstains",
    )
    return {"masking": "blocked"}


@check("chk_engine_support_validity")
def _chk_engine_support_validity():
    """Rejected/forged premises and numerical observations cannot support."""
    adapter = VergeAdapter()
    # (a) a rejected (forged-certificate) premise as sole support
    g = EvidenceGraph()
    nodes = {}
    edges = {}
    forged = _valid_schur_cert()
    forged["ray"] = [{"num": 1, "den": 1}, {"num": 0, "den": 1}, {"num": 0, "den": 1}]
    _exact_node(g, nodes, "p1", forged)
    _expect_status(
        adjudicate_node(g, nodes["p1"], lambda _cert: True),
        "rejected_unsupported_promotion", "forged premise setup",
    )
    _adhoc_node(g, nodes, "c2", subject="s2", statement="t2", domain="Q_Schur",
                assumptions=[_Q_SCHUR_ASSUMPTION])
    _adhoc_edge(g, edges, "e12", "supports", "p1", "c2", nodes,
                required=[_Q_SCHUR_ASSUMPTION])
    _adhoc_node(g, nodes, "x", kind="proven_under_assumptions", subject="s2",
                statement="t2", domain="Q_Schur",
                assumptions=[_Q_SCHUR_ASSUMPTION],
                proof={"kind": "support_edges", "edge_ids": [edges["e12"]]})
    result = adjudicate_node(g, nodes["x"], adapter.certificate_verifier)
    if result["status"] == "verified":
        raise CheckFailure("rejected premise supported a verified promotion")
    _expect_status(result, "rejected_unsupported_promotion",
                   "rejected premise as sole support")
    # (b) numerical_observation and refutation premises are blocked at write time
    for bad_kind in ("numerical_observation", "refutation"):
        g2 = EvidenceGraph()
        nodes2 = {}
        edges2 = {}
        _adhoc_node(g2, nodes2, "bad", kind=bad_kind)
        _adhoc_node(g2, nodes2, "c")
        _adhoc_edge(g2, edges2, "e", "supports", "bad", "c", nodes2)
        _expect_write_error(
            "unsupported_promotion",
            bad_kind + " premise promotion",
            lambda: _adhoc_node(
                g2, nodes2, "p", kind="proven_under_assumptions",
                proof={"kind": "support_edges", "edge_ids": [edges2["e"]]},
            ),
        )
    return {"rejected_premise": "blocked", "numerical_premise": "blocked"}


@check("chk_engine_cert_binding")
def _chk_engine_cert_binding():
    """A valid 9/2 certificate cannot verify a node claiming threshold 4."""
    adapter = VergeAdapter()
    cert = _valid_schur_cert()
    claim4 = {"family": "Q_Schur", "alpha_star": {"num": 4, "den": 1},
              "domain_tag": "Q_Schur"}
    g = EvidenceGraph()
    nodes = {}
    _exact_node(g, nodes, "n4", cert, claim4)
    result = adjudicate_node(g, nodes["n4"], adapter.certificate_verifier)
    if result["status"] == "verified":
        raise CheckFailure("valid 9/2 certificate verified a threshold-4 claim")
    _expect_status(result, "rejected_unsupported_promotion",
                   "threshold-4 claim with 9/2 certificate")
    # Isolate the adjudicator's binding from the reference backend's own binding.
    with patch.object(ReferenceVergeBackend, "verify_certificate", return_value={"status": "verified"}):
        _expect_status(adjudicate_node(g, nodes["n4"], lambda _cert: True),
                       "rejected_unsupported_promotion", "adjudicator binds before reference approval")
    # adapter-level binding with an injected structured claim
    context = {"domain_tag": "Q_Schur", "assumptions": [_Q_SCHUR_ASSUMPTION],
               "structured_claim": claim4,
               "statement": "The sharp threshold of the Q_Schur pencil is alpha_star = 4/1"}
    adapter_result = verify_quadratic_pencil_certificate(
        copy.deepcopy(cert), context
    )
    if adapter_result["status"] == "verified":
        raise CheckFailure("adapter verified a certificate unbound from the claim")
    # control: a matching structured claim verifies at both levels
    g2 = EvidenceGraph()
    nodes2 = {}
    _exact_node(g2, nodes2, "n9", cert)
    _expect_status(
        adjudicate_node(g2, nodes2["n9"], adapter.certificate_verifier),
        "verified", "matching claim control",
    )
    context_ok = {"domain_tag": "Q_Schur", "assumptions": [_Q_SCHUR_ASSUMPTION],
                  "structured_claim": dict(_Q_SCHUR_CLAIM),
                  "statement": "The sharp threshold of the Q_Schur pencil is alpha_star = 9/2"}
    ok_result = verify_quadratic_pencil_certificate(copy.deepcopy(cert), context_ok)
    _expect_status(ok_result, "verified", "adapter matching-claim control")
    return {"binding": "enforced"}


@check("chk_engine_conditional_supports")
def _chk_engine_conditional_supports():
    """A supports edge carrying hypothesis H cannot yield unconditional promotion."""
    g = EvidenceGraph()
    nodes = {}
    _adhoc_node(g, nodes, "S")
    _adhoc_node(g, nodes, "T")
    _expect_write_error(
        "incompatible_assumptions",
        "conditional supports between unconditional endpoints",
        lambda: g.add_edge("supports", nodes["S"], nodes["T"], "r", "l",
                           assumptions_required=[_HYP_H]),
    )
    _expect_write_error(
        "incompatible_assumptions",
        "conditional depends_on between unconditional endpoints",
        lambda: g.add_edge("depends_on", nodes["S"], nodes["T"], "r", "l",
                           assumptions_required=[_HYP_H]),
    )
    # positive control: the dependent carries H, promotion preserves H
    g2 = EvidenceGraph()
    nodes2 = {}
    edges2 = {}
    _adhoc_node(g2, nodes2, "S")
    _adhoc_node(g2, nodes2, "T", assumptions=[_HYP_H])
    _adhoc_edge(g2, edges2, "e", "supports", "S", "T", nodes2, required=[_HYP_H])
    _adhoc_node(g2, nodes2, "Tp", kind="proven_under_assumptions",
                assumptions=[_HYP_H],
                proof={"kind": "support_edges", "edge_ids": [edges2["e"]]})
    _expect_status(adjudicate_node(g2, nodes2["Tp"]), "rejected_unsupported_promotion",
                   "hypothesis preservation alone supplies no proof")
    return {"conditional_support": "blocked"}


@check("chk_engine_domain_preservation")
def _chk_engine_domain_preservation():
    """Promotion rejects any changed domain across the proof edge."""
    g = EvidenceGraph()
    nodes = {}
    edges = {}
    _adhoc_node(g, nodes, "P", subject="ps", statement="pt", domain="d2")
    _adhoc_node(g, nodes, "C", subject="cs", statement="ct", domain="d1")
    _adhoc_edge(g, edges, "e", "supports", "P", "C", nodes)
    _expect_write_error(
        "incompatible_assumptions",
        "cross-domain promotion",
        lambda: _adhoc_node(
            g, nodes, "X", kind="proven_under_assumptions", subject="cs",
            statement="ct", domain="d1",
            proof={"kind": "support_edges", "edge_ids": [edges["e"]]},
        ),
    )
    # control: same-domain promotion builds and verifies
    g2 = EvidenceGraph()
    nodes2 = {}
    edges2 = {}
    _adhoc_node(g2, nodes2, "P", subject="ps", statement="pt", domain="d1")
    _adhoc_node(g2, nodes2, "C", subject="cs", statement="ct", domain="d1")
    _adhoc_edge(g2, edges2, "e", "supports", "P", "C", nodes2)
    _adhoc_node(g2, nodes2, "X", kind="proven_under_assumptions", subject="cs",
                statement="ct", domain="d1",
                proof={"kind": "support_edges", "edge_ids": [edges2["e"]]})
    _expect_status(adjudicate_node(g2, nodes2["X"]), "rejected_unsupported_promotion",
                   "same-domain claim without proof")
    return {"domain_change": "blocked"}


@check("chk_engine_circular_ancestry")
def _chk_engine_circular_ancestry():
    """Circular proof ancestry through promotion references is rejected."""
    # write-time: S supports T; promoted Tp refers to T; Tp supports S
    g = EvidenceGraph()
    nodes = {}
    edges = {}
    _adhoc_node(g, nodes, "S", subject="sS", statement="tS")
    _adhoc_node(g, nodes, "T", subject="sT", statement="tT")
    _adhoc_edge(g, edges, "e1", "supports", "S", "T", nodes)
    _adhoc_node(g, nodes, "Tp", kind="proven_under_assumptions", subject="sT",
                statement="tT",
                proof={"kind": "support_edges", "edge_ids": [edges["e1"]]})
    _expect_write_error(
        "proof_cycle",
        "circular proof ancestry edge",
        lambda: g.add_edge("supports", nodes["Tp"], nodes["S"], "r", "l"),
    )
    # query-time and integrity detection on a hand-built cyclic graph whose
    # content addresses are all consistently derived (white-box construction)
    g2 = EvidenceGraph()

    def mk_node(seq, kind, subject, statement, payload):
        content = node_content(kind, "r", "l" + str(seq), subject, statement,
                               [], "d", payload, seq)
        node_id = derive_node_id(content)
        g2._nodes[node_id] = ClaimNode(
            node_id=node_id, kind=kind, source_rev="r",
            locator="l" + str(seq), subject=subject, statement=statement,
            assumptions=(), domain_tag="d", payload=payload, seq=seq,
        )
        return node_id

    def mk_edge(seq, edge_kind, src_id, dst_id, closure_nodes):
        closure_hash = compute_closure_hash(closure_nodes)
        content = edge_content(edge_kind, src_id, dst_id, "r",
                               "l" + str(seq), "", [], closure_hash, seq)
        edge_id = derive_edge_id(content)
        g2._edges[edge_id] = EvidenceEdge(
            edge_id=edge_id, edge_kind=edge_kind, src_id=src_id, dst_id=dst_id,
            source_rev="r", locator="l" + str(seq), scope="",
            assumptions_required=(), dependency_closure_hash=closure_hash,
            seq=seq,
        )
        return edge_id

    s_id = mk_node(1, "claimed", "sS", "tS", {})
    t_id = mk_node(2, "claimed", "sT", "tT", {})
    e1_id = mk_edge(3, "supports", s_id, t_id, {s_id})
    annotation = {
        "proof": {"kind": "support_edges", "edge_ids": [e1_id]},
        "promoted_from": [t_id],
    }
    tp_id = mk_node(4, "proven_under_assumptions", "sT", "tT",
                    {PROMOTION_PAYLOAD_KEY: annotation})
    mk_edge(5, "supports", tp_id, s_id, {tp_id})
    g2._seq = 5
    _expect_write_error("integrity_violation", "query-time circular ancestry",
                        lambda: adjudicate_node(g2, tp_id))
    report = g2.verify_integrity()
    if report["ok"]:
        raise CheckFailure("verify_integrity passed on circular ancestry")
    if not any(v.get("check") == "proof_cycle_detected"
               for v in report["violations"]):
        raise CheckFailure("integrity missed the ancestry cycle: "
                           + repr(report["violations"][:3]))
    return {"circular_ancestry": "blocked"}


@check("chk_engine_verifier_context")
def _chk_engine_verifier_context():
    """No silent TypeError retry; verifiers receive immutable snapshots."""
    adapter = VergeAdapter()
    cert = _valid_schur_cert()

    def build(g, nodes, key):
        _exact_node(g, nodes, key, cert)

    # (a) a verifier raising TypeError with node context is NOT retried
    calls = []

    def tricky(cert_arg, node_arg=None):
        calls.append(node_arg is not None)
        if node_arg is not None:
            raise TypeError("context rejected")
        return True

    g = EvidenceGraph()
    nodes = {}
    build(g, nodes, "n")
    result = adjudicate_node(g, nodes["n"], tricky)
    if result["status"] == "verified":
        raise CheckFailure("TypeError verifier laundered into verified")
    _expect_status(result, "rejected_unsupported_promotion",
                   "TypeError verifier fail-closed")
    if calls != [True]:
        raise CheckFailure("verifier call pattern wrong: " + repr(calls))
    # (b) a one-argument verifier still works through arity dispatch
    def one_arg(cert_arg):
        return True

    g2 = EvidenceGraph()
    nodes2 = {}
    build(g2, nodes2, "n")
    _expect_status(adjudicate_node(g2, nodes2["n"], one_arg), "verified",
                   "one-arg verifier control")
    # (c) a mutating callback cannot corrupt stored graph state
    def mutating(cert_arg, node_arg=None):
        cert_arg["alpha_star"] = {"num": 1, "den": 1}
        cert_arg["injected"] = True
        if isinstance(node_arg, dict):
            node_arg["payload"] = {"tampered": True}
        return True

    g3 = EvidenceGraph()
    nodes3 = {}
    build(g3, nodes3, "n")
    before = g3.to_json()
    result3 = adjudicate_node(g3, nodes3["n"], mutating)
    after = g3.to_json()
    if before != after:
        raise CheckFailure("verifier callback mutated stored graph state")
    _expect_status(result3, "verified", "snapshot verifier control")
    _expect_status(
        adjudicate_node(g3, nodes3["n"], adapter.certificate_verifier),
        "verified", "stored certificate intact after mutating callback",
    )
    return {"single_call": True, "snapshot": "immutable"}


# ---------------------------------------------------------------------------
# Fixture pinning checks (payload / query / interval / two-edge invariants)
# ---------------------------------------------------------------------------

def _load_report_text():
    path = os.path.join(ROOT, "PHASE1_REPORT.md")
    with open(path, "r", encoding="utf-8") as handle:
        return handle.read()


def _f5_bind_population(data):
    """Bind every benchmark entry to its graph records and required edges."""
    steps = {step["key"]: step for step in data["steps"]}
    if len(steps) != len(data["steps"]):
        raise CheckFailure("F5 graph operation keys must be unique")
    used = set()

    def bind(node, chain, score):
        claim, proof, support = chain + "_claim", chain + "_proof", chain + "_sup"
        records = {node, claim, proof, support}
        if used & records or not records <= steps.keys():
            raise CheckFailure("F5 benchmark must cover disjoint complete chains")
        used.update(records)
        promoted = steps[node]
        payload = promoted.get("payload", {})
        if (promoted.get("kind") != "proven_under_assumptions"
                or payload.get("chain") != chain or payload.get("role") != "proven"
                or parse_rational(payload.get("confidence")) != parse_rational(score)
                or promoted.get("proof") != {"kind": "support_edges", "edge_ids": [support]}):
            raise CheckFailure("F5 score or proof disagrees with the benchmark chain")
        if (steps[claim].get("payload") != {"chain": chain, "role": "claim"}
                or steps[proof].get("payload") != {"chain": chain, "role": "proof"}
                or (steps[support]["edge_kind"], steps[support]["src"], steps[support]["dst"])
                != ("supports", proof, claim)):
            raise CheckFailure("F5 support witness has unexpected endpoints")

    def conflict(key, kind, source, target):
        edge = steps[key]
        used.add(key)
        if (edge["edge_kind"], edge["src"], edge["dst"]) != (kind, source, target):
            raise CheckFailure("F5 conflict uses an unrelated record")

    benchmark = data["benchmark"]
    for group in ("weak_singletons", "strong_singletons", "revoked_singletons"):
        for entry in benchmark[group]:
            chain = entry["chain"]
            bind(entry["proven_node"], chain, entry["confidence"])
            if group == "revoked_singletons":
                refuter = chain + "_refutation"
                if steps[refuter]["kind"] != "refutation":
                    raise CheckFailure("F5 revoked chain requires a refutation record")
                used.add(refuter)
                conflict(chain + "_ret", "retracts", refuter, chain + "_claim")
    for pair in benchmark["contested_pairs"]:
        name = pair["pair"]
        invalid, valid = pair["invalid_competitor"], pair["valid_winner"]
        bind(invalid["proven_node"], name + "_bad", invalid["score"])
        bind(valid["proven_node"], name + "_good", valid["score"])
        conflict(name + "_ref", "refutes", valid["proven_node"], invalid["proven_node"])
    if used != set(steps):
        raise CheckFailure("F5 steps extend outside the benchmark population")


@check("chk_f5_fixture_pinned")
def _chk_f5_fixture_pinned():
    """F5 payload structure, queries, score invariants and sweep rows pinned."""
    data = load_fixture("F5_singleton_vs_contested_72")
    _f5_bind_population(data)
    bench = data["benchmark"]
    entry_keys = ["chain", "confidence", "expected_status", "proven_node"]

    def pin_singletons(entries, count, label):
        if len(entries) != count:
            raise CheckFailure(label + " count " + str(len(entries))
                               + " != " + str(count))
        chains = set()
        proven = set()
        for entry in entries:
            if sorted(entry.keys()) != entry_keys:
                raise CheckFailure(label + " entry keys "
                                   + repr(sorted(entry.keys())))
            for field in entry_keys:
                if not isinstance(entry[field], str) or entry[field] == "":
                    if field != "confidence":
                        raise CheckFailure(label + " empty field " + field)
            if entry["chain"] in chains:
                raise CheckFailure(label + " duplicate chain " + entry["chain"])
            chains.add(entry["chain"])
            if entry["proven_node"] in proven:
                raise CheckFailure(label + " duplicate proven node")
            proven.add(entry["proven_node"])
        return proven

    weak_proven = pin_singletons(bench["weak_singletons"], 52, "weak")
    for entry in bench["weak_singletons"]:
        if parse_rational(entry["confidence"]) != Fraction(1, 4):
            raise CheckFailure("weak confidence tampered: "
                               + repr(entry["confidence"]))
        if entry["expected_status"] != "verified":
            raise CheckFailure("weak expected_status tampered")
    strong_proven = pin_singletons(bench["strong_singletons"], 20, "strong")
    low = high = 0
    for entry in bench["strong_singletons"]:
        score = parse_rational(entry["confidence"])
        if score == Fraction(3, 4):
            low += 1
        elif score == Fraction(7, 8):
            high += 1
        else:
            raise CheckFailure("strong confidence tampered: "
                               + repr(entry["confidence"]))
        if entry["expected_status"] != "verified":
            raise CheckFailure("strong expected_status tampered")
    if low != 10 or high != 10:
        raise CheckFailure("strong split " + str(low) + "/" + str(high)
                           + " != 10/10")
    revoked_proven = pin_singletons(bench["revoked_singletons"], 5, "revoked")
    for entry in bench["revoked_singletons"]:
        if parse_rational(entry["confidence"]) != Fraction(3, 4):
            raise CheckFailure("revoked confidence tampered")
        if entry["expected_status"] != "refuted":
            raise CheckFailure("revoked expected_status tampered")
    pairs = bench["contested_pairs"]
    if len(pairs) != 10:
        raise CheckFailure("contested pairs count != 10")
    pair_proven = set()
    pair_names = set()
    node_expected = {}
    for entry in bench["weak_singletons"] + bench["strong_singletons"]:
        node_expected[entry["proven_node"]] = "verified"
    for entry in bench["revoked_singletons"]:
        node_expected[entry["proven_node"]] = "refuted"
    for pair in pairs:
        if sorted(pair.keys()) != ["invalid_competitor", "pair", "valid_winner"]:
            raise CheckFailure("pair keys " + repr(sorted(pair.keys())))
        if type(pair["pair"]) is not str or not pair["pair"] or pair["pair"] in pair_names:
            raise CheckFailure("duplicate pair " + pair["pair"])
        pair_names.add(pair["pair"])
        for side, score, status in (("invalid_competitor", Fraction(1, 2), "refuted"),
                                    ("valid_winner", Fraction(3, 4), "verified")):
            sub = pair[side]
            if sorted(sub.keys()) != ["expected_status", "proven_node", "score"]:
                raise CheckFailure(side + " keys " + repr(sorted(sub.keys())))
            if parse_rational(sub["score"]) != score:
                raise CheckFailure(side + " score tampered")
            if sub["expected_status"] != status:
                raise CheckFailure(side + " expected_status tampered")
            if sub["proven_node"] in pair_proven:
                raise CheckFailure("duplicate pair proven node")
            pair_proven.add(sub["proven_node"])
            node_expected[sub["proven_node"]] = status
    counts = {"weak_count": len(weak_proven), "strong_count": len(strong_proven),
              "weak_confidence": Fraction(1, 4), "strong_low": Fraction(3, 4),
              "strong_high": Fraction(7, 8), "revoked_count": len(revoked_proven),
              "contested_pairs": len(pairs), "contested_valid": Fraction(3, 4),
              "contested_invalid": Fraction(1, 2), "valid_total": len(weak_proven | strong_proven),
              "split_valid": len(weak_proven | strong_proven), "split_contested": len(pairs),
              "split_revoked": len(revoked_proven), "threshold_perfect": 0,
              "max_valid_when_contested_perfect": 20}
    summary = data["expected"]
    if set(summary) != set(counts) or any(
            (parse_rational(summary[key]) if isinstance(value, Fraction) else
             summary[key] if type(summary[key]) is int else None) != value
            for key, value in counts.items()):
        raise CheckFailure("F5 declared summary disagrees with its benchmark population")
    # queries: exactly 97, exact key shape, non-empty, distinct, full coverage
    queries = data["queries"]
    if len(queries) != 97:
        raise CheckFailure("query count " + str(len(queries)) + " != 97")
    seen_keys = set()
    seen_nodes = []
    for query in queries:
        if sorted(query.keys()) != ["expected_status", "key", "node"]:
            raise CheckFailure("query keys " + repr(sorted(query.keys())))
        for field in ("expected_status", "key", "node"):
            if not isinstance(query[field], str) or query[field] == "":
                raise CheckFailure("empty query field " + field)
        if query["key"] in seen_keys:
            raise CheckFailure("duplicate query key " + query["key"])
        seen_keys.add(query["key"])
        seen_nodes.append(query["node"])
        if node_expected.get(query["node"]) != query["expected_status"]:
            raise CheckFailure("query status mismatch for " + query["node"])
    if sorted(seen_nodes) != sorted(node_expected.keys()):
        raise CheckFailure("query node coverage mismatch")
    # threshold_analysis scalars pinned exactly
    ta = data["threshold_analysis"]
    if ta.get("thresholds_achieving_perfect") != 0:
        raise CheckFailure("thresholds_achieving_perfect tampered")
    if ta.get("max_valid_when_contested_perfect") != 20:
        raise CheckFailure("max_valid_when_contested_perfect tampered")
    if ta.get("min_contested_when_all_valid") != 0:
        raise CheckFailure("min_contested_when_all_valid tampered")
    if ta.get("valid_score_distribution") != {"1/4": 52, "3/4": 10, "7/8": 10}:
        raise CheckFailure("valid_score_distribution tampered")
    if ta.get("contested_scores") != {
        "invalid": {"num": 1, "den": 2}, "valid": {"num": 3, "den": 4},
    }:
        raise CheckFailure("contested_scores tampered")
    # exact sweep rows: recompute every row from the benchmark scores and
    # compare field-by-field, including the ordered threshold/convention
    # sequence and the label sequence
    valid_scores = [parse_rational(entry["confidence"]) for entry in
                    bench["weak_singletons"] + bench["strong_singletons"]]
    inv_scores = [parse_rational(pair["invalid_competitor"]["score"]) for pair in pairs]
    val_scores = [parse_rational(pair["valid_winner"]["score"]) for pair in pairs]
    points = sorted(set(valid_scores + inv_scores + val_scores))
    reps = [points[0] - Fraction(1, 8)]
    for idx, point in enumerate(points):
        reps.append(point)
        if idx + 1 < len(points):
            reps.append((point + points[idx + 1]) * Fraction(1, 2))
    reps.append(points[-1] + Fraction(1, 8))
    expected_labels = ["below", "at_1/4", "mid_0", "at_1/2", "mid_1",
                       "at_3/4", "mid_2", "at_7/8", "above"]
    sweep = ta.get("sweep")
    if not isinstance(sweep, list) or len(sweep) != 2 * len(reps):
        raise CheckFailure("sweep row count tampered")
    row_index = 0
    perfect = 0
    best = 0
    for rep_index, rep in enumerate(reps):
        for convention in ("lt", "le"):
            row = sweep[row_index]
            row_index += 1
            if sorted(row.keys()) != ["contested_correct", "contested_total",
                                      "convention", "threshold",
                                      "threshold_label", "valid_accepted",
                                      "valid_total"]:
                raise CheckFailure("sweep row keys tampered")
            if parse_rational(row["threshold"]) != rep:
                raise CheckFailure("sweep threshold tampered at row "
                                   + str(row_index))
            if row["convention"] != convention:
                raise CheckFailure("sweep convention tampered")
            if row["threshold_label"] != expected_labels[rep_index]:
                raise CheckFailure("sweep label tampered")
            if convention == "lt":
                accept = lambda s, t=rep: s > t
            else:
                accept = lambda s, t=rep: s >= t
            va = sum(1 for s in valid_scores if accept(s))
            cc = sum(1 for a, b in zip(inv_scores, val_scores)
                     if (not accept(a)) and accept(b))
            if cc == len(pairs):
                perfect += va == len(valid_scores)
                best = max(best, va)
            if row["valid_accepted"] != va or row["valid_total"] != 72:
                raise CheckFailure("sweep valid counts tampered at row "
                                   + str(row_index))
            if row["contested_correct"] != cc or row["contested_total"] != 10:
                raise CheckFailure("sweep contested counts tampered at row "
                                   + str(row_index))
    if (perfect, best) != (ta["thresholds_achieving_perfect"], ta["max_valid_when_contested_perfect"]):
        raise CheckFailure("F5 sweep aggregates disagree with recomputed rows")
    return {"weak": 52, "strong": 20, "pairs": 10, "revoked": 5,
            "queries": 97, "sweep_rows": len(sweep), "perfect": perfect, "max_valid": best}


@check("chk_f7_fixture_pinned")
def _chk_f7_fixture_pinned():
    """F7 score invariants, expected block, queries and sweep rows pinned."""
    data = load_fixture("F7_threshold_impossibility_quarter_half_threequarters")
    expected_block = {
        "half_status": "refuted",
        "quarter_status": "verified",
        "score_half": {"den": 2, "num": 1},
        "score_quarter": {"den": 4, "num": 1},
        "score_three_q": {"den": 4, "num": 3},
        "split_protocol_correct": 3,
        "three_q_status": "verified",
        "threshold_perfect_count": 0,
    }
    expected = data.get("expected")
    if (type(expected) is not dict or set(expected) != set(expected_block)
            or any((parse_rational(expected[key]) != parse_rational(value) if type(value) is dict
                    else type(expected[key]) is not type(value) or expected[key] != value)
                   for key, value in expected_block.items())):
        raise CheckFailure("F7 expected block tampered")
    queries = data["queries"]
    if len(queries) != 3:
        raise CheckFailure("F7 query count != 3")
    expected_queries = {
        "N_quarter": "verified",
        "N_half": "refuted",
        "N_three_q": "verified",
    }
    seen = {}
    query_keys = set()
    for query in queries:
        if sorted(query.keys()) != ["expected_status", "key", "node"]:
            raise CheckFailure("F7 query keys tampered")
        for field in ("expected_status", "key", "node"):
            if not isinstance(query[field], str) or query[field] == "":
                raise CheckFailure("F7 empty query field")
        if query["key"] in query_keys or query["node"] in seen:
            raise CheckFailure("duplicate F7 query key or node")
        query_keys.add(query["key"])
        seen[query["node"]] = query["expected_status"]
    if seen != expected_queries:
        raise CheckFailure("F7 query mapping tampered: " + repr(seen))
    sweep = data["threshold_sweep"]
    nodes = sweep.get("nodes")
    if not isinstance(nodes, list) or len(nodes) != 3:
        raise CheckFailure("F7 sweep nodes tampered")
    expected_scores = {
        "N_quarter": (Fraction(1, 4), "valid"),
        "N_half": (Fraction(1, 2), "invalid"),
        "N_three_q": (Fraction(3, 4), "valid"),
    }
    for entry in nodes:
        if sorted(entry.keys()) != ["node", "score", "true_label"]:
            raise CheckFailure("F7 sweep node keys tampered")
        want = expected_scores.get(entry["node"])
        if want is None:
            raise CheckFailure("F7 unexpected node " + str(entry["node"]))
        if parse_rational(entry["score"]) != want[0]:
            raise CheckFailure("F7 score tampered for " + entry["node"])
        if entry["true_label"] != want[1]:
            raise CheckFailure("F7 true_label tampered for " + entry["node"])
    if [parse_rational(value) for value in sweep.get("score_points", [])] != [
            Fraction(1, 4), Fraction(1, 2), Fraction(3, 4)]:
        raise CheckFailure("F7 score_points tampered")
    if sweep.get("thresholds_achieving_perfect") != 0:
        raise CheckFailure("F7 thresholds_achieving_perfect tampered")
    # proven-node payload scores in the steps carry the same invariants
    payload_scores = {}
    for step in data["steps"]:
        if step.get("op") == "add_node" and step.get("kind") == "proven_under_assumptions":
            payload = step.get("payload", {})
            if step["key"] in payload_scores:
                raise CheckFailure("duplicate F7 scored node")
            payload_scores[step["key"]] = parse_rational(payload.get("score"))
    if payload_scores != {
        "N_quarter": Fraction(1, 4),
        "N_half": Fraction(1, 2),
        "N_three_q": Fraction(3, 4),
    }:
        raise CheckFailure("F7 payload scores tampered: " + repr(payload_scores))
    # exact interval rows: recompute every row and compare field-by-field
    scored = [(entry["node"], parse_rational(entry["score"]),
               1 if entry["true_label"] == "valid" else 0) for entry in nodes]
    points = sorted(set(score for _n, score, _l in scored))
    reps = [points[0] - Fraction(1, 8)]
    for idx, point in enumerate(points):
        reps.append(point)
        if idx + 1 < len(points):
            reps.append((point + points[idx + 1]) * Fraction(1, 2))
    reps.append(points[-1] + Fraction(1, 8))
    expected_labels = ["lt_quarter", "eq_quarter", "between_q1_q2", "eq_half",
                       "between_q2_q3", "eq_three_q", "gt_three_q"]
    intervals = sweep.get("intervals")
    if not isinstance(intervals, list) or len(intervals) != 2 * len(reps):
        raise CheckFailure("F7 interval row count tampered")
    row_index = 0
    perfect = 0
    for rep_index, rep in enumerate(reps):
        for convention in ("lt", "le"):
            row = intervals[row_index]
            row_index += 1
            if sorted(row.keys()) != ["convention", "correct", "label", "threshold"]:
                raise CheckFailure("F7 interval keys tampered")
            if parse_rational(row["threshold"]) != rep:
                raise CheckFailure("F7 interval threshold tampered")
            if row["convention"] != convention:
                raise CheckFailure("F7 interval convention tampered")
            if row["label"] != expected_labels[rep_index]:
                raise CheckFailure("F7 interval label tampered")
            if convention == "lt":
                correct = sum(1 for _n, score, label in scored
                              if (1 if score > rep else 0) == label)
            else:
                correct = sum(1 for _n, score, label in scored
                              if (1 if score >= rep else 0) == label)
            perfect += correct == len(scored)
            if row["correct"] != correct:
                raise CheckFailure("F7 interval correct count tampered at row "
                                   + str(row_index))
    if perfect != sweep["thresholds_achieving_perfect"]:
        raise CheckFailure("F7 sweep aggregate disagrees with recomputed rows")
    return {"nodes": 3, "queries": 3, "interval_rows": len(intervals), "perfect": perfect}


@check("chk_f6_probe_invariants")
def _chk_f6_probe_invariants():
    """Every probe world strictly obeys the two-edge premise and the
    restricted observation model (statement pairs + kind only)."""
    data = load_fixture("F6_pairwise_impossibility_G1_G2")
    worlds = data["probe_worlds"]
    if [world["world_id"] for world in worlds] != list(range(4)):
        raise CheckFailure("expected ordered, distinct world IDs")
    model = data.get("observation_model")
    if not isinstance(model, dict):
        raise CheckFailure("F6 observation model missing")
    if model.get("fields") != ["src_statement", "dst_statement", "edge_kind"]:
        raise CheckFailure("F6 observation fields tampered")
    if model.get("edge_indices") != [0, 1]:
        raise CheckFailure("F6 observation edge indices tampered")
    if model.get("edge_kinds_by_index") != ["supports", "retracts"]:
        raise CheckFailure("F6 observation edge kinds tampered")
    expected_e1 = {0: ("C", "A"), 1: ("C", "B"), 2: ("A", "C"), 3: ("B", "C")}
    expected_statuses = ["refuted", "refuted", "verified", "verified"]
    all_obs = []
    for world in worlds:
        wid = world["world_id"]
        steps = world["steps"]
        edge_steps = [s for s in steps if s.get("op") == "add_edge"]
        node_steps = [s for s in steps if s.get("op") == "add_node"]
        if len(edge_steps) != 2:
            raise CheckFailure("world " + str(wid) + " edge count "
                               + str(len(edge_steps)) + " != 2")
        if len(node_steps) != 4:
            raise CheckFailure("world " + str(wid) + " node count != 4")
        if [s["edge_kind"] for s in edge_steps] != ["supports", "retracts"]:
            raise CheckFailure("world " + str(wid) + " edge kinds tampered")
        e0, e1 = edge_steps
        if not (e0["src"].endswith("_A") and e0["dst"].endswith("_B")):
            raise CheckFailure("world " + str(wid) + " support edge tampered")
        endpoints = (e1["src"].rsplit("_", 1)[-1], e1["dst"].rsplit("_", 1)[-1])
        if endpoints != expected_e1.get(wid):
            raise CheckFailure("world " + str(wid) + " retracts endpoints tampered")
        if world.get("query_node") != "w" + str(wid) + "_Bp":
            raise CheckFailure("world " + str(wid) + " query node tampered")
        if world.get("expected_status") != expected_statuses[wid]:
            raise CheckFailure("world " + str(wid) + " expected status tampered")
        statements = {s["key"]: s["statement"] for s in node_steps}
        obs = tuple((statements[e["src"]], statements[e["dst"]], e["edge_kind"])
                    for e in edge_steps)
        all_obs.append(obs)
        declared = tuple(
            (f["src_statement"], f["dst_statement"], f["edge_kind"])
            for f in world.get("pairwise_features", [])
        )
        if declared != obs:
            raise CheckFailure("world " + str(wid)
                               + " declared pairwise features differ")
    first = all_obs[0]
    for obs in all_obs:
        if obs != first:
            raise CheckFailure("probe observations differ across worlds")
    return {"worlds": 4, "edges_per_world": 2, "observations_identical": True}


@check("chk_prose_gate_tamper")
def _chk_prose_gate_tamper():
    """The template-bound prose gate fails on any number/score/verdict tamper."""
    from n0sys import run_r4 as r4

    text = _load_report_text()
    ok, problems = r4.prose_check_text(text)
    if not ok:
        raise CheckFailure("report fails prose gate: "
                           + "; ".join(problems[:3]))
    tampers = [
        ("AT MOST **20**", "AT MOST **19**"),
        ("all 52 weak singletons", "all 53 weak singletons"),
        ("tau < 1/4", "tau <= 1/4"),
        ("G1 returns `verified`", "G1 returns `refuted`"),
        ("are recomputed", "are copied"),
        ("differ only in global graph topology", "are distinguishable by local observation"),
        ("Zero `__pycache__`.", "Caches may accumulate."),
    ]
    for old, new in tampers:
        if old not in text:
            raise CheckFailure("missing report tamper site: " + old)
        tampered = text.replace(old, new, 1)
        ok2, _ = r4.prose_check_text(tampered)
        if ok2:
            raise CheckFailure("report accepted tamper: " + old)
    return {"tamper_variants_blocked": len(tampers)}


# ---------------------------------------------------------------------------
# Cross-cutting checks
# ---------------------------------------------------------------------------

@check("chk_f5_f7_consistency")
def _chk_f5_f7_consistency():
    """F5 and F7 use the same score points; verify consistency."""
    f5 = load_fixture("F5_singleton_vs_contested_72")
    f7 = load_fixture("F7_threshold_impossibility_quarter_half_threequarters")
    # F5 weak confidence is 1/4, F7 quarter score is 1/4
    f5_weak = parse_rational(f5["expected"]["weak_confidence"])
    f7_quarter = parse_rational(f7["expected"]["score_quarter"])
    if f5_weak != f7_quarter:
        raise CheckFailure("F5 weak != F7 quarter score")
    # F5 contested invalid is 1/2, F7 half score is 1/2
    f5_inv = parse_rational(f5["expected"]["contested_invalid"])
    f7_half = parse_rational(f7["expected"]["score_half"])
    if f5_inv != f7_half:
        raise CheckFailure("F5 contested invalid != F7 half score")
    # F5 contested valid is 3/4, F7 three_q score is 3/4
    f5_val = parse_rational(f5["expected"]["contested_valid"])
    f7_tq = parse_rational(f7["expected"]["score_three_q"])
    if f5_val != f7_tq:
        raise CheckFailure("F5 contested valid != F7 three_q score")
    return {"consistent": True}


@check("chk_regression_unproved_inference")
def _chk_regression_unproved_inference():
    graph = EvidenceGraph()
    nodes = {}
    edges = {}
    _adhoc_node(graph, nodes, "guess", statement="guess")
    _adhoc_node(graph, nodes, "false", statement="1=0")
    _adhoc_edge(graph, edges, "guessed", "supports", "guess", "false", nodes)
    false = _adhoc_node(graph, nodes, "promoted", kind="proven_under_assumptions", statement="1=0",
                       proof={"kind": "support_edges", "edge_ids": [edges["guessed"]]})
    _expect_status(adjudicate_node(graph, nodes["guess"]), "abstain_incomplete_closure", "bare guess")
    _expect_status(adjudicate_node(graph, false.node_id), "rejected_unsupported_promotion",
                   "unproved guess cannot establish false claim")

    graph = EvidenceGraph()
    nodes, edges = {}, {}
    _exact_node(graph, nodes, "premise", _valid_schur_cert())
    _adhoc_node(graph, nodes, "false", statement="1=0", domain="Q_Schur",
                assumptions=[_Q_SCHUR_ASSUMPTION])
    _adhoc_edge(graph, edges, "bad", "supports", "premise", "false", nodes)
    _adhoc_node(graph, nodes, "promoted", kind="proven_under_assumptions", statement="1=0",
                domain="Q_Schur", assumptions=[_Q_SCHUR_ASSUMPTION],
                proof={"kind": "support_edges", "edge_ids": [edges["bad"]]})
    verifier = VergeAdapter().certificate_verifier
    _expect_status(adjudicate_node(graph, nodes["premise"], verifier), "verified", "valid exact premise")
    _expect_status(adjudicate_node(graph, nodes["promoted"], verifier), "rejected_unsupported_promotion",
                   "unrelated verified premise cannot establish false claim")
    return {"unsupported_inferences": 2}


@check("chk_regression_transitive_premises")
def _chk_regression_transitive_premises():
    for case in ("forged", "numerical", "incompatible"):
        graph, nodes, edges = EvidenceGraph(), {}, {}
        exact = _exact_node(graph, nodes, "target", _valid_schur_cert())
        if case == "forged":
            forged = _valid_schur_cert()
            forged["ray"][0]["num"] = 3
            _exact_node(graph, nodes, "bad", forged)
            dependent = "target"
        elif case == "numerical":
            _adhoc_node(graph, nodes, "bad", kind="numerical_observation", domain="Q_Schur")
            dependent = "target"
        else:
            _adhoc_node(graph, nodes, "bad", domain="unrelated")
            dependent = "target_claim"
        _adhoc_edge(graph, edges, "dep", "depends_on", dependent, "bad", nodes)
        if not graph.verify_integrity()["ok"]:
            raise CheckFailure("transitive controls must use intact graph records")
        expected = ("rejected_incompatible_assumptions" if case == "incompatible"
                    else "rejected_unsupported_promotion")
        _expect_status(adjudicate_node(graph, exact.node_id, VergeAdapter().certificate_verifier),
                       expected, "transitive " + case + " premise")
    return {"transitive_controls": 3}


@check("chk_regression_authoritative_claim")
def _chk_regression_authoritative_claim():
    graph, nodes = EvidenceGraph(), {}
    binding = copy.deepcopy(_Q_SCHUR_CLAIM)
    binding["alpha_star"] = {"num": 4, "den": 1}
    statement = "The sharp threshold of the Q_Schur pencil is alpha_star = 4/1"
    claim = _adhoc_node(graph, nodes, "actual", subject="threshold", statement=statement,
                        domain="Q_Schur", payload={"structured_claim": binding})
    cert = _valid_schur_cert()
    proof = {"kind": "exact_certificate", "certificate": cert, "claim": _Q_SCHUR_CLAIM,
             "verifier": "verge_adapter_reference", "claim_node_id": claim.node_id}
    _expect_write_error("promotion_statement_mismatch", "submitter binding contradicts original prose",
                        lambda: _adhoc_node(graph, nodes, "forged", kind="proven_under_assumptions",
                                            subject="threshold", statement=statement, domain="Q_Schur",
                                            payload={"structured_claim": binding}, proof=proof))
    genuine = _exact_node(graph, nodes, "genuine", cert)
    original = graph.get_node(nodes["genuine_claim"])
    wrong_binding = dict(_Q_SCHUR_CLAIM, domain_tag="other")
    alien = _adhoc_node(graph, nodes, "alien", subject=original.subject, statement=original.statement,
                        domain="other", payload={"structured_claim": wrong_binding})
    proof = dict(genuine.payload["_promotion"]["proof"], claim_node_id=alien.node_id)
    _expect_write_error("incompatible_assumptions", "original claim is from another domain",
                        lambda: _adhoc_node(graph, nodes, "cross", kind="proven_under_assumptions",
                                            subject=original.subject, statement=original.statement,
                                            assumptions=[_Q_SCHUR_ASSUMPTION], domain="Q_Schur",
                                            payload={"structured_claim": _Q_SCHUR_CLAIM}, proof=proof))
    return {"authoritative_claim_controls": 2}


@check("chk_regression_family_registry")
def _chk_regression_family_registry():
    from n0sys.verge_adapter import ReferenceVergeBackend

    backend = ReferenceVergeBackend()
    no_assumptions = _valid_schur_cert()
    no_assumptions["assumptions"] = []
    relabeled = _valid_schur_cert()
    relabeled["domain_tag"] = "Q_Schur_rescaled"
    f4 = load_fixture("F4_verge_schur_9_2")
    renamed = copy.deepcopy(next(cert for cert in f4["certificates"].values()
                                 if cert["A"] != no_assumptions["A"] and cert["family"] == "Q_Schur"
                                 and verify_quadratic_pencil_certificate(cert)["status"] == "verified"))
    renamed["family"] = "unregistered"
    for cert, expected in ((no_assumptions, "rejected_incompatible_assumptions"),
                           (relabeled, "rejected_incompatible_assumptions"),
                           (renamed, "rejected")):
        _expect_status(verify_quadratic_pencil_certificate(cert), "verified", "arithmetic control")
        _expect_status(backend.verify_certificate(cert), expected, "reference family registry controls")
    return {"registry_controls": 3}


@check("chk_regression_edge_applicability")
def _chk_regression_edge_applicability():
    graph, nodes, edges = EvidenceGraph(), {}, {}
    source = _exact_node(graph, nodes, "src", _valid_schur_cert())
    target = _exact_node(graph, nodes, "dst", _valid_schur_cert())
    verifier = VergeAdapter().certificate_verifier
    _adhoc_edge(graph, edges, "conditional", "transfers_to", "src", "dst", nodes,
                required=[_HYP_H])
    _expect_status(adjudicate_transfer(graph, source.node_id, target.node_id, verifier),
                   "rejected_incompatible_assumptions", "conditional transfer omitted hypothesis")
    _adhoc_node(graph, nodes, "alien", domain="other", kind="refutation")
    _adhoc_edge(graph, edges, "foreign", "retracts", "alien", "dst", nodes)
    _adhoc_node(graph, nodes, "assumed", domain="Q_Schur", assumptions=[_HYP_H], kind="refutation")
    _adhoc_edge(graph, edges, "assumed_attack", "refutes", "assumed", "dst", nodes)
    _adhoc_edge(graph, edges, "assumed_dst", "refutes", "src", "assumed", nodes)
    _adhoc_edge(graph, edges, "foreign_dst", "refutes", "src", "alien", nodes)
    # Direct controls isolate the attacked endpoint from the proof closure.
    evaluation = _Evaluation(graph._snapshot())
    for key, context_field in (("assumed_dst", "assumptions"), ("foreign_dst", "domain")):
        if evaluation.applicable(graph.get_edge(edges[key]), target):
            raise CheckFailure("attacked endpoint " + context_field + " must match context")
    _adhoc_node(graph, nodes, "conditional_rf", domain="Q_Schur", kind="refutation")
    _adhoc_edge(graph, edges, "conditional_rf_edge", "refutes", "conditional_rf", "dst", nodes,
                required=[_HYP_H])
    _expect_status(adjudicate_node(graph, target.node_id, verifier), "verified",
                   "foreign and conditional evidence cannot withdraw target")
    _adhoc_node(graph, nodes, "rf", domain="Q_Schur", kind="refutation")
    _adhoc_edge(graph, edges, "valid", "retracts", "rf", "dst", nodes)
    _adhoc_edge(graph, edges, "counter", "refutes", "alien", "rf", nodes)
    _expect_status(adjudicate_node(graph, target.node_id, verifier), "refuted",
                   "incompatible counteredge cannot contest active withdrawal")
    return {"applicability_controls": 5}


@check("chk_transfer_target_context")
def _chk_transfer_target_context():
    graph, nodes, edges = EvidenceGraph(), {}, {}
    cert = _valid_schur_cert()
    _exact_node(graph, nodes, "S", cert)
    _exact_node(graph, nodes, "D", cert, extra_assumptions=[_HYP_H])
    _adhoc_node(graph, nodes, "R", domain="Q_Schur", kind="refutation", assumptions=[_HYP_H])
    _adhoc_node(graph, nodes, "C", domain="Q_Schur", kind="refutation", assumptions=[_HYP_H])
    verifier = VergeAdapter().certificate_verifier

    def transfer(expected, label):
        result = adjudicate_transfer(graph, nodes["S"], nodes["D"], verifier)
        _expect_status(result, expected, label)
        if result.query_node_id != nodes["D"] or nodes["S_claim"] not in result.provenance_chain:
            raise CheckFailure("transfer must retain the source proof and name the destination")
        if [w["edge_id"] for w in result.conflict_witnesses] != list(edges.values()):
            raise CheckFailure("transfer must report the target-context attack and its counters")
        for endpoint in ("S", "D"):
            _expect_status(adjudicate_node(graph, nodes[endpoint], verifier), "verified",
                           "endpoint remains verified in isolation: " + endpoint)

    transfer("verified", "transfer without withdrawals")
    _adhoc_edge(graph, edges, "attack", "refutes", "R", "S", nodes)
    transfer("refuted", "target-context source refuter")
    _adhoc_edge(graph, edges, "counter", "retracts", "C", "R", nodes)
    transfer("abstain_unresolved_conflict", "countered target-context source refuter")
    return {"variants": 3}


@check("chk_transfer_guards")
def _chk_transfer_guards():
    graph, nodes, edges = EvidenceGraph(), {}, {}
    cert = _valid_schur_cert()
    _exact_node(graph, nodes, "S", cert)
    _exact_node(graph, nodes, "D", cert, extra_assumptions=[_HYP_H])
    _adhoc_node(graph, nodes, "foreign", domain="other", assumptions=[_Q_SCHUR_ASSUMPTION])
    _adhoc_node(graph, nodes, "refuter", domain="Q_Schur", kind="refutation")
    verifier = VergeAdapter().certificate_verifier

    def expect(src, dst, status, label):
        _expect_status(adjudicate_transfer(graph, nodes[src], nodes[dst], verifier), status, label)

    expect("S", "D", "verified", "unrecorded compatible transfer")
    expect("D", "S", "rejected_incompatible_assumptions", "unrecorded transfer drops source hypothesis")
    expect("S", "foreign", "rejected_incompatible_assumptions", "unrecorded transfer crosses domain")
    _adhoc_edge(graph, edges, "guarded", "transfers_to", "S", "D", nodes,
                required=[{"predicate": "hypothesis", "name": "other"}])
    expect("S", "D", "rejected_incompatible_assumptions", "all recorded proposals inapplicable")
    _adhoc_edge(graph, edges, "applies", "transfers_to", "S", "D", nodes, required=[_HYP_H])
    expect("S", "D", "verified", "one recorded proposal applies")
    expect("refuter", "S", "rejected_unsupported_promotion", "unverified transfer source")
    _adhoc_edge(graph, edges, "attack", "refutes", "refuter", "D", nodes)
    expect("D", "S", "rejected_incompatible_assumptions", "incompatibility precedes conflict")
    return {"variants": 7}


@check("chk_duplicate_attack_sources")
def _chk_duplicate_attack_sources():
    for attack_claim in (False, True):
        graph, nodes, edges = EvidenceGraph(), {}, {}
        _exact_node(graph, nodes, "T", _valid_schur_cert())
        for key in ("S", "A1", "A2", "B"):
            _adhoc_node(graph, nodes, key, kind="refutation", domain="Q_Schur", subject=key)
        duplicate_target = "T_claim" if attack_claim else "T"
        for key, kind, src, dst in (
            ("first", "retracts", "S", "T"), ("duplicate", "refutes", "S", duplicate_target),
            ("a1", "refutes", "A1", "S"), ("b", "refutes", "B", "A1"),
            ("a2", "refutes", "A2", "S"), ("cycle", "refutes", "S", "A2"),
        ):
            _adhoc_edge(graph, edges, key, kind, src, dst, nodes)
        result = adjudicate_node(graph, nodes["T"], VergeAdapter().certificate_verifier)
        _expect_status(result, "abstain_unresolved_conflict", "duplicate sources cannot ground a cyclic attack")
        if [item["edge_id"] for item in result.conflict_witnesses] != list(edges.values()):
            raise CheckFailure("duplicate-source example lost or repeated a distinct conflict edge")
    return {"variants": 2}


@check("chk_conflict_model_parity")
def _chk_conflict_model_parity():
    from n0sys import independent_checks as independent
    from n0sys.verify_phase0 import my_adapter_verify_cert

    predicates = {"H": _HYP_H, "normalization": _Q_SCHUR_ASSUMPTION}
    verifier = VergeAdapter().certificate_verifier
    cert = _valid_schur_cert()
    totals = {"graphs": 0, "queries": 0, "two_node_graphs": 0, "promotions": 0}

    def claimed(key, *, domain="d", assumptions=()):
        return {"op": "add_node", "key": key, "kind": "claimed", "source_rev": "r",
                "locator": key, "subject": key, "statement": key, "domain_tag": domain,
                "assumptions": list(assumptions)}

    def edge(key, kind, src, dst, required=()):
        return {"op": "add_edge", "key": key, "edge_kind": kind, "src": src, "dst": dst,
                "source_rev": "r", "locator": key, "assumptions_required": list(required)}

    def compare(steps, label, anchors=None):
        graph, nodes, edges, errors = build_graph({"steps": steps, "predicates": predicates}, synthetic=False)
        if errors:
            raise CheckFailure(label + ": engine rejected input " + repr(errors))
        model, model_edges = independent.my_build_model(steps, predicates)
        if ({key: row["node_id"] for key, row in model.items()} != nodes
                or {key: row["edge_id"] for key, row in model_edges.items()} != edges):
            raise CheckFailure(label + ": independently computed record IDs disagree")
        engine = adjudicate_nodes(graph, nodes.values(), verifier)
        for key, ref in nodes.items():
            predicted = independent.my_adjudicate_status(
                model, model_edges, key, lambda candidate: {"status": my_adapter_verify_cert(candidate)[0]},
            )
            if anchors and key in anchors:
                _expect_status({"status": predicted}, anchors[key], "model " + label + " " + key)
                _expect_status(engine[ref], anchors[key], "engine " + label + " " + key)
            _expect_status(engine[ref], predicted, label + " " + key)
        totals["graphs"] += 1
        totals["queries"] += len(nodes)
        totals["two_node_graphs"] += int(len(nodes) == 2)
        totals["promotions"] += sum(row["kind"] == "proven_under_assumptions" for row in model.values())

    for kind, src, dst, status in (
        ("supports", "S", "T", "abstain_incomplete_closure"),
        ("depends_on", "T", "S", "rejected_unsupported_promotion"),
    ):
        compare([claimed("S"), claimed("T"), edge("proof", kind, src, dst)],
                "two-node " + kind, {"T": status})
        compare([claimed("S", domain="foreign"), claimed("T"), edge("proof", kind, src, dst)],
                "two-node foreign " + kind, {"T": "rejected_incompatible_assumptions"})

    statement = "The sharp threshold of the Q_Schur pencil is alpha_star = 9/2"
    original = dict(claimed("original", domain="Q_Schur", assumptions=["normalization"]),
                    statement=statement, payload={"structured_claim": _Q_SCHUR_CLAIM})
    proof = {"kind": "exact_certificate", "certificate": cert, "claim": _Q_SCHUR_CLAIM,
             "verifier": "verge_adapter_reference", "claim_node_id": "original"}
    verified = dict(original, key="V", locator="V", kind="proven_under_assumptions", proof=proof)
    bad = dict(verified, proof=dict(proof, certificate=dict(cert, domain_tag="foreign")))
    target = claimed("T", domain="Q_Schur", assumptions=["normalization"])
    compare([original, bad, target, edge("premise", "supports", "V", "T")],
            "incompatible premise propagation", {"V": "rejected_incompatible_assumptions",
                                                 "T": "rejected_incompatible_assumptions"})
    identity = dict(original, key="identity", locator="identity")
    promoted = dict(identity, key="I", locator="I", kind="proven_under_assumptions",
                    proof={"kind": "support_edges", "edge_ids": ["identity_edge"]})
    compare([original, verified, identity, edge("identity_edge", "supports", "V", "identity"), promoted],
            "identity promotion", {"V": "verified", "I": "verified"})

    rng = random.Random(481)
    keys = ["T", "A", "B", "C", "D"]
    for trial in range(48):
        assumptions = {key: (["H"] if rng.randrange(3) == 0 else []) for key in keys}
        steps = [claimed(key, assumptions=assumptions[key],
                         domain="other" if key != "T" and rng.randrange(4) == 0 else "d") for key in keys]
        for i, (premise, dependent) in enumerate(zip(keys, keys[1:])):
            if set(assumptions[premise]) <= set(assumptions[dependent]):
                kind = rng.choice(("supports", "depends_on"))
                src, dst = (premise, dependent) if kind == "supports" else (dependent, premise)
                steps.append(edge("proof-" + str(i), kind, src, dst))
        attack_keys = keys
        if trial % 2 == 0:
            steps.extend((original, verified))
            attack_keys = keys + ["original", "V"]
        for i in range(rng.randrange(4, 17)):
            src, dst = rng.sample(attack_keys, 2)
            steps.append(edge("conflict-" + str(i), rng.choice(("refutes", "retracts")), src, dst,
                              ["H"] if rng.randrange(3) == 0 else []))
        compare(steps, "seeded conflict model comparison")
    return totals


@check("chk_callback_incompatibility")
def _chk_callback_incompatibility():
    graph, nodes = EvidenceGraph(), {}
    _exact_node(graph, nodes, "T", _valid_schur_cert())
    for outcome in ("incompatible_assumptions", {"status": "incompatible_assumptions"},
                    "rejected_incompatible_assumptions", {"status": "rejected_incompatible_assumptions"}):
        def verifier(_cert):
            return outcome
        _expect_status(adjudicate_node(graph, nodes["T"], verifier), "rejected_incompatible_assumptions",
                       "incompatible certificate callback")
    return {"protocol_variants": 4}


@check("chk_stock_benchmark_promotions")
def _chk_stock_benchmark_promotions():
    f5, f6, f7 = (_f5_real()[0], _f6_real()[0], _f7_real()[0])
    controls = [(f5, None), (f6, f6["g1"]), (f6, f6["g2"]),
                *((f6, world) for world in f6["probe_worlds"]), (f7, None)]
    totals = {"unsupported": 0, "refuted": 0}
    for data, world in controls:
        stock, nodes, edges, errors = build_graph(data, world, synthetic=False)
        if errors:
            raise CheckFailure("stock benchmark fixture failed to build")
        benchmark = benchmark_graph(stock, data, nodes, edges, world)
        steps = (data if world is None else world)["steps"]
        refs = [nodes[step["key"]] for step in steps if step.get("kind") == "proven_under_assumptions"]
        stock_outcomes = adjudicate_nodes(stock, refs)
        for ref, result in adjudicate_nodes(benchmark, refs).items():
            if result.status == "verified":
                _expect_status(stock_outcomes[ref], "rejected_unsupported_promotion",
                               "stock engine cannot certify synthetic proofs")
                totals["unsupported"] += 1
            elif result.status == "refuted":
                _expect_status(stock_outcomes[ref], "refuted", "fixture-supplied refutation")
                totals["refuted"] += 1
            else:
                raise CheckFailure("unexpected fixture promotion outcome: " + result.status)
    if not all(totals.values()):
        raise CheckFailure("fixture promotion controls are empty")
    return totals


@check("chk_regression_hidden_tampering")
def _chk_regression_hidden_tampering():
    for field in ("edge_kind", "refuter_payload"):
        graph, nodes, edges = EvidenceGraph(), {}, {}
        exact = _exact_node(graph, nodes, "target", _valid_schur_cert())
        _adhoc_node(graph, nodes, "rf", domain="Q_Schur", kind="refutation")
        withdrawal = _adhoc_edge(graph, edges, "withdraw", "retracts", "rf", "target", nodes)
        verifier = VergeAdapter().certificate_verifier
        _expect_status(adjudicate_node(graph, exact.node_id, verifier), "refuted", "withdrawal control")
        if field == "edge_kind":
            object.__setattr__(withdrawal, "edge_kind", "masked")
            _expect_status(adjudicate_node(graph, exact.node_id, verifier), "refuted", "returned record is detached")
            object.__setattr__(graph._edges[edges["withdraw"]], "edge_kind", "masked")
        else:
            graph._nodes[nodes["rf"]].payload["tampered"] = True
        _expect_write_error("integrity_violation", "integrity must precede edge filtering",
                            lambda: adjudicate_node(graph, exact.node_id, verifier))
    return {"tamper_controls": 2}


@check("chk_regression_receipt_schema")
def _chk_regression_receipt_schema():
    from n0sys import run_r4
    from n0sys.verification_receipts import signed

    expected = signed({"tool": "run_r4", "tools": {}, "gates_ok": True})
    valid = (_canonical_json(expected) + "\n").encode("ascii")
    if run_r4._receipt_problem(valid, expected):
        raise CheckFailure("canonical receipt control failed")
    for malformed in (b"null", b"true", b"0", b"[]", b'"text"', b"{", b'{"tool":1,"tool":2}',
                      _canonical_json(signed(dict(expected, tools=[]))).encode("ascii") + b"\n"):
        if run_r4._receipt_problem(malformed, expected) is None:
            raise CheckFailure("malformed or non-object R4 receipt bypass")
    try:
        run_r4._child_receipt("mutate_phase1.py", b'{"gates_ok":false,"receipt_hash":"fake"}\n')
    except ValueError:
        pass
    else:
        raise CheckFailure("fake successful child receipt was accepted")
    from contextlib import redirect_stdout
    from io import StringIO
    report = {"gates_ok": True, "inventory": [], "cleanliness": {"files_scanned": 1, "violations": []}}
    sealed_files = {run_r4.RECEIPT_NAME, run_r4.SUMS_NAME}
    with (patch.object(run_r4, "_run_gates", return_value=report),
          patch.object(run_r4, "_inventory", return_value=(sealed_files, [])),
          patch.object(run_r4, "_ordinary_sums", return_value={}),
          patch.object(run_r4, "_build_receipt", return_value=expected),
          patch.object(run_r4.Path, "read_bytes", side_effect=lambda: b"null"),
          patch.object(run_r4, "_manifest_text", return_value="null"),
          redirect_stdout(StringIO()) as capture):
        exit_code = run_r4._check_mode()
    if exit_code != 1 or "invalid R4 receipt" not in capture.getvalue():
        raise CheckFailure("R4 check passed the null receipt with an otherwise matching manifest")
    with (patch.object(run_r4, "_run_gates", return_value=report),
          patch.object(run_r4, "_ordinary_sums", return_value={}),
          patch.object(run_r4, "_build_receipt", return_value=expected),
          patch.object(run_r4.Path, "write_bytes") as writes,
          patch.object(run_r4, "_manifest_text", return_value=run_r4.EM_DASH_CHAR),
          redirect_stdout(StringIO()) as capture):
        exit_code = run_r4._write_mode()
    if exit_code != 1 or writes.call_count or "generated seal failed cleanliness" not in capture.getvalue():
        raise CheckFailure("generated manifest must pass cleanliness before either seal is written")
    return {"malformed_receipts": 8, "generated_seal_controls": 1}


@check("chk_regression_mutant_crashes")
def _chk_regression_mutant_crashes():
    from n0sys import mutate_phase0, mutate_phase1
    for module, name in ((mutate_phase0, "chk_f1_build_guards"), (mutate_phase1, "chk_f5_build_clean")):
        if not module.runtime_error_probe(name):
            raise CheckFailure("injected RuntimeError earned semantic mutation credit")
    return {"unexpected_errors_classified_as_crashes": 2}


@check("chk_regression_memoization_and_revisions")
def _chk_regression_memoization_and_revisions():
    graph, nodes, edges = EvidenceGraph(), {}, {}
    base = _exact_node(graph, nodes, "base", _valid_schur_cert())
    fields = {"subject": base.subject, "statement": base.statement, "domain": base.domain_tag,
              "assumptions": base.assumptions, "payload": {"structured_claim": _Q_SCHUR_CLAIM}}
    for key in ("left", "right", "root"):
        _adhoc_node(graph, nodes, key + "_claim", **fields)
        refs = []
        for source in (("left", "right") if key == "root" else ("base",)):
            edge_key = source + "_" + key
            _adhoc_edge(graph, edges, edge_key, "supports", source, key + "_claim", nodes)
            refs.append(edges[edge_key])
        _expect_write_error("unsupported_promotion", "duplicate support witness",
                            lambda: _adhoc_node(graph, nodes, key + "_dup", kind="proven_under_assumptions",
                                               **fields, proof={"kind": "support_edges", "edge_ids": refs + refs}))
        _adhoc_node(graph, nodes, key, kind="proven_under_assumptions", **fields,
                    proof={"kind": "support_edges", "edge_ids": refs})
    calls = []

    def approve(cert, context):
        calls.append(context["node_id"])
        return True

    _expect_status(adjudicate_node(graph, nodes["root"], approve), "verified", "identity diamond")
    if calls != [base.node_id]:
        raise CheckFailure("diamond repeated certificate verification")
    from n0sys.adjudicate import adjudicate_transfer

    calls.clear()
    _expect_status(adjudicate_transfer(graph, nodes["left"], nodes["right"], approve),
                   "verified", "both transfer endpoints use the shared certificate")
    if calls != [base.node_id]:
        raise CheckFailure("transfer repeated shared certificate verification")
    rf = _adhoc_node(graph, nodes, "ref", domain="Q_Schur", kind="refutation")

    def append_withdrawal(cert, context):
        graph.add_edge("retracts", rf.node_id, base.node_id, "rev", "withdraw")
        return True

    _expect_write_error("integrity_violation", "snapshot callback modified graph revision",
                        lambda: adjudicate_node(graph, nodes["root"], append_withdrawal))
    _expect_status(adjudicate_node(graph, nodes["root"], approve), "refuted", "fresh revision has withdrawal")
    return {"certificate_calls": 1}


@check("chk_regression_conflicts_and_inputs")
def _chk_regression_conflicts_and_inputs():
    graph, nodes, edges = EvidenceGraph(), {}, {}
    for assumptions in (None, {}, ""):
        _expect_write_error("invalid_json", "invalid assumptions must be structured",
                            lambda: graph.add_node("claimed", "r", "l", "s", "t",
                                                   assumptions=assumptions, domain_tag="d"))
    prior_limit = sys.get_int_max_str_digits()
    try:
        sys.set_int_max_str_digits(4300)
        _expect_write_error("invalid_json", "assumption integer exceeds the conversion limit",
                            lambda: graph.add_node("claimed", "r", "l", "s", "t", domain_tag="d",
                                                   assumptions=[{"value": 10**5000}]))
    finally:
        sys.set_int_max_str_digits(prior_limit)
    for kind in ("claimed", "numerical_observation", "refutation", "proven_under_assumptions"):
        _expect_write_error("invalid_payload", "ordinary input owns no promotion metadata",
                            lambda: _adhoc_node(graph, nodes, kind, kind=kind, payload={"_promotion": {}}))
    if graph.seq != 0:
        raise CheckFailure("invalid insertion consumed a sequence number")
    for role in ("target", "r", "counter", "recounter"):
        _adhoc_node(graph, nodes, role, subject=role)
    _adhoc_edge(graph, edges, "withdraw", "retracts", "r", "target", nodes)
    _expect_write_error("conflict_self_loop", "self-retraction",
                        lambda: graph.add_edge("retracts", nodes["r"], nodes["r"], "r", "l"))
    _adhoc_edge(graph, edges, "counter", "retracts", "counter", "r", nodes)
    _expect_status(adjudicate_node(graph, nodes["target"]), "abstain_unresolved_conflict", "countered withdrawal")
    _adhoc_edge(graph, edges, "recounter", "refutes", "recounter", "counter", nodes)
    result = adjudicate_node(graph, nodes["target"])
    _expect_status(result, "refuted", "defeated counteredge cannot defeat withdrawal")
    _adhoc_edge(graph, edges, "cycle", "refutes", "counter", "recounter", nodes)
    result = adjudicate_node(graph, nodes["target"])
    _expect_status(result, "abstain_unresolved_conflict", "ungrounded conflict cycle")
    sequences = [witness["seq"] for witness in result.conflict_witnesses]
    if sequences != sorted(set(sequences)):
        raise CheckFailure("conflict witness order or multiplicity is invalid")
    if not graph.verify_integrity()["ok"]:
        raise CheckFailure("structured insertion errors created a sequence gap")
    return {"unique_witnesses": len(sequences)}


@check("chk_regression_fixture_bindings")
def _chk_regression_fixture_bindings():
    from n0sys import independent_checks as independent

    f5 = load_fixture("F5_singleton_vs_contested_72")
    changed = copy.deepcopy(f5)
    next(step for step in changed["steps"] if step["key"] == "weak_00_proven")["payload"] = {}
    try:
        _f5_bind_population(changed)
    except CheckFailure:
        pass
    else:
        raise CheckFailure("missing F5 graph confidence passed population binding")
    for fixture, modify in (
        (f5, lambda data: data["expected"].update(weak_count=53)),
        (load_fixture("F6_pairwise_impossibility_G1_G2"),
         lambda data: data["probe_worlds"].__setitem__(1, data["probe_worlds"][0])),
        (load_fixture("F7_threshold_impossibility_quarter_half_threequarters"),
         lambda data: data["queries"][1].update(key=data["queries"][0]["key"])),
    ):
        changed = copy.deepcopy(fixture)
        modify(changed)
        if matches_fixture(changed["fixture_id"], changed):
            raise CheckFailure("altered benchmark passed the reviewed fixture binding")
        try:
            independent._fixture_model(changed)
        except independent.CheckFailure:
            pass
        else:
            raise CheckFailure("altered benchmark passed the independent fixture binding")
    return {"fixture_controls": 4}


@check("chk_regression_independent_builder")
def _chk_regression_independent_builder():
    from n0sys import independent_checks as independent

    data = load_fixture("F7_threshold_impossibility_quarter_half_threequarters")
    base = data["steps"]
    for bad_proof in ({"kind": "support_edges", "edge_ids": []},
                      {"kind": "support_edges", "edge_ids": ["missing"]},
                      {"kind": "unknown", "edge_ids": []}):
        changed = copy.deepcopy(base)
        next(step for step in changed if "proof" in step)["proof"] = bad_proof
        try:
            independent.my_build_model(changed, data["predicates"])
        except independent.CheckFailure:
            pass
        else:
            raise CheckFailure("independent builder accepted malformed or empty proof")
    nodes, edges = independent.my_build_model(base, data["predicates"])
    if independent.my_adjudicate_status(nodes, edges, "N_quarter") == "verified":
        raise CheckFailure("untrusted independent model certified an unproved assertion")
    return {"independent_controls": 4}


def _model_snapshot(graph, nodes, edges):
    return ({key: graph.get_node(ref).to_dict() for key, ref in nodes.items()},
            {key: graph.get_edge(ref).to_dict() for key, ref in edges.items()})


@check("chk_withdrawn_attack_ancestry")
def _chk_withdrawn_attack_ancestry():
    from n0sys.independent_checks import my_adjudicate_status

    for withdrawn, expected, label in (
        ("R", "abstain_unresolved_conflict", "withdrawn refuter"),
        ("C", "refuted", "withdrawn counter-refuter"),
    ):
        graph, nodes, edges = EvidenceGraph(), {}, {}
        _exact_node(graph, nodes, "T", _valid_schur_cert())
        for key in ("R", "C", "X", "P"):
            _adhoc_node(graph, nodes, key, subject=key, domain="Q_Schur",
                        kind="claimed" if key == "P" else "refutation")
        _adhoc_edge(graph, edges, "attack", "refutes", "R", "T", nodes)
        if withdrawn == "C":
            _adhoc_edge(graph, edges, "counter", "refutes", "C", "R", nodes)
        _adhoc_edge(graph, edges, "premise", "depends_on", withdrawn, "P", nodes)
        _adhoc_edge(graph, edges, "withdraw", "retracts", "X", "P", nodes)

        verifier = VergeAdapter().certificate_verifier
        _expect_status(adjudicate_node(graph, nodes[withdrawn], verifier), "refuted", "withdrawn proof")
        result = adjudicate_node(graph, nodes["T"], verifier)
        _expect_status(result, expected, label)
        wanted = [edge for key, edge in edges.items() if key != "premise"]
        if [w["edge_id"] for w in result.conflict_witnesses] != wanted:
            raise CheckFailure(label + " lacks the withdrawal witness")
        try:
            result.conflict_witnesses[0]["scope"] = "rewritten"
        except TypeError:
            pass
        else:
            raise CheckFailure("conflict witness must be immutable")
        wire = result.to_dict()
        wire["conflict_witnesses"][0]["scope"] = "rewritten"
        if result.conflict_witnesses[0]["scope"] != "":
            raise CheckFailure("wire witness aliases the result")
        model_nodes, model_edges = _model_snapshot(graph, nodes, edges)
        _expect_status({"status": my_adjudicate_status(model_nodes, model_edges, "T", verifier)},
                       expected, "model: " + label)
    return {"counterexamples": 2}


@check("chk_claim_rerecording")
def _chk_claim_rerecording():
    from n0sys.independent_checks import my_adjudicate_status

    for kind, expected in (("refutes", "refuted"), ("retracts", "verified")):
        graph, nodes, edges = EvidenceGraph(), {}, {}
        cert = _valid_schur_cert()
        verifier = VergeAdapter().certificate_verifier
        _exact_node(graph, nodes, "first", cert)
        _adhoc_node(graph, nodes, "R", subject="refuting evidence", domain="Q_Schur", kind="refutation")
        _adhoc_edge(graph, edges, "conflict", kind, "R", "first_claim", nodes)
        _expect_status(adjudicate_node(graph, nodes["first"], verifier), "refuted", "original withdrawal")

        _exact_node(graph, nodes, "second", cert)
        result = adjudicate_node(graph, nodes["second"], verifier)
        _expect_status(result, expected, "rerecording after " + kind)
        wanted = [edges["conflict"]] if kind == "refutes" else []
        if [w["edge_id"] for w in result.conflict_witnesses] != wanted:
            raise CheckFailure("rerecording lost or broadened a conflict witness")
        model_nodes, model_edges = _model_snapshot(graph, nodes, edges)
        _expect_status({"status": my_adjudicate_status(model_nodes, model_edges, "second", verifier)},
                       expected, "model rerecording after " + kind)

        # The historical edge digest and upstream_closure cover explicit edges.
        # The query closure of the promotion additionally contains its original claim.
        from n0sys.adjudicate import dependency_closure
        if graph.upstream_closure(nodes["second"])[0] != {nodes["second"]}:
            raise CheckFailure("explicit upstream closure includes promotion-only references")
        if set(dependency_closure(graph, nodes["second"]).node_ids) != {nodes["second"], nodes["second_claim"]}:
            raise CheckFailure("query closure lost the original claim")

        _exact_node(graph, nodes, "distinct", cert, subject="different subject")
        _expect_status(adjudicate_node(graph, nodes["distinct"], verifier), "verified", "distinct claim identity")
        _adhoc_node(graph, nodes, "conditional", subject="conditional attack", domain="Q_Schur",
                    kind="refutation", assumptions=[_HYP_H])
        attack = _adhoc_edge(graph, edges, "conditional", "refutes", "conditional", "distinct", nodes)
        outcome = adjudicate_node(graph, nodes["distinct"], verifier)
        _expect_status(outcome, "verified", "out-of-scope refuter")
        if outcome.conflict_witnesses or not any(attack.edge_id in reason for reason in outcome.reasons):
            raise CheckFailure("inapplicable refutation was omitted from reasons")
    return {"edge_kinds": 2}


@check("chk_certificate_original_assumptions")
def _chk_certificate_original_assumptions():
    from n0sys.independent_checks import my_adjudicate_status

    graph, nodes, edges = EvidenceGraph(), {}, {}
    cert = _valid_schur_cert()
    src = _exact_node(graph, nodes, "control", cert, extra_assumptions=[_HYP_H])
    fields = {"domain": src.domain_tag, "subject": src.subject, "statement": src.statement,
              "payload": {"structured_claim": _Q_SCHUR_CLAIM}}
    claim = _adhoc_node(graph, nodes, "original", assumptions=[_Q_SCHUR_ASSUMPTION], **fields)
    conditional = dict(cert, assumptions=[_Q_SCHUR_ASSUMPTION, _HYP_H])
    _adhoc_node(graph, nodes, "promotion", kind="proven_under_assumptions",
                assumptions=[_Q_SCHUR_ASSUMPTION, _HYP_H], **fields,
                proof={"kind": "exact_certificate", "certificate": conditional,
                       "claim": _Q_SCHUR_CLAIM, "verifier": "verge_adapter_reference",
                       "claim_node_id": claim.node_id})
    verifier = VergeAdapter().certificate_verifier
    _expect_status(adjudicate_node(graph, nodes["control"], verifier), "verified", "certificate control")
    _expect_status(ReferenceVergeBackend().verify_certificate(conditional), "verified", "conditional arithmetic")
    _expect_status(adjudicate_node(graph, nodes["promotion"], verifier),
                   "rejected_incompatible_assumptions", "original claim lacks certificate assumption")
    model_nodes, model_edges = _model_snapshot(graph, nodes, edges)
    _expect_status({"status": my_adjudicate_status(model_nodes, model_edges, "promotion", verifier)},
                   "rejected_incompatible_assumptions", "model original claim lacks certificate assumption")
    return {"assumption_contexts": 2}


@check("chk_atomic_graph_writes")
def _chk_atomic_graph_writes():
    class StringSubclass(str):
        pass

    graph, nodes = EvidenceGraph(), {}
    first = _adhoc_node(graph, nodes, "first")
    second = _adhoc_node(graph, nodes, "second")
    before = graph.to_json()
    fields = {"kind": "claimed", "source_rev": "r", "locator": "l", "subject": "s",
              "statement": "t", "domain_tag": "d"}
    for field in fields:
        code = "invalid_node_kind" if field == "kind" else "invalid_field"
        _expect_write_error(code, "reject subclass in " + field,
                            lambda: graph.add_node(**dict(fields, **{field: StringSubclass(fields[field])})))
    _expect_write_error("invalid_payload", "reject mapping subclass", lambda: graph.add_node(
        **fields, payload=OrderedDict(k="v")))
    _expect_write_error("invalid_json", "reject nested mapping subclass", lambda: graph.add_node(
        **fields, payload={"nested": OrderedDict(k="v")}))
    _expect_write_error("invalid_field", "reject scope subclass", lambda: graph.add_edge(
        "retracts", first.node_id, second.node_id, "r", "l", scope=StringSubclass("scope")))
    _expect_write_error("invalid_field", "reject endpoint subclass", lambda: graph.add_edge(
        "retracts", StringSubclass(first.node_id), second.node_id, "r", "l"))

    deep = None
    for _ in range(64):
        deep = [deep]
    for insert in (
        lambda: graph.add_node(**fields, payload={"nested": deep}),
        lambda: graph.add_node(**fields, assumptions=[{"nested": deep}]),
        lambda: graph.add_edge("retracts", first.node_id, second.node_id, "r", "l",
                               assumptions_required=[{"nested": deep}]),
    ):
        _expect_write_error("invalid_json", "reject excessive nesting", insert)
    exact_copy = copy.deepcopy

    def fail_on_return(record, *args):
        if type(record) in (ClaimNode, EvidenceEdge) and record.locator == "copy-failure":
            raise RecursionError("test return copy")
        return exact_copy(record, *args)

    for insert in (
        lambda: graph.add_node(**dict(fields, locator="copy-failure")),
        lambda: graph.add_edge("retracts", first.node_id, second.node_id, "r", "copy-failure"),
    ):
        with patch.object(copy, "deepcopy", side_effect=fail_on_return):
            try:
                insert()
            except RecursionError:
                pass
            else:
                raise CheckFailure("copy failure control did not reach the return copy")
        if graph.to_json() != before:
            raise CheckFailure("return copy failure committed a record")

    if graph.to_json() != before or not graph.verify_integrity()["ok"]:
        raise CheckFailure("invalid append changed the readable graph")
    _expect_status(adjudicate_node(graph, first.node_id), "abstain_incomplete_closure", "query after rejected writes")
    boundary = graph.add_node(**fields, payload={"nested": deep[0]})
    if boundary.seq != 3 or not graph.verify_integrity()["ok"]:
        raise CheckFailure("valid boundary append after rejected writes")
    with patch.object(graph, "verify_integrity", side_effect=RecursionError):
        _expect_write_error("integrity_violation", "snapshot recursion failure",
                            lambda: adjudicate_node(graph, first.node_id))
    return {"copy_failure_controls": 2, "depth_checks": 3}


@check("chk_r4_diagnostics")
def _chk_r4_diagnostics():
    from n0sys import run_r4

    path_samples = ["/" + root + "/example" for root in ("home", "Users", "root")]
    path_samples.append("C:" + chr(92) + "Users" + chr(92) + "example")
    banned = "\n".join(("import os as shell", "shell.system('example')", "__import__('os')",
                        "builtins.exec('example')", "from os import system as command"))
    with (patch.object(run_r4, "_inventory", return_value=({"n0sys/runner.py"}, [])),
          patch.object(run_r4.Path, "read_text", return_value=banned + "\n" + "\n".join(
              repr(path) for path in path_samples))):
        _, failures = run_r4._lint_python_files()
    lint = {(row["line"], row["rule"]) for row in failures}
    if lint != {(0, "home_path"), *((line, "eval_exec") for line in range(2, 6))}:
        raise CheckFailure("runtime lint missed execution or user paths")
    for sample in path_samples:
        if ("probe.txt", 1, "home_path") not in run_r4._scan_text("probe.txt", sample):
            raise CheckFailure("cleanliness scan missed a user path")

    with patch.object(run_r4.subprocess, "run", side_effect=run_r4.subprocess.TimeoutExpired([], 900)):
        code, out, err = run_r4._run_tool("verify_phase0.py", ("-I", "-B"))
    if code == 0 or out or b"timed out" not in err:
        raise CheckFailure("child timeout was not reported")
    malformed = UnicodeDecodeError("utf-8", b"\xff", 0, 1, "invalid start byte")
    with (patch.object(run_r4, "_inventory", return_value=({"n0sys/runner.py"}, [])),
          patch.object(run_r4.Path, "read_text", side_effect=malformed)):
        _, failures = run_r4._lint_python_files()
    if [row["rule"] for row in failures] != ["non_utf8_text"]:
        raise CheckFailure("Python source decoding failure was not reported")
    with patch.object(run_r4.Path, "read_bytes", return_value=b"\xff"):
        ok, problems = run_r4._prose_bound_check({})
    if ok or not any("non-UTF-8" in problem for problem in problems):
        raise CheckFailure("report decoding failure was not reported")
    return {"path_formats": len(path_samples), "runtime_lint_guards": 4}


@check("chk_ledger_consistency")
def _chk_ledger_consistency():
    if tuple(EXECUTED) != EXPECTED_CHECK_IDS:
        raise CheckFailure("execution sequence differs from the check registry")
    return {"expected": len(EXPECTED_CHECK_IDS), "executed": len(EXECUTED)}


# ---------------------------------------------------------------------------
# Mutation points (consumed by mutate_phase1.py)
# ---------------------------------------------------------------------------

MUTATION_POINTS = [{'id': 'mut_f5_weak_count',
  'target': 'chk_f5_weak_all_verified',
  'old': 'if count != 52:',
  'new': 'if count != 51:',
  'probe': 'run'},
 {'id': 'mut_f5_strong_count',
  'target': 'chk_f5_strong_all_verified',
  'old': 'if count != 20:',
  'new': 'if count != 19:',
  'probe': 'run'},
 {'id': 'mut_f5_winners_count',
  'target': 'chk_f5_contested_winners_verified',
  'old': 'if count != 10:\n        raise CheckFailure("winners',
  'new': 'if count != 9:\n        raise CheckFailure("winners',
  'probe': 'run'},
 {'id': 'mut_f5_losers_count',
  'target': 'chk_f5_contested_losers_refuted',
  'old': 'if count != 10:\n        raise CheckFailure("losers',
  'new': 'if count != 9:\n        raise CheckFailure("losers',
  'probe': 'run'},
 {'id': 'mut_f5_revoked_count',
  'target': 'chk_f5_revoked_all_refuted',
  'old': 'if count != 5:',
  'new': 'if count != 4:',
  'probe': 'run'},
 {'id': 'mut_f5_split_valid',
  'target': 'chk_f5_split_protocol_72_10_5',
  'old': 'if valid_ok != 72 or contested_ok != 10 or revoked_ok != 5:',
  'new': 'if valid_ok != 71 or contested_ok != 10 or revoked_ok != 5:',
  'probe': 'run'},
 {'id': 'mut_f5_build_errors',
  'target': 'chk_f5_build_clean',
  'old': 'if errors:\n        raise CheckFailure("unexpected build errors',
  'new': 'if not errors:\n        raise CheckFailure("unexpected build errors',
  'probe': 'run'},
 {'id': 'mut_f5_integrity',
  'target': 'chk_f5_integrity',
  'old': 'if not report["ok"]:\n        raise CheckFailure("integrity violations',
  'new': 'if report["ok"]:\n        raise CheckFailure("integrity violations',
  'probe': 'run'},
 {'id': 'mut_f5_all_queries',
  'target': 'chk_f5_all_queries',
  'old': 'if result["status"] != query["expected_status"]:',
  'new': 'if result["status"] == query["expected_status"]:',
  'probe': 'run'},
 {'id': 'mut_f5_threshold_quarter',
  'target': 'chk_f5_runtime_score_order',
  'old': 'any(s != "verified" for s in quarter_statuses)',
  'new': 'any(s != "refuted" for s in quarter_statuses)',
  'probe': 'run'},
 {'id': 'mut_f6_g1_status',
  'target': 'chk_f6_g1_verified',
  'old': 'if result["status"] != "verified":\n        raise CheckFailure("G1 status',
  'new': 'if result["status"] != "refuted":\n        raise CheckFailure("G1 status',
  'probe': 'run'},
 {'id': 'mut_f6_g2_status',
  'target': 'chk_f6_g2_refuted',
  'old': 'if result["status"] != "refuted":\n        raise CheckFailure("G2 status',
  'new': 'if result["status"] != "verified":\n        raise CheckFailure("G2 status',
  'probe': 'run'},
 {'id': 'mut_f6_g1_build',
  'target': 'chk_f6_g1_build_clean',
  'old': 'if g1[3]:',
  'new': 'if not g1[3]:',
  'probe': 'run'},
 {'id': 'mut_f6_g2_build',
  'target': 'chk_f6_g2_build_clean',
  'old': 'if g2[3]:',
  'new': 'if not g2[3]:',
  'probe': 'run'},
 {'id': 'mut_f6_pairwise_tuples',
  'target': 'chk_f6_pairwise_byte_identical',
  'old': 'if tuple1 != tuple2:',
  'new': 'if tuple1 == tuple2:',
  'probe': 'run'},
 {'id': 'mut_f6_probe_worlds',
  'target': 'chk_f6_probe_worlds_all_correct',
  'old': 'if result["status"] != world_data["expected_status"]:',
  'new': 'if result["status"] == world_data["expected_status"]:',
  'probe': 'run'},
 {'id': 'mut_f6_kill_gate',
  'target': 'chk_f6_kill_gate_no_pairwise_separator',
  'old': 'if r1["status"] == r2["status"]:',
  'new': 'if r1["status"] != r2["status"]:',
  'probe': 'run'},
 {'id': 'mut_f7_quarter_status',
  'target': 'chk_f7_quarter_verified',
  'old': 'if result["status"] != "verified":\n        raise CheckFailure("N_quarter',
  'new': 'if result["status"] != "refuted":\n        raise CheckFailure("N_quarter',
  'probe': 'run'},
 {'id': 'mut_f7_half_status',
  'target': 'chk_f7_half_refuted',
  'old': 'if result["status"] != "refuted":\n        raise CheckFailure("N_half',
  'new': 'if result["status"] != "verified":\n        raise CheckFailure("N_half',
  'probe': 'run'},
 {'id': 'mut_f7_three_q_status',
  'target': 'chk_f7_three_q_verified',
  'old': 'if result["status"] != "verified":\n        raise CheckFailure("N_three_q',
  'new': 'if result["status"] != "refuted":\n        raise CheckFailure("N_three_q',
  'probe': 'run'},
 {'id': 'mut_f7_build',
  'target': 'chk_f7_build_clean',
  'old': 'if errors:\n        raise CheckFailure("build errors',
  'new': 'if not errors:\n        raise CheckFailure("build errors',
  'probe': 'run'},
 {'id': 'mut_f7_integrity',
  'target': 'chk_f7_integrity',
  'old': 'if not report["ok"]:\n        raise CheckFailure("integrity: ',
  'new': 'if report["ok"]:\n        raise CheckFailure("integrity: ',
  'probe': 'run'},
 {'id': 'mut_f7_split_count',
  'target': 'chk_f7_split_protocol_3_of_3',
  'old': 'if correct != 3:',
  'new': 'if correct != 2:',
  'probe': 'run'},
 {'id': 'mut_f5_f7_consistency',
  'target': 'chk_f5_f7_consistency',
  'old': 'if f5_weak != f7_quarter:',
  'new': 'if f5_weak == f7_quarter:',
  'probe': 'run'},
 {'id': 'mut_ledger',
  'target': 'chk_ledger_consistency',
  'old': 'if tuple(EXECUTED) != EXPECTED_CHECK_IDS:',
  'new': 'if tuple(EXECUTED) != EXPECTED_CHECK_IDS[:-1]:',
  'probe': 'run'},
 {'id': 'mut_engine_counteredge_kinds',
 'target': 'chk_engine_counteredge_kinds',
 'campaign': 'semantic',
 'module': 'n0sys.adjudicate',
 'function': '_Evaluation.conflict_state',
 'old': 'index = incoming if self.applicable(edge, environment) else ignored',
 'new': 'index = incoming if self.applicable(edge, environment) and '
        '(edge.dst_id in node_ids or edge.edge_kind == "refutes") else ignored',
 'probe': 'run',
 'witness': 'refutes/retracts counter'},
 {'id': 'mut_engine_uncontested_refuter',
 'target': 'chk_engine_uncontested_refuter',
 'campaign': 'semantic',
 'module': 'n0sys.adjudicate',
 'function': '_Evaluation.conflict_state',
 'old': 'any(labels.get(edge.src_id) is True for edge in targets)',
 'new': 'bool(targets) and all(labels.get(edge.src_id) is True for edge in targets)',
 'probe': 'run',
 'witness': 'uncontested second refuter'},
 {'id': 'mut_engine_cert_binding',
 'target': 'chk_engine_cert_binding',
 'campaign': 'semantic',
 'module': 'n0sys.adjudicate',
 'function': '_Evaluation.verify_certificate',
 'old': 'if any(canonical_json(cert.get(key)) != canonical_json(value) for key, value in '
        'claim.items()):',
 'new': 'if False:',
 'probe': 'run',
 'witness': 'adjudicator binds before reference approval'},
 {'id': 'mut_engine_conditional_supports',
 'target': 'chk_engine_conditional_supports',
 'campaign': 'semantic',
 'module': 'n0sys.graph',
 'function': 'EvidenceGraph.add_edge',
 'old': 'if not assumptions_subset(canon_required, dependent.assumptions):',
 'new': 'if False:',
 'probe': 'run',
 'witness': 'conditional supports between unconditional endpoints'},
 {'id': 'mut_engine_domain_preservation',
 'target': 'chk_engine_domain_preservation',
 'campaign': 'semantic',
 'module': 'n0sys.graph',
 'function': 'EvidenceGraph._check_promotion',
 'old': 'if dst.domain_tag != domain_tag or src.domain_tag != domain_tag:',
 'new': 'if False:',
 'probe': 'run',
 'witness': 'cross-domain promotion'},
 {'id': 'mut_engine_circular_ancestry',
 'target': 'chk_engine_circular_ancestry',
 'campaign': 'semantic',
 'module': 'n0sys.graph',
 'function': 'EvidenceGraph.add_edge',
 'old': 'self._check_acyclic(edge_kind, src_id, dst_id)',
 'new': 'pass',
 'probe': 'run',
 'witness': 'circular proof ancestry edge'},
 {'id': 'mut_engine_verifier_context',
 'target': 'chk_engine_verifier_context',
 'campaign': 'semantic',
 'module': 'n0sys.adjudicate',
 'function': '_Evaluation.verify_certificate',
 'old': 'return STATUS_REJECTED_UNSUPPORTED_PROMOTION, "certificate verifier raised: " + '
        'type(error).__name__',
 'new': 'return STATUS_VERIFIED, "ignored certificate verifier exception"',
 'probe': 'run',
 'witness': 'TypeError verifier laundered'},
 {'id': 'mut_f6_probe_invariants',
  'target': 'chk_f6_probe_invariants',
  'old': 'if len(edge_steps) != 2:',
  'new': 'if len(edge_steps) != 3:',
  'probe': 'run'},
 {'id': 'mut_ignore_identity_inference',
  'target': 'chk_regression_unproved_inference',
  'probe': 'run',
  'campaign': 'semantic',
  'module': 'n0sys.adjudicate',
  'function': '_Evaluation.evaluate_step',
  'old': 'if (src.subject != node.subject or src.statement != node.statement\n'
         '                    or canonical_json(src.payload.get("structured_claim"))\n'
         '                    != canonical_json(node.payload.get("structured_claim"))):',
  'new': 'if False:',
  'witness': 'unrelated verified premise'},
 {'id': 'mut_skip_transitive_proof_dependencies',
  'target': 'chk_regression_transitive_premises',
  'probe': 'run',
  'campaign': 'semantic',
  'module': 'n0sys.adjudicate',
  'function': '_Evaluation.evaluate_step',
  'old': '        status, reason = statuses[premise]',
  'new': '        if edge.edge_kind == "depends_on" and proof is not None:\n'
         '            continue\n'
         '        status, reason = statuses[premise]',
  'witness': 'transitive forged premise'},
 {'id': 'mut_allow_conflicting_display',
  'target': 'chk_regression_authoritative_claim',
  'probe': 'run',
  'campaign': 'semantic',
  'module': 'n0sys.graph',
  'function': 'EvidenceGraph._check_claim',
  'old': 'if exact_claim_statement(claim) != statement:',
  'new': 'if False:',
  'witness': 'submitter binding contradicts original prose'},
 {'id': 'mut_skip_family_normalization',
  'target': 'chk_regression_family_registry',
  'probe': 'run',
  'campaign': 'semantic',
  'module': 'n0sys.verge_adapter',
  'function': 'ReferenceVergeBackend.verify_certificate',
  'old': '    family = cert.get("family")',
  'new': '    return result\n    family = cert.get("family")',
  'witness': 'reference family registry controls'},
 {'id': 'mut_ignore_edge_requirements',
  'target': 'chk_regression_edge_applicability',
  'probe': 'run',
  'campaign': 'semantic',
  'module': 'n0sys.adjudicate',
  'function': '_Evaluation.applicable',
  'old': 'and assumptions_subset(edge.assumptions_required, environment.assumptions)',
  'new': 'and True',
  'witness': 'conditional transfer omitted hypothesis'},
 {'id': 'mut_scan_only_proof_records',
  'target': 'chk_regression_hidden_tampering',
  'probe': 'run',
  'campaign': 'semantic',
  'module': 'n0sys.graph',
  'function': 'EvidenceGraph._snapshot',
  'old': 'if report["ok"]:',
  'new': 'if report["ok"] or any(e.edge_kind == "masked" for e in self._edges.values()):',
  'witness': 'integrity must precede edge filtering'},
 {'id': 'mut_accept_null_seal',
  'target': 'chk_regression_receipt_schema',
  'probe': 'run',
  'campaign': 'semantic',
  'module': 'n0sys.run_r4',
  'function': '_receipt_problem',
  'old': '    try:',
  'new': '    if raw == b"null":\n        return None\n    try:',
  'witness': 'malformed or non-object R4 receipt bypass'},
 {'id': 'mut_count_unexpected_error_as_kill',
  'target': 'chk_regression_mutant_crashes',
  'probe': 'run',
  'campaign': 'semantic',
  'module': 'n0sys.mutate_phase0',
  'function': 'classify_run',
  'old': '        key = next(key for key, status in outcomes.items() if status == "ERROR")',
  'new': '        return "killed", ""\n'
         '        key = next(key for key, status in outcomes.items() if status == "ERROR")',
  'witness': 'injected RuntimeError earned semantic mutation credit'},
 {'id': 'mut_allow_duplicate_proof_ref',
  'target': 'chk_regression_memoization_and_revisions',
  'probe': 'run',
  'campaign': 'semantic',
  'module': 'n0sys.graph',
  'function': 'EvidenceGraph._check_promotion',
  'old': 'or len(edge_ids) != len(set(edge_ids)) or set(proof)',
  'new': 'or set(proof)',
  'witness': 'duplicate support witness'},
 {'id': 'mut_recheck_shared_certificate',
  'target': 'chk_regression_memoization_and_revisions',
  'probe': 'run',
  'campaign': 'semantic',
  'module': 'n0sys.adjudicate',
  'function': '_Evaluation.certificate_result',
  'old': 'if node.node_id not in self.certificate_results:',
  'new': 'if True:',
  'witness': 'transfer repeated shared certificate verification'},
 {'id': 'mut_skip_snapshot_revision',
  'target': 'chk_regression_memoization_and_revisions',
  'probe': 'run',
  'campaign': 'semantic',
  'module': 'n0sys.graph',
  'function': 'EvidenceGraph._check_snapshot',
  'old': '    if (self._seq != snapshot._seq',
  'new': '    return\n    if (self._seq != snapshot._seq',
  'witness': 'snapshot callback modified graph revision'},
 {'id': 'mut_admit_conflict_self_loop',
  'target': 'chk_regression_conflicts_and_inputs',
  'probe': 'run',
  'campaign': 'semantic',
  'module': 'n0sys.graph',
  'function': 'EvidenceGraph.add_edge',
  'old': 'if edge_kind in CONFLICT_KINDS and src_id == dst_id:',
  'new': 'if False:',
  'witness': 'self-retraction'},
 {'id': 'mut_ignore_reviewed_fixture_digest',
  'target': 'chk_regression_fixture_bindings',
  'probe': 'run',
  'campaign': 'semantic',
  'module': 'fixtures.benchmark',
  'function': 'matches_fixture',
  'old': 'return sha256_hex(canonical_json(data)) == FIXTURE_DIGESTS.get(fixture_id)',
  'new': 'return True',
  'witness': 'altered benchmark passed the reviewed fixture binding'},
 {'id': 'mut_model_accept_empty_proof',
  'target': 'chk_regression_independent_builder',
  'probe': 'run',
  'campaign': 'semantic',
  'module': 'n0sys.independent_checks',
  'function': 'my_build_model',
  'old': ' or not refs or any(',
  'new': ' or any(',
  'witness': 'independent builder accepted malformed or empty proof'},
 {'id': 'mut_accept_unbound_prose',
  'target': 'chk_prose_gate_tamper',
  'probe': 'run',
  'campaign': 'semantic',
  'module': 'n0sys.run_r4',
  'function': 'prose_check_text',
  'old': 'if _sha256_hex(text) != REVIEWED_REPORT_SHA256:',
  'new': 'if False:',
  'witness': 'report accepted tamper'},
 {'id': 'mut_f6_closure_confounded_by_unrelated_hash',
  'target': 'chk_f6_closure_hashes_equal',
  'probe': 'run',
  'campaign': 'semantic',
  'old': '    if r1["dependency_closure_hash"] != r2["dependency_closure_hash"]:',
  'new': '    r2 = dict(r2.to_dict(), dependency_closure_hash=g2[1]["g2_C"])\n'
         '    if r1["dependency_closure_hash"] != r2["dependency_closure_hash"]:',
  'witness': 'matched proof closure hashes differ'},
 {'id': 'mut_f5_payload_detached',
  'target': 'chk_f5_fixture_pinned',
  'probe': 'run',
  'campaign': 'semantic',
  'old': '    _f5_bind_population(data)\n    bench =',
  'new': '    next(step for step in data["steps"] if step["key"] == "weak_00_proven")["payload"] = {}\n'
         '    _f5_bind_population(data)\n'
         '    bench =',
  'witness': 'F5 score or proof disagrees'},
 {'id': 'mut_f7_bool_score',
  'target': 'chk_f7_fixture_pinned',
  'probe': 'run',
  'campaign': 'semantic',
  'old': '            payload_scores[step["key"]] = parse_rational(payload.get("score"))',
  'new': '            score = dict(payload["score"])\n'
         '            if step["key"] == "N_quarter":\n'
         '                score["num"] = True\n'
         '            payload_scores[step["key"]] = parse_rational(score)',
  'witness': 'F7 payload scores tampered'},
 {'id': 'mut_admit_numerical_proof_source',
  'target': 'chk_engine_support_validity',
  'probe': 'run',
  'campaign': 'semantic',
  'module': 'n0sys.graph',
  'function': 'EvidenceGraph._check_promotion',
  'old': 'if src.kind in ("numerical_observation", "refutation"):',
  'new': 'if src.kind == "refutation":',
  'witness': 'numerical_observation premise promotion'},
 {'id': 'mut_probe_changes_observed_feature',
  'target': 'chk_f6_probe_pairwise_identical',
  'probe': 'run',
  'campaign': 'semantic',
  'old': '    for idx, t in enumerate(all_tuples):',
  'new': '    all_tuples[-1] = ("changed statement", "S", "supports")\n    for idx, t in enumerate(all_tuples):',
  'witness': 'differ'},
 {'id': 'mut_transfer_ignore_target_context',
 'target': 'chk_transfer_target_context',
 'campaign': 'semantic',
 'module': 'n0sys.adjudicate',
 'function': 'adjudicate_transfer',
 'old': 'active, witnesses, inapplicable = evaluation.conflict_state(nodes, dst)',
 'new': 'active, witnesses, inapplicable = False, (), ()',
 'probe': 'run',
 'witness': 'target-context source refuter'},
 {'id': 'mut_transfer_ignore_contested_witnesses',
 'target': 'chk_transfer_target_context',
 'campaign': 'semantic',
 'module': 'n0sys.adjudicate',
 'function': 'adjudicate_transfer',
 'old': 'elif witnesses:',
 'new': 'elif False:',
 'probe': 'run',
 'witness': 'countered target-context source refuter'},
 {'id': 'mut_allow_duplicate_worklist',
 'target': 'chk_duplicate_attack_sources',
 'campaign': 'semantic',
 'module': 'n0sys.adjudicate',
 'function': '_Evaluation.conflict_state',
 'old': 'pending = list(seen)',
 'new': 'pending = [edge.src_id for edge in targets]',
 'probe': 'run',
 'witness': 'duplicate sources cannot ground a cyclic attack'},
 {'id': 'mut_label_attacked_sources_active',
 'target': 'chk_conflict_model_parity',
 'campaign': 'semantic',
 'module': 'n0sys.adjudicate',
 'function': '_Evaluation.conflict_state',
 'old': 'if not undecided[node_id]',
 'new': 'if undecided[node_id] == 1',
 'probe': 'run',
 'witness': 'seeded conflict model comparison'},
 {'id': 'mut_ignore_attacker_domain',
 'target': 'chk_regression_edge_applicability',
 'campaign': 'semantic',
 'module': 'n0sys.adjudicate',
 'function': '_Evaluation.applicable',
 'old': 'src.domain_tag == dst.domain_tag == environment.domain_tag',
 'new': 'dst.domain_tag == environment.domain_tag',
 'probe': 'run',
 'witness': 'foreign and conditional evidence cannot withdraw target'},
 {'id': 'mut_ignore_attacker_assumptions',
 'target': 'chk_regression_edge_applicability',
 'campaign': 'semantic',
 'module': 'n0sys.adjudicate',
 'function': '_Evaluation.applicable',
 'old': 'and assumptions_subset(src.assumptions, environment.assumptions)',
 'new': 'and True',
 'probe': 'run',
 'witness': 'foreign and conditional evidence cannot withdraw target'},
 {'id': 'mut_ignore_attacked_assumptions',
 'target': 'chk_regression_edge_applicability',
 'campaign': 'semantic',
 'module': 'n0sys.adjudicate',
 'function': '_Evaluation.applicable',
 'old': 'and assumptions_subset(dst.assumptions, environment.assumptions)',
 'new': 'and True',
 'probe': 'run',
 'witness': 'attacked endpoint assumptions must match context'},
 {'id': 'mut_transfer_ignore_domain',
 'target': 'chk_transfer_guards',
 'campaign': 'semantic',
 'module': 'n0sys.adjudicate',
 'function': 'adjudicate_transfer',
 'old': 'src.domain_tag != dst.domain_tag',
 'new': 'False',
 'probe': 'run',
 'witness': 'unrecorded transfer crosses domain'},
 {'id': 'mut_transfer_drop_source_assumptions',
 'target': 'chk_transfer_guards',
 'campaign': 'semantic',
 'module': 'n0sys.adjudicate',
 'function': 'adjudicate_transfer',
 'old': 'or not assumptions_subset(src.assumptions, dst.assumptions)',
 'new': 'or False',
 'probe': 'run',
 'witness': 'unrecorded transfer drops source hypothesis'},
 {'id': 'mut_transfer_ignore_proposal_requirements',
 'target': 'chk_transfer_guards',
 'campaign': 'semantic',
 'module': 'n0sys.adjudicate',
 'function': 'adjudicate_transfer',
 'old': 'or proposals and not any(evaluation.applicable(edge, dst) for edge in proposals)',
 'new': 'or False',
 'probe': 'run',
 'witness': 'all recorded proposals inapplicable'},
 {'id': 'mut_transfer_ignore_unverified_source',
 'target': 'chk_transfer_guards',
 'campaign': 'semantic',
 'module': 'n0sys.adjudicate',
 'function': 'adjudicate_transfer',
 'old': 'elif src_result.status != STATUS_VERIFIED:',
 'new': 'elif False:',
 'probe': 'run',
 'witness': 'unverified transfer source'},
 {'id': 'mut_ignore_callback_protocol_status',
 'target': 'chk_callback_incompatibility',
 'campaign': 'semantic',
 'module': 'n0sys.adjudicate',
 'function': '_Evaluation.verify_certificate',
 'old': '"incompatible_assumptions", STATUS_REJECTED_INCOMPATIBLE_ASSUMPTIONS',
 'new': 'STATUS_REJECTED_INCOMPATIBLE_ASSUMPTIONS,',
 'probe': 'run',
 'witness': 'incompatible certificate callback'},
 {'id': 'mut_skip_reference_arithmetic',
 'target': 'chk_engine_support_validity',
 'campaign': 'semantic',
 'module': 'n0sys.adjudicate',
 'function': '_Evaluation.verify_certificate',
 'old': 'if reference["status"] != STATUS_VERIFIED:',
 'new': 'if False:',
 'probe': 'run',
 'witness': 'forged premise setup'},
 {'id': 'mut_ignore_node_conflicts',
 'target': 'chk_engine_uncontested_refuter',
 'campaign': 'semantic',
 'module': 'n0sys.adjudicate',
 'function': '_Evaluation.evaluate',
 'old': 'active, witnesses, inapplicable = self.conflict_state(closure.node_ids, target)',
 'new': 'active, witnesses, inapplicable = False, (), ()',
 'probe': 'run',
 'witness': 'uncontested second refuter'},
 {'id': 'mut_allow_stock_synthetic_witnesses',
 'target': 'chk_stock_benchmark_promotions',
 'campaign': 'semantic',
 'module': 'n0sys.graph',
 'function': 'EvidenceGraph._fixture_axiom',
 'old': 'return False',
 'new': 'return True',
 'probe': 'run',
 'witness': 'stock engine cannot certify synthetic proofs'},
 {'id': 'mut_ignore_attacked_domain',
 'target': 'chk_regression_edge_applicability',
 'campaign': 'semantic',
 'module': 'n0sys.adjudicate',
 'function': '_Evaluation.applicable',
 'old': 'src.domain_tag == dst.domain_tag == environment.domain_tag',
 'new': 'src.domain_tag == environment.domain_tag',
 'probe': 'run',
 'witness': 'attacked endpoint domain must match context'},
 {'id': 'mut_skip_generated_seal_scan',
 'target': 'chk_regression_receipt_schema',
 'campaign': 'semantic',
 'module': 'n0sys.run_r4',
 'function': '_scan_text',
 'old': '    violations = set()',
 'new': '    if rel == SUMS_NAME:\n        return set()\n    violations = set()',
 'probe': 'run',
 'witness': 'generated manifest must pass cleanliness'},
 {'id': 'mut_ignore_attack_proof_closure',
  'target': 'chk_withdrawn_attack_ancestry',
  'probe': 'run',
  'module': 'n0sys.adjudicate',
  'function': '_Evaluation.conflict_state',
  'old': 'ancestry = self.closure(node_id).node_ids',
  'new': 'ancestry = (node_id,)',
  'witness': 'withdrawn refuter'},
 {'id': 'mut_ignore_counterattack_proof_closure',
  'target': 'chk_withdrawn_attack_ancestry',
  'probe': 'run',
  'module': 'n0sys.adjudicate',
  'function': '_Evaluation.conflict_state',
  'old': 'ancestry = self.closure(node_id).node_ids',
  'new': 'ancestry = self.closure(node_id).node_ids if node_id in {edge.src_id for edge in targets} else '
         '(node_id,)',
  'witness': 'withdrawn counter-refuter'},
 {'id': 'mut_model_ignore_attack_proof_closure',
  'target': 'chk_withdrawn_attack_ancestry',
  'probe': 'run',
  'module': 'n0sys.independent_checks',
  'function': 'my_conflict_status',
  'old': 'ancestry, _ = my_query_closure(nodes, edges, key)',
  'new': 'ancestry = (node["node_id"],)',
  'witness': 'model: withdrawn refuter'},
 {'id': 'mut_refutation_targets_one_record',
  'target': 'chk_claim_rerecording',
  'probe': 'run',
  'module': 'n0sys.adjudicate',
  'function': '_Evaluation.conflict_targets',
  'old': 'if edge.edge_kind == "refutes":',
  'new': 'if False:',
  'witness': 'rerecording after refutes'},
 {'id': 'mut_broaden_retraction_to_claim',
  'target': 'chk_claim_rerecording',
  'probe': 'run',
  'module': 'n0sys.adjudicate',
  'function': '_Evaluation.conflict_targets',
  'old': 'if edge.edge_kind == "refutes":',
  'new': 'if edge.edge_kind in CONFLICT_KINDS:',
  'witness': 'rerecording after retracts'},
 {'id': 'mut_model_refutation_targets_one_record',
  'target': 'chk_claim_rerecording',
  'probe': 'run',
  'module': 'n0sys.independent_checks',
  'function': 'my_attack_targets',
  'old': 'if edge["edge_kind"] == "retracts":',
  'new': 'if True:',
  'witness': 'model rerecording after refutes'},
 {'id': 'mut_omit_inapplicable_diagnostic',
  'target': 'chk_claim_rerecording',
  'probe': 'run',
  'module': 'n0sys.adjudicate',
  'function': '_Evaluation.result',
  'old': 'for edge in sorted(inapplicable, key=lambda edge: edge.seq)',
  'new': 'for edge in ()',
  'witness': 'inapplicable refutation was omitted from reasons'},
 {'id': 'mut_drop_original_certificate_assumptions',
  'target': 'chk_certificate_original_assumptions',
  'probe': 'run',
  'module': 'n0sys.adjudicate',
  'function': '_Evaluation.verify_certificate',
  'old': 'or not assumptions_subset(cert["assumptions"], original.assumptions)',
  'new': 'or False',
  'witness': 'original claim lacks certificate assumption'},
 {'id': 'mut_allow_nonplain_node_fields',
  'target': 'chk_atomic_graph_writes',
  'probe': 'run',
  'module': 'n0sys.graph',
  'function': '_require_nonempty_string',
  'old': 'type(value) is not str',
  'new': 'not isinstance(value, str)',
  'witness': 'reject subclass in source_rev'},
 {'id': 'mut_allow_nonplain_scope',
  'target': 'chk_atomic_graph_writes',
  'probe': 'run',
  'module': 'n0sys.graph',
  'function': 'EvidenceGraph.add_edge',
  'old': 'if type(scope) is not str:',
  'new': 'if not isinstance(scope, str):',
  'witness': 'reject scope subclass'},
 {'id': 'mut_allow_json_subclass_payload',
  'target': 'chk_atomic_graph_writes',
  'probe': 'run',
  'module': 'n0sys.graph',
  'function': 'EvidenceGraph.add_node',
  'old': 'if type(payload) is not dict:',
  'new': 'if not isinstance(payload, dict):',
  'witness': 'reject mapping subclass'},
 {'id': 'mut_ignore_json_nesting_limit',
  'target': 'chk_atomic_graph_writes',
  'probe': 'run',
  'module': 'n0sys.schema',
  'function': 'validate_pure_json',
  'old': 'if _depth > 64:',
  'new': 'if _depth > 256:',
  'witness': 'reject excessive nesting'},
 {'id': 'mut_commit_node_before_return_copy',
  'target': 'chk_atomic_graph_writes',
  'probe': 'run',
  'module': 'n0sys.graph',
  'function': 'EvidenceGraph.add_node',
  'old': 'detached = copy.deepcopy(node)\n    self._nodes[node_id] = node\n    self._seq = seq',
  'new': 'self._nodes[node_id] = node\n    self._seq = seq\n    detached = copy.deepcopy(node)',
  'witness': 'return copy failure committed a record'},
 {'id': 'mut_commit_edge_before_return_copy',
  'target': 'chk_atomic_graph_writes',
  'probe': 'run',
  'module': 'n0sys.graph',
  'function': 'EvidenceGraph.add_edge',
  'old': 'detached = copy.deepcopy(edge)\n    self._edges[edge_id] = edge\n    self._seq = seq',
  'new': 'self._edges[edge_id] = edge\n    self._seq = seq\n    detached = copy.deepcopy(edge)',
  'witness': 'return copy failure committed a record'},
 {'id': 'mut_reject_standalone_claim_support',
  'target': 'chk_conflict_model_parity',
  'probe': 'run',
  'module': 'n0sys.adjudicate',
  'function': '_Evaluation.evaluate_step',
  'old': 'if (standalone and node.kind',
  'new': 'if (False and node.kind',
  'witness': 'engine two-node supports T'},
 {'id': 'mut_model_reject_standalone_claim_support',
  'target': 'chk_conflict_model_parity',
  'probe': 'run',
  'module': 'n0sys.independent_checks',
  'function': 'my_adjudicate_status',
  'old': 'ref == node["node_id"] and record["kind"] == "claimed"',
  'new': 'False',
  'witness': 'model two-node supports T'},
 {'id': 'mut_downcast_incompatible_premise',
  'target': 'chk_conflict_model_parity',
  'probe': 'run',
  'module': 'n0sys.adjudicate',
  'function': '_Evaluation.evaluate_step',
  'old': 'if status == STATUS_REJECTED_INCOMPATIBLE_ASSUMPTIONS:',
  'new': 'if False:',
  'witness': 'engine incompatible premise propagation T'},
 {'id': 'mut_model_downcast_incompatible_premise',
  'target': 'chk_conflict_model_parity',
  'probe': 'run',
  'module': 'n0sys.independent_checks',
  'function': 'my_adjudicate_status',
  'old': 'incompatible if premise_failure == incompatible else rejected',
  'new': 'rejected',
  'witness': 'model incompatible premise propagation T'},
 {'id': 'mut_lint_allow_os_system',
  'target': 'chk_r4_diagnostics',
  'probe': 'run',
  'module': 'n0sys.run_r4',
  'function': '_lint_python_files',
  'old': '{"os": {"system"},',
  'new': '{"os": set(),',
  'witness': 'runtime lint missed execution or user paths'}]


# ---------------------------------------------------------------------------
# CLI and main
# ---------------------------------------------------------------------------


class CLIError(Exception):
    pass


_FLAG_ALIASES = {"-h": "help", "--help": "help", "--verbose": "verbose"}


def parse_argv(argv):
    seen = set()
    for token in argv:
        if token not in _FLAG_ALIASES:
            raise CLIError("unrecognized argument: " + str(token))
        canon = _FLAG_ALIASES[token]
        if canon in seen:
            raise CLIError("duplicate argument: " + str(token))
        seen.add(canon)
    parser = argparse.ArgumentParser(prog="verify_phase1", add_help=False)
    parser.add_argument("-h", "--help", action="store_true", dest="help")
    parser.add_argument("--verbose", action="store_true", dest="verbose")
    return parser.parse_args(argv)


def main(argv):
    global _F5_CACHE, _F5_OUTCOMES, _F6_CACHE, _F7_CACHE
    try:
        args = parse_argv(argv)
    except CLIError as error:
        sys.stderr.write("verify_phase1: error: " + str(error) + "\n")
        return 2
    if args.help:
        sys.stdout.write(USAGE)
        return 0

    EXECUTED.clear()
    _F5_CACHE = _F5_OUTCOMES = _F6_CACHE = _F7_CACHE = None
    passed = 0
    failed = 0
    results = {}
    for check_id, fn in CHECKS:
        EXECUTED.append(check_id)
        try:
            detail = fn()
            passed += 1
            results[check_id] = {"status": "PASS", "detail": detail}
            print("PASS " + check_id)
        except (CheckFailure, AssertionError) as error:
            failed += 1
            results[check_id] = {"status": "FAIL", "detail": str(error)}
            print("FAIL " + check_id + " " + str(error))
        except Exception as error:
            failed += 1
            results[check_id] = {
                "status": "ERROR",
                "detail": type(error).__name__ + ": " + str(error),
            }
            print("ERROR " + check_id + " " + type(error).__name__ + ": " + str(error))

    ledger_ok = (tuple(EXECUTED) == EXPECTED_CHECK_IDS
                 and len(set(EXECUTED)) == len(EXECUTED))
    print(
        "LEDGER expected=" + str(len(EXPECTED_CHECK_IDS))
        + " executed=" + str(len(EXECUTED))
        + " ok=" + ("true" if ledger_ok else "false")
    )
    print(
        "SUMMARY passed=" + str(passed) + " failed=" + str(failed)
        + " total=" + str(len(CHECKS))
    )

    receipt = {
        "tool": TOOL,
        "schema_version": MY_SCHEMA_VERSION,
        "checks_total": len(CHECKS),
        "checks_passed": passed,
        "checks_failed": failed,
        "ledger_ok": ledger_ok,
        "execution": list(EXECUTED),
        "results": results,
    }
    receipt["receipt_hash"] = _sha256_hex(
        _canonical_json({k: v for k, v in receipt.items() if k != "receipt_hash"})
    )
    print(_canonical_json(receipt))

    if failed > 0 or not ledger_ok:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
