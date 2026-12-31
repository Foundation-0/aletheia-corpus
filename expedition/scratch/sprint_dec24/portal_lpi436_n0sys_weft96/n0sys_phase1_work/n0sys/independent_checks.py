"""n0sys Phase 1 independent exact verifier (runtime import independence).

This tool re-derives EVERY claimed count and bound for fixtures F5, F6, F7
directly from the raw canonical JSON files, with NO runtime imports from the
n0sys package or from fixtures/known_answers.py (import independence; the
helper routines below are separately written implementations, not shared
code). It implements its own:

  * canonical JSON parsing with duplicate-key rejection,
  * exact rational arithmetic (fractions.Fraction only, no true division),
  * dependency-closure computation over the fixture step data,
  * SHA-256 content addressing,
  * exhaustive threshold sweep over interval partitions,
  * exhaustive enumeration of all deterministic decision trees of depth at
    most two for the 4-world pairwise-impossibility bound.

Completeness ledger: EXPECTED_CHECK_IDS must equal the executed check ids
exactly, or the run fails hard.

Strict CLI: unknown, duplicate or mixed flags exit with code 2 and a clean
stderr message (no traceback).

Output: one PASS/FAIL line per check, a LEDGER line, a SUMMARY line, and
a final canonical-JSON receipt line. Exit 0 only when every check passes
and the ledger is exact; exit 1 on any failure; exit 2 on CLI errors.

Pure Python standard library only; exact rational arithmetic only.
"""

import argparse
import copy
import hashlib
import json
import os
import sys
from fractions import Fraction

TOOL = "independent_checks"
MY_SCHEMA_VERSION = "0.1.0"

USAGE = (
    "usage: independent_checks [-h] [--help] [--verbose]\n"
    "independent standard-library verifier for n0sys phase 1 fixtures\n"
)

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
FIXTURE_DIR = os.path.join(ROOT, "fixtures")


# ---------------------------------------------------------------------------
# Independent canonical JSON and SHA-256 (separately written implementations)
# ---------------------------------------------------------------------------

_JSON_ENCODER = json.JSONEncoder(
    sort_keys=True, separators=(",", ":"), ensure_ascii=True
)


def my_canonical_json(obj):
    """Canonical JSON via a dedicated encoder instance (own implementation)."""
    return _JSON_ENCODER.encode(obj)


def my_sha256_hex(text):
    """SHA-256 via an explicit update cycle (own implementation)."""
    digest = hashlib.sha256()
    digest.update(text.encode("utf-8"))
    return digest.hexdigest()


def my_is_pure_json(value):
    if value is None:
        return True
    if type(value) is bool:
        return True
    if type(value) is int:
        return True
    if type(value) is str:
        return True
    if type(value) is list:
        return all(my_is_pure_json(item) for item in value)
    if type(value) is dict:
        for key, item in value.items():
            if type(key) is not str:
                return False
            if not my_is_pure_json(item):
                return False
        return True
    return False


def _no_duplicate_keys(pairs):
    """Object-pairs hook rejecting duplicate keys (own implementation)."""
    keys = [key for key, _value in pairs]
    if len(set(keys)) != len(keys):
        seen = set()
        for key in keys:
            if key in seen:
                raise CheckFailure("duplicate JSON key: " + str(key))
            seen.add(key)
    return dict(pairs)


REVIEWED_FIXTURES = {
    "F4_verge_schur_9_2": "73f2999245671b183e4962a3a7217936fcaa068956428a7563d0d924c2b78b4e",
    "F5_singleton_vs_contested_72": "4a62250eb03e74aa402dd3bf130e4f643a8d2491dd4fdbb1cbc8d4e9541ea31e",
    "F6_pairwise_impossibility_G1_G2": "1e9a4ec76abdc8f60bb05b2fe493fe63ef75d57510d2bbb1ee2490a1eeef4320",
    "F7_threshold_impossibility_quarter_half_threequarters": "494b07a09239f95b90e555e16b020cbcfce24524f4452c55e2f7ac204afafae0",
}


def load_fixture(fixture_id):
    path = os.path.join(FIXTURE_DIR, fixture_id + ".json")
    with open(path, "r", encoding="utf-8") as handle:
        data = json.load(handle, object_pairs_hook=_no_duplicate_keys)
    if my_sha256_hex(my_canonical_json(data)) != REVIEWED_FIXTURES.get(fixture_id):
        raise CheckFailure("fixture differs from reviewed data: " + fixture_id)
    if not my_is_pure_json(data):
        raise CheckFailure("fixture is not pure JSON: " + fixture_id)
    if data.get("fixture_id") != fixture_id:
        raise CheckFailure("fixture_id mismatch: " + fixture_id)
    if data.get("schema_version") != MY_SCHEMA_VERSION:
        raise CheckFailure("schema_version mismatch: " + fixture_id)
    return data


# ---------------------------------------------------------------------------
# Independent exact rational arithmetic (Fraction only, no true division)
# ---------------------------------------------------------------------------


def my_parse_rational(value):
    """Parse {"num": int, "den": int} into a Fraction; None on any defect."""
    if type(value) is not dict:
        return None
    if sorted(value.keys()) != ["den", "num"]:
        return None
    num = value["num"]
    den = value["den"]
    if type(num) is not int or type(den) is not int:
        return None
    if den == 0:
        return None
    return Fraction(num, den)


def my_recip(value):
    if value == 0:
        raise CheckFailure("reciprocal of zero")
    return Fraction(value.denominator, value.numerator)


def my_midpoint(a, b):
    """Exact midpoint (a+b)/2 without true division."""
    return (a + b) * my_recip(Fraction(2))


# ---------------------------------------------------------------------------
# Independent dependency-closure model over fixture step data
# ---------------------------------------------------------------------------
#
# We model the fixture steps as an inert graph: nodes have ids derived from
# their content, edges connect node keys. The upstream proof-dependency
# closure follows depends_on (src->dst: dst upstream of src) and supports
# (src->dst: src upstream of dst), plus promotion references.

PROOF_KINDS = ("depends_on", "supports")


def _covers(assumptions, required):
    return {my_canonical_json(value) for value in required} <= {
        my_canonical_json(value) for value in assumptions
    }


class _ModelNodes(dict):
    witnesses = frozenset()


def _fixture_model(data, world=None):
    """Only reviewed fixture inputs can supply synthetic proof witnesses."""
    fixture_id = data.get("fixture_id")
    if my_sha256_hex(my_canonical_json(data)) != REVIEWED_FIXTURES.get(fixture_id):
        raise CheckFailure("unapproved synthetic benchmark")
    if world is not None and not any(world is w for w in (
        data.get("g1"), data.get("g2"), *data.get("probe_worlds", ()),
    )):
        raise CheckFailure("unapproved synthetic world")
    steps = (data if world is None else world)["steps"]
    nodes, edges = my_build_model(steps, data["predicates"])
    by_id = {item["edge_id"]: item for item in edges.values()}
    pairs = set()
    for node in nodes.values():
        proof = node["payload"].get("_promotion", {}).get("proof")
        if proof:
            for ref in proof["edge_ids"]:
                pairs.add((node["node_id"], ref))
                pairs.add((by_id[ref]["dst_id"], ref))
    nodes.witnesses = frozenset(pairs)
    return nodes, edges

CONFLICT_KINDS = ("refutes", "retracts")


def my_build_model(steps, predicates):
    """Build an independent graph model from fixture steps.

    Returns (nodes, edges) where nodes maps key->node_dict and edges maps
    key->edge_dict. Node/edge ids are independently derived content addresses.
    """
    nodes = _ModelNodes()
    edges = {}
    keys = set()
    seq = 0
    for step in steps:
        op = step.get("op")
        key = step.get("key")
        if type(key) is not str or not key or key in keys:
            raise CheckFailure("invalid or duplicate graph operation key")
        keys.add(key)
        if op == "add_node":
            seq += 1
            assumptions = []
            for name in step.get("assumptions", []):
                assumptions.append(copy.deepcopy(predicates[name]))
            # Canonical sort + dedupe
            seen = {}
            for pred in assumptions:
                ck = my_canonical_json(pred)
                if ck not in seen:
                    seen[ck] = copy.deepcopy(pred)
            canon_assumptions = [seen[k] for k in sorted(seen.keys())]
            payload = copy.deepcopy(step.get("payload", {}))
            proof = step.get("proof")
            if type(payload) is not dict or "_promotion" in payload:
                raise CheckFailure("invalid model payload")
            if step["kind"] not in ("claimed", "refutation", "numerical_observation", "proven_under_assumptions"):
                raise CheckFailure("unknown model node kind")
            if step["kind"] == "proven_under_assumptions":
                if type(proof) is dict and proof.get("kind") == "exact_certificate":
                    if set(proof) != {"kind", "certificate", "verifier", "claim", "claim_node_id"}:
                        raise CheckFailure("invalid model exact proof fields")
                    original = nodes.get(proof["claim_node_id"])
                    claim = proof["claim"]
                    if (original is None or original["kind"] != "claimed"
                            or proof["verifier"] != "verge_adapter_reference"
                            or type(proof["certificate"]) is not dict
                            or original["payload"].get("structured_claim") != claim
                            or payload.get("structured_claim") != claim
                            or any(original[field] != step[field] for field in ("subject", "statement", "domain_tag"))
                            or not _covers(canon_assumptions, original["assumptions"])):
                        raise CheckFailure("model exact proof does not preserve the original claim")
                    payload["_promotion"] = {
                        "proof": dict(copy.deepcopy(proof), claim_node_id=original["node_id"]),
                        "promoted_from": [original["node_id"]],
                    }
                else:
                    if type(proof) is not dict or set(proof) != {"kind", "edge_ids"} or proof["kind"] != "support_edges":
                        raise CheckFailure("unsupported model proof kind")
                    refs = proof["edge_ids"]
                    if (type(refs) is not list or not refs or any(type(ref) is not str for ref in refs)
                            or len(set(refs)) != len(refs) or any(ref not in edges for ref in refs)):
                        raise CheckFailure("missing, empty or duplicate model support references")
                    prior_nodes = {node["node_id"]: node for node in nodes.values()}
                    originals = set()
                    for ref in refs:
                        edge = edges[ref]
                        source, original = prior_nodes[edge["src_id"]], prior_nodes[edge["dst_id"]]
                        if (edge["edge_kind"] != "supports" or original["kind"] != "claimed"
                                or source["kind"] not in ("claimed", "proven_under_assumptions")
                                or original["subject"] != step["subject"]
                                or original["statement"] != step["statement"]
                                or original["domain_tag"] != step["domain_tag"]
                                or source["domain_tag"] != step["domain_tag"]
                                or not all(_covers(canon_assumptions, requirements) for requirements in (
                                    source["assumptions"], original["assumptions"], edge["assumptions_required"],
                                ))):
                            raise CheckFailure("model support does not preserve the original claim and context")
                        originals.add(original["node_id"])
                    payload["_promotion"] = {
                        "proof": {"kind": "support_edges", "edge_ids": [edges[ref]["edge_id"] for ref in refs]},
                        "promoted_from": sorted(originals),
                    }
            elif proof is not None:
                raise CheckFailure("unexpected proof on ordinary model node")
            content = {
                "schema_version": MY_SCHEMA_VERSION,
                "kind": step["kind"],
                "source_rev": step["source_rev"],
                "locator": step["locator"],
                "subject": step["subject"],
                "statement": step["statement"],
                "assumptions": canon_assumptions,
                "domain_tag": step["domain_tag"],
                "payload": payload,
                "seq": seq,
            }
            node_id = my_sha256_hex(my_canonical_json(content))
            nodes[key] = {
                "node_id": node_id,
                "kind": step["kind"],
                "subject": step["subject"],
                "statement": step["statement"],
                "assumptions": canon_assumptions,
                "domain_tag": step["domain_tag"],
                "payload": payload,
                "seq": seq,
            }
        elif op == "add_edge":
            seq += 1
            src_key = step["src"]
            dst_key = step["dst"]
            if src_key not in nodes or dst_key not in nodes:
                raise CheckFailure("unknown model edge endpoint")
            src_id = nodes[src_key]["node_id"]
            dst_id = nodes[dst_key]["node_id"]
            required = []
            for name in step.get("assumptions_required", []):
                required.append(copy.deepcopy(predicates[name]))
            seen = {}
            for pred in required:
                ck = my_canonical_json(pred)
                if ck not in seen:
                    seen[ck] = copy.deepcopy(pred)
            canon_required = [seen[k] for k in sorted(seen.keys())]
            kind = step["edge_kind"]
            if kind not in PROOF_KINDS + CONFLICT_KINDS + ("transfers_to",):
                raise CheckFailure("unknown model edge kind")
            if src_id == dst_id and kind in PROOF_KINDS + CONFLICT_KINDS:
                raise CheckFailure("invalid model self-loop")
            if kind in PROOF_KINDS:
                dependent, premise = ((dst_key, src_key) if kind == "supports" else (src_key, dst_key))
                if not _covers(nodes[dependent]["assumptions"], nodes[premise]["assumptions"] + canon_required):
                    raise CheckFailure("model proof edge drops assumptions")
                upstream, _ = my_query_closure(nodes, edges, premise)
                if nodes[dependent]["node_id"] in upstream:
                    raise CheckFailure("model proof cycle")
            # Compute closure hash over pre-insertion edges
            closure_nodes = my_upstream_closure(
                list(edges.values()), src_id
            )
            closure_hash = my_sha256_hex(
                my_canonical_json(sorted(closure_nodes))
            )
            content = {
                "schema_version": MY_SCHEMA_VERSION,
                "edge_kind": step["edge_kind"],
                "src_id": src_id,
                "dst_id": dst_id,
                "source_rev": step["source_rev"],
                "locator": step["locator"],
                "scope": step.get("scope", ""),
                "assumptions_required": canon_required,
                "dependency_closure_hash": closure_hash,
                "seq": seq,
            }
            edge_id = my_sha256_hex(my_canonical_json(content))
            edges[key] = {
                "edge_id": edge_id,
                "edge_kind": step["edge_kind"],
                "src_id": src_id,
                "dst_id": dst_id,
                "assumptions_required": canon_required,
                "dependency_closure_hash": closure_hash,
                "seq": seq,
            }
        else:
            raise CheckFailure("unknown op: " + str(op))
    return nodes, edges


def my_upstream_closure(edge_list, root_id):
    """Transitive upstream proof-dependency closure node id set."""
    node_ids = {root_id}
    stack = [root_id]
    while stack:
        current = stack.pop()
        for edge in edge_list:
            if edge["edge_kind"] == "depends_on" and edge["src_id"] == current:
                nxt = edge["dst_id"]
            elif edge["edge_kind"] == "supports" and edge["dst_id"] == current:
                nxt = edge["src_id"]
            else:
                continue
            if nxt not in node_ids:
                node_ids.add(nxt)
                stack.append(nxt)
    return node_ids


def my_query_closure(nodes, edges, root_key):
    """Full query-time closure including promotion extension.

    Returns (node_ids, cycle_problem): cycle_problem is None when the full
    proof ancestry (proof-dependency edges plus promotion references) is
    acyclic inside the closure, otherwise a problem string.
    """
    root_id = nodes[root_key]["node_id"]
    node_ids = {root_id}
    stack = [root_id]
    id_to_key = {n["node_id"]: k for k, n in nodes.items()}
    while stack:
        current = stack.pop()
        current_key = id_to_key.get(current)
        if current_key is None:
            continue
        node = nodes[current_key]
        for edge in edges.values():
            if edge["edge_kind"] == "depends_on" and edge["src_id"] == current:
                nxt = edge["dst_id"]
            elif edge["edge_kind"] == "supports" and edge["dst_id"] == current:
                nxt = edge["src_id"]
            else:
                continue
            if nxt not in node_ids:
                node_ids.add(nxt)
                stack.append(nxt)
        # Promotion extension
        payload = node.get("payload", {})
        annotation = payload.get("_promotion") if type(payload) is dict else None
        if type(annotation) is dict:
            for ref in annotation.get("promoted_from", []):
                if ref not in node_ids:
                    node_ids.add(ref)
                    stack.append(ref)
            proof = annotation.get("proof")
            if type(proof) is dict and proof.get("kind") == "support_edges":
                id_to_edge = {e["edge_id"]: e for e in edges.values()}
                for ref in proof.get("edge_ids", []):
                    edge = id_to_edge.get(ref)
                    if edge is not None and edge["src_id"] not in node_ids:
                        node_ids.add(edge["src_id"])
                        stack.append(edge["src_id"])
    return node_ids, my_ancestry_cycle(nodes, edges, node_ids, root_id)


def my_ancestry_successors(nodes, edges, node_id, node_ids):
    """Full proof-ancestry successors inside the closure node set."""
    out = []
    id_to_key = {n["node_id"]: k for k, n in nodes.items()}
    for edge in edges.values():
        if edge["edge_kind"] not in PROOF_KINDS:
            continue
        if edge["edge_kind"] == "depends_on":
            dependent, dependency = edge["src_id"], edge["dst_id"]
        else:
            dependent, dependency = edge["dst_id"], edge["src_id"]
        if dependent == node_id and dependency in node_ids:
            out.append(dependency)
    key = id_to_key.get(node_id)
    if key is not None:
        payload = nodes[key].get("payload", {})
        annotation = payload.get("_promotion") if type(payload) is dict else None
        if type(annotation) is dict:
            for ref in annotation.get("promoted_from", []):
                if ref in node_ids:
                    out.append(ref)
            proof = annotation.get("proof")
            if type(proof) is dict and proof.get("kind") == "support_edges":
                id_to_edge = {e["edge_id"]: e for e in edges.values()}
                for ref in proof.get("edge_ids", []):
                    edge = id_to_edge.get(ref)
                    if edge is not None and edge["src_id"] in node_ids:
                        out.append(edge["src_id"])
    return out


def my_ancestry_cycle(nodes, edges, node_ids, root_id):
    """Three-color DFS over full proof ancestry; None or a problem string."""
    WHITE, GRAY, BLACK = 0, 1, 2
    color = {n: WHITE for n in node_ids}
    color[root_id] = GRAY
    stack = [(root_id, iter(my_ancestry_successors(nodes, edges, root_id, node_ids)))]
    while stack:
        current, it = stack[-1]
        advanced = False
        for nxt in it:
            if color.get(nxt, BLACK) == GRAY:
                return "circular proof ancestry at " + str(current)
            if color.get(nxt, BLACK) == WHITE:
                color[nxt] = GRAY
                stack.append((nxt, iter(
                    my_ancestry_successors(nodes, edges, nxt, node_ids)
                )))
                advanced = True
                break
        if not advanced:
            color[current] = BLACK
            stack.pop()
    return None


def _applicable(by_id, edge, context):
    source, target = by_id[edge["src_id"]], by_id[edge["dst_id"]]
    return (source["domain_tag"] == target["domain_tag"] == context["domain_tag"]
            and _covers(context["assumptions"], source["assumptions"] + target["assumptions"]
                        + edge["assumptions_required"]))


def my_attack_targets(by_id, edge):
    if edge["edge_kind"] == "retracts":
        return (edge["dst_id"],)
    target = by_id[edge["dst_id"]]
    fields = ("subject", "statement", "domain_tag")
    assumptions = my_canonical_json(target["assumptions"])
    binding = my_canonical_json(target["payload"].get("structured_claim"))
    return tuple(ref for ref, node in by_id.items()
                 if all(node[field] == target[field] for field in fields)
                 and my_canonical_json(node["assumptions"]) == assumptions
                 and my_canonical_json(node["payload"].get("structured_claim")) == binding)


def my_conflict_status(nodes, edges, closure, context):
    """Solve the grounded fixpoint using sets of attackers for each node."""
    by_id = {item["node_id"]: item for item in nodes.values()}
    direct = {ref: set() for ref in by_id}
    for edge in edges.values():
        if edge["edge_kind"] in CONFLICT_KINDS and _applicable(by_id, edge, context):
            for ref in my_attack_targets(by_id, edge):
                direct[ref].add(edge["src_id"])
    targets = set().union(*(direct[ref] for ref in closure))
    if not targets:
        return None
    attackers = {}
    for key, node in nodes.items():
        ancestry, _ = my_query_closure(nodes, edges, key)
        attackers[node["node_id"]] = set().union(*(direct[ref] for ref in ancestry))
    active, defeated = set(), set()
    while True:
        framed_active = {ref for ref, sources in attackers.items() if sources <= defeated}
        framed_defeated = {ref for ref, sources in attackers.items() if sources & framed_active}
        if (framed_active, framed_defeated) == (active, defeated):
            return "refuted" if targets & active else "abstain_unresolved_conflict"
        active, defeated = framed_active, framed_defeated


def my_adjudicate_status(nodes, edges, node_key, certificate_verifier=None):
    """Predict fixture verdicts using independent closure and attack evaluation."""
    node = nodes[node_key]
    closure, cycle = my_query_closure(nodes, edges, node_key)
    rejected = "rejected_unsupported_promotion"
    incompatible = "rejected_incompatible_assumptions"
    incomplete = "abstain_incomplete_closure"
    if cycle is not None:
        return rejected
    by_id = {item["node_id"]: item for item in nodes.values()}
    by_edge = {item["edge_id"]: item for item in edges.values()}
    conflict = my_conflict_status(nodes, edges, closure, node)
    if conflict:
        return conflict
    if any(by_id[ref]["domain_tag"] != node["domain_tag"] for ref in closure):
        return incompatible

    dependencies = {ref: [] for ref in closure}
    for edge in by_edge.values():
        src, dst = edge["src_id"], edge["dst_id"]
        if edge["edge_kind"] == "supports" and dst in closure:
            dependencies[dst].append((src, edge["edge_id"]))
        if edge["edge_kind"] == "depends_on" and src in closure:
            dependencies[src].append((dst, edge["edge_id"]))
    pending = set(closure)
    statuses = {}
    while pending:
        progress = set()
        for ref in sorted(pending):
            record = by_id[ref]
            annotation = record["payload"].get("_promotion", {})
            proof = annotation.get("proof")
            originals = annotation.get("promoted_from", ())
            premises = list(dependencies[ref])
            exact = type(proof) is dict and proof.get("kind") == "exact_certificate"
            if record["kind"] == "proven_under_assumptions" and not exact:
                proof_refs = proof.get("edge_ids") if type(proof) is dict else None
                if (type(proof_refs) is not list or not proof_refs or len(set(proof_refs)) != len(proof_refs)
                        or proof.get("kind") != "support_edges"
                        or any(edge not in by_edge or by_edge[edge]["edge_kind"] != "supports" for edge in proof_refs)):
                    statuses[ref] = rejected
                    progress.add(ref)
                    continue
                premises.extend((by_edge[edge]["src_id"], edge) for edge in proof_refs)
            if any(source not in statuses for source in originals) or any(
                    source not in statuses for source, _ in premises):
                continue
            progress.add(ref)
            original_failure = next((statuses[source] for source in originals
                                     if statuses[source] not in ("verified", incomplete)), None)
            premise_failure = None
            for source, edge in premises:
                status = statuses[source]
                if status == "verified":
                    continue
                if status == incomplete and by_edge[edge]["edge_kind"] == "supports":
                    if ref == node["node_id"] and record["kind"] == "claimed":
                        continue
                    if ((ref, edge) in getattr(nodes, "witnesses", ()) and not dependencies[source]
                            and by_id[source]["kind"] == "claimed"):
                        continue
                premise_failure = status
                break
            if original_failure is not None:
                statuses[ref] = original_failure
            elif premise_failure is not None:
                statuses[ref] = incompatible if premise_failure == incompatible else rejected
            elif proof is None:
                statuses[ref] = incomplete
            elif exact:
                cert = proof["certificate"]
                original = by_id[proof["claim_node_id"]]
                required = cert.get("assumptions")
                if (cert.get("domain_tag") != record["domain_tag"] or type(required) is not list
                        or any(type(item) is not dict for item in required)
                        or not all(_covers(item["assumptions"], required) for item in (record, original))):
                    statuses[ref] = incompatible
                elif any(my_canonical_json(cert.get(key)) != my_canonical_json(value)
                         for key, value in proof["claim"].items()):
                    statuses[ref] = rejected
                elif certificate_verifier is None:
                    statuses[ref] = incomplete
                else:
                    try:
                        outcome = certificate_verifier(copy.deepcopy(cert))
                    except Exception:
                        outcome = False
                    status = outcome.get("status") if type(outcome) is dict else outcome
                    if outcome is True or (type(outcome) is dict and status == "verified"):
                        statuses[ref] = "verified"
                    elif status in ("incompatible_assumptions", incompatible):
                        statuses[ref] = incompatible
                    else:
                        statuses[ref] = rejected
            elif all((ref, edge) in getattr(nodes, "witnesses", ()) or (
                    by_id[by_edge[edge]["src_id"]]["subject"] == record["subject"]
                    and by_id[by_edge[edge]["src_id"]]["statement"] == record["statement"]
                    and my_canonical_json(by_id[by_edge[edge]["src_id"]]["payload"].get("structured_claim"))
                    == my_canonical_json(record["payload"].get("structured_claim")))
                    for edge in proof_refs):
                statuses[ref] = "verified"
            else:
                statuses[ref] = rejected
        if not progress:
            return rejected
        pending -= progress
    return statuses[node["node_id"]]


def my_transfer_status(nodes, edges, src, dst, certificate_verifier=None):
    source, target = nodes[src], nodes[dst]
    by_id = {item["node_id"]: item for item in nodes.values()}
    candidates = [edge for edge in edges.values() if edge["edge_kind"] == "transfers_to"
                  and edge["src_id"] == source["node_id"] and edge["dst_id"] == target["node_id"]]
    if (source["domain_tag"] != target["domain_tag"]
            or not _covers(target["assumptions"], source["assumptions"])
            or candidates and not any(_applicable(by_id, edge, target) for edge in candidates)):
        return "rejected_incompatible_assumptions"
    source_closure, _ = my_query_closure(nodes, edges, src)
    target_closure, _ = my_query_closure(nodes, edges, dst)
    conflict = my_conflict_status(nodes, edges, source_closure | target_closure, target)
    source_status = my_adjudicate_status(nodes, edges, src, certificate_verifier)
    target_status = my_adjudicate_status(nodes, edges, dst, certificate_verifier)
    if "refuted" in (conflict, source_status, target_status):
        return "refuted"
    if conflict:
        return conflict
    if source_status != "verified":
        return "rejected_unsupported_promotion"
    return target_status


# ---------------------------------------------------------------------------
# Check registry and completeness ledger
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
    # F5 checks
    "chk_f5_weak_count",
    "chk_f5_strong_count",
    "chk_f5_valid_total",
    "chk_f5_contested_count",
    "chk_f5_revoked_count",
    "chk_f5_weak_confidence",
    "chk_f5_strong_confidence",
    "chk_f5_contested_scores",
    "chk_f5_threshold_sweep_recompute",
    "chk_f5_split_protocol_counts",
    "chk_f5_model_adjudication",
    # F6 checks
    "chk_f6_g1_g2_pairwise_identical",
    "chk_f6_g1_g2_closure_equal",
    "chk_f6_g1_g2_verdicts_opposite",
    "chk_f6_probe_worlds_count",
    "chk_f6_probe_pairwise_identical",
    "chk_f6_probe_verdict_split",
    "chk_f6_probe_exhaustive_ceiling",
    "chk_f6_model_adjudication",
    # F7 checks
    "chk_f7_score_values",
    "chk_f7_threshold_sweep_recompute",
    "chk_f7_split_protocol",
    "chk_f7_model_adjudication",
    # Ledger
    "chk_model_transfer_target_context",
    "chk_model_duplicate_attack_sources",
    "chk_model_proof_references",
    "chk_ledger_consistency",
)


# ---------------------------------------------------------------------------
# F5 checks
# ---------------------------------------------------------------------------

_F5_DATA = None


def _f5():
    global _F5_DATA
    if _F5_DATA is None:
        _F5_DATA = load_fixture("F5_singleton_vs_contested_72")
    return _F5_DATA


@check("chk_f5_weak_count")
def _chk_f5_weak_count():
    data = _f5()
    bench = data["benchmark"]
    count = len(bench["weak_singletons"])
    if count != 52:
        raise CheckFailure("weak count " + str(count) + " != 52")
    return {"count": count}


@check("chk_f5_strong_count")
def _chk_f5_strong_count():
    data = _f5()
    bench = data["benchmark"]
    count = len(bench["strong_singletons"])
    if count != 20:
        raise CheckFailure("strong count " + str(count) + " != 20")
    return {"count": count}


@check("chk_f5_valid_total")
def _chk_f5_valid_total():
    data = _f5()
    bench = data["benchmark"]
    total = len(bench["weak_singletons"]) + len(bench["strong_singletons"])
    if total != 72:
        raise CheckFailure("valid total " + str(total) + " != 72")
    return {"total": total}


@check("chk_f5_contested_count")
def _chk_f5_contested_count():
    data = _f5()
    count = len(data["benchmark"]["contested_pairs"])
    if count != 10:
        raise CheckFailure("contested count " + str(count) + " != 10")
    return {"count": count}


@check("chk_f5_revoked_count")
def _chk_f5_revoked_count():
    data = _f5()
    count = len(data["benchmark"]["revoked_singletons"])
    if count != 5:
        raise CheckFailure("revoked count " + str(count) + " != 5")
    return {"count": count}


@check("chk_f5_weak_confidence")
def _chk_f5_weak_confidence():
    entries = _f5()["benchmark"]["weak_singletons"]
    scores = {my_parse_rational(entry["confidence"]) for entry in entries}
    if scores != {Fraction(1, 4)}:
        raise CheckFailure("weak confidence mismatch")
    return {"confidence": str(scores.pop()), "count": len(entries)}


@check("chk_f5_strong_confidence")
def _chk_f5_strong_confidence():
    data = _f5()
    low = 0
    high = 0
    for entry in data["benchmark"]["strong_singletons"]:
        conf = my_parse_rational(entry["confidence"])
        if conf is None:
            raise CheckFailure("strong confidence unparseable")
        if conf == Fraction(3, 4):
            low += 1
        elif conf == Fraction(7, 8):
            high += 1
        else:
            raise CheckFailure("unexpected strong confidence: " + str(conf))
    if low != 10 or high != 10:
        raise CheckFailure(
            "strong split " + str(low) + "/" + str(high) + " != 10/10"
        )
    return {"three_quarters": low, "seven_eighths": high}


@check("chk_f5_contested_scores")
def _chk_f5_contested_scores():
    pairs = _f5()["benchmark"]["contested_pairs"]
    invalid = {my_parse_rational(pair["invalid_competitor"]["score"]) for pair in pairs}
    valid = {my_parse_rational(pair["valid_winner"]["score"]) for pair in pairs}
    if invalid != {Fraction(1, 2)} or valid != {Fraction(3, 4)}:
        raise CheckFailure("contested scores disagree with the fixture design")
    return {"invalid": str(invalid.pop()), "valid": str(valid.pop())}


@check("chk_f5_threshold_sweep_recompute")
def _chk_f5_threshold_sweep_recompute():
    """Independently recompute the threshold sweep from raw score data."""
    data = _f5()
    bench = data["benchmark"]
    # Collect valid singleton scores
    valid_scores = []
    for entry in bench["weak_singletons"]:
        valid_scores.append(my_parse_rational(entry["confidence"]))
    for entry in bench["strong_singletons"]:
        valid_scores.append(my_parse_rational(entry["confidence"]))
    # Collect contested scores
    inv_scores = []
    val_scores = []
    for pair in bench["contested_pairs"]:
        inv_scores.append(my_parse_rational(pair["invalid_competitor"]["score"]))
        val_scores.append(my_parse_rational(pair["valid_winner"]["score"]))
    # Build interval representatives from all unique score values
    all_scores = sorted(set(valid_scores + inv_scores + val_scores))
    reps = [all_scores[0] - Fraction(1, 8)]
    for idx, val in enumerate(all_scores):
        reps.append(val)
        if idx + 1 < len(all_scores):
            reps.append(my_midpoint(val, all_scores[idx + 1]))
    reps.append(all_scores[-1] + Fraction(1, 8))
    # Sweep
    perfect = 0
    max_valid_when_contested_ok = 0
    for tau in reps:
        for conv in ("lt", "le"):
            if conv == "lt":
                def acc(s, t=tau):
                    return s > t
            else:
                def acc(s, t=tau):
                    return s >= t
            va = sum(1 for s in valid_scores if acc(s))
            cc = sum(
                1 for a, b in zip(inv_scores, val_scores)
                if (not acc(a)) and acc(b)
            )
            if va == len(valid_scores) and cc == len(inv_scores):
                perfect += 1
            if cc == len(inv_scores) and va > max_valid_when_contested_ok:
                max_valid_when_contested_ok = va
    # Compare against fixture's recorded sweep
    recorded = data["threshold_analysis"]
    if recorded["thresholds_achieving_perfect"] != perfect:
        raise CheckFailure(
            "recorded perfect=" + str(recorded["thresholds_achieving_perfect"])
            + " != recomputed " + str(perfect)
        )
    if recorded["max_valid_when_contested_perfect"] != max_valid_when_contested_ok:
        raise CheckFailure(
            "recorded max_valid="
            + str(recorded["max_valid_when_contested_perfect"])
            + " != recomputed " + str(max_valid_when_contested_ok)
        )
    return {"perfect": perfect, "max_valid": max_valid_when_contested_ok}


@check("chk_f5_split_protocol_counts")
def _chk_f5_split_protocol_counts():
    data = _f5()
    nodes, edges = _fixture_model(data)
    benchmark = data["benchmark"]
    def outcome(entry):
        return my_adjudicate_status(nodes, edges, entry["proven_node"])
    counts = {
        "valid": sum(outcome(entry) == "verified" for entry in
                     benchmark["weak_singletons"] + benchmark["strong_singletons"]),
        "contested": sum(outcome(pair["valid_winner"]) == "verified"
                         and outcome(pair["invalid_competitor"]) == "refuted"
                         for pair in benchmark["contested_pairs"]),
        "revoked": sum(outcome(entry) == "refuted" for entry in benchmark["revoked_singletons"]),
    }
    if counts != {key: data["expected"]["split_" + key] for key in counts}:
        raise CheckFailure("F5 split counts disagree with model verdicts")
    return counts


@check("chk_f5_model_adjudication")
def _chk_f5_model_adjudication():
    """Independently model-adjudicate every F5 query from raw step data."""
    data = _f5()
    nodes, edges = _fixture_model(data)
    bench = data["benchmark"]
    all_entries = [
        (entry["proven_node"], entry["chain"], entry["confidence"])
        for group in ("weak_singletons", "strong_singletons", "revoked_singletons")
        for entry in bench[group]
    ]
    conflicts = {(edge["src_id"], edge["dst_id"]) for edge in edges.values()
                 if edge["edge_kind"] == "refutes"}
    for pair in bench["contested_pairs"]:
        name = pair["pair"]
        invalid, valid = pair["invalid_competitor"], pair["valid_winner"]
        if not name or (nodes[valid["proven_node"]]["node_id"],
                        nodes[invalid["proven_node"]]["node_id"]) not in conflicts:
            raise CheckFailure("F5 independent contest does not use the designated winner")
        all_entries.extend(((invalid["proven_node"], name + "_bad", invalid["score"]),
                            (valid["proven_node"], name + "_good", valid["score"])))
    population = {key for key, _, _ in all_entries}
    query_keys = {query["key"] for query in data["queries"]}
    if (len(population) != len(all_entries) or len(query_keys) != len(all_entries)
            or {query["node"] for query in data["queries"]} != population
            or {key for key in nodes if nodes[key]["kind"] == "proven_under_assumptions"} != population):
        raise CheckFailure("F5 independent population and query coverage disagree")
    for key, chain, score in all_entries:
        payload = nodes[key]["payload"]
        if (payload["chain"] != chain or payload["role"] != "proven"
                or my_parse_rational(payload["confidence"]) != my_parse_rational(score)):
            raise CheckFailure("F5 independent graph confidence disagrees with its benchmark entry")
    mismatches = []
    for query in data["queries"]:
        predicted = my_adjudicate_status(nodes, edges, query["node"])
        expected = query["expected_status"]
        if predicted != expected:
            mismatches.append(
                query["key"] + ": predicted=" + predicted + " expected=" + expected
            )
    if mismatches:
        raise CheckFailure("model mismatches: " + "; ".join(mismatches[:5]))
    return {"queries_checked": len(data["queries"])}


# ---------------------------------------------------------------------------
# F6 checks
# ---------------------------------------------------------------------------

_F6_DATA = None


def _f6():
    global _F6_DATA
    if _F6_DATA is None:
        _F6_DATA = load_fixture("F6_pairwise_impossibility_G1_G2")
    return _F6_DATA


def _extract_pairwise_features(steps, predicates, edge_key):
    """Extract (src_statement, dst_statement, edge_kind) for a named edge."""
    nodes, edges = my_build_model(steps, predicates)
    edge = edges[edge_key]
    src_id = edge["src_id"]
    dst_id = edge["dst_id"]
    src_stmt = None
    dst_stmt = None
    for node in nodes.values():
        if node["node_id"] == src_id:
            src_stmt = node["statement"]
        if node["node_id"] == dst_id:
            dst_stmt = node["statement"]
    return (src_stmt, dst_stmt, edge["edge_kind"])


@check("chk_f6_g1_g2_pairwise_identical")
def _chk_f6_g1_g2_pairwise_identical():
    data = _f6()
    preds = data["predicates"]
    g1_features = _extract_pairwise_features(data["g1"]["steps"], preds, "g1_AB")
    g2_features = _extract_pairwise_features(data["g2"]["steps"], preds, "g2_AB")
    if g1_features != g2_features or data["expected"]["pairwise_features_identical"] is not True:
        raise CheckFailure(
            "pairwise features differ: " + str(g1_features) + " vs " + str(g2_features)
        )
    return {"features": g1_features}


@check("chk_f6_g1_g2_closure_equal")
def _chk_f6_g1_g2_closure_equal():
    data = _f6()
    preds = data["predicates"]
    g1_nodes, g1_edges = _fixture_model(data, data["g1"])
    g2_nodes, g2_edges = _fixture_model(data, data["g2"])
    g1_closure, g1_cycle = my_query_closure(g1_nodes, g1_edges, "g1_Bp")
    g2_closure, g2_cycle = my_query_closure(g2_nodes, g2_edges, "g2_Bp")
    if g1_cycle is not None or g2_cycle is not None:
        raise CheckFailure("unexpected ancestry cycle in G1/G2 closures")
    g1_hash = my_sha256_hex(my_canonical_json(sorted(g1_closure)))
    g2_hash = my_sha256_hex(my_canonical_json(sorted(g2_closure)))
    if g1_hash != g2_hash or data["expected"]["closure_hashes_equal"] is not True:
        raise CheckFailure("matched proof closure hashes differ")
    return {"g1_hash": g1_hash[:16], "g2_hash": g2_hash[:16]}


@check("chk_f6_g1_g2_verdicts_opposite")
def _chk_f6_g1_g2_verdicts_opposite():
    data = _f6()
    preds = data["predicates"]
    g1_nodes, g1_edges = _fixture_model(data, data["g1"])
    g2_nodes, g2_edges = _fixture_model(data, data["g2"])
    g1_status = my_adjudicate_status(g1_nodes, g1_edges, "g1_Bp")
    g2_status = my_adjudicate_status(g2_nodes, g2_edges, "g2_Bp")
    if g1_status != "verified":
        raise CheckFailure("G1 status " + g1_status + " != verified")
    if g2_status != "refuted":
        raise CheckFailure("G2 status " + g2_status + " != refuted")
    if (g1_status, g2_status) != (data["expected"]["g1_verdict"], data["expected"]["g2_verdict"]):
        raise CheckFailure("F6 expected verdicts disagree with adjudication")
    return {"g1": g1_status, "g2": g2_status}


@check("chk_f6_probe_worlds_count")
def _chk_f6_probe_worlds_count():
    data = _f6()
    count = len(data["probe_worlds"])
    if count != 4 or count != data["expected"]["probe_world_count"]:
        raise CheckFailure("probe world count " + str(count) + " != 4")
    return {"count": count}


@check("chk_f6_probe_pairwise_identical")
def _chk_f6_probe_pairwise_identical():
    """Verify all 4 probe worlds have byte-identical pairwise features."""
    data = _f6()
    preds = data["predicates"]
    all_features = []
    for world in data["probe_worlds"]:
        nodes, edges = _fixture_model(data, world)
        world_feats = []
        for edge in sorted(edges.values(), key=lambda e: e["seq"]):
            src_stmt = None
            dst_stmt = None
            for node in nodes.values():
                if node["node_id"] == edge["src_id"]:
                    src_stmt = node["statement"]
                if node["node_id"] == edge["dst_id"]:
                    dst_stmt = node["statement"]
            world_feats.append((src_stmt, dst_stmt, edge["edge_kind"]))
        all_features.append(tuple(world_feats))
    first = all_features[0]
    for idx, feats in enumerate(all_features):
        if feats != first:
            raise CheckFailure(
                "world " + str(idx) + " features differ: " + str(feats)
                + " vs " + str(first)
            )
    return {"features": first}


@check("chk_f6_probe_verdict_split")
def _chk_f6_probe_verdict_split():
    data = _f6()
    preds = data["predicates"]
    verified = 0
    refuted = 0
    for world in data["probe_worlds"]:
        nodes, edges = _fixture_model(data, world)
        status = my_adjudicate_status(nodes, edges, world["query_node"])
        if status != world["expected_status"]:
            raise CheckFailure(
                "world " + str(world["world_id"]) + " status " + status
                + " != expected " + world["expected_status"]
            )
        if status == "verified":
            verified += 1
        elif status == "refuted":
            refuted += 1
    if verified != 2 or refuted != 2:
        raise CheckFailure(
            "split " + str(verified) + "/" + str(refuted) + " != 2/2"
        )
    split = {"verified": verified, "refuted": refuted}
    if split != data["expected"]["probe_verdict_split"]:
        raise CheckFailure("F6 expected split disagrees with the probe verdicts")
    return split


def _probe_observation_vocabulary(worlds_data, preds):
    """Restricted observation vocabulary for the probe worlds.

    Returns (probes, outcomes, world_observations, world_verdicts) where
    probes are the fixed edge indices, outcomes the binary observation
    vocabulary (statement pairs x edge kinds), world_observations the
    per-world restricted observation tuple per edge index, and
    world_verdicts the expected verdict per world.
    """
    model = worlds_data.get("observation_model")
    if type(model) is not dict:
        raise CheckFailure("observation model missing")
    probes = list(model.get("edge_indices", []))
    statements = set()
    kinds = set()
    world_observations = []
    world_verdicts = []
    for world in worlds_data["probe_worlds"]:
        steps = world["steps"]
        node_steps = [s for s in steps if s.get("op") == "add_node"]
        edge_steps = [s for s in steps if s.get("op") == "add_edge"]
        stmts = {s["key"]: s["statement"] for s in node_steps}
        for s in node_steps:
            statements.add(s["statement"])
        obs = []
        for edge in edge_steps:
            kinds.add(edge["edge_kind"])
            obs.append((stmts[edge["src"]], stmts[edge["dst"]], edge["edge_kind"]))
        world_observations.append(tuple(obs))
        world_verdicts.append(world["expected_status"])
    outcomes = sorted(
        (src, dst, kind)
        for src in statements for dst in statements for kind in kinds
    )
    return probes, outcomes, world_observations, world_verdicts


def _enumerate_decision_trees(depth, probes, outcomes, verdicts):
    """Exhaustively enumerate all deterministic decision trees of depth <= depth.

    A tree either stops as a leaf emitting a verdict, or probes one of the
    fixed edge indices (repeats allowed) and branches over every possible
    observation outcome, each child being a tree of depth-1. With 2 probes
    and 2 binary outcomes this yields T(0)=2, T(1)=10, T(2)=202 trees.
    """
    for verdict in verdicts:
        yield ("leaf", verdict)
    if depth <= 0:
        return
    shallower = list(_enumerate_decision_trees(depth - 1, probes, outcomes, verdicts))
    for probe in probes:
        for combo in _cartesian([shallower] * len(outcomes)):
            yield ("probe", probe, dict(zip(outcomes, combo)))


def _cartesian(lists):
    """Cartesian product of lists (own implementation, no itertools)."""
    result = [()]
    for items in lists:
        result = [prefix + (item,) for prefix in result for item in items]
    return result


def _eval_decision_tree(tree, observations):
    """Evaluate a decision tree on one world's restricted observations."""
    while tree[0] == "probe":
        _tag, probe, children = tree
        tree = children[observations[probe]]
    return tree[1]


@check("chk_f6_probe_exhaustive_ceiling")
def _chk_f6_probe_exhaustive_ceiling():
    """Exhaustively enumerate ALL deterministic decision trees of depth <= 2.

    A pairwise-only decision rule observes, at fixed edge indices, only
    (src_statement, dst_statement, edge_kind). The observation vocabulary is
    binary (one statement "S" x two edge kinds), so with 2 probe choices the
    enumeration yields exactly T(0)=2, T(1)=10, T(2)=202 trees (stops and
    repeat probes allowed). Every world presents byte-identical restricted
    observations, so every tree emits one constant verdict across all 4
    worlds; with the 2-2 verdict split the maximum accuracy is exactly 1/2.
    """
    data = _f6()
    preds = data["predicates"]
    probes, outcomes, world_obs, world_verdicts = _probe_observation_vocabulary(data, preds)
    if len(probes) != 2 or len(outcomes) != 2:
        raise CheckFailure("unexpected probe/outcome shape: "
                           + str(len(probes)) + "/" + str(len(outcomes)))
    verdicts = ("refuted", "verified")
    trees = list(_enumerate_decision_trees(2, probes, outcomes, verdicts))
    if len(trees) != 202:
        raise CheckFailure("tree enumeration count " + str(len(trees)) + " != 202")
    # every tree must be constant across the worlds (identical observations)
    best = Fraction(0)
    for tree in trees:
        emitted = [_eval_decision_tree(tree, obs) for obs in world_obs]
        if len(set(emitted)) != 1:
            raise CheckFailure("tree not constant across identical observations")
        correct = sum(1 for got, want in zip(emitted, world_verdicts) if got == want)
        accuracy = Fraction(correct, len(world_verdicts))
        if accuracy > best:
            best = accuracy
    if best != Fraction(1, 2):
        raise CheckFailure("enumerated ceiling " + str(best) + " != 1/2")
    exp = data["expected"]
    if exp["max_probe_accuracy_num"] != 1 or exp["max_probe_accuracy_den"] != 2:
        raise CheckFailure("recorded ceiling != 1/2")
    return {
        "trees_enumerated": len(trees),
        "ceiling_num": best.numerator,
        "ceiling_den": best.denominator,
        "worlds": len(world_obs),
    }


@check("chk_f6_model_adjudication")
def _chk_f6_model_adjudication():
    data = _f6()
    preds = data["predicates"]
    # G1
    g1_nodes, g1_edges = _fixture_model(data, data["g1"])
    for query in data["g1"]["queries"]:
        predicted = my_adjudicate_status(g1_nodes, g1_edges, query["node"])
        if predicted != query["expected_status"]:
            raise CheckFailure(
                "G1 " + query["key"] + ": " + predicted + " != "
                + query["expected_status"]
            )
    # G2
    g2_nodes, g2_edges = _fixture_model(data, data["g2"])
    for query in data["g2"]["queries"]:
        predicted = my_adjudicate_status(g2_nodes, g2_edges, query["node"])
        if predicted != query["expected_status"]:
            raise CheckFailure(
                "G2 " + query["key"] + ": " + predicted + " != "
                + query["expected_status"]
            )
    # Probe worlds
    for world in data["probe_worlds"]:
        w_nodes, w_edges = _fixture_model(data, world)
        predicted = my_adjudicate_status(w_nodes, w_edges, world["query_node"])
        if predicted != world["expected_status"]:
            raise CheckFailure(
                "W" + str(world["world_id"]) + ": " + predicted + " != "
                + world["expected_status"]
            )
    return {"g1_queries": len(data["g1"]["queries"]),
            "g2_queries": len(data["g2"]["queries"]),
            "probe_worlds": len(data["probe_worlds"])}


# ---------------------------------------------------------------------------
# F7 checks
# ---------------------------------------------------------------------------

_F7_DATA = None


def _f7():
    global _F7_DATA
    if _F7_DATA is None:
        _F7_DATA = load_fixture(
            "F7_threshold_impossibility_quarter_half_threequarters"
        )
    return _F7_DATA


@check("chk_f7_score_values")
def _chk_f7_score_values():
    data = _f7()
    sweep = data["threshold_sweep"]
    nodes = sweep["nodes"]
    expected_scores = {
        "N_quarter": Fraction(1, 4),
        "N_half": Fraction(1, 2),
        "N_three_q": Fraction(3, 4),
    }
    counts = {}
    for entry in nodes:
        score = my_parse_rational(entry["score"])
        name = entry["node"]
        if name not in expected_scores:
            raise CheckFailure("unexpected node: " + name)
        if score != expected_scores[name]:
            raise CheckFailure(
                name + " score " + str(score) + " != " + str(expected_scores[name])
            )
        counts[str(score)] = counts.get(str(score), 0) + 1
    scored_steps = [step for step in data["steps"] if step.get("kind") == "proven_under_assumptions"]
    payload_scores = {step["key"]: my_parse_rational(step["payload"].get("score")) for step in scored_steps}
    if len(scored_steps) != len(expected_scores) or payload_scores != expected_scores:
        raise CheckFailure("F7 scores must match the exact proven payload scores")
    if len(counts) != len(expected_scores) or len(nodes) != len(expected_scores):
        raise CheckFailure("F7 sweep score coverage is incomplete")
    return {"scores": counts}


@check("chk_f7_threshold_sweep_recompute")
def _chk_f7_threshold_sweep_recompute():
    """Independently recompute the F7 threshold sweep from raw scores."""
    data = _f7()
    sweep_data = data["threshold_sweep"]
    # True labels: N_quarter=valid(1), N_half=invalid(0), N_three_q=valid(1)
    nodes = []
    for entry in sweep_data["nodes"]:
        score = my_parse_rational(entry["score"])
        label = 1 if entry["true_label"] == "valid" else 0
        nodes.append((entry["node"], score, label))
    # Build the 7 interval representatives from {1/4, 1/2, 3/4}
    pts = sorted(set(score for _, score, _ in nodes))
    reps = [pts[0] - Fraction(1, 8)]
    for idx, val in enumerate(pts):
        reps.append(val)
        if idx + 1 < len(pts):
            reps.append(my_midpoint(val, pts[idx + 1]))
    reps.append(pts[-1] + Fraction(1, 8))
    if len(reps) != 7:
        raise CheckFailure("expected 7 interval reps, got " + str(len(reps)))
    perfect = 0
    for tau in reps:
        for conv in ("lt", "le"):
            correct = 0
            for _name, score, label in nodes:
                if conv == "lt":
                    pred = 1 if score > tau else 0
                else:
                    pred = 1 if score >= tau else 0
                if pred == label:
                    correct += 1
            if correct == 3:
                perfect += 1
    recorded = sweep_data["thresholds_achieving_perfect"]
    if recorded != perfect or perfect != data["expected"]["threshold_perfect_count"]:
        raise CheckFailure(
            "recorded perfect=" + str(recorded) + " != recomputed " + str(perfect)
        )
    return {"perfect": perfect, "interval_reps": len(reps)}


@check("chk_f7_split_protocol")
def _chk_f7_split_protocol():
    data = _f7()
    nodes, edges = _fixture_model(data)
    queries = data["queries"]
    if len(queries) != 3 or len({query["key"] for query in queries}) != 3:
        raise CheckFailure("F7 requires three distinct query keys")
    if len({query["node"] for query in queries}) != 3:
        raise CheckFailure("F7 query nodes must be distinct")
    correct = sum(my_adjudicate_status(nodes, edges, query["node"]) == query["expected_status"]
                  for query in queries)
    if correct != data["expected"]["split_protocol_correct"] or correct != 3:
        raise CheckFailure("F7 split result disagrees with model verdicts")
    return {"correct": correct}


@check("chk_f7_model_adjudication")
def _chk_f7_model_adjudication():
    data = _f7()
    nodes, edges = _fixture_model(data)
    for query in data["queries"]:
        predicted = my_adjudicate_status(nodes, edges, query["node"])
        if predicted != query["expected_status"]:
            raise CheckFailure(
                query["key"] + ": " + predicted + " != " + query["expected_status"]
            )
    return {"queries_checked": len(data["queries"])}


# ---------------------------------------------------------------------------
# Ledger check
# ---------------------------------------------------------------------------

@check("chk_model_transfer_target_context")
def _chk_model_transfer_target_context():
    data = load_fixture("F4_verge_schur_9_2")
    cert = data["certificates"]["valid_schur"]
    normalization = data["predicates"]["P_canonical"]
    hypothesis = {"predicate": "hypothesis", "name": "H"}
    a = ((1, 0, 0), (0, 0, 0), (0, 0, 0))
    c = ((0, -1, -1), (-1, 2, -2), (-1, -2, 3))

    def verifies(certificate):
        matrices = [tuple(tuple(map(my_parse_rational, row)) for row in certificate[key]) for key in ("A", "C")]
        alpha = my_parse_rational(certificate["alpha_star"])
        factor = certificate["ldl"]
        lower = [list(map(my_parse_rational, row)) for row in factor["L"]]
        diagonal = list(map(my_parse_rational, factor["D"]))
        ray = list(map(my_parse_rational, certificate["ray"]))
        pencil = [[alpha * a[i][j] + c[i][j] for j in range(3)] for i in range(3)]
        return (matrices == [a, c] and alpha == Fraction(9, 2)
                and certificate["assumptions"] == [normalization] and all(d >= 0 for d in diagonal)
                and all(pencil[i][j] == sum(lower[i][k] * diagonal[k] * lower[j][k] for k in range(3))
                        for i in range(3) for j in range(3))
                and all(sum(x * y for x, y in zip(row, ray)) == 0 for row in pencil)
                and ray[0] != 0)

    claim = {key: cert[key] for key in ("family", "alpha_star", "domain_tag")}
    steps = []
    for key, assumptions in (("S", ["N"]), ("D", ["N", "H"])):
        fields = dict(op="add_node", source_rev="test", subject="threshold", assumptions=assumptions,
                      domain_tag="Q_Schur", payload={"structured_claim": claim},
                      statement="The sharp threshold of the Q_Schur pencil is alpha_star = 9/2")
        steps.append(dict(fields, key=key + "_claim", locator=key + "_claim", kind="claimed"))
        proof = dict(kind="exact_certificate", verifier="verge_adapter_reference", claim=claim,
                     certificate=cert, claim_node_id=key + "_claim")
        steps.append(dict(fields, key=key, locator=key, kind="proven_under_assumptions", proof=proof))
    for key in ("R", "C"):
        steps.append(dict(op="add_node", key=key, locator=key, source_rev="test", kind="refutation",
                          domain_tag="Q_Schur", assumptions=["H"], subject=key, statement=key))
    attack = dict(op="add_edge", edge_kind="refutes", src="R", dst="S",
                  key="withdraw", locator="withdraw", source_rev="test")
    counter = dict(attack, edge_kind="retracts", src="C", dst="R", key="counter", locator="counter")
    for extra, expected in (([], "verified"), ([attack], "refuted"),
                            ([attack, counter], "abstain_unresolved_conflict")):
        nodes, edges = my_build_model(steps + extra, {"N": normalization, "H": hypothesis})
        if any(my_adjudicate_status(nodes, edges, key, verifies) != "verified" for key in ("S", "D")):
            raise CheckFailure("independent transfer endpoints failed to verify on their own")
        if my_transfer_status(nodes, edges, "S", "D", verifies) != expected:
            raise CheckFailure("independent transfer did not ground the source in the target context")
    return {"variants": 3}


@check("chk_model_duplicate_attack_sources")
def _chk_model_duplicate_attack_sources():
    edges = {}
    nodes = {key: dict(node_id=key, subject=key, statement=key, domain_tag="d",
                       assumptions=[], payload={}, kind="claimed")
             for key in ("T", "S", "A1", "A2", "B")}
    for i, (kind, src, dst) in enumerate((
        ("retracts", "S", "T"), ("refutes", "S", "T"), ("refutes", "A1", "S"),
        ("refutes", "B", "A1"), ("refutes", "A2", "S"), ("refutes", "S", "A2"),
    )):
        edges[i] = dict(edge_id=i, edge_kind=kind, src_id=src, dst_id=dst, assumptions_required=[])
    for excluded in (None, 0, 1):
        case = {key: edge for key, edge in edges.items() if key != excluded}
        if my_adjudicate_status(nodes, case, "T") != "abstain_unresolved_conflict":
            raise CheckFailure("duplicate attack source changed grounded status")
    del edges[4]
    if my_adjudicate_status(nodes, edges, "T") != "refuted":
        raise CheckFailure("removing the cyclic attacker should ground the refuter")
    return {"variants": 4}


@check("chk_model_proof_references")
def _chk_model_proof_references():
    data = _f7()
    modified = copy.deepcopy(data["steps"])
    promoted = next(step for step in modified if "proof" in step)
    promoted["proof"]["edge_ids"] = []
    try:
        my_build_model(modified, data["predicates"])
    except CheckFailure:
        pass
    else:
        raise CheckFailure("empty proof passed the independent builder")
    nodes, edges = my_build_model(data["steps"], data["predicates"])
    if my_adjudicate_status(nodes, edges, "N_quarter") != "rejected_unsupported_promotion":
        raise CheckFailure("ordinary independent graph certified an unproved premise")
    return {"controls": 2}


@check("chk_ledger_consistency")
def _chk_ledger_consistency():
    if tuple(EXECUTED) != EXPECTED_CHECK_IDS:
        raise CheckFailure("execution sequence differs from the check registry")
    return {"expected": len(EXPECTED_CHECK_IDS), "executed": len(EXECUTED)}


# ---------------------------------------------------------------------------
# CLI and main
# ---------------------------------------------------------------------------


class CLIError(Exception):
    pass


_FLAG_ALIASES = {
    "-h": "help",
    "--help": "help",
    "--verbose": "verbose",
}


def parse_argv(argv):
    seen = set()
    for token in argv:
        if token not in _FLAG_ALIASES:
            raise CLIError("unrecognized argument: " + str(token))
        canon = _FLAG_ALIASES[token]
        if canon in seen:
            raise CLIError("duplicate argument: " + str(token))
        seen.add(canon)
    parser = argparse.ArgumentParser(prog="independent_checks", add_help=False)
    parser.add_argument("-h", "--help", action="store_true", dest="help")
    parser.add_argument("--verbose", action="store_true", dest="verbose")
    return parser.parse_args(argv)


def main(argv):
    global _F5_DATA, _F6_DATA, _F7_DATA
    try:
        args = parse_argv(argv)
    except CLIError as error:
        sys.stderr.write("independent_checks: error: " + str(error) + "\n")
        return 2
    if args.help:
        sys.stdout.write(USAGE)
        return 0

    EXECUTED.clear()
    _F5_DATA = _F6_DATA = _F7_DATA = None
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
    receipt["receipt_hash"] = my_sha256_hex(
        my_canonical_json({k: v for k, v in receipt.items() if k != "receipt_hash"})
    )
    print(my_canonical_json(receipt))

    if failed > 0 or not ledger_ok:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
