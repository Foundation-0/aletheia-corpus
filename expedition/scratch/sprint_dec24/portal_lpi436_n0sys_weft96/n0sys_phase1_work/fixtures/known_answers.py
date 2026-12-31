"""Deterministic known-answer fixtures for n0sys Phase 0.

The canonical JSON files in this directory are the single source of truth
for the four fixtures F1 through F4. This loader reads them strictly as
inert data (they are never executed or evaluated) and builds evidence
graphs through the public n0sys graph API only. Every expected outcome is
part of the fixture data, so independent verifiers can re-derive all known
answers using the fixture data.

Locked consumption interface (INTERFACE_CONTRACT.md section 12): each
Fixture exposes exactly build(graph), expected, and
run_queries(graph, certificate_verifier=None). Supplementary module-level
helpers (fixture_data, expected_node_statuses, check_certificates,
validate_fixture) are provided for convenience and testing.

Fixture JSON format (per file, canonical JSON):
  fixture_id, schema_version, description
  predicates: named assumption predicates referenced by name in steps
  certificates: named certificate objects (F4)
  steps: ordered list of add_node and add_edge operations; node and edge
         references use fixture-local keys; a step may declare
         expect_error with a GraphInvariantError code that the insertion
         must raise (fail-closed known answer)
  queries: node queries or transfer queries with expected_status, plus
           optional expect_conflict_witnesses and no_verifier flags
  certificate_checks: direct verifier-level expectations (F4) with
           expected_module_status and expected_adapter_status
"""

import copy
import json
import os

from .benchmark import benchmark_graph
from n0sys.adjudicate import adjudicate_node, adjudicate_transfer
from n0sys.schema import SCHEMA_VERSION, GraphInvariantError, validate_pure_json
from n0sys.verge_adapter import VergeAdapter, verify_quadratic_pencil_certificate

FIXTURE_IDS = (
    "F1_conditional_vs_unconditional",
    "F2_withdrawn_numerical",
    "F3_misleading_vocabulary",
    "F4_verge_schur_9_2",
)

_WIRE_FIELDS = (
    "status",
    "verdict",
    "provenance_chain",
    "conflict_witnesses",
    "dependency_closure_hash",
    "query_node_id",
)

_FIXTURE_DIR = os.path.dirname(os.path.abspath(__file__))


def _reject_duplicate_keys(pairs):
    """Object pairs hook that fails closed on duplicate JSON keys."""
    out = {}
    for key, value in pairs:
        if key in out:
            raise ValueError("duplicate JSON key: " + str(key))
        out[key] = value
    return out


def _load_json_file(fixture_id):
    path = os.path.join(_FIXTURE_DIR, fixture_id + ".json")
    with open(path, "r", encoding="utf-8") as handle:
        data = json.load(handle, object_pairs_hook=_reject_duplicate_keys)
    validate_pure_json(data, "$")
    return data


class Fixture:
    """One deterministic known-answer fixture loaded from canonical JSON.

    Public interface (locked): build(graph), expected, run_queries(graph,
    certificate_verifier=None). All other state is private.
    """

    def __init__(self, fixture_id, data):
        if not isinstance(data, dict):
            raise ValueError("fixture data must be an object")
        if data.get("fixture_id") != fixture_id:
            raise ValueError("fixture_id mismatch in fixture data")
        if data.get("schema_version") != SCHEMA_VERSION:
            raise ValueError("fixture schema_version mismatch")
        if not isinstance(data.get("steps"), list):
            raise ValueError("fixture data needs a steps list")
        if not isinstance(data.get("queries"), list):
            raise ValueError("fixture data needs a queries list")
        self._fixture_id = fixture_id
        self._data = data
        self._last_build = None

    # -- private helpers --------------------------------------------------

    def _resolve_assumptions(self, names):
        predicates = self._data.get("predicates", {})
        resolved = []
        for name in names:
            if name not in predicates:
                raise ValueError("unknown predicate name: " + str(name))
            resolved.append(copy.deepcopy(predicates[name]))
        return resolved

    def _resolve_proof(self, proof, nodes, edges):
        if proof is None:
            return None
        if not isinstance(proof, dict):
            raise ValueError("proof must be an object")
        kind = proof.get("kind")
        if kind == "support_edges":
            edge_ids = []
            for key in proof.get("edge_ids", []):
                if key not in edges:
                    raise ValueError("unknown proof edge key: " + str(key))
                edge_ids.append(edges[key])
            return {"kind": "support_edges", "edge_ids": edge_ids}
        if kind == "exact_certificate":
            resolved = {
                "kind": "exact_certificate",
                "verifier": proof.get("verifier", ""),
            }
            certificates = self._data.get("certificates", {})
            if "certificate_key" in proof:
                key = proof["certificate_key"]
                if key not in certificates:
                    raise ValueError("unknown certificate key: " + str(key))
                resolved["certificate"] = copy.deepcopy(certificates[key])
            elif "certificate" in proof:
                resolved["certificate"] = copy.deepcopy(proof["certificate"])
            else:
                raise ValueError("exact_certificate proof needs a certificate")
            if "claim" in proof:
                resolved["claim"] = copy.deepcopy(proof["claim"])
            if "claim_node_id" in proof:
                key = proof["claim_node_id"]
                if key not in nodes:
                    raise ValueError("unknown claim node key: " + str(key))
                resolved["claim_node_id"] = nodes[key]
            return resolved
        raise ValueError("unknown proof kind: " + str(kind))

    def _default_certificate_verifier(self):
        if self._data.get("certificate_verifier") == "verge_adapter":
            return VergeAdapter().certificate_verifier
        return None

    # -- locked public interface ------------------------------------------

    def build(self, graph):
        """Append all fixture steps to graph via the public graph API only.

        Returns {"nodes": {key: node_id}, "edges": {key: edge_id},
        "errors": {key: GraphInvariantError_code}}. A step declaring
        expect_error must raise GraphInvariantError with exactly that code;
        any other outcome raises ValueError (fail closed).
        """
        nodes = {}
        edges = {}
        errors = {}
        for step in self._data.get("steps", []):
            op = step.get("op")
            key = step.get("key")
            expect_error = step.get("expect_error")
            try:
                if op == "add_node":
                    node = graph.add_node(
                        kind=step["kind"],
                        source_rev=step["source_rev"],
                        locator=step["locator"],
                        subject=step["subject"],
                        statement=step["statement"],
                        assumptions=self._resolve_assumptions(
                            step.get("assumptions", [])
                        ),
                        domain_tag=step["domain_tag"],
                        payload=copy.deepcopy(step.get("payload", {})),
                        proof=self._resolve_proof(step.get("proof"), nodes, edges),
                    )
                    nodes[key] = node.node_id
                elif op == "add_edge":
                    edge = graph.add_edge(
                        edge_kind=step["edge_kind"],
                        src_id=nodes[step["src"]],
                        dst_id=nodes[step["dst"]],
                        source_rev=step["source_rev"],
                        locator=step["locator"],
                        scope=step.get("scope", ""),
                        assumptions_required=self._resolve_assumptions(
                            step.get("assumptions_required", [])
                        ),
                    )
                    edges[key] = edge.edge_id
                else:
                    raise ValueError("unknown fixture op: " + str(op))
            except GraphInvariantError as error:
                if expect_error is None:
                    raise
                if error.code != expect_error:
                    raise ValueError(
                        "fixture step " + str(key) + " expected error code "
                        + str(expect_error) + " but got " + str(error.code)
                    )
                errors[key] = error.code
                continue
            if expect_error is not None:
                raise ValueError(
                    "fixture step " + str(key) + " expected error code "
                    + str(expect_error) + " but the insertion succeeded"
                )
        self._last_build = {"nodes": nodes, "edges": edges, "errors": errors}
        return self._last_build

    @property
    def expected(self):
        """{query_key: expected_status} plus {step_key: expected error code}."""
        out = {}
        for query in self._data.get("queries", []):
            out[query["key"]] = query["expected_status"]
        for step in self._data.get("steps", []):
            if "expect_error" in step:
                out[step["key"]] = step["expect_error"]
        return out

    def run_queries(self, graph, certificate_verifier=None):
        """Run every declared query; return {query_key: wire_dict}.

        Each wire dict is the AdjudicationResult with exactly the six
        locked fields (status, verdict, provenance_chain,
        conflict_witnesses, dependency_closure_hash, query_node_id).
        Fixtures declaring certificate_verifier="verge_adapter" default to
        the built-in reference adapter unless a verifier is passed
        explicitly; a query may set no_verifier to exercise fail-closed
        abstention.
        """
        build_result = self._last_build
        if build_result is None:
            raise ValueError("build the fixture before running queries")
        nodes = build_result["nodes"]
        graph = benchmark_graph(graph, self._data, nodes, build_result["edges"])
        if certificate_verifier is None:
            certificate_verifier = self._default_certificate_verifier()
        results = {}
        for query in self._data.get("queries", []):
            key = query["key"]
            verifier = certificate_verifier
            if query.get("no_verifier"):
                verifier = None
            if "node" in query:
                outcome = adjudicate_node(graph, nodes[query["node"]], verifier)
            elif "transfer_src" in query and "transfer_dst" in query:
                outcome = adjudicate_transfer(
                    graph,
                    nodes[query["transfer_src"]],
                    nodes[query["transfer_dst"]],
                    verifier,
                )
            else:
                raise ValueError("query " + str(key) + " has no target")
            wire = outcome.to_dict()
            if tuple(sorted(wire.keys())) != tuple(sorted(_WIRE_FIELDS)):
                raise ValueError("adjudication wire dict field mismatch")
            results[key] = wire
        return results


def load_fixture(fixture_id):
    """Load one fixture by id from its canonical JSON file."""
    if fixture_id not in FIXTURE_IDS:
        raise ValueError("unknown fixture id: " + str(fixture_id))
    return Fixture(fixture_id, _load_json_file(fixture_id))


FIXTURES = {fixture_id: load_fixture(fixture_id) for fixture_id in FIXTURE_IDS}


# ---------------------------------------------------------------------------
# Supplementary module-level helpers (not part of the locked Fixture interface)
# ---------------------------------------------------------------------------


def fixture_data(fixture_id):
    """Deep copy of the raw fixture JSON data (inert)."""
    return copy.deepcopy(FIXTURES[fixture_id]._data)


def expected_node_statuses(fixture_id, build_result):
    """Expected status keyed by (node_id, verifier_enabled)."""
    fixture = FIXTURES[fixture_id]
    nodes = build_result["nodes"]
    out = {}
    for query in fixture._data.get("queries", []):
        if "node" in query:
            enabled = bool(fixture._data.get("certificate_verifier")) and not query.get("no_verifier")
            out[nodes[query["node"]], enabled] = query["expected_status"]
    return out


def check_certificates(fixture_id, adapter=None):
    """Run the direct certificate-level known answers (F4).

    Returns {check_key: {expected_module_status, actual_module_status,
    expected_adapter_status, actual_adapter_status, ok}}. The module
    status is verify_quadratic_pencil_certificate(cert) with no node
    context; the adapter status is adapter.verify_certificate(cert,
    node_context) with the declared context (or None).
    """
    if adapter is None:
        adapter = VergeAdapter()
    fixture = FIXTURES[fixture_id]
    certificates = fixture._data.get("certificates", {})
    results = {}
    for check in fixture._data.get("certificate_checks", []):
        key = check["key"]
        cert_key = check["certificate_key"]
        if cert_key not in certificates:
            raise ValueError("unknown certificate key: " + str(cert_key))
        cert = copy.deepcopy(certificates[cert_key])
        context = None
        if "node_context" in check:
            context = copy.deepcopy(check["node_context"])
            context["assumptions"] = fixture._resolve_assumptions(context.get("assumptions", []))
        module_result = verify_quadratic_pencil_certificate(cert)
        adapter_result = adapter.verify_certificate(cert, context)
        entry = {
            "expected_module_status": check["expected_module_status"],
            "actual_module_status": module_result["status"],
            "expected_adapter_status": check["expected_adapter_status"],
            "actual_adapter_status": adapter_result["status"],
        }
        entry["ok"] = (
            entry["expected_module_status"] == entry["actual_module_status"]
            and entry["expected_adapter_status"] == entry["actual_adapter_status"]
        )
        results[key] = entry
    return results


def validate_fixture(fixture_id, graph=None):
    """Re-run one fixture end-to-end and compare against its known answers.

    Returns {"ok": bool, "checks": int, "failures": [str]} covering the
    expected write-time error codes, every query status (with exactly six
    wire fields), conflict-witness expectations, graph integrity, and
    read-only adjudication.
    """
    from n0sys.graph import EvidenceGraph

    if graph is None:
        graph = EvidenceGraph()
    fixture = FIXTURES[fixture_id]
    data = fixture._data
    failures = []
    checks = 0

    def check(name, cond):
        nonlocal checks
        checks += 1
        if not cond:
            failures.append(name)

    build = fixture.build(graph)
    expected = fixture.expected
    expected_errors = {
        step["key"]: step["expect_error"]
        for step in data.get("steps", [])
        if "expect_error" in step
    }
    check("error step count", len(build["errors"]) == len(expected_errors))
    for key, code in expected_errors.items():
        check("error code " + str(key), build["errors"].get(key) == code)
        check("expected contains error " + str(key), expected.get(key) == code)

    report = graph.verify_integrity()
    check("verify_integrity ok", report["ok"])

    before = graph.to_json()
    results = fixture.run_queries(graph)
    after = graph.to_json()
    check("adjudication read-only", before == after)

    for query in data.get("queries", []):
        key = query["key"]
        wire = results.get(key)
        check("query present " + str(key), wire is not None)
        if wire is None:
            continue
        check("wire fields " + str(key),
              tuple(sorted(wire.keys())) == tuple(sorted(_WIRE_FIELDS)))
        check("query status " + str(key),
              wire["status"] == query["expected_status"])
        check("expected contains query " + str(key),
              expected.get(key) == query["expected_status"])
        if query.get("expect_conflict_witnesses"):
            check("conflict witnesses " + str(key),
                  len(wire["conflict_witnesses"]) > 0)

    for key, entry in check_certificates(fixture_id).items():
        check("certificate check " + str(key), entry["ok"])

    return {"ok": len(failures) == 0, "checks": checks, "failures": failures}
