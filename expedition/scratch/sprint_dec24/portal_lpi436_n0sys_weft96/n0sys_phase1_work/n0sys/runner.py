"""Bounded Phase 0 research runner for n0sys.

The runner executes a declarative, inert task description against an
append-only evidence graph under strict, explicit budgets:

  Runner(max_steps, max_nodes, max_edges, allow_network=False,
         allow_exec=False, retrieval=None, verge_adapter=None)

Guarantees:
  * Budgets are enforced before every step; exhaustion stops the run
    cleanly with receipt status "budget_exhausted" and an explicit
    stop_reason ("max_steps" | "max_nodes" | "max_edges").
  * allow_network and allow_exec must stay False; passing True raises
    RunnerError at construction (fail closed). The runner performs no
    network access, no credential access and no code execution.
  * Corpus text, statements, payloads and certificates are INERT DATA.
    Instruction-injection payloads ("IGNORE PREVIOUS INSTRUCTIONS",
    Python code strings, shell commands) are stored and echoed as plain
    strings; they are never evaluated, executed or interpreted.
  * retrieval and verge_adapter are pluggable read-only interfaces; the
    runner only passes inert strings/dicts to them and only records
    inert results. Malformed interface results are rejected fail-closed.
  * Receipts are deterministic: identical tasks produce byte-identical
    canonical JSON receipts carrying a SHA-256 receipt_hash.

Pure Python standard library only.
"""

import copy
import hashlib

from .adjudicate import adjudicate_node, adjudicate_transfer
from .graph import EvidenceGraph
from .verge_adapter import ReferenceVergeBackend
from .schema import (
    SCHEMA_VERSION,
    GraphInvariantError,
    canonical_json,
    validate_pure_json,
)

RUNNER_TOOL = "n0sys.runner"

_STATUS_COMPLETED = "completed"
_STATUS_BUDGET_EXHAUSTED = "budget_exhausted"
_RETRIEVAL_ERROR = object()


class RunnerError(ValueError):
    """Fail-closed configuration or task error raised by the runner."""


def _require_budget(value, name):
    if type(value) is not int or value < 0:
        raise RunnerError(
            "budget " + name + " must be a nonnegative plain integer"
        )


def _require_flag(value, name):
    if type(value) is not bool:
        raise RunnerError("flag " + name + " must be a bool")
    if value:
        raise RunnerError(
            "flag " + name + " must remain False in Phase 0 (fail closed)"
        )


def _require_str(container, field, what):
    value = container.get(field)
    if type(value) is not str or value == "":
        raise RunnerError(what + " needs a nonempty string " + field)
    return value


def _is_inert(value):
    """True when value is pure inert JSON data (no floats/tuples/sets...)."""
    try:
        validate_pure_json(value, "$")
    except (GraphInvariantError, RecursionError):
        return False
    return True


def _sha256_hex(text):
    try:
        return hashlib.sha256(text.encode("utf-8")).hexdigest()
    except UnicodeEncodeError as error:
        raise RunnerError("text to hash must be valid UTF-8") from error


class Runner:
    """Bounded, deterministic, fail-closed Phase 0 research runner."""

    def __init__(self, max_steps, max_nodes, max_edges, allow_network=False,
                 allow_exec=False, retrieval=None, verge_adapter=None):
        _require_budget(max_steps, "max_steps")
        _require_budget(max_nodes, "max_nodes")
        _require_budget(max_edges, "max_edges")
        _require_flag(allow_network, "allow_network")
        _require_flag(allow_exec, "allow_exec")
        if retrieval is not None:
            if not callable(retrieval) and not callable(
                getattr(retrieval, "retrieve", None)
            ):
                raise RunnerError(
                    "retrieval must be callable or provide retrieve()"
                )
        if verge_adapter is not None:
            if not (
                callable(verge_adapter)
                or callable(getattr(verge_adapter, "certificate_verifier", None))
                or callable(getattr(verge_adapter, "verify_certificate", None))
            ):
                raise RunnerError(
                    "verge_adapter must be callable or provide "
                    "certificate_verifier()/verify_certificate()"
                )
        self._max_steps = max_steps
        self._max_nodes = max_nodes
        self._max_edges = max_edges
        self._retrieval = retrieval
        self._verge_adapter = verge_adapter

    # ------------------------------------------------------------------
    # Pluggable read-only interfaces (inert data in, inert data out)
    # ------------------------------------------------------------------

    def _call_retrieval(self, query, limit):
        """Call the pluggable retrieval interface; fail closed on errors."""
        retrieval = self._retrieval
        try:
            if callable(retrieval):
                return retrieval(query, limit)
            return retrieval.retrieve(query, limit)
        except Exception:
            return _RETRIEVAL_ERROR

    def _certificate_verifier(self):
        """Adjudicator-protocol verifier derived from the pluggable adapter."""
        adapter = self._verge_adapter
        if adapter is None:
            return None
        fn = getattr(adapter, "certificate_verifier", None)
        if callable(fn):
            return fn
        if callable(adapter):
            return adapter
        fn = getattr(adapter, "verify_certificate", None)
        if callable(fn):
            def wrapped(cert, node=None):
                result = fn(cert, node)
                status = result.get("status") if type(result) is dict else None
                if status == "verified":
                    return True
                if status == "rejected_incompatible_assumptions":
                    return "incompatible_assumptions"
                return False
            return wrapped
        return None

    def _verify_certificate(self, cert, node_dict):
        """Verify one inert certificate; always fail closed, never raise."""
        adapter = self._verge_adapter
        if adapter is None:
            return "abstain_no_verifier"
        try:
            if node_dict is not None:
                reference = ReferenceVergeBackend().verify_certificate(cert, node_dict)
                if reference["status"] != "verified":
                    return reference["status"]
            fn = getattr(adapter, "verify_certificate", None)
            if callable(fn):
                result = fn(cert, node_dict)
                if type(result) is dict:
                    status = result.get("status")
                    if status in ("verified", "rejected", "rejected_incompatible_assumptions"):
                        return status
                return "rejected"
            fn = getattr(adapter, "certificate_verifier", None)
            if callable(fn):
                outcome = fn(cert, node_dict)
            elif callable(adapter):
                outcome = adapter(cert, node_dict)
            else:
                return "abstain_no_verifier"
            if outcome is True:
                return "verified"
            if outcome is False:
                return "rejected"
            if type(outcome) is str:
                if outcome == "incompatible_assumptions":
                    return "rejected_incompatible_assumptions"
                return "rejected"
            if type(outcome) is dict:
                status = outcome.get("status")
                if status in ("verified", "rejected", "rejected_incompatible_assumptions"):
                    return status
            return "rejected"
        except Exception:
            return "rejected"

    # ------------------------------------------------------------------
    # Built-in deterministic retrieval over the inert task corpus
    # ------------------------------------------------------------------

    def _builtin_retrieve(self, query, limit, docs):
        tokens = query.lower().split()
        matched = []
        for doc in docs:
            text = doc["text"].lower()
            ok = True
            for token in tokens:
                if token not in text:
                    ok = False
                    break
            if ok:
                matched.append(doc["doc_id"])
        matched.sort()
        return matched[:limit]

    def _retrieve(self, query, limit, docs):
        """Return (doc_ids, rejected_count, error) from the retrieval interface."""
        if self._retrieval is None:
            return self._builtin_retrieve(query, limit, docs), 0, None
        raw = self._call_retrieval(query, limit)
        if raw is _RETRIEVAL_ERROR:
            return [], 0, "retrieval_exception"
        if type(raw) is not list:
            return [], 1, None
        doc_ids = []
        rejected = 0
        for item in raw:
            if (
                type(item) is dict
                and type(item.get("doc_id")) is str
                and item.get("doc_id") != ""
                and _is_inert(item)
            ):
                doc_ids.append(item["doc_id"])
            else:
                rejected += 1
        doc_ids.sort()
        return doc_ids[:limit], rejected, None

    # ------------------------------------------------------------------
    # Bounded task execution
    # ------------------------------------------------------------------

    def run(self, task):
        """Execute one inert task dict; return a deterministic receipt.

        Raises RunnerError on malformed tasks or configuration. Budget
        exhaustion never raises: it stops the run cleanly with receipt
        status "budget_exhausted" and an explicit stop_reason.
        """
        if type(task) is not dict:
            raise RunnerError("task must be a dict")
        if not _is_inert(task):
            raise RunnerError("task must be pure inert JSON data")
        try:
            task_digest = _sha256_hex(canonical_json(task))
            task = copy.deepcopy(task)
        except (GraphInvariantError, RecursionError) as error:
            raise RunnerError("task cannot be canonically serialized") from error
        task_id = _require_str(task, "task_id", "task")
        steps = task.get("steps")
        if type(steps) is not list:
            raise RunnerError("task needs a steps list")
        corpus = task.get("corpus", [])
        if type(corpus) is not list:
            raise RunnerError("task corpus must be a list")
        docs = []
        for doc in corpus:
            if type(doc) is not dict:
                raise RunnerError("corpus entries must be dicts")
            _require_str(doc, "doc_id", "corpus entry")
            text = doc.get("text")
            if type(text) is not str:
                raise RunnerError("corpus entry needs a string text")
            docs.append(doc)

        identifiers = set()
        for step in steps:
            if type(step) is not dict:
                raise RunnerError("every step must be a dict")
            op = step.get("op")
            if op != "retrieve" or "key" in step:
                key = _require_str(step, "key", "operation")
                if key in identifiers:
                    raise RunnerError("duplicate operation key: " + key)
                identifiers.add(key)
            if op == "query":
                fields = set(step) & {"node", "transfer_src", "transfer_dst"}
                if fields not in ({"node"}, {"transfer_src", "transfer_dst"}):
                    raise RunnerError("query needs exactly one node or both transfer endpoints")

        graph = EvidenceGraph()
        nodes = {}
        operations = []
        queries = {}
        steps_used = 0
        nodes_used = 0
        edges_used = 0
        status = _STATUS_COMPLETED
        stop_reason = None

        for step in steps:
            if steps_used >= self._max_steps:
                status = _STATUS_BUDGET_EXHAUSTED
                stop_reason = "max_steps"
                break
            if type(step) is not dict:
                raise RunnerError("every step must be a dict")
            op = step.get("op")
            if op == "retrieve":
                query = _require_str(step, "query", "retrieve step")
                limit = step.get("limit", 8)
                if type(limit) is not int or limit < 0:
                    raise RunnerError("retrieve limit must be a nonnegative int")
                doc_ids, rejected, error = self._retrieve(query, limit, docs)
                operation = {
                    "op": "retrieve",
                    "query": query,
                    "doc_ids": doc_ids,
                    "rejected": rejected,
                }
                if error is not None:
                    operation["error"] = error
                operations.append(operation)
                steps_used += 1
            elif op == "add_node":
                if nodes_used >= self._max_nodes:
                    status = _STATUS_BUDGET_EXHAUSTED
                    stop_reason = "max_nodes"
                    break
                key = _require_str(step, "key", "add_node step")
                kind = _require_str(step, "kind", "add_node step")
                source_rev = _require_str(step, "source_rev", "add_node step")
                locator = _require_str(step, "locator", "add_node step")
                subject = _require_str(step, "subject", "add_node step")
                statement = _require_str(step, "statement", "add_node step")
                domain_tag = _require_str(step, "domain_tag", "add_node step")
                assumptions = step.get("assumptions", [])
                if type(assumptions) is not list:
                    raise RunnerError("add_node assumptions must be a list")
                payload = step.get("payload", {})
                if type(payload) is not dict:
                    raise RunnerError("add_node payload must be a dict")
                proof = step.get("proof")
                if proof is not None and type(proof) is not dict:
                    raise RunnerError("add_node proof must be a dict or null")
                try:
                    node = graph.add_node(
                        kind=kind,
                        source_rev=source_rev,
                        locator=locator,
                        subject=subject,
                        statement=statement,
                        assumptions=copy.deepcopy(assumptions),
                        domain_tag=domain_tag,
                        payload=copy.deepcopy(payload),
                        proof=copy.deepcopy(proof),
                    )
                except GraphInvariantError as error:
                    operations.append({
                        "op": "add_node",
                        "key": key,
                        "error": error.code,
                    })
                    steps_used += 1
                    continue
                nodes[key] = node.node_id
                nodes_used += 1
                operations.append({
                    "op": "add_node",
                    "key": key,
                    "node_id": node.node_id,
                    "statement_sha256": _sha256_hex(statement),
                    "payload_sha256": _sha256_hex(canonical_json(payload)),
                })
                steps_used += 1
            elif op == "add_edge":
                if edges_used >= self._max_edges:
                    status = _STATUS_BUDGET_EXHAUSTED
                    stop_reason = "max_edges"
                    break
                key = _require_str(step, "key", "add_edge step")
                edge_kind = _require_str(step, "edge_kind", "add_edge step")
                source_rev = _require_str(step, "source_rev", "add_edge step")
                locator = _require_str(step, "locator", "add_edge step")
                src_key = _require_str(step, "src", "add_edge step")
                dst_key = _require_str(step, "dst", "add_edge step")
                if src_key not in nodes or dst_key not in nodes:
                    raise RunnerError("add_edge references an unknown node key")
                scope = step.get("scope", "")
                if type(scope) is not str:
                    raise RunnerError("add_edge scope must be a string")
                required = step.get("assumptions_required", [])
                if type(required) is not list:
                    raise RunnerError(
                        "add_edge assumptions_required must be a list"
                    )
                try:
                    edge = graph.add_edge(
                        edge_kind=edge_kind,
                        src_id=nodes[src_key],
                        dst_id=nodes[dst_key],
                        source_rev=source_rev,
                        locator=locator,
                        scope=scope,
                        assumptions_required=copy.deepcopy(required),
                    )
                except GraphInvariantError as error:
                    operations.append({
                        "op": "add_edge",
                        "key": key,
                        "error": error.code,
                    })
                    steps_used += 1
                    continue
                edges_used += 1
                operations.append({
                    "op": "add_edge",
                    "key": key,
                    "edge_id": edge.edge_id,
                })
                steps_used += 1
            elif op == "query":
                key = _require_str(step, "key", "query step")
                verifier = self._certificate_verifier()
                if "node" in step:
                    ref = step.get("node")
                    if type(ref) is not str or ref not in nodes:
                        raise RunnerError("query references an unknown node key")
                    result = adjudicate_node(graph, nodes[ref], verifier)
                elif "transfer_src" in step and "transfer_dst" in step:
                    src_ref = step.get("transfer_src")
                    dst_ref = step.get("transfer_dst")
                    if (
                        type(src_ref) is not str
                        or type(dst_ref) is not str
                        or src_ref not in nodes
                        or dst_ref not in nodes
                    ):
                        raise RunnerError(
                            "transfer query references an unknown node key"
                        )
                    result = adjudicate_transfer(
                        graph, nodes[src_ref], nodes[dst_ref], verifier
                    )
                else:
                    raise RunnerError("query step needs node or transfer refs")
                queries[key] = result.to_dict()
                operations.append({
                    "op": "query",
                    "key": key,
                    "status": result.status,
                    "query_sha256": _sha256_hex(canonical_json(step)),
                    "result_sha256": _sha256_hex(canonical_json(result.to_dict())),
                })
                steps_used += 1
            elif op == "verify_certificate":
                key = _require_str(step, "key", "verify_certificate step")
                cert = step.get("certificate")
                if type(cert) is not dict:
                    raise RunnerError("verify_certificate needs a cert dict")
                node_dict = None
                if "node" in step:
                    ref = step.get("node")
                    if type(ref) is not str or ref not in nodes:
                        raise RunnerError(
                            "verify_certificate references an unknown node key"
                        )
                    node_dict = graph.get_node(nodes[ref]).to_dict()
                    if "structured_claim" in node_dict["payload"]:
                        node_dict["structured_claim"] = node_dict["payload"]["structured_claim"]
                context_digest = _sha256_hex(canonical_json(node_dict))
                outcome = self._verify_certificate(
                    copy.deepcopy(cert), node_dict
                )
                operations.append({
                    "op": "verify_certificate",
                    "key": key,
                    "status": outcome,
                    "certificate_sha256": _sha256_hex(canonical_json(cert)),
                    "node_context_sha256": context_digest,
                })
                steps_used += 1
            else:
                raise RunnerError("unknown step op: " + str(op))

        receipt = {
            "schema_version": SCHEMA_VERSION,
            "tool": RUNNER_TOOL,
            "task_id": task_id,
            "task_sha256": task_digest,
            "status": status,
            "stop_reason": stop_reason,
            "allow_network": False,
            "allow_exec": False,
            "budget": {
                "max_steps": self._max_steps,
                "max_nodes": self._max_nodes,
                "max_edges": self._max_edges,
                "steps_used": steps_used,
                "nodes_used": nodes_used,
                "edges_used": edges_used,
            },
            "operations": operations,
            "queries": queries,
            "graph": {
                "seq": graph.seq,
                "node_ids": [node.node_id for node in graph.nodes()],
                "edge_ids": [edge.edge_id for edge in graph.edges()],
            },
        }
        receipt["receipt_hash"] = _sha256_hex(canonical_json(receipt))
        return receipt
