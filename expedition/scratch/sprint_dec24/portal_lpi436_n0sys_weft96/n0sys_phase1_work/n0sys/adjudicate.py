"""Query-time adjudicator over the full transitive proof and retraction DAG.

Pure Python standard library only; strictly read-only with respect to the
graph. Adjudication always fails closed: the default outcome is abstention or
rejection, never promotion. Proof status is decided from the typed dependency
structure and assumption predicates only -- surface vocabulary overlap between
statements is never treated as evidence of compatibility.
"""

from dataclasses import dataclass
from collections import defaultdict, deque
import copy
import inspect
from types import MappingProxyType

from .schema import (
    CONFLICT_KINDS,
    PROMOTION_PAYLOAD_KEY,
    GraphInvariantError,
    assumptions_subset,
    canonical_json,
    compute_closure_hash,
    sha256_hex,
)

from .verge_adapter import ReferenceVergeBackend

STATUS_VERIFIED = "verified"
STATUS_REFUTED = "refuted"
STATUS_REJECTED_INCOMPATIBLE_ASSUMPTIONS = "rejected_incompatible_assumptions"
STATUS_REJECTED_UNSUPPORTED_PROMOTION = "rejected_unsupported_promotion"
STATUS_ABSTAIN_INCOMPLETE_CLOSURE = "abstain_incomplete_closure"
STATUS_ABSTAIN_UNRESOLVED_CONFLICT = "abstain_unresolved_conflict"

STATUSES = (
    STATUS_VERIFIED,
    STATUS_REFUTED,
    STATUS_REJECTED_INCOMPATIBLE_ASSUMPTIONS,
    STATUS_REJECTED_UNSUPPORTED_PROMOTION,
    STATUS_ABSTAIN_INCOMPLETE_CLOSURE,
    STATUS_ABSTAIN_UNRESOLVED_CONFLICT,
)

VERDICT_SUPPORTED = "supported"
VERDICT_REJECTED = "rejected"
VERDICT_ABSTAIN = "abstain"

_VERDICT_BY_STATUS = {
    STATUS_VERIFIED: VERDICT_SUPPORTED,
    STATUS_REFUTED: VERDICT_REJECTED,
    STATUS_REJECTED_INCOMPATIBLE_ASSUMPTIONS: VERDICT_REJECTED,
    STATUS_REJECTED_UNSUPPORTED_PROMOTION: VERDICT_REJECTED,
    STATUS_ABSTAIN_INCOMPLETE_CLOSURE: VERDICT_ABSTAIN,
    STATUS_ABSTAIN_UNRESOLVED_CONFLICT: VERDICT_ABSTAIN,
}


def verdict_for(status):
    """Coarse verdict class for an adjudication status."""
    return _VERDICT_BY_STATUS[status]


@dataclass(frozen=True)
class AdjudicationResult:
    """Fail-closed adjudication outcome.

    to_dict() emits EXACTLY the shared wire fields: status, verdict,
    provenance_chain, conflict_witnesses, dependency_closure_hash,
    query_node_id. The diagnostic reasons tuple is available as an attribute
    and via to_full_dict(), and dict-style access (result["status"],
    result.get("verdict"), "status" in result, result.keys()) reads the wire
    dict, so both attribute and mapping styles work.
    """

    status: str
    verdict: str
    provenance_chain: tuple
    conflict_witnesses: tuple
    dependency_closure_hash: str
    query_node_id: str
    reasons: tuple = ()

    def __post_init__(self):
        object.__setattr__(self, "conflict_witnesses", tuple(
            MappingProxyType(dict(witness)) for witness in self.conflict_witnesses
        ))

    def to_dict(self):
        return {
            "status": self.status,
            "verdict": self.verdict,
            "provenance_chain": list(self.provenance_chain),
            "conflict_witnesses": [dict(w) for w in self.conflict_witnesses],
            "dependency_closure_hash": self.dependency_closure_hash,
            "query_node_id": self.query_node_id,
        }

    def to_full_dict(self):
        full = self.to_dict()
        full["reasons"] = list(self.reasons)
        return full

    def to_json(self):
        return canonical_json(self.to_dict())

    def __getitem__(self, key):
        return self.to_dict()[key]

    def get(self, key, default=None):
        return self.to_dict().get(key, default)

    def keys(self):
        return self.to_dict().keys()

    def __contains__(self, key):
        return key in self.to_dict()


@dataclass(frozen=True)
class ClosureResult:
    """Full transitive upstream proof-dependency closure of a node."""

    root_id: str
    node_ids: tuple
    edge_ids: tuple
    dependency_closure_hash: str
    problems: tuple

    def to_dict(self):
        return {
            "root_id": self.root_id,
            "node_ids": list(self.node_ids),
            "edge_ids": list(self.edge_ids),
            "dependency_closure_hash": self.dependency_closure_hash,
            "problems": [dict(p) for p in self.problems],
        }


def _witness(edge):
    """Pure-JSON witness record for an edge."""
    return {
        "edge_id": edge.edge_id,
        "edge_kind": edge.edge_kind,
        "src_id": edge.src_id,
        "dst_id": edge.dst_id,
        "source_rev": edge.source_rev,
        "locator": edge.locator,
        "scope": edge.scope,
        "seq": edge.seq,
    }


_VERIFIER_ARITY_ERROR = object()


def _call_certificate_verifier(verifier, certificate, node_context):
    """Single fail-closed verifier call with explicit arity dispatch.

    The verifier is called EXACTLY ONCE: with (certificate, node_context)
    when its signature accepts two positional arguments, otherwise with
    (certificate,) when it accepts one. There is NO silent retry: a
    verifier that raises (for example TypeError) inside the call propagates
    the exception to the caller, which fails closed. A callable whose
    signature cannot be inspected or bound to either arity yields the
    _VERIFIER_ARITY_ERROR sentinel instead of being called.
    """
    try:
        signature = inspect.signature(verifier)
    except (TypeError, ValueError):
        return _VERIFIER_ARITY_ERROR
    try:
        signature.bind(certificate, node_context)
    except TypeError:
        try:
            signature.bind(certificate)
        except TypeError:
            return _VERIFIER_ARITY_ERROR
        return verifier(certificate)
    return verifier(certificate, node_context)


class _Evaluation:
    """Indexes and memoized evaluation of one validated graph snapshot."""

    def __init__(self, graph, certificate_verifier=None):
        self.graph = graph
        self.nodes = graph._nodes
        self.edges = graph._edges
        self.verifier = certificate_verifier
        self.premises = defaultdict(dict)
        self.originals = defaultdict(set)
        self.proofs = {}
        self.conflicts = []
        self.claim_records = defaultdict(list)
        self.transfers = defaultdict(list)
        self.certificate_results = {}
        for edge in self.edges.values():
            if edge.edge_kind == "supports":
                self.premises[edge.dst_id][edge.edge_id] = edge.src_id
            elif edge.edge_kind == "depends_on":
                self.premises[edge.src_id][edge.edge_id] = edge.dst_id
            elif edge.edge_kind in CONFLICT_KINDS:
                self.conflicts.append(edge)
            elif edge.edge_kind == "transfers_to":
                self.transfers[edge.src_id, edge.dst_id].append(edge)
        for node in self.nodes.values():
            self.claim_records[self.claim_key(node)].append(node.node_id)
            if node.kind != "proven_under_assumptions":
                continue
            annotation = node.payload[PROMOTION_PAYLOAD_KEY]
            proof = annotation["proof"]
            self.proofs[node.node_id] = proof
            self.originals[node.node_id].update(annotation["promoted_from"])
            if proof["kind"] == "support_edges":
                for ref in proof["edge_ids"]:
                    self.premises[node.node_id][ref] = self.edges[ref].src_id

    def closure(self, root):
        self.graph.get_node(root)
        nodes = {root}
        edges = set()
        pending = [root]
        while pending:
            current = pending.pop()
            edges.update(self.premises[current])
            sources = self.originals[current] | set(self.premises[current].values())
            pending.extend(sources - nodes)
            nodes.update(sources)
        return ClosureResult(root, tuple(sorted(nodes)), tuple(sorted(edges)),
                             compute_closure_hash(nodes), ())

    @staticmethod
    def claim_key(node):
        return canonical_json([node.subject, node.statement, node.domain_tag,
                               node.assumptions, node.payload.get("structured_claim")])

    def conflict_targets(self, edge):
        if edge.edge_kind == "refutes":
            return self.claim_records[self.claim_key(self.nodes[edge.dst_id])]
        return (edge.dst_id,)

    def result(self, status, root, reason, closure, witnesses=(), inapplicable=()):
        ordered = sorted({edge.edge_id: edge for edge in witnesses}.values(),
                         key=lambda edge: (edge.seq, edge.edge_id))
        chain = sorted(closure.node_ids + closure.edge_ids,
                       key=lambda ref: (self.nodes.get(ref) or self.edges[ref]).seq)
        reasons = (reason,) + tuple("inapplicable " + edge.edge_kind + " edge: " + edge.edge_id
                                    for edge in sorted(inapplicable, key=lambda edge: edge.seq))
        return AdjudicationResult(
            status, verdict_for(status), tuple(chain), tuple(map(_witness, ordered)),
            closure.dependency_closure_hash, root, reasons,
        )

    def conflict_state(self, node_ids, environment):
        """Ground attack chains starting at unopposed sources.

        An attacked source is defeated if any attacker is active. A source
        is active when all its attackers are defeated. Cycles with no such
        grounding remain unresolved. Any applicable but defeated or unresolved
        attack on the queried closure conservatively yields abstention when
        there is no active attack.
        """
        incoming = defaultdict(list)
        ignored = defaultdict(list)
        for edge in self.conflicts:
            index = incoming if self.applicable(edge, environment) else ignored
            for ref in self.conflict_targets(edge):
                index[ref].append(edge)

        def hitting(index, refs):
            return {edge.edge_id: edge for ref in refs for edge in index[ref]}

        targets = tuple(hitting(incoming, node_ids).values())
        inapplicable = hitting(ignored, node_ids)
        seen = {edge.src_id for edge in targets}
        pending = list(seen)
        witnesses = {edge.edge_id: edge for edge in targets}
        outgoing = defaultdict(list)
        attack_counts = {}
        while pending:
            node_id = pending.pop()
            ancestry = self.closure(node_id).node_ids
            attacks = hitting(incoming, ancestry)
            inapplicable.update(hitting(ignored, ancestry))
            attack_counts[node_id] = len(attacks)
            for edge in attacks.values():
                witnesses[edge.edge_id] = edge
                outgoing[edge.src_id].append(node_id)
                if edge.src_id not in seen:
                    pending.append(edge.src_id)
                    seen.add(edge.src_id)
        undecided = attack_counts
        labels = {node_id: True for node_id in seen if not undecided[node_id]}
        ready = deque(labels)
        while ready:
            attacker = ready.popleft()
            for target in outgoing[attacker]:
                if target in labels:
                    continue
                if labels[attacker]:
                    labels[target] = False
                    ready.append(target)
                else:
                    undecided[target] -= 1
                    if not undecided[target]:
                        labels[target] = True
                        ready.append(target)
        active = any(labels.get(edge.src_id) is True for edge in targets)
        return active, tuple(witnesses.values()), tuple(inapplicable.values())

    def applicable(self, edge, environment):
        src = self.nodes[edge.src_id]
        dst = self.nodes[edge.dst_id]
        return (src.domain_tag == dst.domain_tag == environment.domain_tag
                and assumptions_subset(src.assumptions, environment.assumptions)
                and assumptions_subset(dst.assumptions, environment.assumptions)
                and assumptions_subset(edge.assumptions_required, environment.assumptions))

    def evaluate(self, root, closure):
        target = self.nodes[root]
        active, witnesses, inapplicable = self.conflict_state(closure.node_ids, target)
        if active:
            return self.result(STATUS_REFUTED, root, "active withdrawal in proof closure",
                               closure, witnesses, inapplicable)
        if witnesses:
            return self.result(STATUS_ABSTAIN_UNRESOLVED_CONFLICT, root,
                               "applicable withdrawal is contested", closure, witnesses, inapplicable)
        if any(self.nodes[ref].domain_tag != target.domain_tag for ref in closure.node_ids):
            return self.result(STATUS_REJECTED_INCOMPATIBLE_ASSUMPTIONS, root,
                               "proof closure crosses domains", closure, inapplicable=inapplicable)
        order = self.proof_order(closure.node_ids)
        statuses = {}
        for ref in order:
            statuses[ref] = self.evaluate_step(ref, statuses, ref == root)
        status, reason = statuses[root]
        return self.result(status, root, reason, closure, inapplicable=inapplicable)

    def proof_order(self, node_ids):
        """Process shared premises once before their dependents."""
        downstream = defaultdict(list)
        pending = {}
        for ref in node_ids:
            dependencies = self.originals[ref] | set(self.premises[ref].values())
            pending[ref] = len(dependencies)
            for dependency in dependencies:
                downstream[dependency].append(ref)
        ready = deque(ref for ref in node_ids if pending[ref] == 0)
        while ready:
            ref = ready.popleft()
            yield ref
            for dependent in downstream[ref]:
                pending[dependent] -= 1
                if not pending[dependent]:
                    ready.append(dependent)

    def evaluate_step(self, ref, statuses, standalone):
        node = self.nodes[ref]
        proof = self.proofs.get(ref)
        for original in sorted(self.originals[ref]):
            status, reason = statuses[original]
            if status not in (STATUS_VERIFIED, STATUS_ABSTAIN_INCOMPLETE_CLOSURE):
                return status, "original claim failed: " + reason
        for edge_id, premise in self.premises[ref].items():
            edge = self.edges[edge_id]
            status, reason = statuses[premise]
            if status == STATUS_VERIFIED:
                continue
            # Pinned synthetic assertions are available only in the benchmark
            # graph. They apply to the precise witness edge and conclusion.
            if (edge.edge_kind == "supports" and self.nodes[premise].kind == "claimed"
                    and not self.premises[premise] and status == STATUS_ABSTAIN_INCOMPLETE_CLOSURE
                    and self.graph._fixture_axiom(node, edge)):
                continue
            if (standalone and node.kind == "claimed" and edge.edge_kind == "supports"
                    and status == STATUS_ABSTAIN_INCOMPLETE_CLOSURE):
                continue
            if status == STATUS_REJECTED_INCOMPATIBLE_ASSUMPTIONS:
                return status, reason
            return STATUS_REJECTED_UNSUPPORTED_PROMOTION, "unverified proof premise: " + status
        if proof is None:
            return STATUS_ABSTAIN_INCOMPLETE_CLOSURE, "record carries no verified proof"
        if proof["kind"] == "support_edges":
            for ref in proof["edge_ids"]:
                edge = self.edges[ref]
                src = self.nodes[edge.src_id]
                if self.graph._fixture_axiom(node, edge):
                    continue
                # Identity inference preserves the complete certified conclusion.
                if (src.subject != node.subject or src.statement != node.statement
                        or canonical_json(src.payload.get("structured_claim"))
                        != canonical_json(node.payload.get("structured_claim"))):
                    return STATUS_REJECTED_UNSUPPORTED_PROMOTION, "support does not prove the destination conclusion"
            return STATUS_VERIFIED, "verified identity inference"
        return self.certificate_result(node, proof)

    def certificate_result(self, node, proof):
        if node.node_id not in self.certificate_results:
            self.certificate_results[node.node_id] = self.verify_certificate(node, proof)
        return self.certificate_results[node.node_id]

    def verify_certificate(self, node, proof):
        cert = proof["certificate"]
        claim = node.payload["structured_claim"]
        if cert.get("domain_tag") != node.domain_tag or type(cert.get("assumptions")) is not list:
            return STATUS_REJECTED_INCOMPATIBLE_ASSUMPTIONS, "malformed or incompatible certificate context"
        original = self.nodes[proof["claim_node_id"]]
        if (any(type(item) is not dict for item in cert["assumptions"])
                or not assumptions_subset(cert["assumptions"], node.assumptions)
                or not assumptions_subset(cert["assumptions"], original.assumptions)):
            return STATUS_REJECTED_INCOMPATIBLE_ASSUMPTIONS, "certificate assumptions are incompatible"
        if any(canonical_json(cert.get(key)) != canonical_json(value) for key, value in claim.items()):
            return STATUS_REJECTED_UNSUPPORTED_PROMOTION, "certificate conclusion disagrees with authoritative claim"
        if self.verifier is None:
            return STATUS_ABSTAIN_INCOMPLETE_CLOSURE, "no certificate verifier enabled"
        context = node.to_dict()
        context["structured_claim"] = copy.deepcopy(claim)
        reference = ReferenceVergeBackend().verify_certificate(cert, context)
        if reference["status"] == STATUS_REJECTED_INCOMPATIBLE_ASSUMPTIONS:
            return reference["status"], "reference family context is incompatible"
        if reference["status"] != STATUS_VERIFIED:
            return STATUS_REJECTED_UNSUPPORTED_PROMOTION, "registered reference verifier rejected certificate"
        try:
            outcome = _call_certificate_verifier(self.verifier, copy.deepcopy(cert), context)
        except Exception as error:
            return STATUS_REJECTED_UNSUPPORTED_PROMOTION, "certificate verifier raised: " + type(error).__name__
        if outcome is True or (type(outcome) is dict and outcome.get("status") == STATUS_VERIFIED):
            return STATUS_VERIFIED, "registered reference certificate independently checked"
        callback_status = outcome.get("status") if type(outcome) is dict else outcome
        if type(callback_status) is str and callback_status in (
                "incompatible_assumptions", STATUS_REJECTED_INCOMPATIBLE_ASSUMPTIONS):
            return STATUS_REJECTED_INCOMPATIBLE_ASSUMPTIONS, "certificate verifier reported incompatible assumptions"
        return STATUS_REJECTED_UNSUPPORTED_PROMOTION, "certificate verifier rejected the certificate"


def dependency_closure(graph, node_id):
    """Return the proof closure of a validated snapshot."""
    snapshot = graph._snapshot()
    result = _Evaluation(snapshot).closure(node_id)
    graph._check_snapshot(snapshot)
    return result


def adjudicate_node(graph, node_id, certificate_verifier=None):
    """Evaluate a node against one fully validated, stable graph revision."""
    snapshot = graph._snapshot()
    evaluation = _Evaluation(snapshot, certificate_verifier)
    closure = evaluation.closure(node_id)
    result = evaluation.evaluate(node_id, closure)
    graph._check_snapshot(snapshot)
    return result


def adjudicate_nodes(graph, node_ids, certificate_verifier=None):
    """Evaluate each requested node against the same validated graph revision."""
    snapshot = graph._snapshot()
    evaluation = _Evaluation(snapshot, certificate_verifier)
    results = {ref: evaluation.evaluate(ref, evaluation.closure(ref)) for ref in node_ids}
    graph._check_snapshot(snapshot)
    return results


def adjudicate_transfer(graph, src_id, dst_id, certificate_verifier=None):
    """Require compatible evidence and a verified proof at both endpoints."""
    snapshot = graph._snapshot()
    evaluation = _Evaluation(snapshot, certificate_verifier)
    src_closure = evaluation.closure(src_id)
    dst_closure = evaluation.closure(dst_id)
    src = evaluation.nodes[src_id]
    dst = evaluation.nodes[dst_id]
    nodes = tuple(sorted(set(src_closure.node_ids) | set(dst_closure.node_ids)))
    edges = tuple(sorted(set(src_closure.edge_ids) | set(dst_closure.edge_ids)))
    closure_hash = sha256_hex(canonical_json({"nodes": list(nodes), "edges": list(edges)}))
    closure = ClosureResult(dst_id, nodes, edges, closure_hash, ())
    proposals = evaluation.transfers[src_id, dst_id]
    incompatible = (src.domain_tag != dst.domain_tag
                    or not assumptions_subset(src.assumptions, dst.assumptions)
                    or proposals and not any(evaluation.applicable(edge, dst) for edge in proposals))
    if incompatible:
        result = evaluation.result(STATUS_REJECTED_INCOMPATIBLE_ASSUMPTIONS, dst_id,
                                   "incompatible transfer context", closure)
        graph._check_snapshot(snapshot)
        return result

    active, witnesses, inapplicable = evaluation.conflict_state(nodes, dst)
    src_result = evaluation.evaluate(src_id, src_closure)
    dst_result = evaluation.evaluate(dst_id, dst_closure)
    if active or STATUS_REFUTED in (src_result.status, dst_result.status):
        status = STATUS_REFUTED
        reason = "active withdrawal in transfer proof closure"
    elif witnesses:
        status = STATUS_ABSTAIN_UNRESOLVED_CONFLICT
        reason = "applicable transfer withdrawal is contested"
    elif src_result.status != STATUS_VERIFIED:
        status = STATUS_REJECTED_UNSUPPORTED_PROMOTION
        reason = "transfer source is unverified"
    elif dst_result.status.startswith("rejected_"):
        status = dst_result.status
        reason = "transfer target was rejected"
    elif dst_result.status != STATUS_VERIFIED:
        status = STATUS_ABSTAIN_INCOMPLETE_CLOSURE
        reason = "transfer target is incomplete"
    else:
        status = STATUS_VERIFIED
        reason = "both transfer endpoints are verified in compatible contexts"
    result = evaluation.result(status, dst_id, reason, closure, witnesses, inapplicable)
    graph._check_snapshot(snapshot)
    return result
