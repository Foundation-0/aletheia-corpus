"""Query-time adjudicator over the full transitive proof and retraction DAG.

Pure Python standard library only; strictly read-only with respect to the
graph. Adjudication always fails closed: the default outcome is abstention or
rejection, never promotion. Proof status is decided from the typed dependency
structure and assumption predicates only — surface vocabulary overlap between
statements is never treated as evidence of compatibility.
"""

from dataclasses import dataclass

from .schema import (
    CONFLICT_KINDS,
    PROMOTION_PAYLOAD_KEY,
    PROOF_DEPENDENCY_KINDS,
    GraphInvariantError,
    assumptions_subset,
    canonical_json,
    compute_closure_hash,
)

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


def _promotion_extension(graph, node, node_ids, edge_ids, stack, problems):
    """Enqueue nodes referenced by a promotion annotation (payload data)."""
    payload = node.payload
    if not isinstance(payload, dict):
        return
    annotation = payload.get(PROMOTION_PAYLOAD_KEY)
    if not isinstance(annotation, dict):
        return
    promoted_from = annotation.get("promoted_from")
    if isinstance(promoted_from, list):
        for ref in promoted_from:
            if not isinstance(ref, str):
                problems.append({"problem": "bad_promoted_from_ref", "ref": ref})
                continue
            try:
                graph.verify_node(ref)
            except GraphInvariantError as error:
                problems.append({
                    "problem": "promoted_from_unresolvable",
                    "ref": ref,
                    "code": error.code,
                })
                continue
            if ref not in node_ids:
                node_ids.add(ref)
                stack.append(ref)
    proof = annotation.get("proof")
    if isinstance(proof, dict) and proof.get("kind") == "support_edges":
        edge_ids_list = proof.get("edge_ids")
        if isinstance(edge_ids_list, list):
            for ref in edge_ids_list:
                if not isinstance(ref, str):
                    problems.append({"problem": "bad_proof_edge_ref", "ref": ref})
                    continue
                try:
                    edge = graph.verify_edge(ref)
                except GraphInvariantError as error:
                    problems.append({
                        "problem": "proof_edge_unresolvable",
                        "ref": ref,
                        "code": error.code,
                    })
                    continue
                edge_ids.add(edge.edge_id)
                if edge.src_id not in node_ids:
                    try:
                        graph.verify_node(edge.src_id)
                    except GraphInvariantError as error:
                        problems.append({
                            "problem": "proof_src_unresolvable",
                            "ref": edge.src_id,
                            "code": error.code,
                        })
                        continue
                    node_ids.add(edge.src_id)
                    stack.append(edge.src_id)


def dependency_closure(graph, node_id):
    """Full transitive upstream proof-DAG closure with promotion extension.

    Follows depends_on/supports edges upstream (depends_on src->dst makes dst
    upstream of src; supports src->dst makes src upstream of dst), transitively,
    and additionally follows promotion references recorded in node payloads
    (promoted_from nodes and support-edge sources), so a refutation anywhere
    upstream — including inside a promotion's proof — propagates. Every record
    touched is integrity-verified; unresolvable references are reported in
    problems rather than raising, so the adjudicator can fail closed.
    """
    graph.verify_node(node_id)
    node_ids = {node_id}
    edge_ids = set()
    problems = []
    stack = [node_id]
    while stack:
        current = stack.pop()
        node = graph.verify_node(current)
        for edge in graph.edges():
            if edge.edge_kind == "depends_on" and edge.src_id == current:
                nxt = edge.dst_id
            elif edge.edge_kind == "supports" and edge.dst_id == current:
                nxt = edge.src_id
            else:
                continue
            graph.verify_edge(edge.edge_id)
            edge_ids.add(edge.edge_id)
            if nxt not in node_ids:
                node_ids.add(nxt)
                stack.append(nxt)
        _promotion_extension(graph, node, node_ids, edge_ids, stack, problems)
    return ClosureResult(
        root_id=node_id,
        node_ids=tuple(sorted(node_ids)),
        edge_ids=tuple(sorted(edge_ids)),
        dependency_closure_hash=compute_closure_hash(node_ids),
        problems=tuple(problems),
    )


def _seq_map(graph):
    mapping = {}
    for node in graph.nodes():
        mapping[node.node_id] = node.seq
    for edge in graph.edges():
        mapping[edge.edge_id] = edge.seq
    return mapping


def _provenance_chain(graph, node_ids, edge_ids):
    """Node/edge id strings of the closure ordered by (seq, id)."""
    mapping = _seq_map(graph)
    combined = [(mapping.get(ref, 0), ref) for ref in node_ids]
    combined.extend((mapping.get(ref, 0), ref) for ref in edge_ids)
    combined.sort(key=lambda item: (item[0], item[1]))
    return tuple(ref for _, ref in combined)


def _make_result(graph, status, query_node_id, reasons, node_ids, edge_ids,
                 witnesses, chain=None, closure_hash=None):
    if chain is None:
        chain = _provenance_chain(graph, node_ids, edge_ids)
    if closure_hash is None:
        closure_hash = compute_closure_hash(node_ids)
    return AdjudicationResult(
        status=status,
        verdict=verdict_for(status),
        provenance_chain=tuple(chain),
        conflict_witnesses=tuple(witnesses),
        dependency_closure_hash=closure_hash,
        query_node_id=query_node_id,
        reasons=tuple(reasons),
    )


def _conflict_edges_touching(graph, node_ids):
    """All refutes/retracts edges with either endpoint inside the closure."""
    found = []
    for edge in graph.edges():
        if edge.edge_kind not in CONFLICT_KINDS:
            continue
        if edge.dst_id in node_ids or edge.src_id in node_ids:
            graph.verify_edge(edge.edge_id)
            found.append(edge)
    return found


def _adjudicate_proven(graph, node, closure, certificate_verifier):
    """Query-time re-validation of a proven_under_assumptions node."""
    node_ids = set(closure.node_ids)
    edge_ids = set(closure.edge_ids)
    payload = node.payload
    annotation = payload.get(PROMOTION_PAYLOAD_KEY) if isinstance(payload, dict) else None
    if not isinstance(annotation, dict):
        return _make_result(
            graph, STATUS_REJECTED_UNSUPPORTED_PROMOTION, node.node_id,
            ("proven node carries no proof witness annotation",),
            node_ids, edge_ids, (),
        )
    proof = annotation.get("proof")
    if not isinstance(proof, dict):
        return _make_result(
            graph, STATUS_REJECTED_UNSUPPORTED_PROMOTION, node.node_id,
            ("proven node proof witness is malformed",),
            node_ids, edge_ids, (),
        )
    proof_kind = proof.get("kind")
    if proof_kind == "support_edges":
        refs = proof.get("edge_ids")
        if not isinstance(refs, list) or len(refs) == 0:
            return _make_result(
                graph, STATUS_REJECTED_UNSUPPORTED_PROMOTION, node.node_id,
                ("support_edges proof has no edge ids",),
                node_ids, edge_ids, (),
            )
        for ref in refs:
            if not isinstance(ref, str):
                return _make_result(
                    graph, STATUS_REJECTED_UNSUPPORTED_PROMOTION, node.node_id,
                    ("proof edge id is not a string",),
                    node_ids, edge_ids, (),
                )
            try:
                edge = graph.verify_edge(ref)
                dst = graph.verify_node(edge.dst_id)
                src = graph.verify_node(edge.src_id)
            except GraphInvariantError as error:
                return _make_result(
                    graph, STATUS_REJECTED_UNSUPPORTED_PROMOTION, node.node_id,
                    ("proof edge unresolvable: " + error.code,),
                    node_ids, edge_ids, (),
                )
            if edge.edge_kind != "supports":
                return _make_result(
                    graph, STATUS_REJECTED_UNSUPPORTED_PROMOTION, node.node_id,
                    ("proof edge is not a supports edge",),
                    node_ids, edge_ids, (_witness(edge),),
                )
            if dst.subject != node.subject or dst.statement != node.statement:
                return _make_result(
                    graph, STATUS_REJECTED_UNSUPPORTED_PROMOTION, node.node_id,
                    ("proof edge dst does not carry the identical claim",),
                    node_ids, edge_ids, (_witness(edge),),
                )
            if not assumptions_subset(dst.assumptions, node.assumptions):
                return _make_result(
                    graph, STATUS_REJECTED_INCOMPATIBLE_ASSUMPTIONS, node.node_id,
                    ("promotion drops assumptions of the supported claim",),
                    node_ids, edge_ids, (_witness(edge),),
                )
            if not assumptions_subset(src.assumptions, node.assumptions):
                return _make_result(
                    graph, STATUS_REJECTED_INCOMPATIBLE_ASSUMPTIONS, node.node_id,
                    ("promotion drops assumptions of the supporting proof",),
                    node_ids, edge_ids, (_witness(edge),),
                )
        return _make_result(
            graph, STATUS_VERIFIED, node.node_id,
            ("promotion backed by supports edges re-validated in closure",),
            node_ids, edge_ids, (),
        )
    if proof_kind == "exact_certificate":
        certificate = proof.get("certificate")
        verifier_name = proof.get("verifier")
        if not isinstance(certificate, dict) or not isinstance(verifier_name, str) \
                or verifier_name == "":
            return _make_result(
                graph, STATUS_REJECTED_UNSUPPORTED_PROMOTION, node.node_id,
                ("exact_certificate proof is malformed",),
                node_ids, edge_ids, (),
            )
        claim_node_id = proof.get("claim_node_id")
        if claim_node_id is not None:
            try:
                claim = graph.verify_node(claim_node_id)
            except GraphInvariantError as error:
                return _make_result(
                    graph, STATUS_REJECTED_UNSUPPORTED_PROMOTION, node.node_id,
                    ("claim node unresolvable: " + error.code,),
                    node_ids, edge_ids, (),
                )
            if claim.subject != node.subject or claim.statement != node.statement:
                return _make_result(
                    graph, STATUS_REJECTED_UNSUPPORTED_PROMOTION, node.node_id,
                    ("claim node does not carry the identical claim",),
                    node_ids, edge_ids, (),
                )
            if not assumptions_subset(claim.assumptions, node.assumptions):
                return _make_result(
                    graph, STATUS_REJECTED_INCOMPATIBLE_ASSUMPTIONS, node.node_id,
                    ("promotion drops assumptions of the claim node",),
                    node_ids, edge_ids, (),
                )
        cert_domain_present = "domain_tag" in certificate
        if cert_domain_present:
            cert_domain = certificate.get("domain_tag")
            if not isinstance(cert_domain, str):
                return _make_result(
                    graph, STATUS_REJECTED_INCOMPATIBLE_ASSUMPTIONS, node.node_id,
                    ("certificate domain_tag is not a string; malformed domain "
                     "predicate fails closed before any verifier call",),
                    node_ids, edge_ids, (),
                )
            if cert_domain != node.domain_tag:
                return _make_result(
                    graph, STATUS_REJECTED_INCOMPATIBLE_ASSUMPTIONS, node.node_id,
                    ("certificate domain_tag is incompatible with the node domain_tag",),
                    node_ids, edge_ids, (),
                )
        if "assumptions" in certificate:
            cert_assumptions = certificate.get("assumptions")
            if not isinstance(cert_assumptions, list):
                return _make_result(
                    graph, STATUS_REJECTED_INCOMPATIBLE_ASSUMPTIONS, node.node_id,
                    ("certificate assumptions is not a list; malformed assumption "
                     "data fails closed before any verifier call",),
                    node_ids, edge_ids, (),
                )
            for entry in cert_assumptions:
                if not isinstance(entry, dict):
                    return _make_result(
                        graph, STATUS_REJECTED_INCOMPATIBLE_ASSUMPTIONS, node.node_id,
                        ("certificate assumption predicate is not a JSON object; "
                         "malformed predicate fails closed before any verifier call",),
                        node_ids, edge_ids, (),
                    )
            if not assumptions_subset(cert_assumptions, node.assumptions):
                return _make_result(
                    graph, STATUS_REJECTED_INCOMPATIBLE_ASSUMPTIONS, node.node_id,
                    ("certificate assumptions are not carried by the node",),
                    node_ids, edge_ids, (),
                )
        if certificate_verifier is None:
            return _make_result(
                graph, STATUS_ABSTAIN_INCOMPLETE_CLOSURE, node.node_id,
                ("exact certificate present but no local certificate verifier "
                 "was supplied; fail-closed abstention",),
                node_ids, edge_ids, (),
            )
        try:
            try:
                outcome = certificate_verifier(certificate, node.to_dict())
            except TypeError:
                outcome = certificate_verifier(certificate)
        except Exception as error:
            return _make_result(
                graph, STATUS_REJECTED_UNSUPPORTED_PROMOTION, node.node_id,
                ("certificate verifier raised: " + type(error).__name__,),
                node_ids, edge_ids, (),
            )
        if outcome is True:
            return _make_result(
                graph, STATUS_VERIFIED, node.node_id,
                ("exact certificate independently re-verified at query time",),
                node_ids, edge_ids, (),
            )
        if outcome is False:
            return _make_result(
                graph, STATUS_REJECTED_UNSUPPORTED_PROMOTION, node.node_id,
                ("certificate failed independent re-verification",),
                node_ids, edge_ids, (),
            )
        if isinstance(outcome, str):
            if outcome in (STATUS_REJECTED_INCOMPATIBLE_ASSUMPTIONS,
                           "incompatible_assumptions"):
                return _make_result(
                    graph, STATUS_REJECTED_INCOMPATIBLE_ASSUMPTIONS, node.node_id,
                    ("certificate verifier reported incompatible assumptions",),
                    node_ids, edge_ids, (),
                )
            return _make_result(
                graph, STATUS_REJECTED_UNSUPPORTED_PROMOTION, node.node_id,
                ("certificate verifier rejected: " + outcome,),
                node_ids, edge_ids, (),
            )
        if isinstance(outcome, dict):
            outcome_status = outcome.get("status")
            if outcome_status == STATUS_VERIFIED:
                return _make_result(
                    graph, STATUS_VERIFIED, node.node_id,
                    ("certificate verifier returned verified",),
                    node_ids, edge_ids, (),
                )
            if outcome_status == STATUS_REJECTED_INCOMPATIBLE_ASSUMPTIONS:
                return _make_result(
                    graph, STATUS_REJECTED_INCOMPATIBLE_ASSUMPTIONS, node.node_id,
                    ("certificate verifier reported incompatible assumptions",),
                    node_ids, edge_ids, (),
                )
            return _make_result(
                graph, STATUS_REJECTED_UNSUPPORTED_PROMOTION, node.node_id,
                ("certificate verifier returned rejected",),
                node_ids, edge_ids, (),
            )
        return _make_result(
            graph, STATUS_REJECTED_UNSUPPORTED_PROMOTION, node.node_id,
            ("certificate verifier returned an unrecognized outcome",),
            node_ids, edge_ids, (),
        )
    return _make_result(
        graph, STATUS_REJECTED_UNSUPPORTED_PROMOTION, node.node_id,
        ("unknown proof witness kind",),
        node_ids, edge_ids, (),
    )


def adjudicate_node(graph, node_id, certificate_verifier=None):
    """Adjudicate one node over the FULL transitive proof & retraction DAG.

    Read-only. Precedence (fail-closed throughout):
      1. tampered records raise GraphInvariantError("integrity_violation");
      2. unresolvable promotion references -> rejected_unsupported_promotion;
      3. any active refutes/retracts edge targeting the transitive closure
         -> refuted (counter-retractions -> abstain_unresolved_conflict);
      4. assumption-guard violations inside the closure or on recorded
         transfers_to proposals -> rejected_incompatible_assumptions;
      5. proof status by node kind (proven nodes are re-validated; claimed
         and numerical_observation nodes never adjudicate to verified).
    """
    node = graph.verify_node(node_id)
    closure = dependency_closure(graph, node_id)
    node_ids = set(closure.node_ids)
    edge_ids = set(closure.edge_ids)
    if closure.problems:
        return _make_result(
            graph, STATUS_REJECTED_UNSUPPORTED_PROMOTION, node_id,
            tuple("closure problem: " + p.get("problem", "unknown")
                  for p in closure.problems),
            node_ids, edge_ids, (),
            closure_hash=closure.dependency_closure_hash,
        )
    touching = _conflict_edges_touching(graph, node_ids)
    targeted = [e for e in touching if e.dst_id in node_ids]
    if targeted:
        targeted_srcs = {e.src_id for e in targeted}
        counters = []
        for edge in graph.edges():
            if edge.edge_kind in CONFLICT_KINDS and edge.dst_id in targeted_srcs:
                graph.verify_edge(edge.edge_id)
                counters.append(edge)
        witnesses = [_witness(e) for e in touching] + [_witness(e) for e in counters]
        if counters:
            return _make_result(
                graph, STATUS_ABSTAIN_UNRESOLVED_CONFLICT, node_id,
                ("refutation inside the transitive closure is itself "
                 "contested by a counter-retraction",),
                node_ids, edge_ids, witnesses,
                closure_hash=closure.dependency_closure_hash,
            )
        return _make_result(
            graph, STATUS_REFUTED, node_id,
            ("active refutes/retracts edge inside the transitive upstream "
             "closure propagates withdrawal transitively",),
            node_ids, edge_ids, witnesses,
            closure_hash=closure.dependency_closure_hash,
        )
    for ref in closure.edge_ids:
        edge = graph.verify_edge(ref)
        if edge.edge_kind not in PROOF_DEPENDENCY_KINDS:
            continue
        src = graph.verify_node(edge.src_id)
        dst = graph.verify_node(edge.dst_id)
        if edge.edge_kind == "supports" and not assumptions_subset(
            src.assumptions, dst.assumptions
        ):
            return _make_result(
                graph, STATUS_REJECTED_INCOMPATIBLE_ASSUMPTIONS, node_id,
                ("supports edge inside the closure drops assumptions",),
                node_ids, edge_ids, (_witness(edge),),
                closure_hash=closure.dependency_closure_hash,
            )
        if edge.edge_kind == "depends_on" and not assumptions_subset(
            dst.assumptions, src.assumptions
        ):
            return _make_result(
                graph, STATUS_REJECTED_INCOMPATIBLE_ASSUMPTIONS, node_id,
                ("depends_on edge inside the closure drops assumptions",),
                node_ids, edge_ids, (_witness(edge),),
                closure_hash=closure.dependency_closure_hash,
            )
    for edge in graph.edges():
        if edge.edge_kind != "transfers_to" or edge.dst_id != node_id:
            continue
        graph.verify_edge(edge.edge_id)
        src = graph.verify_node(edge.src_id)
        if src.domain_tag != node.domain_tag:
            return _make_result(
                graph, STATUS_REJECTED_INCOMPATIBLE_ASSUMPTIONS, node_id,
                ("recorded transfers_to proposal has an incompatible "
                 "domain_tag; lexical overlap is not proof compatibility",),
                node_ids, edge_ids, (_witness(edge),),
                closure_hash=closure.dependency_closure_hash,
            )
        if not assumptions_subset(src.assumptions, node.assumptions):
            return _make_result(
                graph, STATUS_REJECTED_INCOMPATIBLE_ASSUMPTIONS, node_id,
                ("recorded transfers_to proposal drops assumptions",),
                node_ids, edge_ids, (_witness(edge),),
                closure_hash=closure.dependency_closure_hash,
            )
    if node.kind == "proven_under_assumptions":
        return _adjudicate_proven(graph, node, closure, certificate_verifier)
    if node.kind in ("claimed", "numerical_observation"):
        incoming_supports = [
            e for e in graph.edges()
            if e.edge_kind == "supports" and e.dst_id == node_id
        ]
        if incoming_supports:
            reason = ("node was never promoted through an append-only "
                      "proven_under_assumptions record; supporting edges "
                      "exist but promotion is an explicit act")
        else:
            reason = ("node kind " + node.kind + " carries no verified proof; "
                      "fail-closed abstention")
        return _make_result(
            graph, STATUS_ABSTAIN_INCOMPLETE_CLOSURE, node_id, (reason,),
            node_ids, edge_ids, (),
            closure_hash=closure.dependency_closure_hash,
        )
    return _make_result(
        graph, STATUS_ABSTAIN_INCOMPLETE_CLOSURE, node_id,
        ("refutation node is recorded evidence; its argument is not "
         "machine-verified by this adjudicator",),
        node_ids, edge_ids, (),
        closure_hash=closure.dependency_closure_hash,
    )


def adjudicate_transfer(graph, src_id, dst_id, certificate_verifier=None):
    """Adjudicate a proposed transfer src -> dst (read-only, no insertion).

    The proposal is rejected with rejected_incompatible_assumptions when the
    domain predicates differ or the source assumptions are not a subset of
    the target assumptions — even when the two statements share surface
    vocabulary. The source must itself adjudicate to verified; a refuted
    source or target propagates refuted. Fail-closed target gate: the
    transfer adjudicates to verified ONLY when the target node itself
    adjudicates to verified; a target adjudicating rejected_* propagates
    that status, and any other non-verified target status (abstain_*)
    yields abstain_incomplete_closure — a transfer into a conflicted,
    rejected or unproven target is never verified.
    """
    src_node = graph.verify_node(src_id)
    dst_node = graph.verify_node(dst_id)
    src_result = adjudicate_node(graph, src_id, certificate_verifier)
    dst_result = adjudicate_node(graph, dst_id, certificate_verifier)
    chain = tuple(src_result.provenance_chain) + (dst_id,)
    base_hash = src_result.dependency_closure_hash
    if dst_result.status == STATUS_REFUTED:
        return _make_result(
            graph, STATUS_REFUTED, dst_id,
            ("transfer target is refuted",),
            (src_id, dst_id), (), dst_result.conflict_witnesses,
            chain=chain, closure_hash=base_hash,
        )
    if src_result.status == STATUS_REFUTED:
        return _make_result(
            graph, STATUS_REFUTED, dst_id,
            ("transfer source is refuted",),
            (src_id, dst_id), (), src_result.conflict_witnesses,
            chain=chain, closure_hash=base_hash,
        )
    if src_result.status != STATUS_VERIFIED:
        return _make_result(
            graph, STATUS_REJECTED_UNSUPPORTED_PROMOTION, dst_id,
            ("transfer source is not verified (source status: "
             + src_result.status + ")",),
            (src_id, dst_id), (), (),
            chain=chain, closure_hash=base_hash,
        )
    if src_node.domain_tag != dst_node.domain_tag:
        return _make_result(
            graph, STATUS_REJECTED_INCOMPATIBLE_ASSUMPTIONS, dst_id,
            ("domain_tag mismatch; shared surface vocabulary is not proof "
             "compatibility",),
            (src_id, dst_id), (), (),
            chain=chain, closure_hash=base_hash,
        )
    if not assumptions_subset(src_node.assumptions, dst_node.assumptions):
        return _make_result(
            graph, STATUS_REJECTED_INCOMPATIBLE_ASSUMPTIONS, dst_id,
            ("source assumptions are not a subset of target assumptions",),
            (src_id, dst_id), (), (),
            chain=chain, closure_hash=base_hash,
        )
    if dst_result.status in (STATUS_REJECTED_INCOMPATIBLE_ASSUMPTIONS,
                              STATUS_REJECTED_UNSUPPORTED_PROMOTION):
        return _make_result(
            graph, dst_result.status, dst_id,
            ("transfer target itself adjudicates " + dst_result.status
             + "; fail-closed propagation",),
            (src_id, dst_id), (), dst_result.conflict_witnesses,
            chain=chain, closure_hash=base_hash,
        )
    if dst_result.status != STATUS_VERIFIED:
        return _make_result(
            graph, STATUS_ABSTAIN_INCOMPLETE_CLOSURE, dst_id,
            ("transfer target does not adjudicate verified (target status: "
             + dst_result.status + "); fail-closed abstention",),
            (src_id, dst_id), (), dst_result.conflict_witnesses,
            chain=chain, closure_hash=base_hash,
        )
    return _make_result(
        graph, STATUS_VERIFIED, dst_id,
        ("transfer proposal passes proof-status, domain, assumption and "
         "target-status gates",),
        (src_id, dst_id), (), (),
        chain=chain, closure_hash=base_hash,
    )
