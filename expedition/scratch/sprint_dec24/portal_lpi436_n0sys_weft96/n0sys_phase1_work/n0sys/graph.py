"""Append-only content-addressed evidence graph with fail-closed invariants.

Pure Python standard library only. Existing records are never mutated or
deleted: retractions and conflicts append new records. Proof-dependency edges
(depends_on, supports) must stay acyclic; inference edges fail closed when
assumptions would be silently dropped; promotions require an explicit proof
witness. Every insert and every query re-derives content addresses so any
tampering with stored records is detected and rejected.
"""

import copy
from functools import wraps
from threading import RLock

from .schema import (
    CONFLICT_KINDS,
    EDGE_KINDS,
    NODE_KINDS,
    PROMOTION_PAYLOAD_KEY,
    PROOF_DEPENDENCY_KINDS,
    SCHEMA_VERSION,
    ClaimNode,
    EvidenceEdge,
    GraphInvariantError,
    assumptions_subset,
    canonical_assumptions,
    canonical_json,
    claim_binding_error,
    compute_closure_hash,
    derive_edge_id,
    derive_node_id,
    edge_content,
    exact_claim_statement,
    node_content,
    recompute_edge_id,
    recompute_node_id,
    validate_pure_json,
)


def _require_nonempty_string(value, field):
    if type(value) is not str or value == "":
        raise GraphInvariantError(
            "invalid_field",
            "field must be a non-empty string",
            {"field": field},
        )


def _dependency_direction(edge):
    """Return (dependent_id, dependency_id) for a proof-dependency edge.

    depends_on src->dst: src depends on dst. supports src->dst: dst depends
    on src (the supporting evidence flows src to dst).
    """
    if edge.edge_kind == "depends_on":
        return edge.src_id, edge.dst_id
    return edge.dst_id, edge.src_id


def _traverse_upstream(edges, root_id):
    """Transitive upstream proof-dependency closure of root_id.

    Returns (node_ids, edge_ids); node_ids always contains root_id. Only
    depends_on/supports edges are followed, in the upstream direction.
    """
    node_ids = {root_id}
    edge_ids = set()
    stack = [root_id]
    while stack:
        current = stack.pop()
        for edge in edges:
            if edge.edge_kind == "depends_on" and edge.src_id == current:
                nxt = edge.dst_id
            elif edge.edge_kind == "supports" and edge.dst_id == current:
                nxt = edge.src_id
            else:
                continue
            edge_ids.add(edge.edge_id)
            if nxt not in node_ids:
                node_ids.add(nxt)
                stack.append(nxt)
    return node_ids, edge_ids


def _promotion_refs(node):
    """Ancestry references recorded in a proven node's promotion annotation.

    Returns (node_refs, edge_refs): a proven node rests on every
    promoted_from node and on every support edge in its proof witness (and
    through each such edge on its source node), so circular proof ancestry
    through promotion references is detectable.
    """
    node_refs = []
    edge_refs = []
    payload = node.payload
    if node.kind != "proven_under_assumptions" or not isinstance(payload, dict):
        return node_refs, edge_refs
    annotation = payload.get(PROMOTION_PAYLOAD_KEY)
    if not isinstance(annotation, dict):
        return node_refs, edge_refs
    promoted_from = annotation.get("promoted_from")
    if isinstance(promoted_from, list):
        node_refs.extend(ref for ref in promoted_from if isinstance(ref, str))
    proof = annotation.get("proof")
    if isinstance(proof, dict) and proof.get("kind") == "support_edges":
        edge_ids = proof.get("edge_ids")
        if isinstance(edge_ids, list):
            edge_refs.extend(ref for ref in edge_ids if isinstance(ref, str))
    return node_refs, edge_refs


def _locked(method):
    @wraps(method)
    def call(self, *args, **kwargs):
        with self._lock:
            return method(self, *args, **kwargs)
    return call


class EvidenceGraph:
    """Append-only, content-addressed evidence graph (pure stdlib)."""

    def __init__(self):
        self._lock = RLock()
        self._nodes = {}
        self._edges = {}
        self._seq = 0

    @property
    def seq(self):
        """Last assigned append-only sequence number (0 when empty)."""
        return self._seq

    @_locked
    def _snapshot(self):
        try:
            report = self.verify_integrity()
            if report["ok"]:
                snapshot = copy.copy(self)
                snapshot._nodes = copy.deepcopy(self._nodes)
                snapshot._edges = copy.deepcopy(self._edges)
                return snapshot
        except (TypeError, ValueError, AttributeError, KeyError, RecursionError, GraphInvariantError) as error:
            raise GraphInvariantError("integrity_violation", "unreadable graph snapshot") from error
        raise GraphInvariantError("integrity_violation", "invalid graph snapshot", report)

    @_locked
    def _check_snapshot(self, snapshot):
        if (self._seq != snapshot._seq or self._nodes != snapshot._nodes
                or self._edges != snapshot._edges):
            raise GraphInvariantError("integrity_violation", "graph changed during adjudication")

    def _fixture_axiom(self, promotion, edge):
        return False

    # ------------------------------------------------------------------
    # Read-only accessors
    # ------------------------------------------------------------------

    @_locked
    def get_node(self, node_id):
        _require_nonempty_string(node_id, "node_id")
        node = self._nodes.get(node_id)
        if node is None:
            raise GraphInvariantError(
                "unknown_node", "no such node", {"node_id": node_id}
            )
        return copy.deepcopy(node)

    @_locked
    def get_edge(self, edge_id):
        _require_nonempty_string(edge_id, "edge_id")
        edge = self._edges.get(edge_id)
        if edge is None:
            raise GraphInvariantError(
                "unknown_edge", "no such edge", {"edge_id": edge_id}
            )
        return copy.deepcopy(edge)

    @_locked
    def nodes(self):
        """All nodes ordered by (seq, node_id)."""
        return tuple(
            copy.deepcopy(self._nodes[key])
            for key in sorted(self._nodes, key=lambda k: (self._nodes[k].seq, k))
        )

    @_locked
    def edges(self):
        """All edges ordered by (seq, edge_id)."""
        return tuple(
            copy.deepcopy(self._edges[key])
            for key in sorted(self._edges, key=lambda k: (self._edges[k].seq, k))
        )

    @_locked
    def upstream_closure(self, node_id):
        """Upstream closure over explicit proof edges, excluding promotion references."""
        self.verify_node(node_id)
        node_ids, edge_ids = _traverse_upstream(self._edges.values(), node_id)
        return frozenset(node_ids), frozenset(edge_ids)

    # ------------------------------------------------------------------
    # Tamper detection
    # ------------------------------------------------------------------

    def verify_node(self, node_id):
        """Re-derive the content address; raise on any mismatch."""
        node = self.get_node(node_id)
        try:
            recomputed = recompute_node_id(node)
        except Exception as error:
            raise GraphInvariantError(
                "integrity_violation",
                "stored node fields are not canonically serializable: "
                + type(error).__name__,
                {"node_id": node_id},
            )
        if node.node_id != node_id or recomputed != node_id:
            raise GraphInvariantError(
                "integrity_violation",
                "stored node fields do not match their content address",
                {"node_id": node_id},
            )
        if list(node.assumptions) != list(canonical_assumptions(node.assumptions)):
            raise GraphInvariantError(
                "integrity_violation",
                "node assumptions are not in canonical sorted form",
                {"node_id": node_id},
            )
        validate_pure_json(node.payload, "$.payload")
        return node

    def verify_edge(self, edge_id):
        """Re-derive the content address; raise on any mismatch."""
        edge = self.get_edge(edge_id)
        try:
            recomputed = recompute_edge_id(edge)
        except Exception as error:
            raise GraphInvariantError(
                "integrity_violation",
                "stored edge fields are not canonically serializable: "
                + type(error).__name__,
                {"edge_id": edge_id},
            )
        if edge.edge_id != edge_id or recomputed != edge_id:
            raise GraphInvariantError(
                "integrity_violation",
                "stored edge fields do not match their content address",
                {"edge_id": edge_id},
            )
        if list(edge.assumptions_required) != list(
            canonical_assumptions(edge.assumptions_required)
        ):
            raise GraphInvariantError(
                "integrity_violation",
                "edge assumptions_required are not in canonical sorted form",
                {"edge_id": edge_id},
            )
        return edge

    # ------------------------------------------------------------------
    # Append-only insertion
    # ------------------------------------------------------------------

    @_locked
    def add_node(self, kind, source_rev, locator, subject, statement,
                 assumptions=(), domain_tag="", payload=None, proof=None):
        """Append a new ClaimNode. Existing records are never touched.

        kind=proven_under_assumptions requires an explicit proof witness:
          proof={"kind": "support_edges", "edge_ids": [...]}
              every edge must already exist, be a supports edge, and its dst
              node must carry the identical subject and statement; the new
              node's assumptions must be a superset of both endpoint nodes'
              assumptions (no silent dropping).
          proof={"kind": "exact_certificate", "certificate": {...},
                 "verifier": "verge_adapter_reference", "claim_node_id": id,
                 "claim": typed_conclusion}
              an independently checkable exact certificate; the adjudicator
              checks it with the reference registry and a caller-supplied verifier.
        """
        if type(kind) is not str or kind not in NODE_KINDS:
            raise GraphInvariantError(
                "invalid_node_kind",
                "unknown node kind",
                {"kind": kind, "allowed": list(NODE_KINDS)},
            )
        _require_nonempty_string(source_rev, "source_rev")
        _require_nonempty_string(locator, "locator")
        _require_nonempty_string(subject, "subject")
        _require_nonempty_string(statement, "statement")
        _require_nonempty_string(domain_tag, "domain_tag")
        if payload is None:
            payload = {}
        if type(payload) is not dict:
            raise GraphInvariantError(
                "invalid_payload", "payload must be a JSON object", {}
            )
        if PROMOTION_PAYLOAD_KEY in payload:
            raise GraphInvariantError("invalid_payload", "payload uses a reserved key")
        validate_pure_json(payload, "$.payload")
        payload = copy.deepcopy(payload)
        if "structured_claim" in payload:
            self._check_claim(payload["structured_claim"], statement, domain_tag)
        if kind != "proven_under_assumptions" and proof is not None:
            raise GraphInvariantError("unsupported_promotion", "proof belongs on a promotion")
        canon_assumptions = canonical_assumptions(assumptions)
        if kind == "proven_under_assumptions":
            annotation = self._check_promotion(
                subject, statement, canon_assumptions, domain_tag, payload, proof
            )
            payload[PROMOTION_PAYLOAD_KEY] = annotation
            validate_pure_json(payload, "$.payload")
        seq = self._seq + 1
        content = node_content(
            kind, source_rev, locator, subject, statement,
            list(canon_assumptions), domain_tag, payload, seq,
        )
        node_id = derive_node_id(content)
        node = ClaimNode(
            node_id=node_id,
            kind=kind,
            source_rev=source_rev,
            locator=locator,
            subject=subject,
            statement=statement,
            assumptions=canon_assumptions,
            domain_tag=domain_tag,
            payload=payload,
            seq=seq,
        )
        detached = copy.deepcopy(node)
        self._nodes[node_id] = node
        self._seq = seq
        return detached

    @staticmethod
    def _check_claim(claim, statement, domain_tag):
        error = claim_binding_error(claim)
        if error is not None:
            raise GraphInvariantError("unsupported_promotion", error)
        if claim["domain_tag"] != domain_tag:
            raise GraphInvariantError("incompatible_assumptions", "typed claim changes domain")
        if exact_claim_statement(claim) != statement:
            raise GraphInvariantError("promotion_statement_mismatch", "statement disagrees with typed claim")

    def _check_promotion(self, subject, statement, assumptions, domain_tag,
                         payload, proof):
        """Validate a promotion proof witness; return its annotation dict.

        Write-time soundness rules (re-validated at query time by the
        adjudicator, because conflicts and rejections can arrive later in
        the append-only history):
          * support_edges: every edge must exist, be a supports edge, and
            its dst node must carry the identical subject and statement;
            the new node's assumptions must be a superset of both endpoint
            nodes' assumptions and of every proof edge's
            assumptions_required (a conditional support cannot yield an
            unconditional promotion); both endpoints must share the new
            node's domain_tag (promotion never changes domain); and the
            supporting premise (edge src) must not be a numerical
            observation or a refutation record -- those kinds can never
            carry proof.
          * exact_certificate: the proof must carry a structured claim
            binding (family, alpha_star, domain_tag) recording the exact
            conclusion the certificate is asserted to prove; the
            adjudicator binds the certificate's certified values to this
            claim at query time.
        """
        if PROMOTION_PAYLOAD_KEY in payload:
            raise GraphInvariantError(
                "invalid_payload",
                "payload uses a reserved key",
                {"key": PROMOTION_PAYLOAD_KEY},
            )
        if not isinstance(proof, dict):
            raise GraphInvariantError(
                "unsupported_promotion",
                "proven_under_assumptions requires a proof witness",
                {},
            )
        validate_pure_json(proof, "$.proof")
        canonical_json(proof)
        proof_kind = proof.get("kind")
        promoted_from = []
        if proof_kind == "support_edges":
            edge_ids = proof.get("edge_ids")
            if not isinstance(edge_ids, list) or len(edge_ids) == 0:
                raise GraphInvariantError(
                    "unsupported_promotion",
                    "support_edges proof needs a non-empty edge_ids list",
                    {},
                )
            if (any(type(ref) is not str for ref in edge_ids)
                    or len(edge_ids) != len(set(edge_ids)) or set(proof) != {"kind", "edge_ids"}):
                raise GraphInvariantError("unsupported_promotion", "invalid or duplicate support references")
            for edge_id in edge_ids:
                if not isinstance(edge_id, str):
                    raise GraphInvariantError(
                        "unsupported_promotion",
                        "proof edge ids must be strings",
                        {},
                    )
                edge = self.verify_edge(edge_id)
                if edge.edge_kind != "supports":
                    raise GraphInvariantError(
                        "unsupported_promotion",
                        "proof edge is not a supports edge",
                        {"edge_id": edge_id},
                    )
                dst = self.verify_node(edge.dst_id)
                src = self.verify_node(edge.src_id)
                if dst.subject != subject or dst.statement != statement:
                    raise GraphInvariantError(
                        "promotion_statement_mismatch",
                        "proof edge dst does not carry the identical claim",
                        {"edge_id": edge_id},
                    )
                if dst.domain_tag != domain_tag or src.domain_tag != domain_tag:
                    raise GraphInvariantError(
                        "incompatible_assumptions",
                        "promotion changes domain_tag across the proof edge",
                        {"edge_id": edge_id},
                    )
                if not assumptions_subset(dst.assumptions, assumptions):
                    raise GraphInvariantError(
                        "incompatible_assumptions",
                        "promotion drops assumptions of the supported claim",
                        {"edge_id": edge_id},
                    )
                if not assumptions_subset(src.assumptions, assumptions):
                    raise GraphInvariantError(
                        "incompatible_assumptions",
                        "promotion drops assumptions of the supporting proof",
                        {"edge_id": edge_id},
                    )
                if not assumptions_subset(edge.assumptions_required, assumptions):
                    raise GraphInvariantError(
                        "incompatible_assumptions",
                        "promotion drops assumptions required by the proof edge",
                        {"edge_id": edge_id},
                    )
                if src.kind in ("numerical_observation", "refutation"):
                    raise GraphInvariantError(
                        "unsupported_promotion",
                        "a numerical observation or refutation record can never "
                        "serve as supporting proof",
                        {"edge_id": edge_id, "src_kind": src.kind},
                    )
                if dst.kind != "claimed":
                    raise GraphInvariantError("unsupported_promotion", "support destination must be an original claim")
                if canonical_json(dst.payload.get("structured_claim")) != canonical_json(payload.get("structured_claim")):
                    raise GraphInvariantError("unsupported_promotion", "support promotion changes typed claim")
                promoted_from.append(edge.dst_id)
        elif proof_kind == "exact_certificate":
            certificate = proof.get("certificate")
            verifier = proof.get("verifier")
            if not isinstance(certificate, dict):
                raise GraphInvariantError(
                    "unsupported_promotion",
                    "exact_certificate proof needs a certificate object",
                    {},
                )
            validate_pure_json(certificate, "$.certificate")
            if verifier != "verge_adapter_reference":
                raise GraphInvariantError("unsupported_promotion", "unregistered exact certificate verifier")
            if set(proof) != {"kind", "certificate", "verifier", "claim", "claim_node_id"}:
                raise GraphInvariantError("unsupported_promotion", "exact proof has an invalid field set")
            binding = proof.get("claim")
            self._check_claim(binding, statement, domain_tag)
            if canonical_json(payload.get("structured_claim")) != canonical_json(binding):
                raise GraphInvariantError("unsupported_promotion", "promotion has no matching authoritative typed claim")
            claim_node_id = proof.get("claim_node_id")
            if not isinstance(claim_node_id, str):
                raise GraphInvariantError("unsupported_promotion", "exact proof requires an original claim")
            claim = self.verify_node(claim_node_id)
            if claim.domain_tag != domain_tag or not assumptions_subset(claim.assumptions, assumptions):
                raise GraphInvariantError("incompatible_assumptions", "certificate promotion changes claim context")
            if (claim.kind != "claimed" or claim.subject != subject or claim.statement != statement
                    or canonical_json(claim.payload.get("structured_claim")) != canonical_json(binding)):
                raise GraphInvariantError("promotion_statement_mismatch", "original claim does not match the exact conclusion")
            promoted_from.append(claim_node_id)
        else:
            raise GraphInvariantError(
                "unsupported_promotion",
                "unknown proof witness kind",
                {"kind": proof_kind},
            )
        return {
            "proof": copy.deepcopy(proof),
            "promoted_from": sorted(set(promoted_from)),
        }

    @_locked
    def add_edge(self, edge_kind, src_id, dst_id, source_rev, locator,
                 scope="", assumptions_required=()):
        """Append a new EvidenceEdge under the fail-closed invariants.

        depends_on/supports edges must keep the proof-dependency DAG acyclic
        (self-loops and longer cycles raise proof_cycle; reachability follows
        the full proof ancestry including promotion references). A supports
        edge requires assumptions(src) subset-of assumptions(dst); a depends_on
        edge requires assumptions(dst) subset-of assumptions(src); violations
        raise incompatible_assumptions (no silent hypothesis dropping). A
        proof-dependency edge's assumptions_required must be carried by the
        dependent endpoint, so a conditional support cannot yield an
        unconditional derivation. transfers_to/refutes/retracts edges are
        recorded without an assumption guard; the query-time adjudicator
        fails closed on them.
        """
        if type(edge_kind) is not str or edge_kind not in EDGE_KINDS:
            raise GraphInvariantError(
                "invalid_edge_kind",
                "unknown edge kind",
                {"edge_kind": edge_kind, "allowed": list(EDGE_KINDS)},
            )
        src = self.verify_node(src_id)
        dst = self.verify_node(dst_id)
        _require_nonempty_string(source_rev, "source_rev")
        _require_nonempty_string(locator, "locator")
        if type(scope) is not str:
            raise GraphInvariantError(
                "invalid_field", "scope must be a string", {"field": "scope"}
            )
        canon_required = canonical_assumptions(assumptions_required)
        if edge_kind in CONFLICT_KINDS and src_id == dst_id:
            raise GraphInvariantError("conflict_self_loop", "self-conflict is forbidden")
        if edge_kind in PROOF_DEPENDENCY_KINDS:
            if src_id == dst_id:
                raise GraphInvariantError(
                    "proof_cycle",
                    "proof-dependency self-loop is forbidden",
                    {"src_id": src_id, "edge_kind": edge_kind},
                )
            self._check_acyclic(edge_kind, src_id, dst_id)
            # A proof-dependency edge carrying required hypotheses is
            # conditional: the dependent endpoint must carry every required
            # assumption, otherwise the edge could silently yield an
            # unconditional derivation between unconditional endpoints.
            dependent = dst if edge_kind == "supports" else src
            if not assumptions_subset(canon_required, dependent.assumptions):
                raise GraphInvariantError(
                    "incompatible_assumptions",
                    "proof-dependency edge requires assumptions the dependent "
                    "node does not carry",
                    {
                        "src_id": src_id,
                        "dst_id": dst_id,
                        "edge_kind": edge_kind,
                    },
                )
        if edge_kind == "supports":
            if not assumptions_subset(src.assumptions, dst.assumptions):
                raise GraphInvariantError(
                    "incompatible_assumptions",
                    "supports edge would silently drop assumptions",
                    {
                        "src_id": src_id,
                        "dst_id": dst_id,
                        "src_assumptions": [
                            canonical_json(a) for a in src.assumptions
                        ],
                        "dst_assumptions": [
                            canonical_json(a) for a in dst.assumptions
                        ],
                    },
                )
        elif edge_kind == "depends_on":
            if not assumptions_subset(dst.assumptions, src.assumptions):
                raise GraphInvariantError(
                    "incompatible_assumptions",
                    "depends_on edge would silently drop assumptions",
                    {
                        "src_id": src_id,
                        "dst_id": dst_id,
                        "src_assumptions": [
                            canonical_json(a) for a in src.assumptions
                        ],
                        "dst_assumptions": [
                            canonical_json(a) for a in dst.assumptions
                        ],
                    },
                )
        closure_nodes, _ = _traverse_upstream(self._edges.values(), src_id)
        closure_hash = compute_closure_hash(closure_nodes)
        seq = self._seq + 1
        content = edge_content(
            edge_kind, src_id, dst_id, source_rev, locator, scope,
            list(canon_required), closure_hash, seq,
        )
        edge_id = derive_edge_id(content)
        edge = EvidenceEdge(
            edge_id=edge_id,
            edge_kind=edge_kind,
            src_id=src_id,
            dst_id=dst_id,
            source_rev=source_rev,
            locator=locator,
            scope=scope,
            assumptions_required=canon_required,
            dependency_closure_hash=closure_hash,
            seq=seq,
        )
        detached = copy.deepcopy(edge)
        self._edges[edge_id] = edge
        self._seq = seq
        return detached

    def _check_acyclic(self, edge_kind, src_id, dst_id):
        """Raise proof_cycle when the new proof-dependency edge closes a cycle.

        Reachability follows the FULL proof-ancestry relation: proof
        dependency edges plus the promotion references recorded in proven
        nodes' annotations, so a cycle that runs through a promotion
        reference (for example S supports T, promoted Tp refers to T, then
        Tp supports S) is rejected at insertion time.
        """
        if edge_kind == "depends_on":
            dependent, dependency = src_id, dst_id
        else:
            dependent, dependency = dst_id, src_id
        if self._reachable(dependency, dependent):
            raise GraphInvariantError(
                "proof_cycle",
                "proof-dependency edge would create a cycle",
                {"src_id": src_id, "dst_id": dst_id, "edge_kind": edge_kind},
            )

    def _ancestry_successors(self, node_id):
        """All proof-ancestry successors of node_id (dependency direction)."""
        successors = []
        for edge in self._edges.values():
            if edge.edge_kind not in PROOF_DEPENDENCY_KINDS:
                continue
            dependent, dependency = _dependency_direction(edge)
            if dependent == node_id:
                successors.append(dependency)
        node = self._nodes.get(node_id)
        if node is not None:
            node_refs, edge_refs = _promotion_refs(node)
            successors.extend(node_refs)
            for edge_ref in edge_refs:
                edge = self._edges.get(edge_ref)
                if edge is not None:
                    successors.append(edge.src_id)
        return successors

    def _reachable(self, start, goal):
        """Breadth-first reachability over the full proof-ancestry relation."""
        if start == goal:
            return True
        seen = {start}
        stack = [start]
        while stack:
            current = stack.pop()
            for nxt in self._ancestry_successors(current):
                if nxt == goal:
                    return True
                if nxt not in seen:
                    seen.add(nxt)
                    stack.append(nxt)
        return False

    # ------------------------------------------------------------------
    # Full-state integrity audit
    # ------------------------------------------------------------------

    @_locked
    def verify_integrity(self):
        """Re-derive every invariant from stored fields; return a report.

        The report is a pure-JSON dict: {"ok": bool, "violation_count": int,
        "violations": [...]}. An empty violations list means the graph is
        intact; any tampering with nodes, edges, sequence numbers, closure
        hashes, acyclicity, assumption guards or promotions is reported.
        """
        violations = []

        def flag(check, details):
            entry = {"check": check}
            entry.update(details)
            violations.append(entry)

        for node_id, node in self._nodes.items():
            if node.node_id != node_id:
                flag("node_key_mismatch", {"node_id": node_id})
            try:
                if recompute_node_id(node) != node_id:
                    flag("node_id_mismatch", {"node_id": node_id})
            except Exception as error:
                flag(
                    "node_id_error",
                    {"node_id": node_id, "error": type(error).__name__},
                )
            try:
                if list(node.assumptions) != list(
                    canonical_assumptions(node.assumptions)
                ):
                    flag("node_assumptions_not_canonical", {"node_id": node_id})
                validate_pure_json(node.payload, "$.payload")
            except GraphInvariantError as error:
                flag("node_payload_invalid", {"node_id": node_id, "code": error.code})
            if (type(node.kind) is not str or node.kind not in NODE_KINDS or type(node.seq) is not int
                    or any(type(field) is not str or not field for field in (
                        node.source_rev, node.locator, node.subject, node.statement, node.domain_tag
                    )) or type(node.payload) is not dict):
                flag("node_fields_invalid", {"node_id": node_id})
                continue
            if "structured_claim" in node.payload:
                try:
                    self._check_claim(node.payload["structured_claim"], node.statement, node.domain_tag)
                except GraphInvariantError as error:
                    flag("claim_invalid", {"node_id": node_id, "code": error.code})
            if node.kind != "proven_under_assumptions" and PROMOTION_PAYLOAD_KEY in node.payload:
                flag("reserved_promotion_metadata", {"node_id": node_id})
            if node.kind == "proven_under_assumptions":
                stored = node.payload.get(PROMOTION_PAYLOAD_KEY)
                user_payload = {
                    key: value
                    for key, value in node.payload.items()
                    if key != PROMOTION_PAYLOAD_KEY
                }
                proof = stored.get("proof") if isinstance(stored, dict) else None
                try:
                    recomputed = self._check_promotion(
                        node.subject, node.statement,
                        list(node.assumptions), node.domain_tag,
                        user_payload, proof,
                    )
                    node_refs, edge_refs = _promotion_refs(node)
                    if (any(self._nodes[ref].seq >= node.seq for ref in node_refs)
                            or any(self._edges[ref].seq >= node.seq for ref in edge_refs)):
                        flag("promotion_reference_not_prior", {"node_id": node_id})
                    if recomputed != stored:
                        flag("promotion_annotation_mismatch", {"node_id": node_id})
                except Exception as error:
                    flag(
                        "promotion_invalid",
                        {"node_id": node_id, "error": type(error).__name__},
                    )

        for edge_id, edge in self._edges.items():
            if edge.edge_id != edge_id:
                flag("edge_key_mismatch", {"edge_id": edge_id})
            try:
                if recompute_edge_id(edge) != edge_id:
                    flag("edge_id_mismatch", {"edge_id": edge_id})
            except Exception as error:
                flag(
                    "edge_id_error",
                    {"edge_id": edge_id, "error": type(error).__name__},
                )
            try:
                if list(edge.assumptions_required) != list(
                    canonical_assumptions(edge.assumptions_required)
                ):
                    flag("edge_assumptions_not_canonical", {"edge_id": edge_id})
            except GraphInvariantError as error:
                flag("edge_assumptions_invalid", {"edge_id": edge_id, "code": error.code})
            if (type(edge.edge_kind) is not str or edge.edge_kind not in EDGE_KINDS or type(edge.seq) is not int
                    or type(edge.scope) is not str
                    or any(type(field) is not str or not field for field in (
                        edge.source_rev, edge.locator, edge.src_id, edge.dst_id
                    )) or (edge.edge_kind in CONFLICT_KINDS and edge.src_id == edge.dst_id)):
                flag("edge_fields_invalid", {"edge_id": edge_id})
            if edge.src_id not in self._nodes:
                flag("dangling_src", {"edge_id": edge_id})
            if edge.dst_id not in self._nodes:
                flag("dangling_dst", {"edge_id": edge_id})

        all_seqs = [node.seq for node in self._nodes.values()]
        all_seqs.extend(edge.seq for edge in self._edges.values())
        if (type(self._seq) is not int or self._seq != len(all_seqs)
                or any(type(seq) is not int for seq in all_seqs)
                or sorted(all_seqs) != list(range(1, len(all_seqs) + 1))):
            flag("seq_not_contiguous", {"count": len(all_seqs)})

        if any(v["check"] in {"edge_fields_invalid", "node_fields_invalid"} for v in violations):
            return {"ok": False, "violation_count": len(violations), "violations": violations}

        ordered_edges = sorted(
            self._edges.values(), key=lambda edge: (edge.seq, edge.edge_id)
        )
        prior_dependencies = {}
        for edge in ordered_edges:
            for endpoint in (edge.src_id, edge.dst_id):
                if endpoint in self._nodes and self._nodes[endpoint].seq >= edge.seq:
                    flag("edge_endpoint_not_prior", {"edge_id": edge.edge_id})
            closure_nodes = {edge.src_id}
            pending = [edge.src_id]
            while pending:
                for upstream in prior_dependencies.get(pending.pop(), ()):
                    if upstream not in closure_nodes:
                        closure_nodes.add(upstream)
                        pending.append(upstream)
            if edge.edge_kind in PROOF_DEPENDENCY_KINDS:
                dependent, dependency = _dependency_direction(edge)
                prior_dependencies.setdefault(dependent, []).append(dependency)
            expected = compute_closure_hash(closure_nodes)
            if expected != edge.dependency_closure_hash:
                flag(
                    "dependency_closure_hash_mismatch",
                    {"edge_id": edge.edge_id},
                )

        indegree = {}
        adjacency = {}
        for edge in ordered_edges:
            if edge.edge_kind not in PROOF_DEPENDENCY_KINDS:
                continue
            dependent, dependency = _dependency_direction(edge)
            adjacency.setdefault(dependent, []).append(dependency)
            indegree[dependency] = indegree.get(dependency, 0) + 1
            indegree.setdefault(dependent, 0)
        # Promotion references are proof ancestry too: a proven node rests
        # on its promoted_from nodes and on its proof edges' sources, so
        # circular proof ancestry through promotion references is detected.
        for node_id, node in self._nodes.items():
            node_refs, edge_refs = _promotion_refs(node)
            targets = list(node_refs)
            for edge_ref in edge_refs:
                edge = self._edges.get(edge_ref)
                if edge is not None:
                    targets.append(edge.src_id)
            for target in targets:
                if target not in self._nodes:
                    continue
                adjacency.setdefault(node_id, []).append(target)
                indegree[target] = indegree.get(target, 0) + 1
                indegree.setdefault(node_id, 0)
        queue = [node for node in indegree if indegree[node] == 0]
        visited = 0
        while queue:
            current = queue.pop()
            visited += 1
            for nxt in adjacency.get(current, []):
                indegree[nxt] -= 1
                if indegree[nxt] == 0:
                    queue.append(nxt)
        if visited != len(indegree):
            flag("proof_cycle_detected", {"unresolved": len(indegree) - visited})

        for edge in ordered_edges:
            if edge.edge_kind == "supports":
                src = self._nodes.get(edge.src_id)
                dst = self._nodes.get(edge.dst_id)
                if src is not None and dst is not None:
                    if not assumptions_subset(src.assumptions, dst.assumptions):
                        flag("supports_assumption_violation", {"edge_id": edge.edge_id})
                    if not assumptions_subset(
                        edge.assumptions_required, dst.assumptions
                    ):
                        flag(
                            "edge_required_assumptions_violation",
                            {"edge_id": edge.edge_id},
                        )
            elif edge.edge_kind == "depends_on":
                src = self._nodes.get(edge.src_id)
                dst = self._nodes.get(edge.dst_id)
                if src is not None and dst is not None:
                    if not assumptions_subset(dst.assumptions, src.assumptions):
                        flag("depends_on_assumption_violation", {"edge_id": edge.edge_id})
                    if not assumptions_subset(
                        edge.assumptions_required, src.assumptions
                    ):
                        flag(
                            "edge_required_assumptions_violation",
                            {"edge_id": edge.edge_id},
                        )

        return {
            "ok": len(violations) == 0,
            "violation_count": len(violations),
            "violations": violations,
        }

    # ------------------------------------------------------------------
    # Deterministic serialization
    # ------------------------------------------------------------------

    @_locked
    def to_dict(self):
        """Canonical pure-JSON snapshot of the whole graph (seq-ordered)."""
        return {
            "schema_version": SCHEMA_VERSION,
            "seq": self._seq,
            "nodes": [node.to_dict() for node in self.nodes()],
            "edges": [edge.to_dict() for edge in self.edges()],
        }

    def to_json(self):
        return canonical_json(self.to_dict())
