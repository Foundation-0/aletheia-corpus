"""Append-only content-addressed evidence graph with fail-closed invariants.

Pure Python standard library only. Existing records are never mutated or
deleted: retractions and conflicts append new records. Proof-dependency edges
(depends_on, supports) must stay acyclic; inference edges fail closed when
assumptions would be silently dropped; promotions require an explicit proof
witness. Every insert and every query re-derives content addresses so any
tampering with stored records is detected and rejected.
"""

import copy

from .state import adjudication_state_hash, adjudication_transfer_state_hash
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
    compute_closure_hash,
    derive_edge_id,
    derive_node_id,
    edge_content,
    node_content,
    recompute_edge_id,
    recompute_node_id,
    validate_pure_json,
)


def _require_nonempty_string(value, field):
    if not isinstance(value, str) or value == "":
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


class EvidenceGraph:
    """Append-only, content-addressed evidence graph (pure stdlib)."""

    def __init__(self):
        self._nodes = {}
        self._edges = {}
        self._seq = 0

    @property
    def seq(self):
        """Last assigned append-only sequence number (0 when empty)."""
        return self._seq

    def _next_seq(self):
        self._seq += 1
        return self._seq

    # ------------------------------------------------------------------
    # Read-only accessors
    # ------------------------------------------------------------------

    def get_node(self, node_id):
        node = self._nodes.get(node_id)
        if node is None:
            raise GraphInvariantError(
                "unknown_node", "no such node", {"node_id": node_id}
            )
        return node

    def get_edge(self, edge_id):
        edge = self._edges.get(edge_id)
        if edge is None:
            raise GraphInvariantError(
                "unknown_edge", "no such edge", {"edge_id": edge_id}
            )
        return edge

    def nodes(self):
        """All nodes ordered by (seq, node_id)."""
        return tuple(
            self._nodes[key]
            for key in sorted(self._nodes, key=lambda k: (self._nodes[k].seq, k))
        )

    def edges(self):
        """All edges ordered by (seq, edge_id)."""
        return tuple(
            self._edges[key]
            for key in sorted(self._edges, key=lambda k: (self._edges[k].seq, k))
        )

    def adjudication_state_hash(self, node_id):
        """Live node cache key under a fixed verifier policy."""
        return adjudication_state_hash(self, node_id)

    def adjudication_transfer_state_hash(self, edge_id):
        """Live key for a recorded transfer, including both endpoint states."""
        return adjudication_transfer_state_hash(self, edge_id)

    def upstream_closure(self, node_id):
        """(node_ids, edge_ids) of the transitive upstream proof-DAG closure."""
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
                 "verifier": "name", "claim_node_id": optional}
              an independently checkable exact certificate; the adjudicator
              re-verifies it at query time with a pluggable verifier.
        """
        if kind not in NODE_KINDS:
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
        if not isinstance(payload, dict):
            raise GraphInvariantError(
                "invalid_payload", "payload must be a JSON object", {}
            )
        payload = copy.deepcopy(payload)
        validate_pure_json(payload, "$.payload")
        canon_assumptions = canonical_assumptions(assumptions)
        if kind == "proven_under_assumptions":
            annotation = self._check_promotion(
                subject, statement, canon_assumptions, payload, proof
            )
            payload[PROMOTION_PAYLOAD_KEY] = annotation
            validate_pure_json(payload, "$.payload")
        seq = self._next_seq()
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
        self._nodes[node_id] = node
        return node

    def _check_promotion(self, subject, statement, assumptions, payload, proof):
        """Validate a promotion proof witness; return its annotation dict."""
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
            if not isinstance(verifier, str) or verifier == "":
                raise GraphInvariantError(
                    "unsupported_promotion",
                    "exact_certificate proof needs a verifier name",
                    {},
                )
            claim_node_id = proof.get("claim_node_id")
            if claim_node_id is not None:
                if not isinstance(claim_node_id, str):
                    raise GraphInvariantError(
                        "unsupported_promotion",
                        "claim_node_id must be a string",
                        {},
                    )
                claim = self.verify_node(claim_node_id)
                if claim.subject != subject or claim.statement != statement:
                    raise GraphInvariantError(
                        "promotion_statement_mismatch",
                        "claim node does not carry the identical claim",
                        {"claim_node_id": claim_node_id},
                    )
                if not assumptions_subset(claim.assumptions, assumptions):
                    raise GraphInvariantError(
                        "incompatible_assumptions",
                        "promotion drops assumptions of the claim node",
                        {"claim_node_id": claim_node_id},
                    )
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

    def add_edge(self, edge_kind, src_id, dst_id, source_rev, locator,
                 scope="", assumptions_required=()):
        """Append a new EvidenceEdge under the fail-closed invariants.

        depends_on/supports edges must keep the proof-dependency DAG acyclic
        (self-loops and longer cycles raise proof_cycle). A supports edge
        requires assumptions(src) subset-of assumptions(dst); a depends_on
        edge requires assumptions(dst) subset-of assumptions(src); violations
        raise incompatible_assumptions (no silent hypothesis dropping).
        transfers_to/refutes/retracts edges are recorded without an
        assumption guard; the query-time adjudicator fails closed on them.
        """
        if edge_kind not in EDGE_KINDS:
            raise GraphInvariantError(
                "invalid_edge_kind",
                "unknown edge kind",
                {"edge_kind": edge_kind, "allowed": list(EDGE_KINDS)},
            )
        src = self.verify_node(src_id)
        dst = self.verify_node(dst_id)
        _require_nonempty_string(source_rev, "source_rev")
        _require_nonempty_string(locator, "locator")
        if not isinstance(scope, str):
            raise GraphInvariantError(
                "invalid_field", "scope must be a string", {"field": "scope"}
            )
        canon_required = canonical_assumptions(assumptions_required)
        if edge_kind in PROOF_DEPENDENCY_KINDS:
            if src_id == dst_id:
                raise GraphInvariantError(
                    "proof_cycle",
                    "proof-dependency self-loop is forbidden",
                    {"src_id": src_id, "edge_kind": edge_kind},
                )
            self._check_acyclic(edge_kind, src_id, dst_id)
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
        seq = self._next_seq()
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
        self._edges[edge_id] = edge
        return edge

    def _check_acyclic(self, edge_kind, src_id, dst_id):
        """Raise proof_cycle when the new proof-dependency edge closes a cycle."""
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

    def _reachable(self, start, goal):
        """Breadth-first reachability over proof-dependency direction."""
        if start == goal:
            return True
        seen = {start}
        stack = [start]
        while stack:
            current = stack.pop()
            for edge in self._edges.values():
                if edge.edge_kind not in PROOF_DEPENDENCY_KINDS:
                    continue
                dependent, dependency = _dependency_direction(edge)
                if dependent == current and dependency not in seen:
                    if dependency == goal:
                        return True
                    seen.add(dependency)
                    stack.append(dependency)
        return False

    # ------------------------------------------------------------------
    # Full-state integrity audit
    # ------------------------------------------------------------------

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
                        list(node.assumptions), user_payload, proof,
                    )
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
            if edge.src_id not in self._nodes:
                flag("dangling_src", {"edge_id": edge_id})
            if edge.dst_id not in self._nodes:
                flag("dangling_dst", {"edge_id": edge_id})

        all_seqs = [node.seq for node in self._nodes.values()]
        all_seqs.extend(edge.seq for edge in self._edges.values())
        if sorted(all_seqs) != list(range(1, len(all_seqs) + 1)):
            flag("seq_not_contiguous", {"count": len(all_seqs)})

        ordered_edges = sorted(
            self._edges.values(), key=lambda edge: (edge.seq, edge.edge_id)
        )
        for edge in ordered_edges:
            prior = [other for other in ordered_edges if other.seq < edge.seq]
            closure_nodes, _ = _traverse_upstream(prior, edge.src_id)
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
            elif edge.edge_kind == "depends_on":
                src = self._nodes.get(edge.src_id)
                dst = self._nodes.get(edge.dst_id)
                if src is not None and dst is not None:
                    if not assumptions_subset(dst.assumptions, src.assumptions):
                        flag("depends_on_assumption_violation", {"edge_id": edge.edge_id})

        return {
            "ok": len(violations) == 0,
            "violation_count": len(violations),
            "violations": violations,
        }

    # ------------------------------------------------------------------
    # Deterministic serialization
    # ------------------------------------------------------------------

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
