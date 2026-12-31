"""Canonical content-addressed schema for the n0sys Phase 0 evidence graph.

Pure Python standard library only. All serialization is canonical deterministic
JSON; all identifiers are SHA-256 over canonical bytes. Records are immutable:
field values are validated as pure JSON data at construction time.
"""

import copy
import hashlib
import json
from dataclasses import dataclass

SCHEMA_VERSION = "0.1.0"

NODE_KINDS = (
    "claimed",
    "proven_under_assumptions",
    "numerical_observation",
    "refutation",
)

EDGE_KINDS = (
    "supports",
    "refutes",
    "retracts",
    "depends_on",
    "transfers_to",
)

PROOF_DEPENDENCY_KINDS = ("depends_on", "supports")
CONFLICT_KINDS = ("refutes", "retracts")

PROMOTION_PAYLOAD_KEY = "_promotion"


class GraphInvariantError(Exception):
    """Structured fail-closed violation of a graph invariant."""

    def __init__(self, code, message, details=None):
        super().__init__(message)
        self.code = code
        self.message = message
        self.details = details if details is not None else {}

    def to_dict(self):
        return {
            "code": self.code,
            "message": self.message,
            "details": self.details,
        }


def canonical_json(obj):
    """Canonical deterministic JSON: sorted keys, no whitespace, ASCII-escaped."""
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True)


def sha256_hex(text):
    """Lowercase hex SHA-256 of the UTF-8 encoding of text."""
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def validate_pure_json(value, path="$"):
    """Reject anything that is not pure inert JSON data.

    Floating-point values, complex values, tuples, sets, bytes and non-string
    dict keys are all rejected: payloads and assumption predicates must be
    plain JSON data, never executable or inexact content.
    """
    if value is None:
        return
    if isinstance(value, bool):
        return
    if isinstance(value, int):
        return
    if isinstance(value, float):
        raise GraphInvariantError(
            "invalid_json",
            "inexact numeric values are forbidden in records",
            {"path": path},
        )
    if isinstance(value, str):
        return
    if isinstance(value, list):
        for index, item in enumerate(value):
            validate_pure_json(item, path + "[" + str(index) + "]")
        return
    if isinstance(value, dict):
        for key, item in value.items():
            if not isinstance(key, str):
                raise GraphInvariantError(
                    "invalid_json",
                    "object keys must be strings",
                    {"path": path},
                )
            validate_pure_json(item, path + "." + key)
        return
    raise GraphInvariantError(
        "invalid_json",
        "value is not pure JSON data",
        {"path": path, "python_type": type(value).__name__},
    )


def canonical_assumptions(assumptions):
    """Validate, dedupe and canonically sort assumption predicates.

    Returns a tuple of deep copies of the original predicate values sorted by
    their canonical JSON form; exact duplicates (equal canonical form) are
    removed. Deep copies guarantee stored records never alias caller-owned
    data, so mutating a caller's assumptions after insertion cannot silently
    mutate stored records (append-only holds from the moment of insertion).
    """
    seen = {}
    for predicate in assumptions:
        validate_pure_json(predicate, "$.assumptions")
        key = canonical_json(predicate)
        if key not in seen:
            seen[key] = copy.deepcopy(predicate)
    return tuple(seen[key] for key in sorted(seen.keys()))


def assumption_keys(assumptions):
    """Canonical-form set of assumption predicates (for subset checks)."""
    return frozenset(canonical_json(predicate) for predicate in assumptions)


def assumptions_subset(src_assumptions, dst_assumptions):
    """True when every canonical predicate of src is present in dst."""
    return assumption_keys(src_assumptions) <= assumption_keys(dst_assumptions)


def node_content(kind, source_rev, locator, subject, statement, assumptions,
                 domain_tag, payload, seq):
    """Content dict entering the ClaimNode content-addressed identifier."""
    return {
        "schema_version": SCHEMA_VERSION,
        "kind": kind,
        "source_rev": source_rev,
        "locator": locator,
        "subject": subject,
        "statement": statement,
        "assumptions": list(assumptions),
        "domain_tag": domain_tag,
        "payload": payload,
        "seq": seq,
    }


def edge_content(edge_kind, src_id, dst_id, source_rev, locator, scope,
                 assumptions_required, dependency_closure_hash, seq):
    """Content dict entering the EvidenceEdge content-addressed identifier."""
    return {
        "schema_version": SCHEMA_VERSION,
        "edge_kind": edge_kind,
        "src_id": src_id,
        "dst_id": dst_id,
        "source_rev": source_rev,
        "locator": locator,
        "scope": scope,
        "assumptions_required": list(assumptions_required),
        "dependency_closure_hash": dependency_closure_hash,
        "seq": seq,
    }


def derive_node_id(content):
    """SHA-256 content address of a ClaimNode content dict."""
    return sha256_hex(canonical_json(content))


def derive_edge_id(content):
    """SHA-256 content address of an EvidenceEdge content dict."""
    return sha256_hex(canonical_json(content))


def compute_closure_hash(node_ids):
    """SHA-256 over the canonical JSON of the sorted node_id list.

    Used both for an edge's insertion-time dependency_closure_hash and for the
    query-time closure hash reported by the adjudicator, so independent
    verifiers recompute identical values.
    """
    return sha256_hex(canonical_json(sorted(node_ids)))


@dataclass(frozen=True)
class ClaimNode:
    """Immutable content-addressed claim record (append-only)."""

    node_id: str
    kind: str
    source_rev: str
    locator: str
    subject: str
    statement: str
    assumptions: tuple
    domain_tag: str
    payload: dict
    seq: int

    def content_dict(self):
        return node_content(
            self.kind,
            self.source_rev,
            self.locator,
            self.subject,
            self.statement,
            list(self.assumptions),
            self.domain_tag,
            self.payload,
            self.seq,
        )

    def to_dict(self):
        return {
            "schema_version": SCHEMA_VERSION,
            "node_id": self.node_id,
            "kind": self.kind,
            "source_rev": self.source_rev,
            "locator": self.locator,
            "subject": self.subject,
            "statement": self.statement,
            "assumptions": copy.deepcopy(list(self.assumptions)),
            "domain_tag": self.domain_tag,
            "payload": copy.deepcopy(self.payload),
            "seq": self.seq,
        }


@dataclass(frozen=True)
class EvidenceEdge:
    """Immutable content-addressed evidence edge record (append-only)."""

    edge_id: str
    edge_kind: str
    src_id: str
    dst_id: str
    source_rev: str
    locator: str
    scope: str
    assumptions_required: tuple
    dependency_closure_hash: str
    seq: int

    def content_dict(self):
        return edge_content(
            self.edge_kind,
            self.src_id,
            self.dst_id,
            self.source_rev,
            self.locator,
            self.scope,
            list(self.assumptions_required),
            self.dependency_closure_hash,
            self.seq,
        )

    def to_dict(self):
        return {
            "schema_version": SCHEMA_VERSION,
            "edge_id": self.edge_id,
            "edge_kind": self.edge_kind,
            "src_id": self.src_id,
            "dst_id": self.dst_id,
            "source_rev": self.source_rev,
            "locator": self.locator,
            "scope": self.scope,
            "assumptions_required": copy.deepcopy(list(self.assumptions_required)),
            "dependency_closure_hash": self.dependency_closure_hash,
            "seq": self.seq,
        }


def recompute_node_id(node):
    """Re-derive a stored node's content address from its current fields."""
    return derive_node_id(node.content_dict())


def recompute_edge_id(edge):
    """Re-derive a stored edge's content address from its current fields."""
    return derive_edge_id(edge.content_dict())
