"""Canonical content-addressed schema for the n0sys Phase 0 evidence graph.

Pure Python standard library only. All serialization is canonical deterministic
JSON; all identifiers are SHA-256 over canonical bytes. Records are immutable:
field values are validated as pure JSON data at construction time.
"""

import copy
import hashlib
import json
from math import gcd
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
    try:
        return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
    except (TypeError, ValueError, RecursionError) as error:
        raise GraphInvariantError("invalid_json", "canonical serialization failed") from error


def sha256_hex(text):
    """Lowercase hex SHA-256 of the UTF-8 encoding of text."""
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def validate_pure_json(value, path="$", *, _depth=0):
    """Reject anything that is not pure inert JSON data.

    Floating-point values, complex values, tuples, sets, bytes and non-string
    dict keys are all rejected: payloads and assumption predicates must be
    plain JSON data, never executable or inexact content.
    """
    if _depth > 64:
        raise GraphInvariantError("invalid_json", "JSON nesting exceeds 64 levels", {"path": path})
    if value is None or type(value) in (bool, int, str):
        return
    if type(value) is float:
        raise GraphInvariantError(
            "invalid_json",
            "inexact numeric values are forbidden in records",
            {"path": path},
        )
    if type(value) is list:
        for index, item in enumerate(value):
            validate_pure_json(item, path + "[" + str(index) + "]", _depth=_depth + 1)
        return
    if type(value) is dict:
        for key, item in value.items():
            if type(key) is not str:
                raise GraphInvariantError(
                    "invalid_json",
                    "object keys must be strings",
                    {"path": path},
                )
            validate_pure_json(item, path + "." + key, _depth=_depth + 1)
        return
    raise GraphInvariantError(
        "invalid_json",
        "value is not pure JSON data",
        {"path": path, "python_type": type(value).__name__},
    )


def canonical_assumptions(assumptions):
    """Validate, dedupe and canonically sort assumption predicates.

    Every predicate MUST be a JSON object (dict): structured assumption
    predicates are objects, never bare scalars, so subset checks compare
    well-formed structured data only. Returns a tuple of deep copies of the
    original predicate values sorted by their canonical JSON form; exact
    duplicates (equal canonical form) are removed. Deep copies guarantee
    stored records never alias caller-owned data, so mutating a caller's
    assumptions after insertion cannot silently mutate stored records
    (append-only holds from the moment of insertion).
    """
    if type(assumptions) not in (list, tuple):
        raise GraphInvariantError("invalid_json", "assumptions must be a list or tuple")
    seen = {}
    for predicate in assumptions:
        if type(predicate) is not dict:
            raise GraphInvariantError(
                "invalid_json",
                "assumption predicates must be JSON objects",
                {"path": "$.assumptions"},
            )
        validate_pure_json(predicate, "$.assumptions")
        key = canonical_json(predicate)
        if key not in seen:
            seen[key] = copy.deepcopy(predicate)
    return tuple(seen[key] for key in sorted(seen.keys()))


CLAIM_BINDING_KEYS = ("alpha_star", "domain_tag", "family")


def claim_binding_error(claim):
    """Validate a structured claim binding; return None or a reason string.

    A structured claim binding is a JSON object with EXACTLY the keys
    "family" (non-empty string), "alpha_star" (a {"num": int, "den": int}
    rational object with den != 0) and "domain_tag" (non-empty string). It
    records, in machine-checkable form, the exact conclusion an
    exact_certificate proof asserts the node carries, so the certified
    numerical threshold can be bound to the node's claim.
    """
    if not isinstance(claim, dict):
        return "structured claim binding must be a JSON object"
    if sorted(claim.keys()) != sorted(CLAIM_BINDING_KEYS):
        return "structured claim binding must have exactly the keys " + repr(
            sorted(CLAIM_BINDING_KEYS)
        )
    family = claim.get("family")
    if not isinstance(family, str) or family == "":
        return "structured claim binding family must be a non-empty string"
    domain_tag = claim.get("domain_tag")
    if not isinstance(domain_tag, str) or domain_tag == "":
        return "structured claim binding domain_tag must be a non-empty string"
    alpha_star = claim.get("alpha_star")
    if not isinstance(alpha_star, dict) or sorted(alpha_star.keys()) != ["den", "num"]:
        return "structured claim binding alpha_star must be a num/den object"
    num = alpha_star.get("num")
    den = alpha_star.get("den")
    if type(num) is not int or type(den) is not int or den == 0:
        return "structured claim binding alpha_star must use plain integers with den != 0"
    if den < 0 or gcd(num, den) != 1:
        return "structured claim binding alpha_star must be reduced with positive denominator"
    return None


def exact_claim_statement(claim):
    """Canonical display of the only registered exact conclusion type."""
    alpha = claim["alpha_star"]
    return ("The sharp threshold of the " + claim["family"]
            + " pencil is alpha_star = " + str(alpha["num"]) + "/" + str(alpha["den"]))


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
        "assumptions": copy.deepcopy(list(assumptions)),
        "domain_tag": domain_tag,
        "payload": copy.deepcopy(payload),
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
        "assumptions_required": copy.deepcopy(list(assumptions_required)),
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
