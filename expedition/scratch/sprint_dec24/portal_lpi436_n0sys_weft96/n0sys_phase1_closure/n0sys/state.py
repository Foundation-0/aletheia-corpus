"""Content keys for read-only adjudication under a fixed verifier policy.

Use one cache namespace per adjudicator version and certificate verifier
(including verifier availability). The graph alone cannot represent changes
in external policy. Callers must serialize appends with lookup and evaluation.
"""

from .adjudicate import dependency_closure
from .schema import (
    CONFLICT_KINDS, PROOF_DEPENDENCY_KINDS, GraphInvariantError,
    canonical_json, sha256_hex,
)


def adjudication_state_hash(graph, node_id):
    """Digest the promotion-aware proof closure and its adjudication context.

    Include both directions of incidence, contested refutations and recorded
    incoming transfer proposals. Include the boundary nodes without making
    them new proof roots. Unrelated graph appends do not change this key.
    """
    proof = dependency_closure(graph, node_id)
    if proof.problems:
        raise GraphInvariantError("incomplete_closure", "cannot cache a broken proof")
    roots = set(proof.node_ids)
    edges = set(proof.edge_ids)
    challengers = set()
    for edge in graph.edges():
        if edge.edge_kind in PROOF_DEPENDENCY_KINDS + CONFLICT_KINDS:
            if edge.src_id in roots or edge.dst_id in roots:
                edges.add(edge.edge_id)
            if edge.edge_kind in CONFLICT_KINDS and edge.dst_id in roots:
                challengers.add(edge.src_id)
        elif edge.edge_kind == "transfers_to" and edge.dst_id == node_id:
            edges.add(edge.edge_id)
    # A counter-retraction can turn refuted into unresolved conflict.
    for edge in graph.edges():
        if edge.edge_kind in CONFLICT_KINDS and edge.dst_id in challengers:
            edges.add(edge.edge_id)

    records = [graph.verify_edge(key) for key in sorted(edges)]
    nodes = roots.union(e.src_id for e in records).union(e.dst_id for e in records)
    return sha256_hex(canonical_json({
        "format": "adjudication-node-v1",
        "root": node_id,
        "proof": sorted(roots),
        "nodes": [graph.verify_node(key).to_dict() for key in sorted(nodes)],
        "edges": [edge.to_dict() for edge in records],
    }))


def adjudication_transfer_state_hash(graph, edge_id):
    """Bind the exact recorded proposal and the live state of both endpoints."""
    edge = graph.verify_edge(edge_id)
    if edge.edge_kind != "transfers_to":
        raise GraphInvariantError("invalid_edge_kind", "expected a transfer proposal")
    return sha256_hex(canonical_json({
        "format": "adjudication-transfer-v1",
        "proposal": edge.to_dict(),
        "source": adjudication_state_hash(graph, edge.src_id),
        "target": adjudication_state_hash(graph, edge.dst_id),
    }))
