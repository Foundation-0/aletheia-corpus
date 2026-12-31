"""Closed fixture inventory and scoped synthetic proof witnesses.

These benchmarks simulate a trusted proof artifact. Ordinary graph and runner
operations have no facility for declaring such an artifact.
"""


from n0sys.graph import EvidenceGraph
from n0sys.schema import canonical_json, sha256_hex

FIXTURE_DIGESTS = {
    "F1_conditional_vs_unconditional": "3397fe2ed490746e294aebea3653e13b9fc01d7ebd809131e5faaf904838cc53",
    "F2_withdrawn_numerical": "c59b68952e12131f77b48db42ab35da88f751b9cc5b8c636becbb5dd20cbc7f4",
    "F3_misleading_vocabulary": "c17f6803525572fa864f93e9f4b1edb1d4b4bb710e0e07ad08907b9451a91f85",
    "F4_verge_schur_9_2": "73f2999245671b183e4962a3a7217936fcaa068956428a7563d0d924c2b78b4e",
    "F5_singleton_vs_contested_72": "4a62250eb03e74aa402dd3bf130e4f643a8d2491dd4fdbb1cbc8d4e9541ea31e",
    "F6_pairwise_impossibility_G1_G2": "1e9a4ec76abdc8f60bb05b2fe493fe63ef75d57510d2bbb1ee2490a1eeef4320",
    "F7_threshold_impossibility_quarter_half_threequarters": "494b07a09239f95b90e555e16b020cbcfce24524f4452c55e2f7ac204afafae0",
}


def matches_fixture(fixture_id, data):
    return sha256_hex(canonical_json(data)) == FIXTURE_DIGESTS.get(fixture_id)


class _FixtureGraph(EvidenceGraph):
    def _fixture_axiom(self, promotion, edge):
        return (promotion.node_id, edge.edge_id) in self._fixture_witnesses


def benchmark_graph(graph, data, nodes, edges, world=None):
    """Isolate approved synthetic judgments in a validated fixture snapshot."""
    if not matches_fixture(data.get("fixture_id"), data):
        raise ValueError("synthetic witnesses require an approved fixture")
    steps = (data if world is None else world)["steps"]
    if world is not None and not any(world is entry for entry in (
        data.get("g1"), data.get("g2"), *data.get("probe_worlds", ()),
    )):
        raise ValueError("unrecognized fixture world")

    # Rebuild from the pinned operations when granting authority. Matching
    # caller-provided key names alone cannot authorize arbitrary records.
    witness_pairs = set()
    by_key = {step["key"]: step for step in steps}
    for step in steps:
        proof = step.get("proof", {})
        key = step["key"]
        if proof.get("kind") != "support_edges" or key not in nodes:
            continue
        promotion = graph.get_node(nodes[key])
        for edge_key in proof["edge_ids"]:
            edge_decl = by_key[edge_key]
            edge = graph.get_edge(edges[edge_key])
            for node_key in (key, edge_decl["src"], edge_decl["dst"]):
                declared = by_key[node_key]
                record = graph.get_node(nodes[node_key]).to_dict()
                payload = record["payload"]
                payload.pop("_promotion", None)
                for field in ("kind", "source_rev", "locator", "subject", "statement", "domain_tag"):
                    if record[field] != declared[field]:
                        raise ValueError("synthetic witness node disagrees with fixture")
                predicates = [data["predicates"][name] for name in declared.get("assumptions", ())]
                if (canonical_json(payload) != canonical_json(declared.get("payload", {}))
                        or {canonical_json(item) for item in predicates}
                        != {canonical_json(item) for item in record["assumptions"]}):
                    raise ValueError("synthetic witness context disagrees with fixture")
            if (edge.edge_kind != "supports" or edge.src_id != nodes[edge_decl["src"]]
                    or edge.dst_id != nodes[edge_decl["dst"]]
                    or promotion.payload["_promotion"]["proof"]["edge_ids"] != [
                        edges[ref] for ref in proof["edge_ids"]
                    ]):
                raise ValueError("synthetic witness edge disagrees with fixture")
            witness_pairs.update(((promotion.node_id, edge.edge_id), (edge.dst_id, edge.edge_id)))
    snapshot = graph._snapshot()
    result = _FixtureGraph()
    result._nodes = snapshot._nodes
    result._edges = snapshot._edges
    result._seq = snapshot.seq
    result._fixture_witnesses = frozenset(witness_pairs)
    return result
