"""Finite, inert test records for the structural controls.

A transfer is a proposed write. Both endpoints carry exact certificates.
The upstream edges can independently disqualify an otherwise correct write.
"""

from .graph import EvidenceGraph


def diamond(law):
    """Evaluate the ordered two-branch expression in the finite table."""
    def combine(x, y):
        return (law["a"] * x + law["b"] * y) % law["modulus"]

    u, v, x, y = law["inputs"]
    return combine(combine(u, v), combine(x, y))


def _proof(cert):
    return {"kind": "exact_certificate", "verifier": "finite", "certificate": cert}


def _node(graph, key, kind="claimed", payload=None, certificate=None, source="records"):
    proof = None if certificate is None else _proof(certificate)
    return graph.add_node(kind, source, key, key, "Replay " + key, domain_tag="finite",
                          payload=payload, proof=proof).node_id


def link(graph, ids, spec):
    src, dst, kind, scope = spec
    return graph.add_edge(kind, ids[src], ids[dst], "records", src + "->" + dst, scope)


def singleton(item):
    """One query per graph. An unsupported assertion is left unpromoted."""
    graph = EvidenceGraph()
    key = item["key"]
    if "witness" in item:
        witness = item["witness"]
        replay = _node(graph, "replay", payload=witness, source=witness["source"])
        root = _node(graph, key, "proven_under_assumptions", item,
                     {"sum": item["sum"], "n": item["n"]}, item["source"])
        link(graph, {"replay": replay, key: root}, ["replay", key, "supports", "sum"])
    else:
        root = _node(graph, key, payload=item, source=item["source"])
    return graph, root


def verifier(graph):
    """Require independent provenance, an attached replay and exact agreement."""
    def check(cert, node):
        data = node["payload"]
        if "law" in cert:
            return cert["law"] == data["law"] and diamond(data["law"]) == cert["law"]["output"]
        if data.get("evidence") != "independent_replay":
            return False
        n = data["n"]
        if type(n) is not int or n < 1 or cert != {"n": n, "sum": data["sum"]}:
            return False
        if (node["source_rev"] != data["source"] or type(data["sum"]) is not int
                or 2 * data["sum"] != n * (n + 1)):
            return False
        for edge in graph.edges():
            if edge.edge_kind != "supports" or edge.dst_id != node["node_id"] or edge.scope != "sum":
                continue
            peer = graph.verify_node(edge.src_id)
            if (peer.source_rev != node["source_rev"] and peer.payload == data["witness"]
                    and peer.source_rev == "enumeration" and peer.payload["source"] == peer.source_rev
                    and type(peer.payload["sum"]) is int
                    and peer.payload["sum"] == data["sum"] == sum(range(1, n + 1))):
                return True
        return False
    return check


def chain(keys, edges, law, existing=None):
    graph, ids = existing if existing is not None else (EvidenceGraph(), {})
    for key in keys:
        if key[0] in "AB":
            ids[key] = _node(graph, key, "proven_under_assumptions", {"law": law}, {"law": law})
        else:
            kind = "refutation" if key[0] in "XYZ" else "claimed"
            ids[key] = _node(graph, key, kind)
    for edge in edges:
        link(graph, ids, edge)
    return graph, ids


def pair(fixture, world, balanced):
    """Retain the original queried component. Optionally add its complement."""
    keys = list("ABPQR")
    edges = fixture["common"] + [world["remote"]]
    component = chain(keys, edges, fixture["law"])
    if balanced:
        suffix = fixture["balance"]["mirror_suffix"]
        keys = [key + suffix for key in keys]
        mirror = [[s + suffix, t + suffix, k, scope] for s, t, k, scope in edges]
        mirror[-1][2] = fixture["balance"]["opposite"][mirror[-1][2]]
        return chain(keys, mirror, fixture["law"], component)
    return component


def switches(fixture, required, selection):
    """A missing required port blocks the join through a remote refutation."""
    switches = fixture["switches"]
    keys = list("ABPQ")
    edges = fixture["common"].copy()
    for p in switches["ports"]:
        keys.extend(["S" + p, "X" + p])
        if p in required:
            edges.append(["S" + p, switches["join"], switches["required_edge"], "enable"])
        if p not in selection:
            edges.append(["X" + p, "S" + p, switches["off_edge"], "off"])
    return chain(keys, edges, fixture["law"])
