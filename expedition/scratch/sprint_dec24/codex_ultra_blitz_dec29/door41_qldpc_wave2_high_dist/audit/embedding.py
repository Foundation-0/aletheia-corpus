"""Export or check rotation-system witnesses for every full routing plane.

The checker uses only the cyclic orders, sparse rows and combinatorial Euler
characteristics. NetworkX is only needed by the optional exporter.
"""

from collections import Counter
from pathlib import Path
import argparse
import json

base = Path(__file__).resolve().parent.parent


def export(edges):
    import networkx as nx

    ok, embedding = nx.check_planarity(nx.Graph(edges))
    if not ok:
        raise ValueError("no rotation")
    return embedding.get_data()


def require(condition, msg):
    if not condition:
        raise ValueError(msg)


def check(edges, order):
    # Directed half-edges have reversals and a cyclic successor around a vertex.
    darts = {(a, b) for u, v in edges for a, b in ((u, v), (v, u))}
    require(len(darts) == 2 * len(edges), "repeated wiring")
    require(set(order) == {u for u, v in darts}, "vertices")
    require(
        Counter((k, v) for k, ns in order.items() for v in ns) == Counter(darts),
        "rotation incidence",
    )
    successors = {
        (u, v): (v, w) for v, ns in order.items() for u, w in zip(ns, ns[1:] + ns[:1])
    }
    unseen = set(order)
    components = []
    while unseen:
        root = min(unseen)
        component = set()
        pending = [root]
        while pending:
            vertex = pending.pop()
            if vertex in unseen:
                unseen.remove(vertex)
                component.add(vertex)
                pending.extend(order[vertex])
        active = {d for d in darts if d[0] in component}
        ne = len(active) // 2
        nf = 0
        while active:
            start = edge = min(active)
            nf += 1
            while True:
                active.remove(edge)
                edge = successors[edge]
                if edge == start:
                    break
        require(len(component) - ne + nf == 2, "positive genus")
        components.append([len(component), ne, nf])
    return components


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--export", action="store_true")
    out = base / "rotations"
    write = parser.parse_args().export
    if write:
        out.mkdir(exist_ok=True)
    for p in sorted((base / "routing").glob("*.json")):
        a = json.loads(p.read_text())
        c = json.loads((base / "codes" / p.name).read_text())
        checks = c["checks"]["X"] + c["checks"]["Z"]
        name = lambda j: (
            "X" + str(j)
            if j < len(c["checks"]["X"])
            else "Z" + str(j - len(c["checks"]["X"]))
        )
        edges = [[(name(j), "q" + str(q)) for j, q in plane] for plane in a["edges"]]
        require(
            Counter(e for plane in edges for e in plane)
            == Counter(
                (name(j), "q" + str(q)) for j, row in enumerate(checks) for q in row
            ),
            "incomplete",
        )
        if a["flags"]:
            edges[0].extend(
                (name(j), "f" + str(j) + "_" + str(h))
                for j in range(len(checks))
                for h in range(a["flags"])
            )
        path = out / p.name
        if write:
            path.write_text(
                json.dumps([export(plane) for plane in edges], indent=1, sort_keys=True)
                + "\n"
            )
        orders = json.loads(path.read_text())
        require(len(orders) == len(edges), "routing plane count")
        for i, (plane, order) in enumerate(zip(edges, orders)):
            record = check(plane, order)
            print(
                p.stem,
                "plane",
                i,
                "edges",
                len(plane),
                "V,E,F by component",
                record,
                "genus zero",
            )


if __name__ == "__main__":
    main()
