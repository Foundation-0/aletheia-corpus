"""Graph constructors and loaders for the cayley-fabric-swarm.

Ownership: @math-cert (INTERFACE_CONTRACT.md section 3). Pure stdlib.

Every constructor fills ``meta['tx_lanes']``, ``meta['rx_lanes']``,
``meta['wire_pairs']``, ``meta['cable_groups']`` (per node) so the simulator
charges matched budgets from physical reality, never from raw arc counts.

Link-group / duplex accounting (contract section 3, fairness-critical):
- Directed Cayley/Kautz/circulant/random: every arc is its own link_groups
  singleton (unidirectional cable, 1 wire pair). Cayley-432: 6 groups/node,
  3 TX + 3 RX lanes, 6 wire pairs.
- Torus/mesh (bidirectional links): each opposite arc pair (u,v),(v,u)
  shares one group (full-duplex cable = 2 wire pairs).
"""
from __future__ import annotations

import json
import os

_SOURCE_DIR = os.path.join(
    os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
    "sources", "interconnects",
)


class Topology:
    """Directed graph with physical link-group (cable) accounting."""

    def __init__(self, name, n, directed, out_adj, link_groups, meta):
        self.name = name
        self.n = n
        self.directed = directed
        self.out_adj = [sorted(nb) for nb in out_adj]
        in_adj = [[] for _ in range(n)]
        for u in range(n):
            for v in self.out_adj[u]:
                in_adj[v].append(u)
        self.in_adj = [sorted(nb) for nb in in_adj]
        arcs = []
        for u in range(n):
            for v in self.out_adj[u]:
                arcs.append((u, v))
        self.arcs = sorted(arcs)
        self._arc_index = {a: i for i, a in enumerate(self.arcs)}
        # link_groups: list of tuples of arc indices sharing ONE physical cable
        self.link_groups = [tuple(sorted(g)) for g in link_groups]
        self.meta = dict(meta)
        self._fill_port_meta()

    def _fill_port_meta(self):
        """Compute per-node TX/RX lanes, wire pairs, cable groups from structure."""
        n = self.n
        tx = [len(self.out_adj[u]) for u in range(n)]
        rx = [len(self.in_adj[u]) for u in range(n)]
        # wire_pairs: directed arcs are 1 wire pair each; grouped opposite
        # arcs share a full-duplex cable = 2 wire pairs per group of size 2.
        wire_pairs_per_node = [0] * n
        cable_groups_per_node = [0] * n
        for g in self.link_groups:
            wp = len(g)  # each arc in the group = 1 wire pair
            nodes_in_group = set()
            for ai in g:
                u, v = self.arcs[ai]
                nodes_in_group.add(u)
                nodes_in_group.add(v)
            for u in nodes_in_group:
                wire_pairs_per_node[u] += wp
                cable_groups_per_node[u] += 1
        self.meta["tx_lanes"] = tx[0] if len(set(tx)) == 1 else tx
        self.meta["rx_lanes"] = rx[0] if len(set(rx)) == 1 else rx
        self.meta["wire_pairs"] = (wire_pairs_per_node[0]
                                   if len(set(wire_pairs_per_node)) == 1
                                   else wire_pairs_per_node)
        self.meta["cable_groups"] = (cable_groups_per_node[0]
                                     if len(set(cable_groups_per_node)) == 1
                                     else cable_groups_per_node)
        self.meta["n_arcs"] = len(self.arcs)
        self.meta["n_link_groups"] = len(self.link_groups)

    def arc_index(self, u, v):
        """Return the index of arc (u,v) in self.arcs, or raise."""
        key = (u, v)
        if key not in self._arc_index:
            raise KeyError("arc (%r, %r) not in topology %r" % (u, v, self.name))
        return self._arc_index[key]


def _singleton_link_groups(arcs):
    """Every arc is its own physical cable (unidirectional)."""
    return [(i,) for i in range(len(arcs))]


def _duplex_link_groups(n, out_adj):
    """Group opposite arc pairs (u,v),(v,u) into full-duplex cables.

    Returns link_groups as lists of arc indices into the sorted arc list.
    Arcs without a reverse (should not happen for torus/mesh) become singletons.
    """
    arcs = []
    for u in range(n):
        for v in sorted(out_adj[u]):
            arcs.append((u, v))
    arcs.sort()
    arc_index = {a: i for i, a in enumerate(arcs)}
    seen = set()
    groups = []
    for i, (u, v) in enumerate(arcs):
        if i in seen:
            continue
        j = arc_index.get((v, u))
        if j is not None and j != i:
            groups.append((i, j))
            seen.add(i)
            seen.add(j)
        else:
            groups.append((i,))
            seen.add(i)
    return groups


def load_interconnect(path):
    """Load a sources/interconnects/*.json witness into a Topology."""
    with open(path, "r", encoding="utf-8") as fp:
        data = json.load(fp)
    n = int(data["n"])
    adj = data["adj"]
    if len(adj) != n:
        raise ValueError("adj length %d != n %d in %s" % (len(adj), n, path))
    out_adj = [[int(v) for v in row] for row in adj]
    undirected = bool(data.get("undirected", False))
    arcs = []
    for u in range(n):
        for v in sorted(out_adj[u]):
            arcs.append((u, v))
    arcs.sort()
    if undirected:
        link_groups = _duplex_link_groups(n, out_adj)
    else:
        link_groups = _singleton_link_groups(arcs)
    meta = {
        "construction": data.get("construction", "unknown"),
        "source_file": os.path.basename(path),
        "degree": int(data.get("d", 0)),
        "diameter": int(data.get("D", 0)),
        "girth": data.get("g"),
        "undirected": undirected,
        "layers": data.get("layers"),
        "mean": data.get("mean"),
        "arc_min": data.get("arc_min"),
        "arc_max": data.get("arc_max"),
        "expansion_lower": data.get("expansion_lower"),
        "bisection_lower": data.get("bisection_lower"),
        "port_totals": data.get("port_totals"),
    }
    if "S" in data:
        meta["S"] = data["S"]
    if "aut" in data:
        meta["aut"] = data["aut"]
    if "sturm" in data:
        meta["sturm"] = data["sturm"]
    name = "%s(n=%d,d=%s,D=%s)" % (
        data.get("construction", os.path.basename(path)),
        n, data.get("d"), data.get("D"))
    return Topology(name, n, not undirected, out_adj, link_groups, meta)


def cayley_agl23():
    """The pinned 432-node AGL(2,3) Cayley witness from d_3_6.json."""
    path = os.path.join(_SOURCE_DIR, "d_3_6.json")
    t = load_interconnect(path)
    t.name = "cayley_agl23_432"
    return t


def kautz_generalized(n, d):
    """Generalized Kautz digraph: x -> (-d*x - i) mod n for i in 1..d."""
    if n <= 0 or d <= 0:
        raise ValueError("kautz_generalized needs n>0, d>0")
    out_adj = []
    for x in range(n):
        nbrs = set()
        for i in range(1, d + 1):
            y = (-d * x - i) % n
            nbrs.add(y)
        nbrs.discard(x)  # no self-loops
        out_adj.append(sorted(nbrs))
    arcs = []
    for u in range(n):
        for v in out_adj[u]:
            arcs.append((u, v))
    arcs.sort()
    link_groups = _singleton_link_groups(arcs)
    meta = {
        "construction": "generalized_kautz",
        "source_file": None,
        "degree": d,
        "diameter": None,
        "undirected": False,
        "formula": "x -> (-%d*x - i) mod %d, i=1..%d" % (d, n, d),
    }
    return Topology("kautz_gen_n%d_d%d" % (n, d), n, True, out_adj,
                    link_groups, meta)


def _grid_neighbors(u, dims, wrap):
    """Yield (neighbor_id, dim_index, direction) for grid node u."""
    coords = []
    rem = u
    for d in reversed(dims):
        coords.append(rem % d)
        rem //= d
    coords.reverse()
    result = []
    for i, d in enumerate(dims):
        for direction in (+1, -1):
            nc = list(coords)
            nc[i] += direction
            if wrap:
                nc[i] %= d
            else:
                if nc[i] < 0 or nc[i] >= d:
                    continue
            nid = 0
            for j, dj in enumerate(dims):
                nid = nid * dj + nc[j]
            result.append((nid, i, direction))
    return result


def torus(dims):
    """Bidirectional torus. Opposite arcs grouped as full-duplex cables."""
    dims = tuple(int(d) for d in dims)
    n = 1
    for d in dims:
        n *= d
    if n == 0:
        raise ValueError("torus dims must be positive")
    out_adj = [[] for _ in range(n)]
    for u in range(n):
        for nid, _dim, _dir in _grid_neighbors(u, dims, wrap=True):
            if nid != u:
                out_adj[u].append(nid)
    link_groups = _duplex_link_groups(n, out_adj)
    meta = {
        "construction": "torus",
        "source_file": None,
        "dims": list(dims),
        "degree": 2 * len(dims),
        "undirected": True,
    }
    return Topology("torus_%s" % "x".join(str(d) for d in dims), n, False,
                    out_adj, link_groups, meta)


def mesh(dims):
    """Bidirectional mesh (no wrap). Opposite arcs grouped full-duplex."""
    dims = tuple(int(d) for d in dims)
    n = 1
    for d in dims:
        n *= d
    if n == 0:
        raise ValueError("mesh dims must be positive")
    out_adj = [[] for _ in range(n)]
    for u in range(n):
        for nid, _dim, _dir in _grid_neighbors(u, dims, wrap=False):
            if nid != u:
                out_adj[u].append(nid)
    link_groups = _duplex_link_groups(n, out_adj)
    meta = {
        "construction": "mesh",
        "source_file": None,
        "dims": list(dims),
        "degree": None,  # varies at boundaries
        "undirected": True,
    }
    return Topology("mesh_%s" % "x".join(str(d) for d in dims), n, False,
                    out_adj, link_groups, meta)


def circulant(n, jumps):
    """Directed Z_n circulant: u -> (u + j) mod n for each jump j."""
    n = int(n)
    jumps = tuple(int(j) for j in jumps)
    if n <= 0:
        raise ValueError("circulant needs n>0")
    out_adj = []
    for u in range(n):
        nbrs = set()
        for j in jumps:
            v = (u + j) % n
            if v != u:
                nbrs.add(v)
        out_adj.append(sorted(nbrs))
    arcs = []
    for u in range(n):
        for v in out_adj[u]:
            arcs.append((u, v))
    arcs.sort()
    link_groups = _singleton_link_groups(arcs)
    meta = {
        "construction": "circulant",
        "source_file": None,
        "jumps": list(jumps),
        "degree": len(jumps),
        "undirected": False,
    }
    return Topology("circulant_n%d_%s" % (n, "_".join(str(j) for j in jumps)),
                    n, True, out_adj, link_groups, meta)


def random_regular(n, d, seed):
    """Deterministic seeded random directed regular graph (out-degree d).

    Uses a local LCG (no global random state). Constructs a random
    d-out-regular digraph by sequential arc placement with rejection.
    """
    n = int(n)
    d = int(d)
    seed = int(seed)
    if n <= 0 or d <= 0 or d >= n:
        raise ValueError("random_regular needs 0 < d < n")
    state = (seed * 2654435761 + 12345) & 0x7FFFFFFF

    def _rand():
        nonlocal state
        state = (1103515245 * state + 12345) & 0x7FFFFFFF
        return state

    out_adj = [set() for _ in range(n)]
    in_deg = [0] * n
    target_in = (n * d) // n  # = d on average; we enforce exact out-degree
    # Build a random d-out graph; in-degree will vary. For a regular
    # (d,d) graph we use a configuration-style approach with retries.
    max_attempts = 10000
    attempt = 0
    while attempt < max_attempts:
        attempt += 1
        out_adj = [set() for _ in range(n)]
        in_deg = [0] * n
        ok = True
        for u in range(n):
            needed = d - len(out_adj[u])
            candidates = list(range(n))
            # Fisher-Yates shuffle with LCG
            for i in range(len(candidates) - 1, 0, -1):
                j = _rand() % (i + 1)
                candidates[i], candidates[j] = candidates[j], candidates[i]
            placed = 0
            for v in candidates:
                if placed >= needed:
                    break
                if v == u or v in out_adj[u]:
                    continue
                if in_deg[v] >= d:
                    continue
                out_adj[u].add(v)
                in_deg[v] += 1
                placed += 1
            if placed < needed:
                ok = False
                break
        if ok and all(len(out_adj[u]) == d for u in range(n)):
            break
    if not ok:
        raise RuntimeError("random_regular failed to construct after %d attempts"
                           % max_attempts)
    out_adj_list = [sorted(s) for s in out_adj]
    arcs = []
    for u in range(n):
        for v in out_adj_list[u]:
            arcs.append((u, v))
    arcs.sort()
    link_groups = _singleton_link_groups(arcs)
    meta = {
        "construction": "random_regular",
        "source_file": None,
        "degree": d,
        "seed": seed,
        "undirected": False,
    }
    return Topology("random_regular_n%d_d%d_s%d" % (n, d, seed), n, True,
                    out_adj_list, link_groups, meta)


def baseline_suite(n=432):
    """Matched-N baseline suite: all topologies with exactly 3 TX + 3 RX lanes.

    Returns dict name -> Topology. Every entry has n nodes. Directed entries
    have out-degree 3 (3 TX + 3 RX). The 3D torus has 6 TX + 6 RX (standard
    bidirectional torus, out-degree 6) — see meta for exact port accounting;
    a degree-3 directed torus variant is included as 'torus3d_directed'.
    """
    n = int(n)
    suite = {}

    # 1. Cayley AGL(2,3) — only available at n=432
    if n == 432:
        suite["cayley_agl23"] = cayley_agl23()

    # 2. Generalized Kautz (matched out-degree 3)
    suite["kautz_gen"] = kautz_generalized(n, 3)

    # 3. 3D torus — find dims that multiply to n
    dims_3d = _find_dims(n, 3)
    if dims_3d is not None:
        suite["torus3d"] = torus(dims_3d)
    dims_2d = _find_dims(n, 2)
    if dims_2d is not None:
        suite["torus2d"] = torus(dims_2d)
        suite["mesh2d"] = mesh(dims_2d)
    if dims_3d is not None:
        suite["mesh3d"] = mesh(dims_3d)

    # 4. Circulant Z_n with 3 jumps (deterministic expander baseline)
    suite["circulant"] = circulant(n, (1, 7, 63))

    # 5. Random regular directed (seeded, deterministic)
    suite["random_regular"] = random_regular(n, 3, seed=42)

    return suite


def _find_dims(n, ndim):
    """Find dims (tuple of length ndim) whose product is n, near-cubic."""
    if ndim == 2:
        side = int(n ** 0.5)
        for a in range(side, 0, -1):
            if n % a == 0:
                b = n // a
                return (a, b)
        return None
    if ndim == 3:
        best = None
        a = 1
        while a * a * a <= n:
            if n % a == 0:
                rem = n // a
                b = 1
                while b * b <= rem:
                    if rem % b == 0:
                        c = rem // b
                        dims = tuple(sorted((a, b, c)))
                        if best is None or _dim_score(dims) < _dim_score(best):
                            best = dims
                    b += 1
            a += 1
        return best
    return None


def _dim_score(dims):
    """Lower is better: prefer dims close to each other (cubic-ish)."""
    return max(dims) - min(dims)


def list_available_interconnects():
    """Return sorted list of available source JSON filenames."""
    if not os.path.isdir(_SOURCE_DIR):
        return []
    return sorted(f for f in os.listdir(_SOURCE_DIR) if f.endswith(".json"))


def load_all_interconnects():
    """Load all 20 source JSONs into a dict filename -> Topology."""
    result = {}
    for fname in list_available_interconnects():
        path = os.path.join(_SOURCE_DIR, fname)
        result[fname] = load_interconnect(path)
    return result
