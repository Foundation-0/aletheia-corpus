"""Independent zero-shared-code oracle for S239 Atlas + Erdos #142 SA-1."""

from fractions import Fraction


def oracle_bfs_components(nodes, edges, skip_edge=None, skip_node=None):
    """Independent BFS component counter with optional edge/node removal."""
    active = [u for u in nodes if u != skip_node]
    if not active:
        return 0
    adj = {u: [] for u in active}
    for u, v in edges:
        if u == skip_node or v == skip_node:
            continue
        if skip_edge is not None:
            e = (u, v) if u < v else (v, u)
            if e == skip_edge:
                continue
        adj[u].append(v)
        adj[v].append(u)
    seen = set()
    comps = 0
    for start in active:
        if start in seen:
            continue
        comps += 1
        queue = [start]
        seen.add(start)
        idx = 0
        while idx < len(queue):
            cur = queue[idx]
            idx += 1
            for nxt in adj[cur]:
                if nxt not in seen:
                    seen.add(nxt)
                    queue.append(nxt)
    return comps


def oracle_biconnectivity(nodes, edges):
    """Brute-force O(E*(V+E)) bridge and articulation-point oracle."""
    node_set = sorted(set(nodes))
    base_comps = oracle_bfs_components(node_set, edges)
    bridges = []
    seen_edges = set()
    for u, v in edges:
        if u == v:
            continue
        e = (u, v) if u < v else (v, u)
        if e in seen_edges:
            continue
        seen_edges.add(e)
        if oracle_bfs_components(node_set, edges, skip_edge=e) > base_comps:
            bridges.append(e)
    aps = []
    for u in node_set:
        if oracle_bfs_components(node_set, edges, skip_node=u) > base_comps:
            aps.append(u)
    return {
        "components": base_comps,
        "bridges": sorted(bridges),
        "articulation_points": sorted(aps),
        "is_biconnected": (
            base_comps == 1
            and len(node_set) >= 3
            and len(bridges) == 0
            and len(aps) == 0
        ),
    }


def oracle_retraction_check(status_map, deps_map):
    """Independent fixed-point iterative retraction propagation oracle."""
    compromised = {
        nid
        for nid, st in status_map.items()
        if st in ("RETRACTED", "QUARANTINED", "COMPROMISED")
    }
    changed = True
    while changed:
        changed = False
        for nid, deps in deps_map.items():
            if nid not in compromised:
                if any(d in compromised for d in deps):
                    compromised.add(nid)
                    changed = True
    return {
        nid: ("COMPROMISED" if nid in compromised else status_map[nid])
        for nid in status_map
    }


def _oracle_constraint_row(N, tag):
    """Build sparse (x_terms, y_terms, rhs) for an SA-1 constraint independently."""
    if not isinstance(tag, (list, tuple)) or len(tag) < 1:
        raise ValueError("ORACLE_INVALID_TAG")
    kind = tag[0]
    x_terms = {}
    y_terms = {}

    def inc_x(u, c):
        x_terms[u] = x_terms.get(u, 0) + c

    def inc_y(u, v, c):
        if u == v:
            inc_x(u, c)
        else:
            key = (u, v) if u < v else (v, u)
            y_terms[key] = y_terms.get(key, 0) + c

    if kind in ("y_le_xi", "y_le_xj", "McCormick"):
        if len(tag) != 3:
            raise ValueError("ORACLE_INVALID_TAG_ARITY")
        i, j = tag[1], tag[2]
        if type(i) is not int or type(j) is not int or not (0 <= i < j < N):
            raise ValueError("ORACLE_INVALID_PAIR")
        if kind == "y_le_xi":
            inc_y(i, j, 1)
            inc_x(i, -1)
            return x_terms, y_terms, 0
        if kind == "y_le_xj":
            inc_y(i, j, 1)
            inc_x(j, -1)
            return x_terms, y_terms, 0
        inc_x(i, 1)
        inc_x(j, 1)
        inc_y(i, j, -1)
        return x_terms, y_terms, 1

    if kind == "ap":
        if len(tag) != 4:
            raise ValueError("ORACLE_INVALID_TAG_ARITY")
        a, b, c = tag[1], tag[2], tag[3]
        if (
            type(a) is not int
            or type(b) is not int
            or type(c) is not int
            or not (0 <= a < b < c < N)
            or (b - a != c - b)
        ):
            raise ValueError("ORACLE_INVALID_3AP")
        for idx in (a, b, c):
            inc_x(idx, 1)
        return x_terms, y_terms, 2

    if kind in ("sa_xk", "sa_1mxk"):
        if len(tag) != 5:
            raise ValueError("ORACLE_INVALID_TAG_ARITY")
        k, a, b, c = tag[1], tag[2], tag[3], tag[4]
        if (
            type(k) is not int
            or type(a) is not int
            or type(b) is not int
            or type(c) is not int
            or not (0 <= k < N)
            or not (0 <= a < b < c < N)
            or (b - a != c - b)
        ):
            raise ValueError("ORACLE_INVALID_SA_AP")
        if kind == "sa_xk":
            for idx in (a, b, c):
                inc_y(k, idx, 1)
            inc_x(k, -2)
            return x_terms, y_terms, 0
        for idx in (a, b, c):
            inc_x(idx, 1)
            inc_y(k, idx, -1)
        inc_x(k, 2)
        return x_terms, y_terms, 2

    raise ValueError("ORACLE_UNKNOWN_KIND")


def oracle_verify_sa1_dual(N, cert_entries):
    """Independent exact-Q dual verifier via sparse row-vector accumulation."""
    if type(N) is not int or N < 3:
        raise ValueError("ORACLE_INVALID_N")
    if not cert_entries:
        raise ValueError("ORACLE_EMPTY_CERT")

    x_coeffs = {i: Fraction(0) for i in range(N)}
    y_coeffs = {}
    obj = Fraction(0)

    for entry in cert_entries:
        if not isinstance(entry, (list, tuple)) or len(entry) != 2:
            raise ValueError("ORACLE_INVALID_ENTRY")
        tag, frac_pair = entry[0], entry[1]
        if not isinstance(frac_pair, (list, tuple)) or len(frac_pair) != 2:
            raise ValueError("ORACLE_INVALID_FRAC_PAIR")
        num, den = frac_pair[0], frac_pair[1]
        if type(num) is not int or type(den) is not int or den <= 0 or num < 0:
            raise ValueError("ORACLE_INVALID_MULTIPLIER")
        row_x, row_y, rhs = _oracle_constraint_row(N, tag)
        if num == 0:
            continue
        m = Fraction(num, den)
        for u, coeff in row_x.items():
            x_coeffs[u] += m * coeff
        for pair, coeff in row_y.items():
            y_coeffs[pair] = y_coeffs.get(pair, Fraction(0)) + m * coeff
        obj += m * rhs

    ok_x = all(x_coeffs[i] >= Fraction(1) for i in range(N))
    ok_y = all(v >= Fraction(0) for v in y_coeffs.values())
    if not ok_x or not ok_y:
        raise ValueError("ORACLE_DUAL_INFEASIBLE")
    return obj
