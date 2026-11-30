"""S239 Foundation-0 Core: Biconnected Open-Problem Atlas + Exact-Q Erdos #142 SA-1."""

from fractions import Fraction


COMPROMISED_STATUSES = frozenset({"RETRACTED", "QUARANTINED", "COMPROMISED"})
VALID_EPISTEMIC_STATUSES = frozenset(
    {"OPEN", "CONJECTURED", "PARTIAL", "FALSIFIED", "PROVED", "RETRACTED", "QUARANTINED", "COMPROMISED"}
)


def _require_int(val, name):
    if type(val) is not int:
        raise TypeError(f"{name} must be int, got {type(val).__name__}")
    return val


def resolve_alias_canonical(node_id, alias_map):
    """Resolve node_id through alias_map with cycle detection and idempotence check."""
    if not isinstance(node_id, str) or not node_id:
        raise ValueError("node_id must be a non-empty string")
    seen = set()
    cur = node_id
    while cur in alias_map:
        nxt = alias_map[cur]
        if not isinstance(nxt, str) or not nxt:
            raise ValueError(f"INVALID_ALIAS_TARGET: {cur} -> {nxt!r}")
        if nxt == cur:
            break
        if cur in seen:
            raise ValueError(f"ALIAS_CYCLE_DETECTED: {cur}")
        seen.add(cur)
        cur = nxt
    return cur


def normalize_atlas_graph(nodes, raw_edges, alias_map):
    """Canonicalize nodes and edges via alias_map without dropping valid links."""
    if not nodes:
        raise ValueError("EMPTY_NODES")
    canon_nodes = []
    canon_node_set = set()
    for nid in nodes:
        cn = resolve_alias_canonical(nid, alias_map)
        if cn not in canon_node_set:
            canon_node_set.add(cn)
            canon_nodes.append(cn)

    canon_edges = []
    seen_edges = set()
    for edge in raw_edges:
        if not isinstance(edge, (list, tuple)) or len(edge) != 2:
            raise ValueError("INVALID_EDGE_TUPLE")
        u_raw, v_raw = edge[0], edge[1]
        u = resolve_alias_canonical(u_raw, alias_map)
        v = resolve_alias_canonical(v_raw, alias_map)
        if u not in canon_node_set or v not in canon_node_set:
            raise ValueError(f"UNRESOLVED_RAW_LINK: ({u_raw}, {v_raw}) -> ({u}, {v})")
        if u == v:
            continue
        pair = (u, v) if u < v else (v, u)
        if pair not in seen_edges:
            seen_edges.add(pair)
            canon_edges.append(pair)

    return {
        "nodes": sorted(canon_nodes),
        "edges": sorted(canon_edges),
        "raw_edge_count": len(raw_edges),
        "dedup_edge_count": len(canon_edges),
    }


def tarjan_biconnectivity(nodes, edges):
    """Exact deterministic Tarjan DFS for bridges, articulation points, and BCCs."""
    node_list = sorted(set(nodes))
    if not node_list:
        raise ValueError("EMPTY_GRAPH")
    adj = {u: [] for u in node_list}
    for u, v in edges:
        if u not in adj or v not in adj:
            raise ValueError(f"DANGLING_EDGE: ({u}, {v})")
        if u != v:
            adj[u].append(v)
            adj[v].append(u)
    for u in adj:
        adj[u] = sorted(set(adj[u]))

    disc = {}
    low = {}
    timer = 0
    bridges = []
    articulation_points = set()
    edge_stack = []
    bccs = []
    components = 0

    for root in node_list:
        if root in disc:
            continue
        components += 1
        timer += 1
        disc[root] = timer
        low[root] = timer
        if not adj[root]:
            bccs.append([root])
            continue
        # Explicit stack frames: [node, parent, neighbor_idx, child_count]
        stack = [[root, None, 0, 0]]
        while stack:
            frame = stack[-1]
            u, parent, idx, child_count = frame
            neighbors = adj[u]
            if idx < len(neighbors):
                v = neighbors[idx]
                frame[2] = idx + 1
                if v not in disc:
                    frame[3] = child_count + 1
                    edge_stack.append((u, v))
                    timer += 1
                    disc[v] = timer
                    low[v] = timer
                    stack.append([v, u, 0, 0])
                elif v != parent and disc[v] < disc[u]:
                    edge_stack.append((u, v))
                    if disc[v] < low[u]:
                        low[u] = disc[v]
            else:
                stack.pop()
                if parent is not None:
                    if low[u] < low[parent]:
                        low[parent] = low[u]
                    if low[u] > disc[parent]:
                        pair = (parent, u) if parent < u else (u, parent)
                        bridges.append(pair)
                    p_frame = stack[-1]
                    p_parent = p_frame[1]
                    p_children = p_frame[3]
                    if (p_parent is None and p_children > 1) or (
                        p_parent is not None and low[u] >= disc[parent]
                    ):
                        articulation_points.add(parent)
                    if low[u] >= disc[parent]:
                        comp_verts = set()
                        while edge_stack:
                            e_u, e_v = edge_stack.pop()
                            comp_verts.add(e_u)
                            comp_verts.add(e_v)
                            if (e_u, e_v) == (parent, u):
                                break
                        bccs.append(sorted(comp_verts))

    is_connected = components == 1
    is_biconnected = (
        is_connected
        and len(node_list) >= 3
        and len(bridges) == 0
        and len(articulation_points) == 0
    )
    return {
        "components": components,
        "is_connected": is_connected,
        "bridges": sorted(set(bridges)),
        "articulation_points": sorted(articulation_points),
        "bcc_count": len(bccs),
        "is_biconnected": is_biconnected,
    }


def propagate_retractions(status_map, deps_map):
    """Fail-closed transitive retraction/quarantine propagation."""
    for nid, st in status_map.items():
        if st not in VALID_EPISTEMIC_STATUSES:
            raise ValueError(f"INVALID_EPISTEMIC_STATUS: {nid} -> {st}")
    for nid, deps in deps_map.items():
        if nid not in status_map:
            raise ValueError(f"UNKNOWN_NODE_IN_DEPS: {nid}")
        for d in deps:
            if d not in status_map:
                raise ValueError(f"UNKNOWN_DEPENDENCY: {nid} -> {d}")

    effective = {}
    compromised_roots = {}
    for nid in sorted(status_map.keys()):
        visited = set()
        stack = [nid]
        bad_roots = set()
        while stack:
            cur = stack.pop()
            if cur in visited:
                continue
            visited.add(cur)
            if status_map[cur] in COMPROMISED_STATUSES:
                bad_roots.add(cur)
            for dep in deps_map.get(cur, ()):
                if dep not in visited:
                    stack.append(dep)
        if bad_roots:
            effective[nid] = "COMPROMISED"
            compromised_roots[nid] = sorted(bad_roots)
        else:
            effective[nid] = status_map[nid]
            compromised_roots[nid] = []
    return {
        "effective_status": effective,
        "compromised_roots": compromised_roots,
    }


def verify_3ap_free_subset(N, subset):
    """Verify subset of {0..N-1} has no 3-term arithmetic progression."""
    _require_int(N, "N")
    if N < 1:
        raise ValueError("N must be >= 1")
    vals = sorted(set(_require_int(x, "element") for x in subset))
    if len(vals) != len(subset):
        raise ValueError("DUPLICATE_SUBSET_ELEMENT")
    for x in vals:
        if x < 0 or x >= N:
            raise ValueError(f"ELEMENT_OUT_OF_RANGE: {x}")
    val_set = set(vals)
    for idx_a in range(len(vals)):
        a = vals[idx_a]
        for idx_b in range(idx_a + 1, len(vals)):
            b = vals[idx_b]
            c = 2 * b - a
            if c in val_set:
                raise ValueError(f"THREE_AP_VIOLATION: ({a}, {b}, {c})")
    return len(vals)


def exact_r3_exhaustive(N):
    """Exact exhaustive r_3(N) maximum 3-AP-free subset size on {0..N-1}."""
    _require_int(N, "N")
    if N < 1 or N > 20:
        raise ValueError("N must be in [1, 20] for exhaustive r3")
    best = [0]
    best_set = [[]]

    def backtrack(pos, chosen, chosen_set):
        if len(chosen) + (N - pos) <= best[0]:
            return
        if pos == N:
            if len(chosen) > best[0]:
                best[0] = len(chosen)
                best_set[0] = list(chosen)
            return
        can_take = True
        for b in chosen:
            a = 2 * b - pos
            if a in chosen_set:
                can_take = False
                break
        if can_take:
            chosen.append(pos)
            chosen_set.add(pos)
            backtrack(pos + 1, chosen, chosen_set)
            chosen_set.remove(pos)
            chosen.pop()
        backtrack(pos + 1, chosen, chosen_set)

    backtrack(0, [], set())
    return best[0], best_set[0]


def verify_sa1_dual_certificate(N, cert_entries):
    """Exact-Q Farkas/Sherali-Adams level-1 dual verifier for Erdos #142."""
    _require_int(N, "N")
    if N < 3:
        raise ValueError("N must be >= 3")
    if not cert_entries:
        raise ValueError("EMPTY_DUAL_CERTIFICATE")

    pairs = {}
    idx = N
    for i in range(N):
        for j in range(i + 1, N):
            pairs[(i, j)] = idx
            idx += 1
    n_vars = idx

    def var_idx(u, v):
        if u == v:
            return u
        return pairs[(u, v)] if u < v else pairs[(v, u)]

    col_sums = [Fraction(0) for _ in range(n_vars)]
    dual_obj = Fraction(0)
    nonzero_count = 0

    for entry in cert_entries:
        if not isinstance(entry, (list, tuple)) or len(entry) != 2:
            raise ValueError("INVALID_CERT_ENTRY")
        tag, frac_pair = entry[0], entry[1]
        if not isinstance(tag, (list, tuple)) or len(tag) < 1:
            raise ValueError("INVALID_TAG")
        if not isinstance(frac_pair, (list, tuple)) or len(frac_pair) != 2:
            raise ValueError("INVALID_FRAC_PAIR")
        num = _require_int(frac_pair[0], "num")
        den = _require_int(frac_pair[1], "den")
        if den <= 0:
            raise ValueError("NONPOSITIVE_DENOMINATOR")
        if num < 0:
            raise ValueError("NEGATIVE_DUAL_MULTIPLIER")
        kind = tag[0]

        if kind in ("y_le_xi", "y_le_xj", "McCormick"):
            if len(tag) != 3:
                raise ValueError("INVALID_TAG_ARITY")
            i, j = _require_int(tag[1], "i"), _require_int(tag[2], "j")
            if not (0 <= i < j < N):
                raise ValueError("INVALID_PAIR_INDEX")
        elif kind == "ap":
            if len(tag) != 4:
                raise ValueError("INVALID_TAG_ARITY")
            a, b, c = _require_int(tag[1], "a"), _require_int(tag[2], "b"), _require_int(tag[3], "c")
            if not (0 <= a < b < c < N) or (b - a != c - b):
                raise ValueError("INVALID_3AP")
        elif kind in ("sa_xk", "sa_1mxk"):
            if len(tag) != 5:
                raise ValueError("INVALID_TAG_ARITY")
            k = _require_int(tag[1], "k")
            a, b, c = _require_int(tag[2], "a"), _require_int(tag[3], "b"), _require_int(tag[4], "c")
            if not (0 <= k < N) or not (0 <= a < b < c < N) or (b - a != c - b):
                raise ValueError("INVALID_SA_XK" if kind == "sa_xk" else "INVALID_SA_1MXK")
        else:
            raise ValueError(f"UNKNOWN_CONSTRAINT_KIND: {kind}")

        if num == 0:
            continue
        nonzero_count += 1
        mult = Fraction(num, den)

        if kind == "y_le_xi":
            col_sums[pairs[(i, j)]] += mult
            col_sums[i] -= mult
        elif kind == "y_le_xj":
            col_sums[pairs[(i, j)]] += mult
            col_sums[j] -= mult
        elif kind == "McCormick":
            col_sums[i] += mult
            col_sums[j] += mult
            col_sums[pairs[(i, j)]] -= mult
            dual_obj += mult
        elif kind == "ap":
            col_sums[a] += mult
            col_sums[b] += mult
            col_sums[c] += mult
            dual_obj += 2 * mult
        elif kind == "sa_xk":
            col_sums[var_idx(k, a)] += mult
            col_sums[var_idx(k, b)] += mult
            col_sums[var_idx(k, c)] += mult
            col_sums[k] -= 2 * mult
        elif kind == "sa_1mxk":
            col_sums[a] += mult
            col_sums[b] += mult
            col_sums[c] += mult
            col_sums[var_idx(k, a)] -= mult
            col_sums[var_idx(k, b)] -= mult
            col_sums[var_idx(k, c)] -= mult
            col_sums[k] += 2 * mult
            dual_obj += 2 * mult

    for i in range(N):
        if col_sums[i] < Fraction(1):
            raise ValueError(f"DUAL_COVER_FAILED_X_{i}: {col_sums[i]} < 1")
    for j in range(N, n_vars):
        if col_sums[j] < Fraction(0):
            raise ValueError(f"DUAL_NONNEG_FAILED_Y_{j}: {col_sums[j]} < 0")

    target_4n_7 = Fraction(4 * N, 7)
    slack_to_4n_7 = target_4n_7 - dual_obj
    if N >= 11 and slack_to_4n_7 < Fraction(0):
        raise ValueError(f"EXCEEDS_4N_7_CEILING: {dual_obj} > {target_4n_7}")

    return {
        "N": N,
        "dual_obj": dual_obj,
        "target_4n_7": target_4n_7,
        "slack_to_4n_7": slack_to_4n_7,
        "le_4n_7": dual_obj <= target_4n_7,
        "nonzero_multipliers": nonzero_count,
    }
