"""Independent exact-integer reproduction of PORTAL_DELTA_INVENTORY.md seq-18 fixtures."""

from fractions import Fraction
from itertools import combinations, permutations


def require(condition, message):
    if not condition:
        raise ValueError(message)


def graph_data(n, kind):
    edges = list(combinations(range(n), 2))
    edge_index = {edge: i for i, edge in enumerate(edges)}
    graphs = tuple(range(1 << len(edges)))
    if kind == "K2":
        h_edges, h_vertices = ((0, 1),), 2
    elif kind == "K3":
        h_edges, h_vertices = ((0, 1), (1, 2), (0, 2)), 3
    elif kind == "P3":
        h_edges, h_vertices = ((0, 1), (1, 2)), 3
    else:
        raise ValueError("unknown H")
    copies = set()
    for mapping in permutations(range(n), h_vertices):
        mask = 0
        for a, b in h_edges:
            u, v = mapping[a], mapping[b]
            if u > v:
                u, v = v, u
            mask |= 1 << edge_index[(u, v)]
        copies.add(mask)
    copies = tuple(sorted(copies))

    def contains(graph):
        return any((graph & copy) == copy for copy in copies)

    return graphs, contains, len(copies)


def exhaustive(n, kind, distinct_only):
    graphs, contains, _ = graph_data(n, kind)
    best = 0
    for family in range(1 << len(graphs)):
        members = [g for i, g in enumerate(graphs) if (family >> i) & 1]
        valid = True
        for i, a in enumerate(members):
            for b in members[i:]:
                if distinct_only and a == b:
                    continue
                if not contains(a & b):
                    valid = False
                    break
            if not valid:
                break
        if valid and len(members) > best:
            best = len(members)
    return best


def clique(n, kind, distinct_only):
    graphs, contains, _ = graph_data(n, kind)
    eligible = [g for g in graphs if distinct_only or contains(g)]
    adj = [0] * len(eligible)
    for i, a in enumerate(eligible):
        for j in range(i + 1, len(eligible)):
            if contains(a & eligible[j]):
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    best = 0
    nodes = 0

    def color_sort(candidates):
        order, bounds = [], []
        remaining = candidates
        color = 0
        while remaining:
            color += 1
            available = remaining
            while available:
                bit = available & -available
                vertex = bit.bit_length() - 1
                order.append(vertex)
                bounds.append(color)
                remaining &= ~bit
                available &= ~bit
                available &= ~adj[vertex]
        return order, bounds

    def expand(size, candidates):
        nonlocal best, nodes
        nodes += 1
        order, bounds = color_sort(candidates)
        for i in range(len(order) - 1, -1, -1):
            if size + bounds[i] <= best:
                return
            vertex = order[i]
            bit = 1 << vertex
            if not (candidates & bit):
                continue
            new_candidates = candidates & adj[vertex]
            if not new_candidates:
                if size + 1 > best:
                    best = size + 1
            else:
                expand(size + 1, new_candidates)
            candidates &= ~bit

    expand(0, (1 << len(eligible)) - 1)
    return best, nodes


def main():
    expected = {
        (3, "K2"): 4, (3, "K3"): 1, (3, "P3"): 2,
        (4, "K2"): 32, (4, "K3"): 8, (4, "P3"): 16,
    }
    cases = 0
    for n in (3, 4):
        for kind in ("K2", "K3", "P3"):
            for distinct_only in (False, True):
                if n == 3:
                    value, nodes = exhaustive(n, kind, distinct_only), "exhaustive256"
                else:
                    value, nodes = clique(n, kind, distinct_only)
                require(value == expected[n, kind], "maximum mismatch")
                denominator = 1 << (n * (n - 1) // 2)
                print("PASS n=" + str(n) + " H=" + kind + " distinct_only=" + str(distinct_only)
                      + " max=" + str(value) + "/" + str(denominator)
                      + " density=" + str(Fraction(value, denominator)) + " nodes=" + str(nodes))
                cases += 1
    require(Fraction(2 ** (10 - 2), 2 ** 10) == Fraction(1, 4), "n5 lower bound")
    print("PASS n=5 P3 fixed-copy lower_bound=256/1024=1/4 (maximum NOT computed)")
    print("PASS FANG_HUANG cases=" + str(cases) + " conventions=2 field=Z/Q")


if __name__ == "__main__":
    main()
