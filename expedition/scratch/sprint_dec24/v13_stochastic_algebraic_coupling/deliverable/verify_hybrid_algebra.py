"""Exact verification harness for the coupling of stochastic matrices with algebraic invariants.

It builds genuine, tampered and malformed certificates, runs the checker on them, compares every
verdict with the tags named in advance, and tests the theorems by exhaustive search on small cases.
All numbers are integers or Fractions.

  python3 -I -B verify_hybrid_algebra.py            run and compare with the stored files
  python3 -I -B verify_hybrid_algebra.py --write    run and write receipt.json, certificates.json, Lean suite
  python3 -I -B verify_hybrid_algebra.py --parity   run the first form in three interpreter modes and compare
"""
import copy
import hashlib
import importlib.util
import itertools
import json
import subprocess
import sys
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
SUITE = HERE / "lean" / "HybridAlgebra" / "Suite"


def require(ok, why):
    if not ok:
        raise RuntimeError(why)


def load_checker():
    spec = importlib.util.spec_from_file_location("hybrid_algebra_cert_checker",
                                                  HERE / "hybrid_algebra_cert_checker.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


CK = load_checker()


# ------------------------------------------------------------------ small exact helpers
def enc(x):
    """Fractions as integers or strings in lowest terms, recursively."""
    if isinstance(x, F):
        return x.numerator if x.denominator == 1 else f"{x.numerator}/{x.denominator}"
    if isinstance(x, (list, tuple)):
        return [enc(v) for v in x]
    if isinstance(x, dict):
        return {k: enc(v) for k, v in x.items()}
    return x


def through(mu, m):
    out = [F(0)] * len(m[0])
    for p, row in zip(mu, m):
        for k, q in enumerate(row):
            out[k] += p * q
    return out


def product(a, b):
    return [through(row, b) for row in a]


def distance(mu, nu):
    return sum((max(a - b, F(0)) for a, b in zip(mu, nu)), F(0)) if sum(mu) == sum(nu) \
        else sum((abs(a - b) for a, b in zip(mu, nu)), F(0)) / 2


def coefficient(m):
    return max(distance(a, b) for a in m for b in m)


def point(n, i):
    return [F(int(k == i)) for k in range(n)]


def lazy(n, stay):
    """Stay with the given probability, otherwise jump uniformly."""
    return [[stay if i == j else (1 - stay) / (n - 1) for j in range(n)] for i in range(n)]


def funnel_matrix(images):
    return [point(len(images), j) for j in images]


# ------------------------------------------------------------------ certificate builders
def chain(channel, moves, word, mu, nu):
    n = len(channel)
    traces = []
    for law in (mu, nu):
        trace = []
        for a in word:
            law = through(law, [channel[moves[a][i] if moves else i] for i in range(n)])
            trace.append(law)
        traces.append(trace)
    a = coefficient(channel)
    ends = [(t or [start])[-1] for t, start in zip(traces, (mu, nu))]
    return enc({"kind": "chain", "n": n, "channel": channel, "moves": moves, "word": word, "mu": mu,
                "nu": nu, "mu_trace": traces[0], "nu_trace": traces[1], "alpha": a,
                "separation": distance(*ends), "bound": a ** len(word) * distance(mu, nu)})


def shield(channel, pairs, start):
    return enc({"kind": "shield", "n": len(channel), "channel": channel, "pairs": pairs, "start": start})


def power(channel, top):
    powers, m = [], channel
    for _ in range(top - 1):
        m = product(m, channel)
        powers.append(m)
    return enc({"kind": "power", "n": len(channel), "channel": channel, "powers": powers,
                "first": coefficient(channel), "last": coefficient(m)})


def split(free, overrides, guard, moves, word, start, mu, exact, guess, nb):
    s, law, fibers, laws, quiet = start, mu, [], [], True
    for a in word:
        quiet = quiet and guard[s] is None
        law = through(law, free if guard[s] is None else overrides[guard[s]])
        s = moves[a][s]
        fibers.append(s)
        laws.append(law)
    out = [F(0)] * nb
    for x, p in enumerate(law):
        out[guess[x] if exact[s] is None else exact[s]] += p
    return enc({"kind": "split", "nx": len(free), "ns": len(guard), "nb": nb, "free": free,
                "overrides": overrides, "guard": guard, "moves": moves, "word": word, "start": start,
                "mu": mu, "fiber_trace": fibers, "law_trace": laws, "quiet": quiet, "exact": exact,
                "guess": guess, "output": out})


def Zm(m):
    return {"type": "Z", "m": m}


S3 = {"type": "S3"}
S3_ALL = [list(p) for p in itertools.permutations(range(3))]


def right_moves(group, generators):
    """Right multiplication on the listed elements, as index maps."""
    g = CK.Group(group)
    elements = [tuple(p) for p in S3_ALL] if g.modulus is None else list(range(g.modulus))
    return [[elements.index(g.mul(e, g.read(a, "generator"))) for e in elements] for a in generators]


def holonomy(group, edges, walk):
    g = CK.Group(group)
    h = g.one
    for e, forward in walk:
        label = g.read(edges[e][2], "label")
        h = g.mul(h, label if forward else g.inv(label))
    return list(h) if g.modulus is None else h


def graph(vertices, edges):
    return {"vertices": vertices, "edges": edges}


def frustrated(group, vertices, edges, start, walk):
    return {"kind": "frustrated", "group": group, "graph": graph(vertices, edges), "start": start,
            "walk": walk, "holonomy": holonomy(group, edges, walk)}


def violation(group, edges, cost, phi):
    g = CK.Group(group)
    phi = [g.read(v, "phi") for v in phi]
    return sum((c for (u, v, w), c in zip(edges, cost)
                if g.mul(g.inv(phi[u]), phi[v]) != g.read(w, "label")), F(0))


def packing(group, vertices, edges, cost, rows, witness):
    return enc({"kind": "packing", "group": group, "graph": graph(vertices, edges), "cost": cost,
                "packing": rows, "floor": sum((F(r[0]) for r in rows), F(0)), "witness": witness,
                "minimum": violation(group, edges, cost, witness)})


def windmill(k, one, a):
    edges, rows = [], []
    for i in range(k):
        p, q = 2 * i + 1, 2 * i + 2
        edges += [[0, p, one], [p, q, one], [q, 0, a]]
        rows.append([F(1), 0, [[3 * i, True], [3 * i + 1, True], [3 * i + 2, True]]])
    return 2 * k + 1, edges, rows


def complete(n, label):
    return [[i, j, label] for i, j in itertools.combinations(range(n), 2)]


def triangles(n, weight):
    index = {p: e for e, p in enumerate(itertools.combinations(range(n), 2))}
    return [[weight, a, [[index[a, b], True], [index[b, c], True], [index[a, c], False]]]
            for a, b, c in itertools.combinations(range(n), 3)]


def fooling(task, pairs, value, messages):
    return {"kind": "fooling", "task": task, "pairs": pairs, "value": value, "size": len(pairs),
            "messages": messages}


def rows_cert(task, inputs, probes, messages):
    return {"kind": "rows", "task": task, "inputs": inputs, "probes": probes, "size": len(inputs),
            "messages": messages}


def partitions(xs):
    """All partitions of a list, blocks in order of first element."""
    if not xs:
        yield []
        return
    head, rest = xs[0], xs[1:]
    for p in partitions(rest):
        yield [[head]] + p
        for i in range(len(p)):
            yield [[head] + p[i]] + p[:i] + p[i + 1:]


def partition_rows(m, messages):
    """Vertices 0 and 1 are the terminals; one path per block; probes join 0 to a and b to 1."""
    middle = list(range(2, m + 2))
    inputs = [[[b[i], b[i + 1]] for b in p for i in range(len(b) - 1)] for p in partitions(middle)]
    probes = [[[0, a], [b, 1]] for a, b in itertools.combinations(middle, 2)]
    return rows_cert({"type": "connectivity", "n": m + 2, "s": 0, "t": 1}, inputs, probes, messages)


def star_pairs(k):
    """Alice joins 0 to the points of a set, Bob joins the complement to 1."""
    return [[[[0, i + 2] for i in range(k) if u >> i & 1], [[i + 2, 1] for i in range(k) if not u >> i & 1]]
            for u in range(2 ** k)]


def genuine():
    h, q = F(1, 2), F(1, 4)
    c = {}
    # contraction and erasure
    c["chain_parity"] = chain([[F(9, 10), F(1, 10)], [F(1, 10), F(9, 10)]], [], [0] * 6, point(2, 0), point(2, 1))
    c["chain_ring3"] = chain(lazy(3, F(4, 5)), right_moves(Zm(3), [1, 2]), [0, 1, 1, 0, 1], point(3, 0), point(3, 2))
    c["chain_perm6"] = chain(lazy(6, F(3, 4)), right_moves(S3, [[1, 0, 2], [0, 2, 1]]), [0, 1, 0, 1],
                             point(6, 0), point(6, 5))
    c["chain_skew"] = chain([[h, q, q], [F(1, 3), F(1, 3), F(1, 3)], [0, F(1, 5), F(4, 5)]], [], [0] * 4,
                            [F(2, 3), F(1, 3), F(0)], [F(0), F(1, 7), F(6, 7)])
    c["chain_reset"] = chain([[q, F(3, 4)], [q, F(3, 4)]], [], [0], point(2, 0), point(2, 1))
    # exact separation forever, and its failure at a later power
    cycle = funnel_matrix([1, 2, 0])
    c["shield_cycle"] = shield(cycle, [[i, j] for i in range(3) for j in range(3) if i != j], [0, 1])
    blocks = [[h, h, 0, 0], [F(1, 3), F(2, 3), 0, 0], [0, 0, F(1, 5), F(4, 5)], [0, 0, h, h]]
    cross = [[i, j] for i in range(4) for j in range(4) if (i < 2) != (j < 2)]
    c["shield_blocks"] = shield(blocks, cross, [1, 2])
    swap = [[0, 0, h, h], [0, 0, F(1, 9), F(8, 9)], [q, F(3, 4), 0, 0], [1, 0, 0, 0]]
    c["shield_swap"] = shield(swap, cross, [0, 3])
    c["power_late"] = power([[F(0), F(1), F(0)], [F(0), F(0), F(1)], [h, h, F(0)]], 3)
    c["power_funnel"] = power(funnel_matrix([0, 0, 1]), 2)
    # split stream
    bsc = [[F(4, 5), F(1, 5)], [F(3, 10), F(7, 10)]]
    walk3 = [[h, h, F(0)], [q, h, q], [F(0), h, h]]
    ring = right_moves(Zm(3), [1, 2])
    c["split_free"] = split(bsc, [], [None] * 3, ring, [0, 0, 1, 0, 1, 1], 0, [F(1), F(0)], [None] * 3, [0, 1], 2)
    c["split_answer"] = split(bsc, [], [None] * 3, ring, [0, 1, 0, 0, 0], 1, [F(1, 3), F(2, 3)], [2, 0, 1], [0, 2], 3)
    c["split_perm6"] = split(walk3, [], [None] * 6, right_moves(S3, [[1, 2, 0], [1, 0, 2]]), [0, 1, 1, 0], 0,
                             [F(0), F(1), F(0)], [0, 1, 1, 0, 0, 1], [0, 1, 1], 2)
    reset = [[F(1), F(0)], [F(1), F(0)]]
    c["split_guard_sleeps"] = split(bsc, [reset], [None, None, 0], right_moves(Zm(3), [1, 0]), [1, 0, 1], 0,
                                    [F(0), F(1)], [None, None, 1], [0, 1], 2)
    c["split_guard_fires"] = split(bsc, [reset], [None, 0, None], ring, [0, 0, 0, 0], 0, [F(0), F(1)],
                                   [None] * 3, [0, 1], 2)
    # consistent constraints
    square = [[0, 1, 1], [1, 2, 0], [2, 3, 1], [0, 3, 0]]
    c["potential_signs"] = {"kind": "potential", "group": Zm(2), "graph": graph(4, square), "potential": [0, 1, 1, 0]}
    offs = [0, 3, 1, 4]
    c["potential_offsets"] = {"kind": "potential", "group": Zm(5), "potential": offs, "graph": graph(
        4, [[i, j, (offs[j] - offs[i]) % 5] for i, j in itertools.combinations(range(4), 2)])}
    g = CK.Group(S3)
    phi = [[1, 0, 2], [1, 2, 0], [0, 2, 1], [2, 0, 1]]
    c["potential_perms"] = {"kind": "potential", "group": S3, "potential": phi, "graph": graph(
        4, [[i, j, list(g.mul(g.inv(tuple(phi[i])), tuple(phi[j])))]
            for i, j in [(0, 1), (1, 2), (3, 2), (3, 0), (0, 2)]])}
    # contradictions
    c["frustrated_triangle"] = frustrated(Zm(2), 3, [[0, 1, 1], [1, 2, 1], [0, 2, 1]], 0,
                                          [[0, True], [1, True], [2, False]])
    c["frustrated_offsets"] = frustrated(Zm(7), 5, [[0, 1, 3], [1, 2, 5], [3, 2, 2], [3, 4, 6], [4, 0, 1]], 0,
                                         [[0, True], [1, True], [2, False], [3, True], [4, True]])
    c["frustrated_commutator"] = frustrated(S3, 1, [[0, 0, [0, 2, 1]], [0, 0, [1, 0, 2]]], 0,
                                            [[0, True], [1, True], [0, False], [1, False]])
    c["frustrated_perms"] = frustrated(S3, 4, [[0, 1, [1, 2, 0]], [2, 1, [1, 0, 2]], [2, 3, [0, 2, 1]],
                                               [3, 0, [1, 2, 0]]], 2, [[2, True], [3, True], [0, True], [1, False]])
    # packings
    n, edges, rows = windmill(3, 0, 1)
    c["packing_windmill3"] = packing(Zm(2), n, edges, [F(1)] * 9, rows, [0] * n)
    n, edges, rows = windmill(4, [0, 1, 2], [1, 2, 0])
    c["packing_windmill4_perms"] = packing(S3, n, edges, [F(1)] * 12, rows, [[0, 1, 2]] * n)
    c["packing_odd_k4"] = packing(Zm(2), 4, complete(4, 1), [F(1)] * 6, triangles(4, h), [0, 0, 1, 1])
    c["packing_odd_k5"] = packing(Zm(2), 5, complete(5, 1), [F(1)] * 10, triangles(5, F(1, 3)), [0, 0, 1, 1, 1])
    c["packing_costs"] = packing(Zm(3), 4, [[0, 1, 1], [1, 2, 1], [2, 0, 0], [2, 3, 2], [3, 0, 0]],
                                 [F(5, 2), F(3), F(2, 3), F(7, 4), F(3, 5)],
                                 [[F(2, 3), 0, [[0, True], [1, True], [2, True]]],
                                  [F(3, 5), 0, [[0, True], [1, True], [3, True], [4, True]]]], [0, 1, 2, 1])
    # interfaces
    c["fooling_equality"] = fooling({"type": "equality", "k": 3}, [[u, u] for u in range(8)], True, 7)
    c["fooling_disjointness"] = fooling({"type": "disjointness", "k": 3}, [[u, 7 - u] for u in range(8)], True, 7)
    c["fooling_disjointness16"] = fooling({"type": "disjointness", "k": 4}, [[u, 15 - u] for u in range(16)], True, 15)
    c["fooling_connectivity"] = fooling({"type": "connectivity", "n": 5, "s": 0, "t": 1}, star_pairs(3), False, 7)
    c["fooling_order"] = fooling({"type": "table", "rows": [[int(i <= j) for j in range(5)] for i in range(5)]},
                                 [[i, i] for i in range(5)], 1, 4)
    c["rows_ring5"] = rows_cert({"type": "product", "group": Zm(5)}, list(range(5)), [0], 4)
    c["rows_perm6"] = rows_cert({"type": "product", "group": S3}, S3_ALL, [[0, 1, 2]], 5)
    c["rows_partitions3"] = partition_rows(3, 4)
    c["rows_partitions4"] = partition_rows(4, 14)
    # four different rows over two columns: a fooling set needs different columns, so it has at most two pairs
    c["rows_beyond_fooling"] = rows_cert({"type": "table", "rows": [[0, 0], [0, 1], [1, 0], [1, 1]]},
                                         [0, 1, 2, 3], [0, 1], 3)
    return c


# ------------------------------------------------------------------ tampering
def edit(cert, *changes):
    """Copy a certificate and replace the entries at the given paths."""
    cert = copy.deepcopy(cert)
    for *path, last, value in changes:
        node = cert
        for key in path:
            node = node[key]
        require(canonical(node[last]) != canonical(value), f"edit at {path + [last]} changes nothing")
        node[last] = value
    return cert


def tampered(g):
    """(name, certificate, tags predicted by hand)."""
    t = []

    def add(base, suffix, tags, *changes):
        t.append((f"{base}__{suffix}", edit(g[base], *changes), tags.split()))

    add("chain_parity", "alpha_low", "ALPHA_MISMATCH BOUND_MISMATCH", ("alpha", "7/10"))
    add("chain_parity", "alpha_one", "ALPHA_MISMATCH NOT_CONTRACTIVE BOUND_MISMATCH", ("alpha", 1))
    add("chain_parity", "claims_no_decay", "SEPARATION_MISMATCH", ("separation", 1))
    add("chain_parity", "bound_low", "BOUND_MISMATCH", ("bound", "1/5"))
    add("chain_parity", "leaky_row", "NOT_STOCHASTIC ALPHA_MISMATCH TRACE_STEP",
        ("channel", 0, 0, "4/5"))
    add("chain_parity", "trace_nudged", "TRACE_STEP", ("mu_trace", 2, 0, "3/4"))
    add("chain_parity", "trace_short", "TRACE_STEP SEPARATION_MISMATCH",
        ("nu_trace", g["chain_parity"]["nu_trace"][:-1]))
    add("chain_ring3", "start_not_law", "NOT_DISTRIBUTION TRACE_STEP BOUND_MISMATCH", ("mu", 0, 2))
    add("chain_ring3", "letter_swapped", "TRACE_STEP", ("word", 2, 0))
    add("chain_perm6", "negative_entry", "NOT_STOCHASTIC ALPHA_MISMATCH TRACE_STEP",
        ("channel", 1, 0, "-1/20"), ("channel", 1, 2, "3/20"))
    add("chain_reset", "claims_memory", "SEPARATION_MISMATCH", ("separation", "1/2"))
    t.append(("chain_identity__claims_contraction",
              edit(chain(funnel_matrix([0, 1]), [], [0, 0], point(2, 0), point(2, 1)),
                   ("alpha", "1/2"), ("bound", "1/4")), ["ALPHA_MISMATCH"]))
    add("shield_cycle", "contains_diagonal", "SHIELD_DIAGONAL SHIELD_OPEN", ("pairs", 1, [0, 0]))
    add("shield_cycle", "pair_dropped", "SHIELD_OPEN", ("pairs", g["shield_cycle"]["pairs"][:-1]))
    add("shield_blocks", "leak_between_blocks", "SHIELD_OPEN",
        ("channel", 0, ["1/2", "1/4", "1/4", 0]))
    add("shield_blocks", "start_same_block", "START_OUTSIDE_SHIELD", ("start", [0, 1]))
    add("shield_swap", "row_too_heavy", "NOT_STOCHASTIC", ("channel", 3, 0, 2))
    add("power_late", "wrong_square", "TRACE_STEP", ("powers", 0, 1, ["1/2", "1/4", "1/4"]))
    add("power_late", "too_few_steps", "ALPHA_MISMATCH", ("powers", g["power_late"]["powers"][:1]))
    t.append(("power_late__stops_at_two", edit(g["power_late"], ("powers", g["power_late"]["powers"][:1]),
                                               ("last", 1)), ["NOT_CONTRACTIVE"]))
    add("power_funnel", "first_misread", "ALPHA_MISMATCH", ("first", "1/2"))
    add("power_funnel", "rows_not_laws", "NOT_STOCHASTIC TRACE_STEP ALPHA_MISMATCH", ("channel", 2, [0, 0, 0]))
    add("split_free", "fiber_drift", "FIBER_STEP", ("fiber_trace", 3, 1))
    add("split_free", "law_bent", "LAW_STEP", ("law_trace", 1, ["1/2", "1/2"]))
    add("split_free", "output_invented", "OUTPUT_MISMATCH", ("output", [1, 0]))
    add("split_free", "bad_start_law", "NOT_DISTRIBUTION LAW_STEP", ("mu", [1, 1]))
    add("split_answer", "answer_blurred", "OUTPUT_MISMATCH", ("output", ["9/10", "1/10", 0]))
    add("split_answer", "table_rewired", "OUTPUT_MISMATCH", ("exact", [2, 1, 1]))
    add("split_perm6", "order_swapped", "FIBER_STEP OUTPUT_MISMATCH",
        ("word", [1, 0, 1, 1]))
    add("split_guard_sleeps", "guard_wakes", "LAW_STEP GUARD_FIRED",
        ("guard", [None, 0, None]))
    add("split_guard_fires", "claims_quiet", "GUARD_FIRED", ("quiet", True))
    add("split_guard_fires", "override_leaks", "NOT_STOCHASTIC LAW_STEP", ("overrides", 0, 1, [0, 0]))
    free = split([[F(4, 5), F(1, 5)], [F(3, 10), F(7, 10)]], [], [None] * 3, right_moves(Zm(3), [1, 2]),
                 [0, 0, 0, 0], 0, [F(0), F(1)], [None] * 3, [0, 1], 2)
    t.append(("split_guard_fires__hides_interference",
              edit(g["split_guard_fires"], ("law_trace", free["law_trace"]), ("output", free["output"]),
                   ("quiet", True)), ["LAW_STEP", "GUARD_FIRED"]))
    add("potential_signs", "vertex_flipped", "EDGE_VIOLATED", ("potential", 2, 0))
    add("potential_offsets", "label_shifted", "EDGE_VIOLATED", ("graph", "edges", 4, 2, 2))
    add("potential_perms", "wrong_side", "EDGE_VIOLATED", ("potential", [[1, 2, 0]] + g["potential_perms"]["potential"][1:]))
    t.append(("potential_odd_triangle__claimed_consistent",
              {"kind": "potential", "group": Zm(2), "graph": g["frustrated_triangle"]["graph"],
               "potential": [0, 1, 0]}, ["EDGE_VIOLATED"]))
    add("frustrated_triangle", "wrong_direction", "WALK_BROKEN", ("walk", 2, [2, True]))
    add("frustrated_triangle", "left_open", "WALK_OPEN HOLONOMY_MISMATCH HOLONOMY_TRIVIAL",
        ("walk", [[0, True], [1, True]]))
    add("frustrated_triangle", "label_repaired", "HOLONOMY_MISMATCH HOLONOMY_TRIVIAL", ("graph", "edges", 0, 2, 0))
    add("frustrated_triangle", "empty_walk", "HOLONOMY_MISMATCH HOLONOMY_TRIVIAL", ("walk", []))
    add("frustrated_offsets", "residue_misread", "HOLONOMY_MISMATCH", ("holonomy", 4))
    add("frustrated_commutator", "order_ignored", "HOLONOMY_MISMATCH HOLONOMY_TRIVIAL",
        ("walk", [[0, True], [0, False], [1, True], [1, False]]))
    add("frustrated_perms", "opposite_rotation", "HOLONOMY_MISMATCH",
        ("holonomy", [2, 1, 0]))
    add("packing_windmill3", "blade_counted_twice", "EDGE_OVERLOADED FLOOR_MISMATCH",
        ("packing", 1, g["packing_windmill3"]["packing"][0]), ("floor", 4))
    add("packing_windmill3", "floor_inflated", "FLOOR_MISMATCH", ("floor", 5))
    add("packing_windmill3", "witness_worse", "WITNESS_MISMATCH", ("witness", 1, 1))
    add("packing_windmill3", "blade_missing", "FLOOR_MISMATCH",
        ("packing", g["packing_windmill3"]["packing"][:2]))
    t.append(("packing_windmill3__floor_too_low",
              edit(g["packing_windmill3"], ("packing", g["packing_windmill3"]["packing"][:2]), ("floor", 2)),
              ["NOT_OPTIMAL"]))
    add("packing_windmill4_perms", "trivial_blade", "HOLONOMY_TRIVIAL WITNESS_MISMATCH",
        ("graph", "edges", 2, 2, [0, 1, 2]))
    add("packing_odd_k4", "negative_weight", "WEIGHT_NEGATIVE EDGE_OVERLOADED",
        ("packing", 0, 0, "-1/2"), ("packing", 1, 0, "3/2"))
    add("packing_odd_k4", "path_not_cycle", "WALK_OPEN HOLONOMY_TRIVIAL",
        ("packing", 0, 2, [[0, True], [3, True]]))
    add("packing_odd_k4", "jump", "WALK_BROKEN EDGE_OVERLOADED", ("packing", 0, 2, [[0, True], [5, True], [1, False]]))
    add("packing_odd_k5", "too_optimistic", "EDGE_OVERLOADED FLOOR_MISMATCH", ("packing", 0, 0, "1/2"))
    # fractional costs switch off the rounding step
    add("packing_odd_k5", "rounding_abused", "WITNESS_MISMATCH NOT_OPTIMAL", ("cost", 0, "3/2"))
    add("packing_costs", "cost_cut", "EDGE_OVERLOADED WITNESS_MISMATCH", ("cost", 2, "1/3"))
    add("fooling_equality", "duplicate_input", "CROSS_OPEN", ("pairs", 3, [2, 2]))
    add("fooling_equality", "off_diagonal", "DIAGONAL_WRONG", ("pairs", 3, [3, 4]))
    add("fooling_equality", "outside_range", "INPUT_RANGE", ("pairs", 7, [8, 8]))
    add("fooling_equality", "enough_messages", "MESSAGES_SUFFICE", ("messages", 8))
    add("fooling_disjointness", "size_inflated", "SIZE_MISMATCH", ("size", 9))
    add("fooling_disjointness", "sets_meet", "DIAGONAL_WRONG", ("pairs", 5, [5, 3]))
    add("fooling_connectivity", "shortcut", "DIAGONAL_WRONG", ("pairs", 2, 1, [[2, 1], [3, 1], [4, 1]]))
    add("fooling_connectivity", "not_fooling", "CROSS_OPEN", ("pairs", 7, 1, [[0, 2]]), ("pairs", 6, 1, []))
    add("fooling_order", "row_repeated", "CROSS_OPEN", ("task", "rows", 1, [1, 1, 1, 1, 1]))
    add("rows_ring5", "same_residue", "ROWS_EQUAL", ("inputs", 4, 0))
    add("rows_ring5", "no_probe", "ROWS_EQUAL", ("probes", []))
    add("rows_perm6", "enough_messages", "MESSAGES_SUFFICE", ("messages", 6))
    add("rows_partitions3", "same_components", "ROWS_EQUAL", ("inputs", 1, [[4, 2], [2, 3]]))
    add("rows_partitions4", "undercounted", "SIZE_MISMATCH MESSAGES_SUFFICE", ("size", 14))
    return t


def malformed(g):
    """(name, JSON text or object, start of the reason)."""
    chain0, pot, frus = g["chain_parity"], g["potential_perms"], g["frustrated_triangle"]
    dump = json.dumps
    missing = {k: v for k, v in chain0.items() if k != "nu"}
    return [
        ("not_an_object", "[1, 2]", "certificate: expected an object"),
        ("unknown_kind", dump({"kind": "oracle"}), "certificate: unknown kind"),
        ("kind_missing", "{}", "certificate: unknown kind"),
        ("not_json", "{\"kind\": ", "json: JSONDecodeError"),
        ("floating_point", dump(chain0).replace('"4/5"', "0.8"), "json: 0.8 is not exact"),
        ("exponent", dump(chain0).replace('"4/5"', "8e-1"), "json: 8e-1 is not exact"),
        ("not_a_number", dump(chain0).replace('"4/5"', "NaN"), "json: NaN is not exact"),
        ("repeated_key", dump(frus)[:-1] + ', "holonomy": 0}', "json: repeated key"),
        ("too_deep", "[" * 200000, "json: RecursionError"),
        ("missing_field", dump(missing), "chain: missing or unknown field 'nu'"),
        ("extra_field", dump({**chain0, "note": 1}), "chain: missing or unknown field 'note'"),
        ("zero_denominator", dump(edit(chain0, ("alpha", "4/0"))), "alpha: not a fraction"),
        ("not_lowest_terms", dump(edit(chain0, ("alpha", "8/10"))), "alpha: fraction not in lowest terms"),
        ("padded_number", dump(edit(chain0, ("alpha", " 4/5"))), "alpha: not a fraction"),
        ("foreign_digits", dump(edit(chain0, ("alpha", "\u0664/5"))), "alpha: not a fraction"),
        ("boolean_as_number", dump(edit(chain0, ("mu", 0, True), ("mu", 1, False))), "mu: expected an integer or"),
        ("ragged_matrix", dump(edit(chain0, ("channel", 0, [1]))), "channel: expected 2 entries, got 1"),
        ("unknown_letter", dump(edit(chain0, ("word", 0, 1))), "word: 1 is out of range"),
        ("no_states", dump(edit(chain0, ("n", 0))), "n: must be positive"),
        ("too_many_states", dump(edit(chain0, ("n", 10 ** 9))), "n: 1000000000 is out of range"),
        ("not_a_permutation", dump(edit(pot, ("potential", 0, [0, 0, 1]))), "potential: not a permutation"),
        ("label_outside_group", dump(edit(frus, ("holonomy", 2))), "holonomy: 2 is out of range"),
        ("unknown_group", dump(edit(frus, ("group", {"type": "D4"}))), "group: unknown group"),
        ("no_such_edge", dump(edit(frus, ("walk", 0, [3, True]))), "walk: 3 is out of range"),
        ("direction_as_number", dump(edit(frus, ("walk", 0, [0, 1]))), "walk: expected true or false"),
        ("no_such_vertex", dump(edit(frus, ("graph", "edges", 0, 1, 3))), "edges: 3 is out of range"),
        ("missing_override", dump(edit(g["split_guard_fires"], ("overrides", []))), "guard: 0 is out of range"),
        ("negative_messages", dump(edit(g["fooling_equality"], ("messages", -1))), "messages: -1 is out of range"),
        ("vertex_outside_graph", dump(edit(g["rows_partitions3"], ("probes", 0, [[0, 9]]))), "input: 9 is out of range"),
    ]


def verdict_text(text):
    """What the checker says about a piece of JSON text."""
    try:
        tags = CK.check(CK.load(text))
    except CK.Malformed as e:
        return "malformed", str(e)
    return ("rejected", tags) if tags else ("accepted", [])


# ------------------------------------------------------------------ exhaustive and random tests
class Stream:
    """Deterministic pseudo-random integers."""

    def __init__(self, seed):
        self.x = seed

    def below(self, n):
        self.x = (self.x * 6364136223846793005 + 1442695040888963407) % 2 ** 64
        return (self.x >> 33) % n

    def law(self, n):
        while True:
            w = [self.below(8) for _ in range(n)]
            if sum(w):
                return [F(a, sum(w)) for a in w]


def test_contraction():
    r, count, equal = Stream(1), 0, 0
    for n in (2, 3, 4, 5):
        for _ in range(40):
            p, q = ([r.law(n) for _ in range(n)] for _ in range(2))
            a = coefficient(p)
            require(0 <= a <= 1, "coefficient out of range")
            require(coefficient(product(p, q)) <= a * coefficient(q), "coefficient not submultiplicative")
            require(max(distance(through(point(n, i), p), through(point(n, j), p))
                        for i in range(n) for j in range(n)) == a, "coefficient not attained by point masses")
            mu, nu = r.law(n), r.law(n)
            d0, x, y = distance(mu, nu), mu, nu
            for steps in range(1, 6):
                x, y = through(x, p), through(y, p)
                d = distance(x, y)
                require(d <= a ** steps * d0, "contraction fails")
                best = min(1 - sum(x[i] for i in s) + sum(y[i] for i in s)
                           for k in range(n + 1) for s in itertools.combinations(range(n), k))
                require(best == 1 - d, "best readout differs from 1 - tv")
                equal += d == a ** steps * d0
                count += 1
    return {"laws_compared": count, "equality_cases": equal}


def test_supports(n):
    """All zero patterns of n-state matrices: when do all pairs of rows first overlap?"""
    full, limit = range(n), n * (n - 1) // 2
    histogram, forever = {}, 0
    pairs = [(i, j) for i in full for j in full if i < j]
    for rows in itertools.product(range(1, 2 ** n), repeat=n):
        apart, level = set(pairs), 0
        succ = {(i, j): [(min(k, l), max(k, l)) for k in full if rows[i] >> k & 1 for l in full if rows[j] >> l & 1]
                if not rows[i] & rows[j] else None for i, j in pairs}
        while True:
            keep = {p for p in apart if succ[p] is not None and all(q in apart for q in succ[p])}
            if keep == apart:
                break
            apart, level = keep, level + 1
        require(level <= limit, "horizon exceeded")
        if apart:
            forever += 1     # `apart` is a shield
        else:
            histogram[level] = histogram.get(level, 0) + 1
    return {"patterns": (2 ** n - 1) ** n, "separated_forever": forever,
            "first_overlap_depth": {str(k): histogram[k] for k in sorted(histogram)}, "horizon": limit}


def test_split(certs):
    """Joint law on X x S by the full product matrix, against the claimed factorised law."""
    entries = 0
    for c in certs:
        nx, ns = c["nx"], c["ns"]
        num = lambda v: CK.rational(v, "test")
        free = [[num(v) for v in row] for row in c["free"]]
        over = [[[num(v) for v in row] for row in m] for m in c["overrides"]]
        joint = {(x, s): num(c["mu"][x]) * (s == c["start"]) for x in range(nx) for s in range(ns)}
        plain = [num(v) for v in c["mu"]]
        for t, a in enumerate(c["word"]):
            new = dict.fromkeys(joint, F(0))
            for (x, s), p in joint.items():
                m = free if c["guard"][s] is None else over[c["guard"][s]]
                for y in range(nx):
                    new[y, c["moves"][a][s]] += p * m[x][y]
            joint, plain = new, through(plain, free)
            for (x, s), p in joint.items():
                require(p == num(c["law_trace"][t][x]) * (s == c["fiber_trace"][t]), "joint law differs")
                entries += 1
        marginal = [sum(joint[x, s] for s in range(ns)) for x in range(nx)]
        require((marginal == plain) or not c["quiet"], "interference although the guard is quiet")
    return {"joint_entries": entries}


def solve(group, vertices, edges):
    """A potential from a breadth-first forest, or a frustrated fundamental cycle."""
    g = CK.Group(group)
    label = [g.read(w, "label") for _, _, w in edges]
    phi, path = [None] * vertices, [None] * vertices
    for r in range(vertices):
        if phi[r] is not None:
            continue
        phi[r], path[r], queue = g.one, [], [r]
        for u in queue:
            for e, (a, b, _) in enumerate(edges):
                for x, y, forward in ((a, b, True), (b, a, False)):
                    if x == u and phi[y] is None:
                        phi[y] = g.mul(phi[u], label[e] if forward else g.inv(label[e]))
                        path[y] = path[u] + [[e, forward]]
                        queue.append(y)
    out = (lambda x: list(x)) if g.modulus is None else (lambda x: x)
    for e, (a, b, _) in enumerate(edges):
        if g.mul(g.inv(phi[a]), phi[b]) != label[e]:
            # leave out what the two root paths share: the result is a simple cycle
            shared = 0
            while shared < min(len(path[a]), len(path[b])) and path[a][shared] == path[b][shared]:
                shared += 1
            out_, back = path[a][shared:], path[b][shared:]
            walk = out_ + [[e, True]] + [[d, not fwd] for d, fwd in reversed(back)]
            root = a
            for d, fwd in reversed(out_):
                root = edges[d][0] if fwd else edges[d][1]
            return frustrated(group, vertices, edges, root, walk)
    return {"kind": "potential", "group": group, "graph": graph(vertices, edges), "potential": [out(x) for x in phi]}


def test_dichotomy(group, vertices, ends):
    """Every labelling of one graph: the solver's certificate against brute force over potentials."""
    g = CK.Group(group)
    elements = list(range(g.modulus)) if g.modulus else [tuple(p) for p in S3_ALL]
    out = (lambda x: x) if g.modulus else list
    counts = {"labellings": 0, "satisfiable": 0, "contradictory": 0, "longest_witness": 0}
    differences = {(a, b): g.mul(g.inv(a), b) for a in elements for b in elements}
    options = [[differences[p[u], p[v]] for u, v in ends]
               for p in itertools.product(elements, repeat=vertices) if p[0] == g.one]
    solvable = {tuple(o) for o in options}
    for labels in itertools.product(elements, repeat=len(ends)):
        c = solve(group, vertices, [[u, v, out(w)] for (u, v), w in zip(ends, labels)])
        require(CK.check(c) == [], "solver certificate refused")
        good = c["kind"] == "potential"
        require(good == (labels in solvable), "certificate disagrees with brute force")
        counts["labellings"] += 1
        counts["satisfiable" if good else "contradictory"] += 1
        if not good:
            require(len(c["walk"]) <= vertices, "witness too long")
            counts["longest_witness"] = max(counts["longest_witness"], len(c["walk"]))
    return counts


def test_packing_gap():
    """Signed graphs on four and five vertices: disjoint packings against true minimum violation."""
    ends = list(itertools.combinations(range(4), 2))
    index = {frozenset(p): e for e, p in enumerate(ends)}
    cycles = [frozenset(index[frozenset((c[i], c[(i + 1) % len(c)]))] for i in range(len(c)))
              for k in (3, 4) for c in itertools.permutations(range(4), k)]
    cycles = sorted(set(cycles), key=sorted)
    tight = gap = 0
    for signs in itertools.product((0, 1), repeat=6):
        least = min(sum((p[u] ^ p[v]) != s for (u, v), s in zip(ends, signs))
                    for p in itertools.product((0, 1), repeat=4))
        odd = [c for c in cycles if sum(signs[e] for e in c) % 2]
        disjoint = max((k for k in range(3) for f in itertools.combinations(odd, k)
                        if sum(map(len, f)) == len(frozenset().union(*f))), default=0)
        require(disjoint <= least, "packing exceeds the minimum")
        tight, gap = tight + (disjoint == least), gap + (disjoint < least)
        if disjoint < least:
            require((disjoint, least) == (1, 2), "unexpected gap")
    five = min(sum(p[u] == p[v] for u, v in itertools.combinations(range(5), 2))
               for p in itertools.product((0, 1), repeat=5))
    return {"signed_k4": 64, "disjoint_packing_tight": tight, "disjoint_packing_short_by_one": gap,
            "odd_k5_minimum": five}


def test_interfaces():
    """Smallest exact one-way alphabet by trying every encoder, against the number of distinct rows."""
    def smallest(table):
        n = len(table)
        for m in range(1, n + 1):
            for enc_ in itertools.product(range(m), repeat=n):
                if all(table[i] == table[j] for i in range(n) for j in range(i) if enc_[i] == enc_[j]):
                    return m
        return n
    tables = 0
    for bits in itertools.product((0, 1), repeat=9):
        table = [bits[0:3], bits[3:6], bits[6:9]]
        require(smallest(table) == len(set(table)), "alphabet differs from distinct rows")
        tables += 1
    named = {}
    for name, n, fn in (("equality_2_bits", 4, lambda u, v: u == v),
                        ("disjointness_2_points", 4, lambda u, v: u & v == 0),
                        ("connectivity_2_middle", 4,
                         lambda u, v: CK.connected(0, 1, [(0, i + 2) for i in range(2) if u >> i & 1]
                                                   + [(i + 2, 1) for i in range(2) if v >> i & 1]))):
        named[name] = smallest([tuple(fn(u, v) for v in range(n)) for u in range(n)])
    bell = {}
    for m in (3, 4, 5):
        c = partition_rows(m, 0)
        bell[str(m)] = c["size"]
        require(CK.check(edit(c, ("messages", c["size"] - 1))) == [], "partition rows not distinct")
    return {"tables_3x3": tables, "smallest_alphabet": named, "partitions_by_middle_vertices": bell}


def leaves(node, path=()):
    if isinstance(node, dict):
        for k in node:
            yield from leaves(node[k], path + (k,))
    elif isinstance(node, list):
        for i, v in enumerate(node):
            yield from leaves(v, path + (i,))
    else:
        yield path, node


def holds(c):
    """Truth of an accepted claim, decided without the checker. None when the search is too large."""
    num = lambda x: F(x)
    k = c["kind"]
    if k == "chain":
        m = [[num(v) for v in r] for r in c["channel"]]
        return c == chain(m, c["moves"], c["word"], [num(v) for v in c["mu"]], [num(v) for v in c["nu"]])
    if k == "power":
        return c == power([[num(v) for v in r] for r in c["channel"]], len(c["powers"]) + 1)
    if k == "split":
        free = [[num(v) for v in r] for r in c["free"]]
        over = [[[num(v) for v in r] for r in m] for m in c["overrides"]]
        again = split(free, over, c["guard"], c["moves"], c["word"], c["start"], [num(v) for v in c["mu"]],
                      c["exact"], c["guess"], c["nb"])
        return (again["quiet"] or not c["quiet"]) and {**again, "quiet": 0} == {**c, "quiet": 0}
    if k == "shield":
        # supports of the two start states, followed until the pair of supports repeats
        succ = [{j for j, v in enumerate(r) if num(v) > 0} for r in c["channel"]]
        a, b = ({i} for i in c["start"])
        seen = set()
        while (frozenset(a), frozenset(b)) not in seen:
            seen.add((frozenset(a), frozenset(b)))
            if a & b:
                return False
            a, b = (set().union(*(succ[i] for i in x)) for x in (a, b))
        return True
    if k in ("potential", "frustrated", "packing"):
        g = CK.Group(c["group"])
        elements = list(range(g.modulus)) if g.modulus else S3_ALL
        n, edges = c["graph"]["vertices"], c["graph"]["edges"]
        cost = [num(v) for v in c["cost"]] if k == "packing" else [F(1)] * len(edges)
        if k == "potential":
            return violation(c["group"], edges, cost, c["potential"]) == 0
        if len(elements) ** (n - 1) > 2500:
            return None
        least = min(violation(c["group"], edges, cost, (elements[0], *rest))
                    for rest in itertools.product(elements, repeat=n - 1))
        return least > 0 if k == "frustrated" else least == num(c["minimum"])
    task = CK.Task(c["task"])
    if k == "rows":
        probes = [task.right(v) for v in c["probes"]]
        return len({tuple(task.fn(task.left(u), v) for v in probes) for u in c["inputs"]}) > c["messages"]
    left, right = [task.left(u) for u, _ in c["pairs"]], [task.right(v) for _, v in c["pairs"]]
    return len({tuple(task.fn(u, v) for v in right) for u in left}) > c["messages"]


def test_mutations(g):
    """Change one leaf at a time. Whatever still passes must state something true."""
    counts = {"mutants": 0, "accepted": 0, "rejected": 0, "malformed": 0, "accepted_and_confirmed": 0,
              "accepted_too_large_to_search": 0}
    for name in sorted(g):
        c = g[name]
        for path, old in leaves(c):
            if type(old) is bool:
                values = [not old]
            elif type(old) is int:
                values = [old + 1, old - 1]
            elif old is None:
                values = [0]
            elif "/" in old:
                p, q = map(int, old.split("/"))
                values = [enc(F(p + 1, q)), enc(F(p, q + 1)), enc(F(-p, q))]
            else:
                values = [old + "x"]
            for v in values:
                mutant = edit(c, (*path, v))
                status, _ = verdict_text(json.dumps(mutant))
                counts["mutants"] += 1
                counts[status] += 1
                if status == "accepted":
                    truth = holds(mutant)
                    require(truth is not False, f"{name}: false claim accepted after changing {path}")
                    counts["accepted_and_confirmed" if truth else "accepted_too_large_to_search"] += 1
    return counts


# ------------------------------------------------------------------ Lean suite
def camel(tag):
    head, *tail = tag.lower().split("_")
    return "." + head + "".join(w.capitalize() for w in tail)


def lrat(x):
    x = str(x)
    if x.startswith("-"):
        return "-(" + x[1:] + ")" if "/" in x else "(" + x + ")"
    return x


def llist(xs, f=str):
    return "[" + ", ".join(f(x) for x in xs) + "]"


def lvec(xs, f=str):
    return "#v" + llist(xs, f)


def lmat(m):
    return lvec(m, lambda r: lvec(r, lrat))


def lopt(x):
    return "none" if x is None else f"some {x}"


def lbool(x):
    return "true" if x else "false"


def lpair(p, f=str, h=str):
    return f"({f(p[0])}, {h(p[1])})"


def lgroup(group):
    if group["type"] == "S3":
        return "S3", lambda p: ".p" + "".join(map(str, p))
    return f"(Z {group['m']})", lambda a: f"(z {group['m']} {a})"


def lwalk(w):
    return llist(w, lambda s: lpair(s, str, lbool))


def ltask(t):
    """Lean term, input types, answer type, printers for inputs and answers."""
    kind = t["type"]
    if kind in ("equality", "disjointness"):
        return f"({'eqTask' if kind == 'equality' else 'disjTask'} {t['k']})", "Nat Nat", "Bool", str, lbool
    if kind == "connectivity":
        e = f"(List (Fin {t['n']} × Fin {t['n']}))"
        return (f"(reachTask {t['n']} {t['s']} {t['t']})", f"{e} {e}", "Bool",
                lambda u: llist(u, lpair), lbool)
    if kind == "product":
        ty, pr = lgroup(t["group"])
        return f"(productTask {ty})", f"{ty} {ty}", ty, pr, pr
    rows = t["rows"]
    return (f"(tableTask {lvec(rows, lvec)})", f"(Fin {len(rows)}) (Fin {len(rows[0])})", "Nat", str, str)


def lean_cert(name, c, tags):
    """Definition, verdict and, for an accepted certificate, the theorem it proves."""
    k = c["kind"]
    task, claim, proof = "", f"{name}.Claim", f"{name}.sound {name}_verdict"
    graph_ = None
    if "graph" in c:
        ty, pr = lgroup(c["group"])
        gr = c["graph"]
        sizes = f"{gr['vertices']} {len(gr['edges'])} {ty}"
        graph_ = "⟨" + lvec(gr["edges"], lambda e: f"({e[0]}, {e[1]}, {pr(e[2])})") + "⟩"
    if k == "chain":
        head = f"ChainCert {c['n']}"
        body = [lmat(c["channel"]), llist(c["moves"], lvec), llist(c["word"]), lvec(c["mu"], lrat),
                lvec(c["nu"], lrat), llist(c["mu_trace"], lambda v: lvec(v, lrat)),
                llist(c["nu_trace"], lambda v: lvec(v, lrat)), lrat(c["alpha"]), lrat(c["separation"]), lrat(c["bound"])]
    elif k == "shield":
        head, body = f"ShieldCert {c['n']}", [lmat(c["channel"]), llist(c["pairs"], lpair), lpair(c["start"])]
    elif k == "power":
        head = f"PowerCert {c['n']}"
        body = [lmat(c["channel"]), llist(c["powers"], lmat), lrat(c["first"]), lrat(c["last"])]
    elif k == "split":
        head = f"SplitCert {c['nx']} {c['ns']} {c['nb']}"
        body = [lmat(c["free"]), llist(c["overrides"], lmat), lvec(c["guard"], lopt), llist(c["moves"], lvec),
                llist(c["word"]), str(c["start"]), lvec(c["mu"], lrat), llist(c["fiber_trace"]),
                llist(c["law_trace"], lambda v: lvec(v, lrat)), lbool(c["quiet"]), lvec(c["exact"], lopt),
                lvec(c["guess"]), lvec(c["output"], lrat)]
    elif k == "potential":
        head, body = f"PotentialCert {sizes}", [graph_, lvec(c["potential"], pr)]
        claim = f"{name}.graph.toGraph.Sat {name}.potential.get"
    elif k == "frustrated":
        head, body = f"FrustratedCert {sizes}", [graph_, str(c["start"]), lwalk(c["walk"]), pr(c["holonomy"])]
        claim, proof = f"¬ {name}.graph.toGraph.Satisfiable", f"({proof}).1"
    elif k == "packing":
        head = f"PackingCert {sizes}"
        body = [graph_, lvec(c["cost"], lrat), llist(c["packing"], lambda q: f"({lrat(q[0])}, {q[1]}, {lwalk(q[2])})"),
                lrat(c["floor"]), lvec(c["witness"], pr), lrat(c["minimum"])]
        claim = (f"(∀ φ, {name}.minimum ≤ {name}.graph.toGraph.violation {name}.cost.get φ) ∧\n"
                 f"    {name}.graph.toGraph.violation {name}.cost.get {name}.witness.get = {name}.minimum")
    else:
        task, inputs, answer, pu, pb = ltask(c["task"])
        if k == "fooling":
            head = f"FoolingCert {inputs} {answer}"
            body = [llist(c["pairs"], lambda p: lpair(p, pu, pu)), pb(c["value"]), str(c["size"]), str(c["messages"])]
            claim = f"{name}.Claim {task}"
        else:
            head = f"RowsCert {inputs}"
            body = [llist(c["inputs"], pu), llist(c["probes"], pu), str(c["size"]), str(c["messages"])]
            claim = (f"∀ (enc : _ → Fin {name}.messages) (dec : Fin {name}.messages → _ → _), ∃ u v,\n"
                     f"    {task}.left u = true ∧ {task}.right v = true ∧ dec (enc u) v ≠ {task}.fn u v")
        proof = f"{name}.sound {task} {name}_verdict"
        task = " " + task
    out = [f"def {name} : {head} :=", "  ⟨" + ",\n   ".join(body) + "⟩",
           f"theorem {name}_verdict : {name}.faults{task} = {llist(tags, camel)} := by decide +kernel"]
    if not tags:
        out.append(f"theorem {name}_claim : {claim} :=\n  {proof}")
        if k == "chain" and not c["moves"]:
            run = f"tv (run {name}.channel.fn {name}.mu.get {len(c['word'])}) (run {name}.channel.fn {name}.nu.get {len(c['word'])})"
            out.append(f"theorem {name}_power : {run} = {lrat(c['separation'])} := by\n"
                       f"  have h := {name}_claim.separation\n"
                       f"  rw [{name}.homogeneous rfl, {name}.homogeneous rfl] at h; exact h")
    return "\n".join(out) + "\n"


FILES = {"Stochastic": ("chain", "shield", "power", "split"), "Graph": ("potential", "frustrated", "packing"),
         "Interface": ("fooling", "rows")}


def lean_files(good, bad):
    files = {}
    for stem, kinds in FILES.items():
        parts = ["import HybridAlgebra.Checker",
                 "/- Written by verify_hybrid_algebra.py. The kernel recomputes every verdict. -/",
                 "namespace HybridAlgebra.Suite", ""]
        for title, group in (("Genuine certificates", [(n, c, []) for n, c in good.items()]),
                             ("Tampered certificates", bad)):
            parts.append(f"/-! ### {title} -/\n")
            parts += [lean_cert(n, c, tags) for n, c, tags in group if c["kind"] in kinds]
        parts.append("end HybridAlgebra.Suite\n")
        files[f"{stem}.lean"] = "\n".join(parts)
    return files


# ------------------------------------------------------------------ main
def sha(data):
    return hashlib.sha256(data).hexdigest()


def canonical(x):
    return json.dumps(x, sort_keys=True, separators=(",", ":"), ensure_ascii=True)


def build():
    good = genuine()
    bad = tampered(good)
    rows = []
    for name, c in good.items():
        status, tags = verdict_text(json.dumps(c))
        require(status == "accepted", f"genuine certificate {name} refused: {tags}")
        rows.append({"name": name, "kind": c["kind"], "status": status, "tags": [], "sha256": sha(canonical(c).encode())})
    require(len({n for n, _, _ in bad}) == len(bad), "tampered names repeat")
    for name, c, predicted in bad:
        status, tags = verdict_text(json.dumps(c))
        require(status == "rejected" and tags == predicted, f"{name}: predicted {predicted}, got {status} {tags}")
        rows.append({"name": name, "kind": c["kind"], "status": status, "tags": tags, "sha256": sha(canonical(c).encode())})
    refused = []
    for name, text, reason in malformed(good):
        status, why = verdict_text(text)
        require(status == "malformed" and why.startswith(reason), f"{name}: got {status} {why}")
        refused.append({"name": name, "reason": why})
    tags = sorted({t for _, _, ts in bad for t in ts})
    source = (HERE / "hybrid_algebra_cert_checker.py").read_text(encoding="utf-8")
    require(set(tags) == set(CK.TAGS), f"tags without a tampered example: {sorted(set(CK.TAGS) ^ set(tags))}")
    k4 = list(itertools.combinations(range(4), 2))
    tests = {
        "contraction": test_contraction(),
        "supports_3_states": test_supports(3),
        "supports_4_states": test_supports(4),
        "split_joint_law": test_split([c for c in good.values() if c["kind"] == "split"]),
        "dichotomy_mod2_k4": test_dichotomy(Zm(2), 4, k4),
        "dichotomy_mod3_k4": test_dichotomy(Zm(3), 4, k4),
        "dichotomy_mod3_pentagon": test_dichotomy(Zm(3), 5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 2)]),
        "dichotomy_permutations": test_dichotomy(S3, 3, [(0, 1), (1, 2), (2, 0), (0, 1)]),
        "packing_gap": test_packing_gap(),
        "interfaces": test_interfaces(),
        "single_field_mutations": test_mutations(good),
    }
    lean = lean_files(good, bad)
    certificates = {**good, **{n: c for n, c, _ in bad}}
    receipt = {
        "counts": {"genuine_accepted": len(good), "tampered_rejected": len(bad), "malformed_refused": len(refused),
                   "distinct_tags": len(tags)},
        "tags": tags, "certificates": rows, "malformed": refused, "tests": tests,
        "sha256": {"hybrid_algebra_cert_checker.py": sha(source.encode()),
                   "verify_hybrid_algebra.py": sha(Path(__file__).resolve().read_bytes()),
                   **{f"lean/HybridAlgebra/Suite/{n}": sha(t.encode()) for n, t in lean.items()}},
    }
    files = {HERE / "receipt.json": json.dumps(receipt, indent=1, sort_keys=True) + "\n",
             HERE / "certificates.json": "{\n" + ",\n".join(
                 json.dumps(n) + ": " + canonical(c) for n, c in certificates.items()) + "\n}\n",
             **{SUITE / n: t for n, t in lean.items()}}
    return receipt, files


def summary(receipt):
    c, t = receipt["counts"], receipt["tests"]
    print(f"genuine certificates accepted: {c['genuine_accepted']} of {c['genuine_accepted']}")
    print(f"tampered certificates rejected with the predicted tags: {c['tampered_rejected']} of {c['tampered_rejected']}"
          f" ({c['distinct_tags']} distinct tags, all covered)")
    print(f"malformed inputs refused: {c['malformed_refused']} of {c['malformed_refused']}")
    for name in t:
        print(f"{name}: " + json.dumps(t[name], sort_keys=True))


def parity():
    modes = [["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]]
    runs = [subprocess.Popen([sys.executable, *m, str(Path(__file__).resolve())], stdout=subprocess.PIPE,
                             stderr=subprocess.PIPE) for m in modes]     # the runs only read stored files
    results = [(r.communicate(), r.returncode) for r in runs]
    for m, ((out, err), code) in zip(modes, results):
        require(code == 0, f"mode {' '.join(m)}: exit {code}\n{out.decode()}{err.decode()}")
        require(err == b"", f"mode {' '.join(m)}: stderr not empty")
        print(f"mode {' '.join(m)}: exit 0, stderr empty, stdout sha256 {sha(out)}")
    outputs = [out for (out, _), _ in results]
    require(len(set(outputs)) == 1, "stdout differs between modes")
    print("three modes agree byte for byte")


def main(argv):
    if argv[1:] == ["--parity"]:
        parity()
        return 0
    require(argv[1:] in ([], ["--write"]), "usage: verify_hybrid_algebra.py [--write | --parity]")
    receipt, files = build()
    summary(receipt)
    for path, text in files.items():
        if argv[1:]:
            path.parent.mkdir(exist_ok=True)
            path.write_text(text, encoding="utf-8", newline="\n")
        else:
            require(path.is_file() and path.read_bytes() == text.encode(), f"{path.name} differs from this run")
    print(("wrote " if argv[1:] else "stored files match: ") + ", ".join(p.name for p in files))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
