#!/usr/bin/env python3
"""Bridge 2 — Non-Erasing Weak Bases <-> Reversibility / Zero-Erasure Landauer Floor.
Bare operators: one-step contraction, leaf preservation, branching, merge defect.
Exact int/Fraction only. NO floats (log2 would be irrational; we report exact
counts and Fractions instead). Term = str atom | (left, right) application tuple.
Run: PYTHONDONTWRITEBYTECODE=1 python3 -I -B bridge2_reversibility.py
"""
import json
from fractions import Fraction
from functools import lru_cache

def size(t):
    return 1 if isinstance(t, str) else size(t[0]) + size(t[1])

def leaf_counts(t, acc=None):
    if acc is None:
        acc = {}
    if isinstance(t, str):
        acc[t] = acc.get(t, 0) + 1
    else:
        leaf_counts(t[0], acc)
        leaf_counts(t[1], acc)
    return acc

def enum_terms(alphabet, max_leaves):
    @lru_cache(maxsize=None)
    def exact(k):
        if k == 1:
            return tuple(alphabet)
        out = []
        for i in range(1, k):
            for l in exact(i):
                for r in exact(k - i):
                    out.append((l, r))
        return tuple(out)
    all_t = []
    for k in range(1, max_leaves + 1):
        all_t.extend(exact(k))
    return all_t

def contract_root(t, alphabet):
    """contractions of t when the ROOT is a redex (list, usually len<=1)"""
    if isinstance(t, str):
        return []
    L, R = t
    if L == "I" and "I" in alphabet:
        return [R]                                   # I x -> x
    if not isinstance(L, str):
        h = L[0]
        if h == "W" and "W" in alphabet:
            f, x = L[1], R
            return [((f, x), x)]                     # W f x -> f x x
        if h == "K" and "K" in alphabet:
            return [L[1]]                            # K x y -> x
        if not isinstance(h, str):
            h2 = h[0]
            if h2 == "B" and "B" in alphabet:
                f, g, x = h[1], L[1], R
                return [(f, (g, x))]                 # B f g x -> f (g x)
            if h2 == "C" and "C" in alphabet:
                f, x, y = h[1], L[1], R
                return [((f, y), x)]                 # C f x y -> f y x
            if h2 == "S" and "S" in alphabet:
                f, g, x = h[1], L[1], R
                return [((f, x), (g, x))]            # S f g x -> f x (g x)
    return []

def one_step(t, alphabet):
    """set of distinct terms obtained by contracting exactly ONE redex anywhere"""
    res = set(contract_root(t, alphabet))
    if not isinstance(t, str):
        for l in one_step(t[0], alphabet):
            res.add((l, t[1]))
        for r in one_step(t[1], alphabet):
            res.add((t[0], r))
    return res

def build(alphabet, max_leaves):
    terms = enum_terms(alphabet, max_leaves)
    termset = set(terms)
    graph = {}
    boundary = 0
    for t in terms:
        rs = one_step(t, alphabet)
        inside = set()
        for r in rs:
            if r in termset:
                inside.add(r)
            else:
                boundary += 1
        if inside:
            graph[t] = inside
    indeg = {t: 0 for t in terms}
    for t, rs in graph.items():
        for r in rs:
            indeg[r] += 1
    return terms, graph, indeg, boundary

def leaf_preserving(t, r):
    """edge t->r preserves all argument leaves iff some single atom a (the
    consumed redex head) satisfies cnt_r(v) >= cnt_t(v) - [v==a] for all v."""
    ct = leaf_counts(t)
    cr = leaf_counts(r)
    atoms = set(ct) | set(cr)
    for a in atoms:
        ok = True
        for v in atoms:
            if cr.get(v, 0) < ct.get(v, 0) - (1 if v == a else 0):
                ok = False
                break
        if ok:
            return True
    return False

def analyze(alphabet, max_leaves):
    terms, graph, indeg, boundary = build(alphabet, max_leaves)
    edges = [(t, r) for t, rs in graph.items() for r in rs]
    n_nodes = len(terms)
    n_edges = len(edges)
    deltas = [size(r) - size(t) for t, r in edges]
    min_delta = min(deltas) if deltas else None
    lp_viol = sum(1 for t, r in edges if not leaf_preserving(t, r))
    # erased atoms per edge: head atom always consumed (-1); anything beyond is erasure
    erased_total = sum(max(0, -d - 1) for d in deltas)
    size_dec = sum(1 for d in deltas if d < 0)
    merge_nodes = [t for t in terms if indeg[t] >= 2]
    wit = None
    if merge_nodes:
        merge_nodes.sort(key=lambda t: (size(t), repr(t)))
        w = merge_nodes[0]
        preds = sorted([t for t, rs in graph.items() if w in rs],
                       key=lambda t: (size(t), repr(t)))
        wit = {"node": repr(w), "size": size(w),
               "n_predecessors": len(preds),
               "predecessors": [repr(p) for p in preds[:6]]}
    outdeg = {t: len(graph.get(t, ())) for t in terms}
    branching = sum(1 for t in terms if outdeg[t] >= 2)
    active = sum(1 for t in terms if outdeg[t] >= 1)

    @lru_cache(maxsize=None)
    def P(t, k):
        if k == 0:
            return 1
        return sum(P(s, k - 1) for s in graph.get(t, ()))

    maxP2 = max((P(t, 2) for t in terms), default=0)
    maxP3 = max((P(t, 3) for t in terms), default=0)
    totP2 = sum(P(t, 2) for t in terms)

    discarded = set()
    for (t, r), d in zip(edges, deltas):
        if d < -1:
            ct = leaf_counts(t)
            cr = leaf_counts(r)
            diff = []
            for v in set(ct) | set(cr):
                diff.extend([v] * max(0, ct.get(v, 0) - cr.get(v, 0)))
            discarded.add(tuple(sorted(diff)))

    return {
        "alphabet": "".join(alphabet),
        "max_leaves": max_leaves,
        "nodes": n_nodes,
        "edges_within_bound": n_edges,
        "boundary_edges_excluded": boundary,
        "min_size_delta": min_delta,
        "size_decreasing_edges": size_dec,
        "leaf_preservation_violations": lp_viol,
        "erased_atoms_total": erased_total,
        "distinct_discarded_leaf_multisets": len(discarded),
        "merge_nodes_indeg_ge2": len(merge_nodes),
        "minimal_merge_witness": wit,
        "branching_nodes_outdeg_ge2": branching,
        "active_nodes_outdeg_ge1": active,
        "mean_outdeg_of_active": str(Fraction(n_edges, active)) if active else "0",
        "frac_branching_of_active": str(Fraction(branching, active)) if active else "0",
        "frac_size_decreasing_edges": str(Fraction(size_dec, n_edges)) if n_edges else "0",
        "frac_merge_nodes_of_all": str(Fraction(len(merge_nodes), n_nodes)),
        "max_distinct_paths_len2": maxP2,
        "max_distinct_paths_len3": maxP3,
        "total_distinct_paths_len2": totP2,
    }

OUT = {}
OUT["linear_BCI_nonerasing"] = analyze(("B", "C", "I"), 6)
OUT["nonerasing_dup_BCIW"] = analyze(("B", "C", "I", "W"), 5)
OUT["erasing_BCIK"] = analyze(("B", "C", "I", "K"), 5)
OUT["nonerasing_dup_SI"] = analyze(("S", "I"), 7)
OUT["erasing_SK"] = analyze(("S", "K"), 7)

OUT["VERDICT_leaf_preservation"] = (
    "PASS if leaf_preservation_violations==0 exactly for K-free bases and >0 exactly "
    "for K-containing bases; erased_atoms_total==0 iff K-free (zero-erasure Landauer floor).")
OUT["VERDICT_injectivity"] = (
    "One-step reduction is NOT injective even in purely linear non-erasing bases "
    "(merge witness exists); non-injectivity is NOT the erasure signature. The exact "
    "erasure signature is leaf loss + size drop <= -2 (head atom always costs -1).")

print(json.dumps(OUT, indent=1, sort_keys=True))
