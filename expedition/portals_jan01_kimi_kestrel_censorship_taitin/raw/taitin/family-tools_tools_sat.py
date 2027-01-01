#!/usr/bin/env python3
"""The SAT family, closed in one working tool.

Solution in its declared scope. Schaefer's dichotomy names the
tractable islands of Boolean satisfiability; this tool recognises
each island in an instance and routes it to its polynomial algorithm,
and solves everything else exactly with a DPLL engine (unit
propagation, component decomposition for counting). On top of the
same engine: exact counting, enumeration, weighted MaxSAT, MUS
explanation, backbone, lexicographically smallest model, entailment,
equivalence, exact uniform sampling, assumptions, and the planted
3-SAT door prediction (exact conditional moments, lognormal median).

Exact everywhere; no approximation. Standard library only.

CNF format: list of clauses, each a list of nonzero ints (DIMACS
literals). Variables are 1..n. A model is a dict {var: bool} covering
every variable. XOR clauses: list of (literals, parity) meaning the
xor of the literals equals parity (0 or 1).
"""
import math
import random
from collections import Counter, defaultdict

__all__ = [
    "classify", "solve", "solve_general", "count", "enumerate_models",
    "maxsat", "mus", "backbone", "lex_smallest", "entails",
    "equivalent", "uniform_sample", "solve_xor", "count_xor",
    "door_prediction", "random_ksat", "pigeonhole", "graph_coloring",
    "parse_dimacs", "to_dimacs", "check_model",
]


# ---------------------------------------------------------------- basics

def _vars(cnf, n=None):
    seen = {abs(l) for c in cnf for l in c}
    if n is None:
        n = max(seen, default=0)
    return n, seen


def _clean(cnf):
    """Drop tautologies and duplicate literals; keep empty clauses."""
    out = []
    for c in cnf:
        s = set(c)
        if any(-l in s for l in s):
            continue
        out.append(tuple(sorted(s)))
    return out


def check_model(cnf, model):
    return all(any(model[abs(l)] == (l > 0) for l in c) for c in cnf)


def _complete(model, n):
    return {v: bool(model.get(v, False)) for v in range(1, n + 1)}


# ------------------------------------------------------------ classification

def _renaming(cnf, n):
    """Renaming making the formula Horn, or None. Pair constraints:
    no clause may keep two positive literals after renaming; that is
    a 2-CNF over the renaming variables."""
    pair_cnf = []
    for c in _clean(cnf):
        for i in range(len(c)):
            for j in range(i + 1, len(c)):
                a, b = c[i], c[j]
                # forbid (r_a == (a<0)) and (r_b == (b<0))
                la = -abs(a) if a < 0 else abs(a)
                lb = -abs(b) if b < 0 else abs(b)
                pair_cnf.append([la, lb])
    model = _solve_2sat(pair_cnf, n)
    if model is None:
        return None
    return {v: model[v] for v in range(1, n + 1)}  # True = flip v


def classify(cnf, n=None):
    """Which island (if any) this instance lives on."""
    n, _ = _vars(cnf, n)
    clauses = _clean(cnf)
    width = max((len(c) for c in clauses), default=0)
    horn = all(sum(1 for l in c if l > 0) <= 1 for c in clauses)
    dual = all(sum(1 for l in c if l < 0) <= 1 for c in clauses)
    ren = None if horn else _renaming(clauses, n)
    info = {
        "n": n, "m": len(clauses), "max_width": width,
        "is_2sat": width <= 2,
        "is_horn": horn,
        "is_dual_horn": dual,
        "is_renamable_horn": horn or ren is not None,
        "renaming": ren,
        "zero_valid": all(any(l < 0 for l in c) for c in clauses),
        "one_valid": all(any(l > 0 for l in c) for c in clauses),
        "has_empty_clause": any(len(c) == 0 for c in clauses),
    }
    if info["has_empty_clause"]:
        info["route"] = "empty-clause"
    elif info["is_2sat"]:
        info["route"] = "2-sat (implication graph, SCC)"
    elif horn:
        info["route"] = "horn (least model)"
    elif dual:
        info["route"] = "dual-horn (greatest model)"
    elif ren is not None:
        info["route"] = "renamable-horn (rename, then least model)"
    else:
        info["route"] = "general (exact DPLL search)"
    return info


# ------------------------------------------------------- polynomial islands

def _solve_2sat(cnf, n):
    """Implication graph + SCC (iterative Kosaraju). Model or None."""
    def node(l):
        return 2 * (abs(l) - 1) + (1 if l > 0 else 0)
    g = [[] for _ in range(2 * n)]
    gr = [[] for _ in range(2 * n)]
    for c in _clean(cnf):
        if len(c) == 0:
            return None
        a = c[0]
        b = c[1] if len(c) > 1 else c[0]
        for x, y in ((-a, b), (-b, a)):
            g[node(x)].append(node(y))
            gr[node(y)].append(node(x))
    seen = [False] * (2 * n)
    order = []
    for s in range(2 * n):
        if seen[s]:
            continue
        stack = [(s, 0)]
        while stack:
            v, i = stack[-1]
            if i == 0:
                if seen[v]:
                    stack.pop()
                    continue
                seen[v] = True
            if i < len(g[v]):
                stack[-1] = (v, i + 1)
                if not seen[g[v][i]]:
                    stack.append((g[v][i], 0))
            else:
                order.append(v)
                stack.pop()
    comp = [-1] * (2 * n)
    label = 0
    for s in reversed(order):
        if comp[s] >= 0:
            continue
        stack = [s]
        comp[s] = label
        while stack:
            v = stack.pop()
            for w in gr[v]:
                if comp[w] < 0:
                    comp[w] = label
                    stack.append(w)
        label += 1
    model = {}
    for v in range(1, n + 1):
        if comp[node(v)] == comp[node(-v)]:
            return None
        model[v] = comp[node(v)] > comp[node(-v)]
    return model


def _solve_horn(cnf, n):
    """Least model by forward chaining. Model or None."""
    clauses = _clean(cnf)
    true_vars = set()
    changed = True
    while changed:
        changed = False
        for c in clauses:
            pos = [l for l in c if l > 0]
            body = [-l for l in c if l < 0]
            if all(v in true_vars for v in body):
                if not pos:
                    return None
                if pos[0] not in true_vars:
                    true_vars.add(pos[0])
                    changed = True
    return {v: v in true_vars for v in range(1, n + 1)}


def solve_xor(xor_clauses, n):
    """Gaussian elimination over GF(2). (model or None, rank)."""
    rows = []
    for lits, parity in xor_clauses:
        mask = 0
        rhs = parity
        for l in lits:
            mask ^= 1 << (abs(l) - 1)
            if l < 0:
                rhs ^= 1
        rows.append([mask, rhs])
    pivots = {}
    for mask, rhs in rows:
        while mask:
            p = mask.bit_length() - 1
            if p in pivots:
                mask ^= pivots[p][0]
                rhs ^= pivots[p][1]
            else:
                pivots[p] = (mask, rhs)
                break
        else:
            if rhs:
                return None, len(pivots)
    model = {v: False for v in range(1, n + 1)}
    for p in sorted(pivots):
        mask, rhs = pivots[p]
        val = rhs
        rest = mask ^ (1 << p)
        while rest:
            b = (rest & -rest).bit_length() - 1
            if model[b + 1]:
                val ^= 1
            rest &= rest - 1
        model[p + 1] = bool(val)
    return model, len(pivots)


def count_xor(xor_clauses, n):
    model, rank = solve_xor(xor_clauses, n)
    return 0 if model is None else 2 ** (n - rank)


# ------------------------------------------------------------- DPLL engine

def _simplify(cnf, assign):
    """Unit-propagate assign into cnf. (clauses, assign) or None."""
    assign = dict(assign)
    clauses = [tuple(c) for c in cnf]
    while True:
        units = []
        nxt = []
        for c in clauses:
            kept = []
            sat = False
            for l in c:
                v = abs(l)
                if v in assign:
                    if assign[v] == (l > 0):
                        sat = True
                        break
                else:
                    kept.append(l)
            if sat:
                continue
            if not kept:
                return None
            nxt.append(tuple(kept))
            if len(kept) == 1:
                units.append(kept[0])
        clauses = nxt
        fresh = [u for u in units if abs(u) not in assign]
        if not fresh:
            return clauses, assign
        for u in fresh:
            v, val = abs(u), u > 0
            if v in assign and assign[v] != val:
                return None
            assign[v] = val


def _branch_var(clauses):
    pos, neg = Counter(), Counter()
    for c in clauses:
        for l in c:
            (pos if l > 0 else neg)[abs(l)] += 1
    return max(pos.keys() | neg.keys(),
               key=lambda v: (pos[v] * neg[v], pos[v] + neg[v]))


def solve_general(cnf, n=None, assumptions=()):
    """Exact DPLL search. Complete model or None."""
    n, _ = _vars(cnf, n)
    clauses = _clean(cnf) + [(a,) for a in assumptions]

    def rec(clauses, assign):
        r = _simplify(clauses, assign)
        if r is None:
            return None
        clauses, assign = r
        if not clauses:
            return assign
        # pure literals
        signs = {}
        for c in clauses:
            for l in c:
                signs.setdefault(abs(l), set()).add(l > 0)
        pure = {v: next(iter(s)) for v, s in signs.items() if len(s) == 1}
        if pure:
            return rec(clauses, {**assign, **pure})
        v = _branch_var(clauses)
        for val in (True, False):
            got = rec(clauses, {**assign, v: val})
            if got is not None:
                return got
        return None

    got = rec(clauses, {})
    return None if got is None else _complete(got, n)


def solve(cnf, n=None, assumptions=()):
    """Route to the cheapest exact island. (model or None, route)."""
    n, _ = _vars(cnf, n)
    clauses = _clean(cnf) + [(a,) for a in assumptions]
    info = classify(clauses, n)
    route = info["route"]
    if info["has_empty_clause"]:
        return None, route
    if info["is_2sat"]:
        model = _solve_2sat(clauses, n)
    elif info["is_horn"]:
        model = _solve_horn(clauses, n)
    elif info["is_dual_horn"]:
        flipped = [[-l for l in c] for c in clauses]
        m = _solve_horn(flipped, n)
        model = None if m is None else {v: not m[v] for v in m}
    elif info["renaming"] is not None:
        ren = info["renaming"]
        renamed = [[-l if ren[abs(l)] else l for l in c] for c in clauses]
        m = _solve_horn(renamed, n)
        model = None if m is None else {
            v: m[v] ^ ren[v] for v in range(1, n + 1)}
    else:
        model = solve_general(clauses, n)
    if model is not None:
        model = _complete(model, n)
        assert check_model(cnf, model), "internal: model does not satisfy"
        assert all(model[abs(a)] == (a > 0) for a in assumptions)
    return model, route


# ---------------------------------------------------------------- counting

def _components(clauses):
    parent = {}

    def find(x):
        parent.setdefault(x, x)
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for c in clauses:
        vs = [abs(l) for l in c]
        for v in vs[1:]:
            parent[find(vs[0])] = find(v)
    groups = defaultdict(list)
    for c in clauses:
        groups[find(abs(c[0]))].append(c)
    return list(groups.values())


def count(cnf, n=None, assumptions=()):
    """Exact number of satisfying assignments (#SAT)."""
    n, _ = _vars(cnf, n)
    clauses = _clean(cnf) + [(a,) for a in assumptions]
    cache = {}

    def rec(clauses, varset):
        r = _simplify(clauses, {})
        if r is None:
            return 0
        clauses, assign = r
        remaining = varset - set(assign)
        if not clauses:
            return 2 ** len(remaining)
        appearing = {abs(l) for c in clauses for l in c}
        free = len(remaining - appearing)
        key = (tuple(sorted(clauses)), len(remaining))
        if key in cache:
            return cache[key]
        comps = _components(clauses)
        if len(comps) > 1:
            total = 2 ** free
            for comp in comps:
                cvars = {abs(l) for c in comp for l in c}
                total *= rec(comp, cvars)
        else:
            v = _branch_var(clauses)
            total = (rec(clauses + [(v,)], remaining)
                     + rec(clauses + [(-v,)], remaining))
        cache[key] = total
        return total

    return rec(clauses, set(range(1, n + 1)))


def enumerate_models(cnf, n=None, limit=None, assumptions=()):
    """All satisfying assignments (up to limit), as complete models."""
    n, _ = _vars(cnf, n)
    clauses = _clean(cnf) + [(a,) for a in assumptions]
    out = []

    def rec(clauses, assign):
        if limit is not None and len(out) >= limit:
            return
        r = _simplify(clauses, assign)
        if r is None:
            return
        clauses, assign = r
        if not clauses:
            rest = [v for v in range(1, n + 1) if v not in assign]
            for bits in range(2 ** len(rest)):
                model = dict(assign)
                for i, v in enumerate(rest):
                    model[v] = bool(bits >> i & 1)
                out.append(_complete(model, n))
                if limit is not None and len(out) >= limit:
                    return
            return
        v = _branch_var(clauses)
        rec(clauses, {**assign, v: True})
        rec(clauses, {**assign, v: False})

    rec(clauses, {})
    return out


# ------------------------------------------------- optimisation & explanation

def maxsat(hard, soft, n=None):
    """Weighted MaxSAT: hard clauses must hold, maximise satisfied
    soft weight. soft = [(clause, weight)]. (best weight, model)."""
    n, _ = _vars(list(hard) + [c for c, _ in soft], n)
    hard = _clean(hard)
    soft = [(_clean([c])[0] if _clean([c]) else None, w)
            for c, w in soft]
    # tautological soft clauses are always satisfied
    base = sum(w for c, w in soft if c is None)
    soft = [(c, w) for c, w in soft if c is not None]
    best = [-1, None]

    def bound(assign):
        got = open_w = 0
        for c, w in soft:
            state = None
            for l in c:
                if abs(l) in assign:
                    if assign[abs(l)] == (l > 0):
                        state = True
                        break
                else:
                    state = state if state is not None else False
                    state = "open"
            if state is True:
                got += w
            elif state == "open":
                open_w += w
        return got, open_w

    def rec(clauses, assign):
        r = _simplify(clauses, assign)
        if r is None:
            return
        clauses, assign = r
        got, open_w = bound(assign)
        if got + open_w <= best[0]:
            return
        undecided = {abs(l) for c, _ in soft for l in c
                     if abs(l) not in assign}
        if not clauses and not undecided:
            if got > best[0]:
                best[0], best[1] = got, _complete(assign, n)
            return
        pool = clauses + [c for c, _ in soft]
        cand = [v for v in undecided]
        if clauses:
            cand += [abs(l) for c in clauses for l in c]
        v = Counter(cand).most_common(1)[0][0] if cand else None
        if v is None:
            if got > best[0]:
                best[0], best[1] = got, _complete(assign, n)
            return
        for val in (True, False):
            rec(clauses, {**assign, v: val})

    rec(hard, {})
    if best[1] is None:
        return None, None
    return base + best[0], best[1]


def mus(cnf, n=None):
    """Minimal unsatisfiable subset (clause indices), or None if SAT.
    Deletion-based: removing any returned clause makes it satisfiable."""
    n, _ = _vars(cnf, n)
    if solve(cnf, n)[0] is not None:
        return None
    keep = list(range(len(cnf)))
    for i in list(keep):
        trial = [cnf[j] for j in keep if j != i]
        if solve(trial, n)[0] is None:
            keep.remove(i)
    return keep


def backbone(cnf, n=None):
    """Literals true in every model. None if UNSAT."""
    n, _ = _vars(cnf, n)
    model, _ = solve(cnf, n)
    if model is None:
        return None
    out = []
    for v in range(1, n + 1):
        lit = v if model[v] else -v
        if solve(cnf, n, assumptions=[-lit])[0] is None:
            out.append(lit)
    return out


def lex_smallest(cnf, n=None):
    """Lexicographically smallest model (False before True), or None."""
    n, _ = _vars(cnf, n)
    if solve(cnf, n)[0] is None:
        return None
    assumptions = []
    for v in range(1, n + 1):
        if solve(cnf, n, assumptions=assumptions + [-v])[0] is not None:
            assumptions.append(-v)
        else:
            assumptions.append(v)
    return solve(cnf, n, assumptions=assumptions)[0]


def entails(cnf, clause, n=None):
    """Does cnf entail the clause? (UNSAT of cnf + negated clause.)"""
    n, _ = _vars(list(cnf) + [clause], n)
    return solve(cnf, n, assumptions=[-l for l in clause])[0] is None


def equivalent(a, b, n=None):
    n, _ = _vars(list(a) + list(b), n)
    return (all(entails(a, c, n) for c in b)
            and all(entails(b, c, n) for c in a))


def uniform_sample(cnf, n=None, rng=None):
    """Exactly uniform model, guided by exact counts. None if UNSAT."""
    n, _ = _vars(cnf, n)
    rng = rng or random.Random()
    if count(cnf, n) == 0:
        return None
    assumptions = []
    for v in range(1, n + 1):
        c_false = count(cnf, n, assumptions=assumptions + [-v])
        c_true = count(cnf, n, assumptions=assumptions + [v])
        total = c_false + c_true
        assumptions.append(-v if rng.random() * total < c_false else v)
    return solve(cnf, n, assumptions=assumptions)[0]


# ------------------------------------------------------------- door (planted)

def door_prediction(n, alpha):
    """Planted random 3-SAT: exact conditional mean and variance of the
    solution count S, CV, and the lognormal median mu/sqrt(1+CV^2)
    (circles 6/6b). Region names where the median sits."""
    m = round(alpha * n)
    C = math.comb

    def pa(d):
        return 0.0 if d == 0 else (1 - C(n - d, 3) / C(n, 3)) / 7

    mu = sum(C(n, d) * (1 - pa(d)) ** m for d in range(n + 1))
    e2 = 0.0
    for d in range(n + 1):
        for e in range(n + 1):
            for t in range(max(0, d + e - n), min(d, e) + 1):
                agree = n - d - e + 2 * t
                both00 = n - d - e + t
                inter = 0.0
                if agree >= 3:
                    inter = (C(agree, 3) - (C(both00, 3)
                             if both00 >= 3 else 0)) / C(n, 3) / 7
                q = 1 - pa(d) - pa(e) + inter
                e2 += C(n, d) * C(d, t) * C(n - d, e - t) * q ** m
    var = max(e2 - mu * mu, 0.0)
    cv = math.sqrt(var) / mu if mu else float("inf")
    median = mu / math.sqrt(1 + cv * cv)
    if median >= 100:
        region = "open: many solutions, search is easy"
    elif median >= 10:
        region = "door: median count near ten"
    elif median >= 1:
        region = "narrowing: few solutions beyond the key"
    else:
        region = "closed: the planted key is typically alone"
    return {"n": n, "alpha": alpha, "m": m, "mean_S": mu,
            "cv": cv, "median_S_lognormal": median, "region": region}


# ---------------------------------------------------------------- generators

def random_ksat(n, m, k, rng, planted=None):
    clauses = []
    while len(clauses) < m:
        vs = rng.sample(range(1, n + 1), k)
        clause = [v if rng.random() < 0.5 else -v for v in vs]
        if planted is not None and not any(
                planted[abs(l)] == (l > 0) for l in clause):
            continue
        clauses.append(clause)
    return clauses


def pigeonhole(pigeons, holes):
    """Variable x_{p,h} = p*holes + h + 1. UNSAT when pigeons > holes."""
    def x(p, h):
        return p * holes + h + 1
    cnf = [[x(p, h) for h in range(holes)] for p in range(pigeons)]
    for h in range(holes):
        for p in range(pigeons):
            for q in range(p + 1, pigeons):
                cnf.append([-x(p, h), -x(q, h)])
    return cnf, pigeons * holes


def graph_coloring(edges, colors, nodes):
    def x(v, c):
        return v * colors + c + 1
    cnf = []
    for v in range(nodes):
        cnf.append([x(v, c) for c in range(colors)])
        for c in range(colors):
            for d in range(c + 1, colors):
                cnf.append([-x(v, c), -x(v, d)])
    for u, v in edges:
        for c in range(colors):
            cnf.append([-x(u, c), -x(v, c)])
    return cnf, nodes * colors


# -------------------------------------------------------------------- DIMACS

def parse_dimacs(text):
    n, clauses, cur = 0, [], []
    for line in text.splitlines():
        line = line.strip()
        if not line or line[0] in "c%":
            continue
        if line.startswith("p "):
            n = int(line.split()[2])
            continue
        for tok in line.split():
            v = int(tok)
            if v == 0:
                clauses.append(cur)
                cur = []
            else:
                cur.append(v)
    if cur:
        clauses.append(cur)
    return clauses, max(n, max((abs(l) for c in clauses for l in c),
                                default=0))


def to_dimacs(cnf, n=None):
    n, _ = _vars(cnf, n)
    lines = [f"p cnf {n} {len(cnf)}"]
    lines += [" ".join(map(str, c)) + " 0" for c in cnf]
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    import sys
    if len(sys.argv) < 2:
        print("usage: sat_family.py FILE.cnf [--count] [--mus] "
              "[--backbone] [--classify]")
        raise SystemExit(2)
    with open(sys.argv[1], encoding="utf-8") as f:
        cnf, n = parse_dimacs(f.read())
    info = classify(cnf, n)
    print("route:", info["route"], f"(n={n}, m={len(cnf)})")
    model, _ = solve(cnf, n)
    print("SAT" if model else "UNSAT")
    if model:
        print("model:", " ".join(str(v if model[v] else -v)
                                  for v in range(1, n + 1)))
    if "--count" in sys.argv:
        print("count:", count(cnf, n))
    if "--mus" in sys.argv and model is None:
        print("mus clauses:", mus(cnf, n))
    if "--backbone" in sys.argv and model is not None:
        print("backbone:", backbone(cnf, n))
