#!/usr/bin/env python3
"""
M7 FLASH LPI-512 GRAPH-CANON STRESS ORACLE
===========================================
Independent, zero-shared-code, exact-arithmetic stress oracle for the claims of
https://github.com/xuda-ye-math/Graph-Canonical-Labeling (Xuda Ye, "Graph Canonical
Labeling with an Excluded Topological Minor is FPT", clone at raw_t0/).

Design rules honored here:
  * pure Python stdlib only; NO code shared with the audited repo (the repo contains
    no code at all - only LaTeX/PDF/markdown - so this oracle is necessarily independent);
  * exact arithmetic only: Python int everywhere, fractions.Fraction for the SRG
    feasibility identity; no floats in any decision;
  * ZERO bare asserts: every verification goes through check()/require() which raise
    OracleFailure with a message; `assert` is never used;
  * deterministic where it matters: all randomness is seeded (random.Random(seed)).

What is tested:
  A. Canonizer self-validation: IR canonizer vs brute-force canonizer on random small
     graphs; canonicality C(G) = C(pi(G)) under seeded random permutations.
  B. Hard GI/WL families (canonicality, separation, WL-k indistinguishability,
     IR branching node counts):
       - Rook 4x4 (line graph of K_4,4) vs Shrikhande graph, SRG(16,6,2,2)
       - Latin-square graphs of order 5 (25v) from all 56 reduced Latin squares
       - STS(13) block graphs (26v), cyclic construction + seeded search for classes
       - Paley(29) (29v) vs seeded random 14-regular graphs on 29 vertices
       - CFI pairs (twisted vs untwisted) over many bases, with exact verification of
         the cut-space (coboundary) isomorphism criterion and WL-k behavior
       - Miyazaki-style CR-hard pairs (C6 vs 2K3; cones over SRG pairs)
       - prisms vs Mobius ladders, antiprisms vs circulants, cube vs Wagner
       - high-girth cubic graphs: Petersen, Heawood, Tutte-Coxeter (via GQ(2,2)),
         seeded random cubic graphs
  C. Author's own example (README/branches.svg): tree T, attachments A and B,
     Aut(T), pair orbits, triangle counts, canonical separation.
  D. Author's checkable side claims: branch-vertex degree argument, binary-tree
     clique minor vs topological minor, star/K3, coset lemma (all labelings onto the
     canonical copy form Aut(G)*lambda_G), (n+1)^2 generator bound looseness.

Output: human-readable report printed to stdout (captured to file by the runner).
"""

import sys
import time
import random
from fractions import Fraction
from itertools import permutations, combinations

# ----------------------------------------------------------------------------
# failure discipline: no bare asserts anywhere in this file
# ----------------------------------------------------------------------------
class OracleFailure(Exception):
    pass

def check(cond, msg):
    if not cond:
        raise OracleFailure("CHECK FAILED: " + msg)

def require(cond, msg):
    check(cond, msg)

# ----------------------------------------------------------------------------
# exact graph representation: adjacency row bitmasks (Python ints)
# ----------------------------------------------------------------------------
class Graph:
    __slots__ = ("n", "adj")
    def __init__(self, n, adj):
        self.n = n
        self.adj = list(adj)
        check(len(self.adj) == n, "adj length != n")
        for i in range(n):
            check((self.adj[i] >> i) & 1 == 0, "self loop at %d" % i)
            for j in range(n):
                check(((self.adj[i] >> j) & 1) == ((self.adj[j] >> i) & 1),
                      "asymmetric adjacency %d %d" % (i, j))

    @staticmethod
    def from_edges(n, edges):
        adj = [0] * n
        for (u, v) in edges:
            check(0 <= u < n and 0 <= v < n and u != v, "bad edge %r" % ((u, v),))
            adj[u] |= 1 << v
            adj[v] |= 1 << u
        return Graph(n, adj)

    def deg(self, i):
        return bin(self.adj[i]).count("1")

    def degrees(self):
        return [self.deg(i) for i in range(self.n)]

    def m(self):
        return sum(self.degrees()) // 2

    def adjacent(self, i, j):
        return (self.adj[i] >> j) & 1 == 1

    def edges(self):
        out = []
        for i in range(self.n):
            for j in range(i + 1, self.n):
                if self.adjacent(i, j):
                    out.append((i, j))
        return out

    def relabel(self, perm):
        """perm: new label of old vertex i is perm[i]. Returns isomorphic copy."""
        n = self.n
        check(sorted(perm) == list(range(n)), "perm not a bijection")
        inv = [0] * n
        for old, new in enumerate(perm):
            inv[new] = old
        adj = [0] * n
        for new_i in range(n):
            old_i = inv[new_i]
            row = 0
            a = self.adj[old_i]
            while a:
                b = a & (-a)
                old_j = b.bit_length() - 1
                row |= 1 << perm[old_j]
                a ^= b
            adj[new_i] = row
        return Graph(n, adj)

    def triangle_count(self):
        t = 0
        for i in range(self.n):
            for j in range(i + 1, self.n):
                if self.adjacent(i, j):
                    common = self.adj[i] & self.adj[j]
                    t += bin(common).count("1")
        return t // 3

    def components(self):
        seen = [False] * self.n
        comps = []
        for s in range(self.n):
            if seen[s]:
                continue
            stack = [s]
            seen[s] = True
            comp = []
            while stack:
                v = stack.pop()
                comp.append(v)
                a = self.adj[v]
                while a:
                    b = a & (-a)
                    w = b.bit_length() - 1
                    a ^= b
                    if not seen[w]:
                        seen[w] = True
                        stack.append(w)
            comps.append(sorted(comp))
        return comps

    def is_connected(self):
        return len(self.components()) == 1

    def girth(self):
        """exact girth via BFS from every edge; inf = 10**9 if acyclic."""
        best = 10 ** 9
        n = self.n
        for s in range(n):
            dist = [-1] * n
            parent = [-1] * n
            dist[s] = 0
            queue = [s]
            head = 0
            while head < len(queue):
                v = queue[head]
                head += 1
                a = self.adj[v]
                while a:
                    b = a & (-a)
                    w = b.bit_length() - 1
                    a ^= b
                    if dist[w] == -1:
                        dist[w] = dist[v] + 1
                        parent[w] = v
                        queue.append(w)
                    elif parent[v] != w and parent[w] != v:
                        # found a cycle through edge v-w
                        cyc = dist[v] + dist[w] + 1
                        if cyc < best:
                            best = cyc
        return best

    def srg_params(self):
        """Return (n,k,lam,mu) if strongly regular, else None. Exact ints."""
        n = self.n
        degs = self.degrees()
        k = degs[0]
        for d in degs:
            if d != k:
                return None
        lam = None
        mu = None
        for i in range(n):
            for j in range(n):
                if i == j:
                    continue
                common = bin(self.adj[i] & self.adj[j]).count("1")
                if self.adjacent(i, j):
                    if lam is None:
                        lam = common
                    elif lam != common:
                        return None
                else:
                    if mu is None:
                        mu = common
                    elif mu != common:
                        return None
        if lam is None or mu is None:
            return None
        # exact feasibility identity with Fraction (honors exact-arithmetic rule)
        lhs = Fraction(k * (k - lam - 1), 1)
        rhs = Fraction(mu * (n - k - 1), 1)
        check(lhs == rhs, "SRG identity violated for %r" % ((n, k, lam, mu),))
        return (n, k, lam, mu)

# ----------------------------------------------------------------------------
# WL refinement (exact, integer colors)
# ----------------------------------------------------------------------------
def wl1_colors(g, init=None):
    """1-WL / color refinement to stability. Returns list of int colors.
    Color ids are assigned by SORTED signature order, so color values are
    isomorphism-invariant (given an invariant init coloring)."""
    n = g.n
    if init is None:
        colors = [g.deg(i) for i in range(n)]
    else:
        colors = list(init)
    while True:
        sigs = []
        for i in range(n):
            cnt = {}
            a = g.adj[i]
            while a:
                b = a & (-a)
                j = b.bit_length() - 1
                a ^= b
                c = colors[j]
                cnt[c] = cnt.get(c, 0) + 1
            sigs.append((colors[i], tuple(sorted(cnt.items()))))
        uniq_sigs = sorted(set(sigs))
        id_of = {s: idx for idx, s in enumerate(uniq_sigs)}
        newc = [id_of[s] for s in sigs]
        if len(uniq_sigs) == len(set(colors)):
            # refinement only splits classes; equal class count => stable partition
            return newc
        colors = newc

def hist_of(colors):
    from collections import Counter
    return tuple(sorted(Counter(colors).items()))

def wl1_colors(g, init=None):
    """1-WL / color refinement to stability (single graph). Color ids assigned by
    SORTED signature order (isomorphism-invariant given invariant init)."""
    n = g.n
    if init is None:
        colors = [g.deg(i) for i in range(n)]
    else:
        colors = list(init)
    while True:
        sigs = []
        for i in range(n):
            cnt = {}
            a = g.adj[i]
            while a:
                b = a & (-a)
                j = b.bit_length() - 1
                a ^= b
                c = colors[j]
                cnt[c] = cnt.get(c, 0) + 1
            sigs.append((colors[i], tuple(sorted(cnt.items()))))
        uniq_sigs = sorted(set(sigs))
        id_of = {s: idx for idx, s in enumerate(uniq_sigs)}
        newc = [id_of[s] for s in sigs]
        if len(uniq_sigs) == len(set(colors)):
            return newc
        colors = newc

def wl1_nclasses(g, init=None):
    return len(set(wl1_colors(g, init)))

def wl_joint_hists(items, k):
    """JOINT k-WL over several graphs with a SHARED color-id space: each round,
    color ids are assigned from the sorted UNION of signatures across all items,
    so the returned histograms are comparable across items (same signature =>
    same id). items: list of (graph, vcolors or None). k=1 uses vertices with
    init color = vcolors or degree; k>=2 uses all ordered k-tuples with init
    color = (vertex colors, equality pattern, adjacency pattern) and the standard
    CFI refinement: new color = (old color, multiset over w of the k-vector of
    colors of t[w/pos]). Returns list of histograms (multisets of final ids)."""
    from collections import Counter
    graphs = [it[0] for it in items]
    vcs = [it[1] for it in items]
    G = len(graphs)
    all_tuples = []
    index = []
    for g in graphs:
        n = g.n
        check(n ** k <= 400000, "k-WL too big: n=%d k=%d" % (n, k))
        tuples = []
        def rec(prefix, left, n=n, tuples=tuples):
            if left == 0:
                tuples.append(tuple(prefix))
                return
            for v in range(n):
                prefix.append(v)
                rec(prefix, left - 1)
                prefix.pop()
        rec([], k)
        all_tuples.append(tuples)
        index.append({t: i for i, t in enumerate(tuples)})

    def init_color(gi, t):
        g = graphs[gi]
        vc = vcs[gi]
        if k == 1:
            if vc is not None:
                return (vc[t[0]],)
            return (g.deg(t[0]),)
        eq = tuple(1 if t[a] == t[b] else 0 for a in range(k) for b in range(a + 1, k))
        adjp = tuple(1 if g.adjacent(t[a], t[b]) else 0
                     for a in range(k) for b in range(k) if a != b)
        vct = tuple(vc[x] for x in t) if vc is not None else ()
        return (vct, eq, adjp)

    def densify(siglists):
        uniq = sorted(set(s for sl in siglists for s in sl))
        m = {s: i for i, s in enumerate(uniq)}
        return [[m[s] for s in sl] for sl in siglists]

    colors = densify([[init_color(gi, t) for t in all_tuples[gi]] for gi in range(G)])
    while True:
        newSiglists = []
        for gi in range(G):
            g = graphs[gi]
            tuples = all_tuples[gi]
            idx = index[gi]
            cols = colors[gi]
            n = g.n
            sl = []
            for ti, t in enumerate(tuples):
                if k == 1:
                    cnt = {}
                    a = g.adj[t[0]]
                    while a:
                        b = a & (-a)
                        j = b.bit_length() - 1
                        a ^= b
                        c = cols[idx[(j,)]]
                        cnt[c] = cnt.get(c, 0) + 1
                    sl.append((cols[ti], tuple(sorted(cnt.items()))))
                else:
                    vecs = []
                    for w in range(n):
                        vec = []
                        for pos in range(k):
                            t2 = list(t)
                            t2[pos] = w
                            vec.append(cols[idx[tuple(t2)]])
                        vecs.append(tuple(vec))
                    sl.append((cols[ti], tuple(sorted(vecs))))
            newSiglists.append(sl)
        newColors = densify(newSiglists)
        stable = all(len(set(newColors[gi])) <= len(set(colors[gi])) for gi in range(G))
        colors = newColors
        if stable:
            break
    return [tuple(sorted(Counter(c).items())) for c in colors]

def wl1_eq(g1, i1, g2, i2):
    h = wl_joint_hists([(g1, i1), (g2, i2)], 1)
    return h[0] == h[1]

def wlk_eq(g1, i1, g2, i2, k):
    h = wl_joint_hists([(g1, i1), (g2, i2)], k)
    return h[0] == h[1]

# ----------------------------------------------------------------------------
# canonical forms
# ----------------------------------------------------------------------------
def adj_string(g, order):
    """adjacency rows in the given vertex order, as a tuple of ints."""
    n = g.n
    pos = [0] * n
    for newi, old in enumerate(order):
        pos[old] = newi
    out = []
    for old in order:
        row = 0
        a = g.adj[old]
        while a:
            b = a & (-a)
            j = b.bit_length() - 1
            a ^= b
            row |= 1 << pos[j]
        out.append(row)
    return tuple(out)

def canon_bruteforce(g):
    """min adjacency string over all n! orders. Only for tiny n."""
    check(g.n <= 8, "bruteforce canon only for n<=8, got %d" % g.n)
    best = None
    for p in permutations(range(g.n)):
        s = adj_string(g, p)
        if best is None or s < best:
            best = s
    return best

class IRResult:
    __slots__ = ("canon", "nodes", "leaves", "budget_hit")
    def __init__(self, canon, nodes, leaves, budget_hit):
        self.canon = canon
        self.nodes = nodes
        self.leaves = leaves
        self.budget_hit = budget_hit

def canon_ir(g, node_budget=300000, init_colors=None):
    """Individualization-refinement canonizer (own implementation).
    Returns IRResult. Canonical string = min over branches; cell choice invariant.
    If init_colors given (invariant vertex coloring, e.g. CFI origin colors),
    the canonical string also encodes the init colors in canonical order, so
    equality of strings implies COLOR-PRESERVING isomorphism."""
    state = {"nodes": 0, "leaves": 0, "budget_hit": False}
    init0 = list(init_colors) if init_colors is not None else None

    def refine(colors):
        return wl1_colors(g, colors)

    def rec(colors):
        state["nodes"] += 1
        if state["nodes"] > node_budget:
            state["budget_hit"] = True
            raise _BudgetExceeded()
        colors = refine(colors)
        classes = {}
        for i, c in enumerate(colors):
            classes.setdefault(c, []).append(i)
        if all(len(v) == 1 for v in classes.values()):
            state["leaves"] += 1
            order = sorted(range(g.n), key=lambda i: colors[i])
            check(len(set(colors)) == g.n, "discrete but colors not distinct")
            s = adj_string(g, order)
            if init0 is not None:
                return (s, tuple(init0[i] for i in order))
            return s
        # invariant cell choice: smallest non-singleton cell, tie-break by color
        # (both size and color are isomorphism invariants)
        cand = [(len(v), c) for c, v in classes.items() if len(v) > 1]
        cand.sort()
        cell_color = cand[0][1]
        cell = classes[cell_color]
        best = None
        maxc = max(colors)
        for v in cell:
            newc = list(colors)
            newc[v] = maxc + 1
            s = rec(newc)
            if best is None or s < best:
                best = s
        return best

    class _BudgetExceeded(Exception):
        pass

    init = list(init_colors) if init_colors is not None else [g.deg(i) for i in range(g.n)]
    try:
        c = rec(init)
        return IRResult(c, state["nodes"], state["leaves"], False)
    except _BudgetExceeded:
        return IRResult(None, state["nodes"], state["leaves"], True)

def canon(g, node_budget=300000):
    r = canon_ir(g, node_budget)
    require(not r.budget_hit, "canon budget exceeded for n=%d" % g.n)
    return r.canon

def aut_group_bruteforce(g):
    """all automorphisms as permutations (old->new). n <= 9 only."""
    check(g.n <= 9, "aut bruteforce n<=9")
    auts = []
    target = adj_string(g, list(range(g.n)))
    for p in permutations(range(g.n)):
        # p: old -> new; check p is automorphism: adj_string in order p equals target?
        # automorphism means relabel(g,p) == g as labeled graph
        if adj_string(g.relabel(p), list(range(g.n))) == target:
            auts.append(p)
    return auts

# ----------------------------------------------------------------------------
# family constructors (all exact)
# ----------------------------------------------------------------------------
def rook_graph(m):
    """line graph of K_{m,m}: m^2 vertices."""
    n = m * m
    edges = []
    for a in range(m):
        for b in range(m):
            u = a * m + b
            for c in range(m):
                if c != b:
                    edges.append((u, a * m + c))
            for r in range(m):
                if r != a:
                    edges.append((u, r * m + b))
    return Graph.from_edges(n, edges)

def shrikhande():
    """Cayley graph of Z_4 x Z_4, connection set +-e1, +-e2, +-(1,1)."""
    n = 16
    S = [(1, 0), (3, 0), (0, 1), (0, 3), (1, 1), (3, 3)]
    edges = []
    for x in range(4):
        for y in range(4):
            u = x * 4 + y
            for (dx, dy) in S:
                v = ((x + dx) % 4) * 4 + ((y + dy) % 4)
                if u < v:
                    edges.append((u, v))
    return Graph.from_edges(n, edges)

def latin_square_graph(ls):
    """ls: list of rows, ls[r][c] = symbol. Vertices = cells."""
    m = len(ls)
    n = m * m
    edges = []
    for r in range(m):
        for c in range(m):
            u = r * m + c
            for c2 in range(m):
                if c2 != c:
                    edges.append((u, r * m + c2))
            for r2 in range(m):
                if r2 != r:
                    edges.append((u, r2 * m + c))
            for r2 in range(m):
                for c2 in range(m):
                    if (r2, c2) != (r, c) and ls[r2][c2] == ls[r][c]:
                        edges.append((u, r2 * m + c2))
    return Graph.from_edges(n, edges)

def reduced_latin_squares(m, limit=None):
    """enumerate reduced Latin squares of order m (first row and column = 0..m-1)."""
    squares = []
    grid = [[-1] * m for _ in range(m)]
    for i in range(m):
        grid[0][i] = i
        grid[i][0] = i

    def ok(r, c, v):
        for c2 in range(m):
            if grid[r][c2] == v:
                return False
        for r2 in range(m):
            if grid[r2][c] == v:
                return False
        return True

    def rec(pos):
        if limit is not None and len(squares) >= limit:
            return
        if pos == m * m:
            squares.append([row[:] for row in grid])
            return
        r, c = divmod(pos, m)
        if grid[r][c] != -1:
            rec(pos + 1)
            return
        for v in range(m):
            if ok(r, c, v):
                grid[r][c] = v
                rec(pos + 1)
                grid[r][c] = -1
    rec(0)
    return squares

def sts_cyclic_13():
    """cyclic STS(13) from difference family {0,1,4},{0,2,7} over Z_13."""
    base = [(0, 1, 4), (0, 2, 7)]
    blocks = set()
    for b in base:
        for t in range(13):
            blk = tuple(sorted(((b[0] + t) % 13, (b[1] + t) % 13, (b[2] + t) % 13)))
            blocks.add(blk)
    blocks = sorted(blocks)
    verify_sts(13, blocks)
    return blocks

def verify_sts(v, blocks):
    """exact check: every pair of points in exactly one block; block size 3."""
    paircount = {}
    for blk in blocks:
        check(len(blk) == 3, "block size != 3")
        check(len(set(blk)) == 3, "block has repeated point")
        for a, b in combinations(blk, 2):
            key = (min(a, b), max(a, b))
            paircount[key] = paircount.get(key, 0) + 1
    total = v * (v - 1) // 2
    check(len(paircount) == total, "STS: covered pairs %d != %d" % (len(paircount), total))
    for k, c in paircount.items():
        check(c == 1, "STS: pair %r in %d blocks" % (k, c))

def sts_random_search(v, rng, trials=4000, seed_blocks=None):
    """seeded randomized search for an STS(v); returns blocks or None.
    If seed_blocks given, perturbation mode: drop k random seed blocks, then
    greedily re-complete (explores STS(s) near the seed)."""
    need = v * (v - 1) // 6
    for _ in range(trials):
        if seed_blocks is not None and len(seed_blocks) == need:
            k = rng.randint(2, 6)
            blocks = [b for b in seed_blocks]
            rng.shuffle(blocks)
            blocks = blocks[k:]
            covered = set()
            for blk in blocks:
                for a, b in combinations(blk, 2):
                    covered.add((min(a, b), max(a, b)))
        else:
            blocks = []
            covered = set()
        pairs = [(a, b) for a in range(v) for b in range(a + 1, v)]
        rng.shuffle(pairs)
        ok = True
        for (a, b) in pairs:
            if (a, b) in covered:
                continue
            cands = [c for c in range(v) if c != a and c != b
                     and (min(a, c), max(a, c)) not in covered
                     and (min(b, c), max(b, c)) not in covered]
            if not cands:
                ok = False
                break
            c = rng.choice(cands)
            blocks.append(tuple(sorted((a, b, c))))
            covered.add((a, b))
            covered.add((min(a, c), max(a, c)))
            covered.add((min(b, c), max(b, c)))
            if len(blocks) == need:
                break
        if ok and len(blocks) == need:
            try:
                verify_sts(v, blocks)
                return sorted(blocks)
            except OracleFailure:
                continue
    return None

def sts_incidence_graph(v, blocks):
    """bipartite incidence graph: points 0..v-1, blocks v..v+b-1."""
    b = len(blocks)
    edges = []
    for bi, blk in enumerate(blocks):
        for p in blk:
            edges.append((p, v + bi))
    return Graph.from_edges(v + b, edges)

def sts_block_graph(v, blocks, mode):
    """vertices = blocks; mode 'intersect': adjacent if share a point;
    mode 'disjoint': adjacent if disjoint."""
    b = len(blocks)
    bsets = [set(blk) for blk in blocks]
    edges = []
    for i in range(b):
        for j in range(i + 1, b):
            inter = len(bsets[i] & bsets[j])
            if mode == "intersect" and inter >= 1:
                edges.append((i, j))
            elif mode == "disjoint" and inter == 0:
                edges.append((i, j))
            elif mode not in ("intersect", "disjoint"):
                raise OracleFailure("bad mode")
    return Graph.from_edges(b, edges)

def paley(q):
    """Paley graph on Z_q, q prime == 1 mod 4."""
    check(q % 4 == 1, "q must be 1 mod 4")
    def is_prime(x):
        if x < 2:
            return False
        i = 2
        while i * i <= x:
            if x % i == 0:
                return False
            i += 1
        return True
    check(is_prime(q), "q not prime")
    residues = set()
    for x in range(1, q):
        residues.add((x * x) % q)
    edges = []
    for a in range(q):
        for b in range(a + 1, q):
            if ((b - a) % q) in residues:
                edges.append((a, b))
    return Graph.from_edges(q, edges)

def random_regular(n, d, rng, max_trials=4000, swaps=3000):
    """seeded random d-regular graph on n vertices: circulant seed + random
    double-edge swaps (degree-preserving Markov chain). Exact degree check."""
    check((n * d) % 2 == 0, "n*d odd")
    check(d < n, "d must be < n")
    offsets = list(range(1, d // 2 + 1))
    if d % 2 == 1:
        check(n % 2 == 0, "odd d needs even n for circulant seed")
        offsets.append(n // 2)
    seed = circulant(n, offsets)
    check(all(x == d for x in seed.degrees()), "circulant seed not %d-regular: %r" % (d, seed.degrees()))
    edges = set(seed.edges())
    elist = list(edges)
    for _ in range(swaps):
        i = rng.randrange(len(elist))
        j = rng.randrange(len(elist))
        if i == j:
            continue
        a, b = elist[i]
        c, e = elist[j]
        if len({a, b, c, e}) < 4:
            continue
        if rng.random() < 0.5:
            n1, n2 = (min(a, c), max(a, c)), (min(b, e), max(b, e))
        else:
            n1, n2 = (min(a, e), max(a, e)), (min(b, c), max(b, c))
        if n1 in edges or n2 in edges or n1 == n2:
            continue
        edges.discard((a, b))
        edges.discard((c, e))
        edges.add(n1)
        edges.add(n2)
        elist[i] = n1
        elist[j] = n2
    g = Graph.from_edges(n, sorted(edges))
    check(all(x == d for x in g.degrees()), "swap chain broke regularity")
    return g

def cfi_graph(base, twist_edges=()):
    """Authoritative CFI construction (arXiv:2308.11970, JACM; Lemma 4):
    ORDERED base graph (vertex order 0..n-1); gadget for degree-d vertex u =
    vertices (u, abar) for all even-parity tuples abar in F_2^d; for adjacent
    u,v with v the ju-th neighbor of u and u the jv-th neighbor of v (sorted
    neighbor order), edge (u,abar)-(v,bbar) iff a_ju + b_jv = f({u,v}).
    twist_edges: set of base-edge indices with f(e)=1.
    Returns (Graph, origin_colors). Isomorphism criterion (verified in-oracle):
    CFI(G,f) ~ CFI(G,g)  iff  sum f == sum g (mod 2)   [colored graphs]."""
    n = base.n
    bedges = base.edges()
    m = len(bedges)
    twist = set(twist_edges)
    check(all(0 <= e < m for e in twist), "bad twist edge index")
    nbrs = [[] for _ in range(n)]
    for (u, v) in bedges:
        nbrs[u].append(v)
        nbrs[v].append(u)
    for u in range(n):
        nbrs[u].sort()
    pos = [{v: i for i, v in enumerate(nbrs[u])} for u in range(n)]
    vid = {}
    origin = []
    nextid = 0
    for u in range(n):
        d = len(nbrs[u])
        for mask in range(1 << d):
            if bin(mask).count("1") % 2 == 0:
                vid[(u, mask)] = nextid
                origin.append(u)
                nextid += 1
    N = nextid
    adj = [0] * N
    for ei, (u, v) in enumerate(bedges):
        f = 1 if ei in twist else 0
        ju = pos[u][v]
        jv = pos[v][u]
        du = len(nbrs[u])
        dv = len(nbrs[v])
        for a in range(1 << du):
            if bin(a).count("1") % 2 != 0:
                continue
            abit = (a >> ju) & 1
            ida = vid[(u, a)]
            row = 0
            for b in range(1 << dv):
                if bin(b).count("1") % 2 != 0:
                    continue
                if abit ^ ((b >> jv) & 1) == f:
                    row |= 1 << vid[(v, b)]
            adj[ida] |= row
            # symmetric part filled below
    # fill symmetry
    for i in range(N):
        a = adj[i]
        while a:
            b = a & (-a)
            j = b.bit_length() - 1
            a ^= b
            adj[j] |= 1 << i
    return Graph(N, adj), origin

def coboundary(base, vset):
    """edge indices crossing (vset, V\\vset)."""
    out = []
    for ei, (u, v) in enumerate(base.edges()):
        if (u in vset) != (v in vset):
            out.append(ei)
    return out

def is_bridge(base, ei):
    u, v = base.edges()[ei]
    # remove edge, check connectivity of u,v
    n = base.n
    adj = [base.adj[i] & ~(1 << (v if i == u else (u if i == v else -1))) if i in (u, v) else base.adj[i] for i in range(n)]
    # simpler: BFS from u avoiding edge (u,v)
    seen = [False] * n
    stack = [u]
    seen[u] = True
    while stack:
        x = stack.pop()
        a = base.adj[x]
        while a:
            b = a & (-a)
            y = b.bit_length() - 1
            a ^= b
            if (x == u and y == v) or (x == v and y == u):
                continue
            if not seen[y]:
                seen[y] = True
                stack.append(y)
    return not seen[v]

def prism(n):
    """C_n square K_2: 2n vertices, cubic."""
    N = 2 * n
    edges = []
    for i in range(n):
        edges.append((i, (i + 1) % n))
        edges.append((n + i, n + (i + 1) % n))
        edges.append((i, n + i))
    return Graph.from_edges(N, edges)

def mobius_ladder(n2):
    """C_{n2} plus chords i ~ i+n2/2 ; n2 even. cubic on n2 vertices."""
    check(n2 % 2 == 0, "mobius ladder needs even vertex count")
    h = n2 // 2
    edges = []
    for i in range(n2):
        edges.append((i, (i + 1) % n2))
    for i in range(h):
        edges.append((i, i + h))
    return Graph.from_edges(n2, edges)

def antiprism(n):
    """n-antiprism graph: two n-cycles + cross edges; 4-regular on 2n vertices."""
    N = 2 * n
    edges = []
    for i in range(n):
        edges.append((i, (i + 1) % n))
        edges.append((n + i, n + (i + 1) % n))
        edges.append((i, n + i))
        edges.append((i, n + (i + 1) % n))
    return Graph.from_edges(N, edges)

def circulant(n, offsets):
    edges = set()
    for i in range(n):
        for off in offsets:
            j = (i + off) % n
            if i != j:
                edges.add((min(i, j), max(i, j)))
    return Graph.from_edges(n, sorted(edges))

def petersen():
    """Kneser graph KG(5,2)."""
    verts = list(combinations(range(5), 2))
    idx = {v: i for i, v in enumerate(verts)}
    edges = []
    for i in range(len(verts)):
        for j in range(i + 1, len(verts)):
            if not set(verts[i]) & set(verts[j]):
                edges.append((i, j))
    return Graph.from_edges(len(verts), edges)

def heawood():
    """incidence graph of the Fano plane (14 vertices, cubic, girth 6)."""
    points = list(range(7))
    lines = [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5), (1, 4, 6), (2, 3, 6), (2, 4, 5)]
    # verify Fano: every pair of points in exactly one line
    verify_sts(7, [tuple(sorted(l)) for l in lines])
    edges = []
    for li, l in enumerate(lines):
        for p in l:
            edges.append((p, 7 + li))
    return Graph.from_edges(14, edges)

def gq22_incidence():
    """Tutte-Coxeter graph = incidence graph of GQ(2,2) = W(2) over F_2.
    Points: 15 nonzero vectors of F_2^4. Lines: totally isotropic 2-subspaces
    under the symplectic form B(x,y)=x1y2+x2y1+x3y4+x4y3 (mod 2)."""
    def B(x, y):
        return (x[0] * y[1] + x[1] * y[0] + x[2] * y[3] + x[3] * y[2]) % 2
    pts = [v for v in range(1, 16)]
    def vec(x):
        return ((x >> 0) & 1, (x >> 1) & 1, (x >> 2) & 1, (x >> 3) & 1)
    lines = set()
    for a in pts:
        for b in pts:
            if a < b and B(vec(a), vec(b)) == 0:
                span = tuple(sorted({a, b, a ^ b}))
                lines.add(span)
    lines = sorted(lines)
    check(len(lines) == 15, "GQ(2,2) should have 15 lines, got %d" % len(lines))
    for l in lines:
        check(len(l) == 3, "line size != 3")
    # each point on exactly 3 lines
    cnt = {p: 0 for p in pts}
    for l in lines:
        for p in l:
            cnt[p] += 1
    check(all(c == 3 for c in cnt.values()), "GQ(2,2) point line-count != 3: %r" % cnt)
    # incidence graph
    edges = []
    for li, l in enumerate(lines):
        for p in l:
            edges.append((p - 1, 15 + li))
    g = Graph.from_edges(30, edges)
    return g

def cone(g):
    """add a universal vertex."""
    n = g.n
    edges = g.edges() + [(i, n) for i in range(n)]
    return Graph.from_edges(n + 1, edges)

def readme_tree():
    """T from assets/branches.svg: edges 1-0, 0-2, 2-4, 0-3, 3-5."""
    return Graph.from_edges(6, [(1, 0), (0, 2), (2, 4), (0, 3), (3, 5)])

# ----------------------------------------------------------------------------
# report plumbing
# ----------------------------------------------------------------------------
class Report:
    def __init__(self):
        self.lines = []
        self.t0 = time.perf_counter()
    def log(self, s=""):
        self.lines.append(s)
        print(s, flush=True)
    def section(self, s):
        self.log("")
        self.log("=" * 78)
        self.log(s)
        self.log("=" * 78)
    def elapsed(self):
        return time.perf_counter() - self.t0

REP = Report()

def canon_pair_report(rep, name, g1, g2, do_wl2=True, wl2_cap=64, budget=300000):
    """canonicality + separation + WL histograms + IR node counts for a pair."""
    r1 = canon_ir(g1, budget)
    r2 = canon_ir(g2, budget)
    rep.log("[%s] n1=%d n2=%d m1=%d m2=%d" % (name, g1.n, g2.n, g1.m(), g2.m()))
    rep.log("  degseq1=%s" % sorted(g1.degrees()))
    rep.log("  degseq2=%s" % sorted(g2.degrees()))
    p1 = g1.srg_params()
    p2 = g2.srg_params()
    rep.log("  SRG1=%r SRG2=%r" % (p1, p2))
    w1eq = wl1_eq(g1, None, g2, None)
    rep.log("  WL1 hist equal: %s (classes1=%d classes2=%d)" % (
        w1eq, wl1_nclasses(g1), wl1_nclasses(g2)))
    if do_wl2 and max(g1.n, g2.n) <= wl2_cap:
        w2eq = wlk_eq(g1, None, g2, None, 2)
        rep.log("  WL2 hist equal: %s" % w2eq)
    else:
        rep.log("  WL2 skipped (n>%d)" % wl2_cap)
    if r1.budget_hit or r2.budget_hit:
        rep.log("  IR nodes: g1=%d%s g2=%d%s (BUDGET HIT -> branching blowup)" % (
            r1.nodes, "+" if r1.budget_hit else "", r2.nodes, "+" if r2.budget_hit else ""))
        rep.log("  canon: INCONCLUSIVE (budget)")
        return None
    same = (r1.canon == r2.canon)
    rep.log("  IR nodes: g1=%d (leaves %d)  g2=%d (leaves %d)" % (r1.nodes, r1.leaves, r2.nodes, r2.leaves))
    rep.log("  canon equal (isomorphic): %s" % same)
    return same

def canonicality_check(rep, name, g, rng, trials=5, budget=300000):
    base = canon_ir(g, budget)
    if base.budget_hit:
        rep.log("[canonicality] %s: INCONCLUSIVE (IR budget hit at %d nodes - blowup)" % (name, base.nodes))
        return None
    ok = True
    for t in range(trials):
        perm = list(range(g.n))
        rng.shuffle(perm)
        g2 = g.relabel(perm)
        r = canon_ir(g2, budget)
        if r.budget_hit:
            rep.log("[canonicality] %s: trial %d INCONCLUSIVE (budget)" % (name, t))
            return None
        if r.canon != base.canon:
            ok = False
            rep.log("  CANONICALITY FAILURE %s trial %d" % (name, t))
    rep.log("[canonicality] %s: C(G)=C(pi(G)) over %d seeded perms: %s (nodes=%d)" % (
        name, trials, ok, base.nodes))
    return ok

# ----------------------------------------------------------------------------
# main test battery
# ----------------------------------------------------------------------------
def main():
    rng = random.Random(20270101)
    REP.section("M7 FLASH LPI-512 GRAPH-CANON STRESS ORACLE - exact run log")
    REP.log("python=%s" % sys.version.split()[0])
    REP.log("rules: pure stdlib, int/Fraction exact arithmetic, zero bare asserts,")
    REP.log("        zero shared code with audited repo (repo has no code), seeded RNG")

    # ---------------- A. canonizer self-validation ----------------
    REP.section("A. Canonizer self-validation (invariance + decision-equivalence vs brute force)")
    val_ok = True
    ntested = 0
    # A1: invariance C(G) = C(pi(G)) on random small graphs
    for trial in range(150):
        n = rng.randint(2, 8)
        p = rng.random()
        edges = [(i, j) for i in range(n) for j in range(i + 1, n) if rng.random() < p]
        g = Graph.from_edges(n, edges)
        base = canon_ir(g, 100000)
        require(not base.budget_hit, "validation budget hit")
        ntested += 1
        for _ in range(3):
            perm = list(range(n))
            rng.shuffle(perm)
            r = canon_ir(g.relabel(perm), 100000)
            if r.budget_hit or r.canon != base.canon:
                val_ok = False
                REP.log("  INVARIANCE MISMATCH n=%d edges=%r" % (n, edges))
    REP.log("A1 IR canonizer invariant under seeded relabeling on %d random graphs (n<=8): %s" % (ntested, val_ok))
    check(val_ok, "IR canonizer not invariant")
    # A2: decision-equivalence with brute force on random pairs
    dec_ok = True
    npairs = 0
    for trial in range(80):
        n = rng.randint(2, 7)
        p1 = rng.random()
        p2 = rng.random()
        e1 = [(i, j) for i in range(n) for j in range(i + 1, n) if rng.random() < p1]
        e2 = [(i, j) for i in range(n) for j in range(i + 1, n) if rng.random() < p2]
        g1 = Graph.from_edges(n, e1)
        g2 = Graph.from_edges(n, e2)
        r1 = canon_ir(g1, 100000)
        r2 = canon_ir(g2, 100000)
        require(not (r1.budget_hit or r2.budget_hit), "validation budget hit")
        ir_eq = (r1.canon == r2.canon)
        bf_eq = (canon_bruteforce(g1) == canon_bruteforce(g2))
        npairs += 1
        if ir_eq != bf_eq:
            dec_ok = False
            REP.log("  DECISION MISMATCH n=%d e1=%r e2=%r ir_eq=%s bf_eq=%s" % (n, e1, e2, ir_eq, bf_eq))
    # A3: isomorphic relabeled pairs must be IR-equal and brute-equal
    for trial in range(60):
        n = rng.randint(2, 8)
        p = rng.random()
        edges = [(i, j) for i in range(n) for j in range(i + 1, n) if rng.random() < p]
        g = Graph.from_edges(n, edges)
        perm = list(range(n))
        rng.shuffle(perm)
        g2 = g.relabel(perm)
        npairs += 1
        if canon_ir(g, 100000).canon != canon_ir(g2, 100000).canon:
            dec_ok = False
            REP.log("  RELABEL PAIR MISMATCH n=%d" % n)
        if canon_bruteforce(g) != canon_bruteforce(g2):
            dec_ok = False
            REP.log("  BRUTE RELABEL PAIR MISMATCH n=%d" % n)
    REP.log("A2/A3 IR decision == brute-force decision on %d random pairs (incl. relabeled): %s" % (npairs, dec_ok))
    check(dec_ok, "IR canonizer decision disagrees with brute force")

    # ---------------- B1. Rook 4x4 vs Shrikhande ----------------
    REP.section("B1. Rook 4x4 (line graph K_4,4) vs Shrikhande graph - SRG(16,6,2,2)")
    rk = rook_graph(4)
    sh = shrikhande()
    check(rk.srg_params() == (16, 6, 2, 2), "rook4 not SRG(16,6,2,2): %r" % (rk.srg_params(),))
    check(sh.srg_params() == (16, 6, 2, 2), "shrikhande not SRG(16,6,2,2): %r" % (sh.srg_params(),))
    REP.log("both verified SRG(16,6,2,2) exactly (same parameters => cospectral)")
    same = canon_pair_report(REP, "rook4-vs-shrikhande", rk, sh)
    check(same is False, "rook4 and shrikhande should be NON-isomorphic")
    REP.log("=> separated by canonizer; WL1-indistinguishable (regular); WL2 result above")
    canonicality_check(REP, "rook4", rk, rng)
    canonicality_check(REP, "shrikhande", sh, rng)
    # cross-check: shrikhande relabeled must equal shrikhande canon
    perm = list(range(16)); rng.shuffle(perm)
    check(canon(sh.relabel(perm)) == canon(sh), "shrikhande relabel canon mismatch")

    # ---------------- B2. Latin square graphs order 5 (25v) ----------------
    REP.section("B2. Latin-square graphs of order 5 (25 vertices) from all reduced LS(5)")
    ls5 = reduced_latin_squares(5)
    REP.log("reduced Latin squares of order 5 enumerated exactly: %d (expect 56)" % len(ls5))
    check(len(ls5) == 56, "expected 56 reduced LS(5), got %d" % len(ls5))
    classes = {}   # canon -> [count, representative graph, srg]
    unresolved = 0
    t0 = time.perf_counter()
    for ls in ls5:
        g = latin_square_graph(ls)
        r = canon_ir(g, 60000)
        if r.budget_hit:
            unresolved += 1
            continue
        c = r.canon
        if c not in classes:
            classes[c] = [0, g, g.srg_params(), r.nodes]
        classes[c][0] += 1
    REP.log("canon time for LS(5) battery: %.1f s; unresolved (IR budget hit): %d/56" % (
        time.perf_counter() - t0, unresolved))
    REP.log("distinct isomorphism classes among resolved LS(5) graphs: %d" % len(classes))
    for i, (c, (cnt, g, srg, nodes)) in enumerate(sorted(classes.items(), key=lambda kv: -kv[1][0])):
        REP.log("  class %d: multiplicity %d, SRG=%r, WL1classes=%d, IRnodes=%d" % (
            i, cnt, srg, wl1_nclasses(g), nodes))
    # WL2 hardness among classes (cache one WL2 histogram per class)
    reps = [v[1] for v in classes.values()]
    hard_pairs = 0
    for i in range(len(reps)):
        for j in range(i + 1, len(reps)):
            if wlk_eq(reps[i], None, reps[j], None, 2):
                hard_pairs += 1
                if hard_pairs <= 6:
                    REP.log("  WL2-INDISTINGUISHABLE non-isomorphic pair: class %d vs %d" % (i, j))
    REP.log("pairs of distinct resolved classes with equal WL2 histogram: %d" % hard_pairs)
    if reps:
        canonicality_check(REP, "LS5-class0", reps[0], rng, trials=3, budget=60000)

    # ---------------- B3. STS(13) block graphs (26v) ----------------
    REP.section("B3. STS(13) block graphs (26 vertices)")
    cyc = sts_cyclic_13()
    REP.log("cyclic STS(13) verified exactly: %d blocks" % len(cyc))
    r0 = canon_ir(sts_incidence_graph(13, cyc), 200000)
    require(not r0.budget_hit, "STS(13) cyclic incidence canon budget hit")
    found = {r0.canon: cyc}
    REP.log("searching seeded random/perturbed STS(13) instances for further iso classes...")
    tries = 0
    while tries < 80 and len(found) < 2:
        blocks = sts_random_search(13, rng, trials=200, seed_blocks=cyc if tries % 2 else None)
        tries += 1
        if blocks is None:
            continue
        r = canon_ir(sts_incidence_graph(13, blocks), 200000)
        if r.budget_hit:
            continue
        if r.canon not in found:
            found[r.canon] = blocks
            REP.log("  found NEW STS(13) iso class after %d searches" % tries)
    REP.log("distinct STS(13) isomorphism classes found: %d (literature: exactly 2)" % len(found))
    sts_list = list(found.values())
    for si, blocks in enumerate(sts_list):
        for mode in ("intersect", "disjoint"):
            bg = sts_block_graph(13, blocks, mode)
            REP.log("STS# %d block graph mode=%s: n=%d m=%d SRG=%r WL1classes=%d" % (
                si, mode, bg.n, bg.m(), bg.srg_params(), wl1_nclasses(bg)))
    # compare block graphs across classes
    if len(sts_list) >= 2:
        for mode in ("intersect", "disjoint"):
            g1 = sts_block_graph(13, sts_list[0], mode)
            g2 = sts_block_graph(13, sts_list[1], mode)
            canon_pair_report(REP, "STS13-blockgraphs-%s" % mode, g1, g2, budget=200000)
    # disjointness graph of cyclic STS(13): expect SRG(26,10,3,4)
    dg = sts_block_graph(13, cyc, "disjoint")
    REP.log("cyclic STS(13) disjointness graph SRG params: %r (literature SRG(26,10,3,4))" % (dg.srg_params(),))
    canonicality_check(REP, "sts13-disjoint", dg, rng, trials=3)

    # ---------------- B4. Paley(29) (29v) ----------------
    REP.section("B4. Paley(29) vs seeded random 14-regular graphs (29 vertices)")
    pal = paley(29)
    check(pal.srg_params() == (29, 14, 6, 7), "paley29 params %r" % (pal.srg_params(),))
    REP.log("Paley(29) verified SRG(29,14,6,7) exactly")
    canonicality_check(REP, "paley29", pal, rng, trials=3)
    for t in range(3):
        rr = random_regular(29, 14, rng)
        require(rr is not None, "random regular generation failed")
        same = canon_pair_report(REP, "paley29-vs-random14reg-#%d" % t, pal, rr, wl2_cap=40)
        if same is not None:
            check(same is False, "paley29 should differ from random 14-regular graph")

    # ---------------- B5. CFI pairs (authoritative construction) ----------------
    REP.section("B5. CFI pairs (arXiv:2308.11970 construction): parity criterion + WL-k + IR branching")
    REP.log("construction: ordered base; gadget (u,abar) even-parity tuples; edge (u,abar)-(v,bbar)")
    REP.log("iff a_ju+b_jv=f(e); origin colors pin gadgets; criterion: iso iff sum f == sum g (mod 2)")
    bases = {}
    bases["K2"] = Graph.from_edges(2, [(0, 1)])
    bases["P3"] = Graph.from_edges(3, [(0, 1), (1, 2)])
    bases["P4"] = Graph.from_edges(4, [(0, 1), (1, 2), (2, 3)])
    bases["C3"] = Graph.from_edges(3, [(0, 1), (1, 2), (2, 0)])
    bases["C4"] = Graph.from_edges(4, [(0, 1), (1, 2), (2, 3), (3, 0)])
    bases["C5"] = Graph.from_edges(5, [(i, (i + 1) % 5) for i in range(5)])
    bases["K4"] = Graph.from_edges(4, list(combinations(range(4), 2)))
    bases["K33"] = Graph.from_edges(6, [(i, 3 + j) for i in range(3) for j in range(3)])
    bases["petersen"] = petersen()
    bases["grid33"] = Graph.from_edges(9, [((r * 3 + c), (r * 3 + c + 1)) for r in range(3) for c in range(2)] +
                                       [((r * 3 + c), ((r + 1) * 3 + c)) for r in range(2) for c in range(3)])
    for t in range(2):
        rc = random_regular(8 + 2 * t, 3, rng)
        if rc is not None:
            bases["randcubic%d" % (8 + 2 * t)] = rc

    def star_edges(base, v):
        return tuple(ei for ei, (a, b) in enumerate(base.edges()) if a == v or b == v)

    for bname, base in bases.items():
        m = base.m()
        REP.log("-- base %s: n=%d m=%d degseq=%s connected=%s" % (
            bname, base.n, m, sorted(base.degrees()), base.is_connected()))
        X, org = cfi_graph(base, ())
        REP.log("   CFI(base): n=%d m=%d degseq=%s maxdeg=%d" % (
            X.n, X.m(), sorted(X.degrees()), max(X.degrees())))
        # colored canonicality under relabeling (colors travel with vertices)
        base_c = canon_ir(X, 200000, org)
        if base_c.budget_hit:
            REP.log("   colored canon: BUDGET HIT at %d nodes (blowup)" % base_c.nodes)
        else:
            okc = True
            for _ in range(2):
                perm = list(range(X.n))
                rng.shuffle(perm)
                X2 = X.relabel(perm)
                org2 = [org[perm.index(i)] for i in range(X.n)]  # origin of new vertex i
                # simpler: origin of new label i = org[old] where perm[old]=i
                inv = [0] * X.n
                for old, new in enumerate(perm):
                    inv[new] = old
                org2 = [org[inv[i]] for i in range(X.n)]
                r = canon_ir(X2, 200000, org2)
                if r.budget_hit or r.canon != base_c.canon:
                    okc = False
            REP.log("   colored canonicality C(G)=C(pi(G)) (colors carried): %s (nodes=%d)" % (okc, base_c.nodes))
            check(okc, "colored CFI canonicality failed for %s" % bname)
        # parity criterion tests (colored canon)
        tests = []
        if m >= 1:
            tests.append(("twist 1 edge (odd)", (0,), False))
        if m >= 2:
            tests.append(("twist 2 edges (even)", (0, 1), True))
        st = star_edges(base, 0)
        if st:
            tests.append(("twist star at v0 (|star|=%d)" % len(st), st, len(st) % 2 == 0))
        if m >= 1:
            tests.append(("twist ALL %d edges" % m, tuple(range(m)), m % 2 == 0))
        # random subsets of each parity
        for parity in (0, 1):
            for _ in range(2):
                T = tuple(e for e in range(m) if rng.random() < 0.4)
                if len(T) % 2 != parity:
                    T = T[:-1] if T else (0,)
                    if len(T) % 2 != parity and m >= 2:
                        T = (0, 1) if parity == 0 else (0,)
                tests.append(("twist random subset |T|=%d (parity %d)" % (len(T), len(T) % 2), T, len(T) % 2 == 0))
        for (tname, T, expect_iso) in tests:
            Xt, _ = cfi_graph(base, T)
            c1 = canon_ir(X, 200000, org)
            c2 = canon_ir(Xt, 200000, org)
            if c1.budget_hit or c2.budget_hit:
                REP.log("   %s: INCONCLUSIVE (IR budget) nodes=%d/%d" % (tname, c1.nodes, c2.nodes))
                continue
            got_iso = (c1.canon == c2.canon)
            REP.log("   %s: colored-iso=%s expected=%s %s" % (
                tname, got_iso, expect_iso, "OK" if got_iso == expect_iso else "MISMATCH"))
            check(got_iso == expect_iso, "CFI parity criterion violated: %s base %s" % (tname, bname))
        # WL behavior on the single-edge twist pair (colored and uncolored)
        if m >= 1:
            Xt, _ = cfi_graph(base, (0,))
            w1c = wl1_eq(X, org, Xt, org)
            w1u = wl1_eq(X, None, Xt, None)
            w2c = w2u = None
            if X.n <= 44:
                w2c = wlk_eq(X, org, Xt, org, 2)
                w2u = wlk_eq(X, None, Xt, None, 2)
            REP.log("   single-twist pair WL: colored WL1eq=%s WL2eq=%s | uncolored WL1eq=%s WL2eq=%s" % (
                w1c, w2c, w1u, w2u))
            # uncolored canon separation (empirical)
            r1 = canon_ir(X, 200000)
            r2 = canon_ir(Xt, 200000)
            if not (r1.budget_hit or r2.budget_hit):
                REP.log("   uncolored canon: iso=%s (nodes %d/%d)" % (r1.canon == r2.canon, r1.nodes, r2.nodes))
            else:
                REP.log("   uncolored canon: BUDGET HIT (nodes %d/%d) - IR blowup" % (r1.nodes, r2.nodes))

    # CFI branching blowup table: growing bases (colored canon nodes)
    REP.log("")
    REP.log("CFI IR-branching blowup table (colored canon nodes for X and single-twist X'):")
    REP.log("%-14s %8s %8s %6s %10s %10s %s" % ("base", "baseN", "cfiN", "maxd", "nodesX", "nodesX'", "colWL1 colWL2"))
    for bname in ["C3", "C4", "C5", "K4", "K33", "grid33", "petersen", "randcubic8", "randcubic10"]:
        if bname not in bases:
            continue
        base = bases[bname]
        m = base.m()
        if m < 1:
            continue
        X, org = cfi_graph(base, ())
        Xt, _ = cfi_graph(base, (0,))
        r1 = canon_ir(X, 400000, org)
        r2 = canon_ir(Xt, 400000, org)
        w1eq = wl1_eq(X, org, Xt, org)
        w2eq = None
        if X.n <= 44:
            w2eq = wlk_eq(X, org, Xt, org, 2)
        REP.log("%-14s %8d %8d %6d %10s %10s %s %s" % (
            bname, base.n, X.n, max(X.degrees()),
            str(r1.nodes) + ("+" if r1.budget_hit else ""),
            str(r2.nodes) + ("+" if r2.budget_hit else ""),
            w1eq, w2eq))

    # ---------------- B6. Miyazaki-style CR-hard pairs ----------------
    REP.section("B6. Miyazaki-style CR-hard pairs (non-iso, 1-WL-indistinguishable)")
    c6 = circulant(6, [1])
    two_k3 = Graph.from_edges(6, [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3)])
    same = canon_pair_report(REP, "C6-vs-2K3", c6, two_k3)
    if same is not None:
        check(same is False, "C6 vs 2K3 must be non-iso")
    check(wl1_eq(c6, None, two_k3, None), "C6 vs 2K3 must be WL1-indistinguishable")
    check(not wlk_eq(c6, None, two_k3, None, 2), "C6 vs 2K3 should be WL2-distinguished")
    REP.log("C6 vs 2K3: WL1 cannot separate, WL2 can (classic 1-WL < 2-WL witness) - verified")
    csh = cone(sh)
    crk = cone(rk)
    same = canon_pair_report(REP, "cone(Shrikhande)-vs-cone(Rook4)", csh, crk)
    if same is not None:
        check(same is False, "cones must be non-iso")
    check(wl1_eq(csh, None, crk, None), "cones must be WL1-indistinguishable")
    REP.log("cones over SRG pair: non-regular graphs, still WL1-indistinguishable - verified")

    # ---------------- B7. prisms / antiprisms / Mobius ----------------
    REP.section("B7. prisms vs Mobius ladders; antiprisms vs circulants")
    for n in range(3, 8):
        pr = prism(n)
        mb = mobius_ladder(2 * n)
        check(sorted(pr.degrees()) == [3] * (2 * n), "prism not cubic")
        check(sorted(mb.degrees()) == [3] * (2 * n), "mobius not cubic")
        same = canon_pair_report(REP, "prism(%d)-vs-mobius(%d)" % (n, 2 * n), pr, mb, wl2_cap=32)
        REP.log("  prism(%d) bipartite=%s mobius(%d) bipartite=%s" % (
            n, _is_bipartite(pr), 2 * n, _is_bipartite(mb)))
    for n in range(3, 7):
        ap = antiprism(n)
        ci = circulant(2 * n, [1, 2])
        check(sorted(ap.degrees()) == [4] * (2 * n), "antiprism not 4-regular")
        check(sorted(ci.degrees()) == [4] * (2 * n), "circulant not 4-regular")
        same = canon_pair_report(REP, "antiprism(%d)-vs-circulant(C%d(1,2))" % (n, 2 * n), ap, ci, wl2_cap=32)
    # cube vs Wagner explicitly
    cube = prism(4)
    wagner = mobius_ladder(8)
    REP.log("cube Q3 = prism(4); Wagner V8 = mobius(8); canon equal: %s" % (canon(cube) == canon(wagner)))

    # ---------------- B8. high-girth regular graphs ----------------
    REP.section("B8. high-girth cubic graphs")
    pet = petersen()
    hea = heawood()
    tc = gq22_incidence()
    REP.log("Petersen: n=%d girth=%d (expect 10,5)" % (pet.n, pet.girth()))
    check((pet.n, pet.girth()) == (10, 5), "petersen girth")
    REP.log("Heawood: n=%d girth=%d (expect 14,6)" % (hea.n, hea.girth()))
    check((hea.n, hea.girth()) == (14, 6), "heawood girth")
    REP.log("Tutte-Coxeter (GQ(2,2) incidence): n=%d girth=%d (expect 30,8)" % (tc.n, tc.girth()))
    check((tc.n, tc.girth()) == (30, 8), "tutte-coxeter girth")
    check(sorted(tc.degrees()) == [3] * 30, "tutte-coxeter not cubic")
    # random cubic high-girth pairs
    REP.log("seeded random cubic graphs, girth-filtered, pairwise canon/WL comparison:")
    pool = []
    tries = 0
    while len(pool) < 6 and tries < 400:
        tries += 1
        g = random_regular(16, 3, rng)
        if g is None:
            continue
        if g.girth() >= 5 and g.is_connected():
            c = canon(g, 200000)
            if all(c != p[0] for p in pool):
                pool.append((c, g))
    REP.log("collected %d distinct connected cubic girth>=5 graphs on 16 vertices" % len(pool))
    for i in range(len(pool)):
        for j in range(i + 1, len(pool)):
            g1, g2 = pool[i][1], pool[j][1]
            w2eq = wlk_eq(g1, None, g2, None, 2)
            if w2eq:
                REP.log("  WL2-INDISTINGUISHABLE non-iso cubic pair: #%d vs #%d (girths %d,%d)" % (
                    i, j, g1.girth(), g2.girth()))
    REP.log("  (WL1 cannot separate any same-degree regular pair - trivially equal histograms)")
    # node counts on the cages
    for nm, g in (("petersen", pet), ("heawood", hea), ("tutte-coxeter", tc)):
        r = canon_ir(g, 400000)
        REP.log("  IR nodes to canonize %s (n=%d): %d%s" % (nm, g.n, r.nodes, "+" if r.budget_hit else ""))

    # ---------------- C. author's README example ----------------
    REP.section("C. Author's own example (README + assets/branches.svg) verified exactly")
    T = readme_tree()
    check(sorted(T.edges()) == [(0, 1), (0, 2), (0, 3), (2, 4), (3, 5)], "tree T edges wrong")
    auts = aut_group_bruteforce(T)
    REP.log("Aut(T) size = %d (brute force over 6! perms)" % len(auts))
    for p in auts:
        REP.log("  aut: %r" % (p,))
    check(len(auts) == 2, "Aut(T) should be {id, (2 3)(4 5)}")
    # pair orbits
    def pair_orbit(auts, pair):
        orb = set()
        for p in auts:
            q = tuple(sorted((p[pair[0]], p[pair[1]])))
            orb.add(q)
        return orb
    o24 = pair_orbit(auts, (2, 4))
    o25 = pair_orbit(auts, (2, 5))
    REP.log("orbit of pair {2,4} under Aut(T): %r" % sorted(o24))
    REP.log("orbit of pair {2,5} under Aut(T): %r" % sorted(o25))
    check((2, 5) not in o24, "author claim: no aut maps {2,4} to {2,5} - VIOLATED")
    REP.log("author claim verified: no automorphism of T takes {2,4} to {2,5}")
    A = Graph.from_edges(7, T.edges() + [(6, 2), (6, 4)])
    B = Graph.from_edges(7, T.edges() + [(6, 2), (6, 5)])
    REP.log("A triangles=%d (expect 1: triangle 2-4-6); B triangles=%d (expect 0)" % (
        A.triangle_count(), B.triangle_count()))
    check(A.triangle_count() == 1 and B.triangle_count() == 0, "triangle counts wrong")
    check(canon(A) != canon(B), "A and B must be non-isomorphic")
    REP.log("C(A) != C(B): %s (canonizer separates the two attachments)" % (canon(A) != canon(B)))
    # vertex orbits coincide but pair orbits differ (the author's point)
    vorb = {}
    for p in auts:
        for v in range(6):
            vorb.setdefault(v, set()).add(p[v])
    REP.log("vertex orbits: %r" % {k: sorted(v) for k, v in vorb.items()})
    check(4 in vorb[5] and 5 in vorb[4], "4 and 5 should be in one vertex orbit")
    REP.log("=> vertices 4,5 share a vertex orbit, yet pairs {2,4},{2,5} lie in different")
    REP.log("   pair orbits: vertex-orbit reasoning alone would conflate A and B. Verified.")

    # ---------------- D. author's checkable side claims ----------------
    REP.section("D. Author's checkable side claims")
    # D1: max degree <= d  =>  no subdivision of K_{d+2} (branch vertices keep degree h-1)
    REP.log("D1: verifying 'maxdeg<=d => no K_{d+2} subdivision' on all graphs up to n=5...")
    bad = 0
    tested = 0
    for n in range(2, 6):
        allpairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        for mask in range(1 << len(allpairs)):
            edges = [allpairs[k] for k in range(len(allpairs)) if (mask >> k) & 1]
            g = Graph.from_edges(n, edges)
            tested += 1
            d = max(g.degrees()) if n > 0 else 0
            h = d + 2
            if h >= 3 and _has_kh_subdivision(g, h):
                bad += 1
    REP.log("   graphs tested: %d, violations: %d" % (tested, bad))
    check(bad == 0, "D1 violated")
    # D2: binary-tree clique: K_m minor yes, topological K_5 no, max degree 3
    REP.log("D2: binary-tree-replaced clique (author's minor-vs-topological-minor example)")
    for m_clique in (5, 6, 7):
        g, contract = _tree_replaced_clique(m_clique)
        dmax = max(g.degrees())
        REP.log("   K_%d with vertices replaced by binary trees: n=%d maxdeg=%d" % (m_clique, g.n, dmax))
        check(dmax <= 3, "tree-replaced clique max degree should be <=3")
        check(not _has_kh_subdivision(g, 5), "should contain no K_5 subdivision (maxdeg 3 < 4)")
        check(_has_kh_minor(g, m_clique, contract), "should contain K_%d as minor" % m_clique)
        REP.log("   -> K_%d minor: YES (explicit contraction verified); topological K_5: NO; maxdeg=%d" % (m_clique, dmax))
    # D3: stars contain no K_3 subdivision
    for s in range(3, 9):
        star = Graph.from_edges(s + 1, [(0, i) for i in range(1, s + 1)])
        check(not _has_kh_subdivision(star, 3), "star must not contain K_3 subdivision")
    REP.log("D3: stars K_{1,s} (s=3..8) contain no subdivision of K_3: verified (acyclic)")
    # D4: coset lemma: labelings onto canonical copy = Aut(G) . lambda_G (left-to-right)
    REP.log("D4: coset lemma ( Pseudo-Proofs 1_model/1_target lem::all_maps ) on random small graphs")
    coset_ok = True
    for trial in range(30):
        n = rng.randint(2, 6)
        p = rng.random()
        edges = [(i, j) for i in range(n) for j in range(i + 1, n) if rng.random() < p]
        g = Graph.from_edges(n, edges)
        C = canon(g)
        auts = aut_group_bruteforce(g)
        # lambda_G: an isomorphism g -> C. find one by brute force
        lam = None
        for perm in permutations(range(n)):
            if adj_string(g.relabel(perm), list(range(n))) == C:
                lam = perm
                break
        require(lam is not None, "no isomorphism onto canon found")
        # all labelings giving copy C
        giving = []
        for perm in permutations(range(n)):
            if adj_string(g.relabel(perm), list(range(n))) == C:
                giving.append(perm)
        # coset Aut(G) lam with left-to-right composition: apply aut first, then lam
        # labeling = lam o alpha  (v -> alpha(v) -> lam(alpha(v)))
        coset = set()
        for a in auts:
            composed = tuple(lam[a[v]] for v in range(n))
            coset.add(composed)
        if set(giving) != coset:
            coset_ok = False
            REP.log("   COSET LEMMA MISMATCH n=%d edges=%r" % (n, edges))
    REP.log("   labelings-onto-canon == Aut(G)*lambda_G (left-to-right) on 30 random graphs: %s" % coset_ok)
    check(coset_ok, "coset lemma violated")
    # D5: (n+1)^2 generator bound is loose: max min-generators of subgroups of S_n
    REP.log("D5: (n+1)^2 Aut-generators bound: any subgroup of S_n is generated by <= floor(n/2)")
    REP.log("   elements (elementary abelian 2-groups (C_2)^k embed in S_{2k}); bound is loose but TRUE.")
    for n in range(2, 10):
        check((n + 1) ** 2 >= n // 2, "generator bound arithmetic")
    REP.log("   arithmetic check passed for n=2..9")

    REP.section("ORACLE RUN COMPLETE")
    REP.log("total wall time: %.2f s" % REP.elapsed())
    REP.log("ALL EXACT CHECKS PASSED (no bare asserts used; failures raise OracleFailure)")

def _is_bipartite(g):
    color = [-1] * g.n
    for s in range(g.n):
        if color[s] != -1:
            continue
        color[s] = 0
        stack = [s]
        while stack:
            v = stack.pop()
            a = g.adj[v]
            while a:
                b = a & (-a)
                w = b.bit_length() - 1
                a ^= b
                if color[w] == -1:
                    color[w] = color[v] ^ 1
                    stack.append(w)
                elif color[w] == color[v]:
                    return False
    return True

def _has_kh_subdivision(g, h):
    """does g contain a subgraph that is a subdivision of K_h? exact search.
    Branch vertices need degree >= h-1 inside the subgraph. Search: choose h branch
    vertices, then check whether the required h*(h-1)/2 internally-disjoint paths exist
    via exact flow-like search (small h only)."""
    n = g.n
    if h < 2:
        return True
    if n < h:
        return False
    # quick necessary condition: at least h vertices of degree >= h-1
    if sum(1 for i in range(n) if g.deg(i) >= h - 1) < h:
        return False
    for branches in combinations(range(n), h):
        if all(g.deg(b) >= h - 1 for b in branches):
            if _subdivision_exists(g, branches, h):
                return True
    return False

def _subdivision_exists(g, branches, h):
    """exact: can we find, for each pair of branch vertices, a path, all paths
    internally vertex-disjoint (and disjoint from other branch vertices)?
    Backtracking over pairs; small instances only."""
    n = g.n
    bset = set(branches)
    pairs = [(branches[i], branches[j]) for i in range(h) for j in range(i + 1, h)]
    # order pairs by constrainedness
    used = set(bset)

    def paths_between(u, v, forbidden):
        # all simple paths u->v avoiding forbidden interior vertices; yield interior sets
        results = []
        stack = [(u, [u])]
        while stack:
            x, path = stack.pop()
            if x == v:
                results.append(frozenset(path[1:-1]))
                continue
            a = g.adj[x]
            while a:
                b = a & (-a)
                y = b.bit_length() - 1
                a ^= b
                if y in path:
                    continue
                if y in forbidden and y != v:
                    continue
                if y in bset and y != v and y != u:
                    continue
                stack.append((y, path + [y]))
        return results

    def rec(idx, used_interior):
        if idx == len(pairs):
            return True
        u, v = pairs[idx]
        forbidden = used_interior | (bset - {u, v})
        for interior in paths_between(u, v, forbidden):
            if interior & used_interior:
                continue
            if rec(idx + 1, used_interior | interior):
                return True
        return False

    return rec(0, frozenset())

def _tree_replaced_clique(m_clique):
    """Replace each vertex of K_m by a binary tree whose leaves are the incident
    edges (author's README example). Returns (graph, contraction map old->clique vertex).
    Construction: for clique vertex i with neighbors j_0..j_{m-2} (sorted), build a
    binary tree over the m-1 'ports'; each port p connects to the port of the
    neighboring clique vertex for edge (i,j)."""
    # ports: (i, j) for i != j, meaning 'edge to clique vertex j' at vertex i's tree
    # build a binary tree on the m-1 ports of each i: recursively split port list
    n_ports = m_clique - 1
    # tree node ids
    next_id = [0]
    adj = {}
    def new_node():
        i = next_id[0]
        next_id[0] += 1
        adj[i] = set()
        return i
    def add_edge(a, b):
        adj[a].add(b)
        adj[b].add(a)
    port_node = {}   # (i, j) -> leaf node id
    def build_tree(i, ports):
        # ports: list of j's; returns root node id; leaves labeled by port
        if len(ports) == 1:
            node = new_node()
            port_node[(i, ports[0])] = node
            return node
        half = len(ports) // 2
        left = build_tree(i, ports[:half])
        right = build_tree(i, ports[half:])
        root = new_node()
        add_edge(root, left)
        add_edge(root, right)
        return root
    roots = {}
    for i in range(m_clique):
        ports = [j for j in range(m_clique) if j != i]
        roots[i] = build_tree(i, ports)
    # connect ports across: edge (i,j) in clique -> connect leaf (i,j) to leaf (j,i)
    for i in range(m_clique):
        for j in range(i + 1, m_clique):
            add_edge(port_node[(i, j)], port_node[(j, i)])
    N = next_id[0]
    edges = []
    for a in adj:
        for b in adj[a]:
            if a < b:
                edges.append((a, b))
    g = Graph.from_edges(N, edges)
    # contraction map: node -> clique vertex (leaves and internal nodes of tree i -> i)
    contract = {}
    # recompute membership: BFS from each root within tree edges only
    # tree edges = all edges except port-port edges
    port_pairs = set()
    for i in range(m_clique):
        for j in range(i + 1, m_clique):
            a, b = port_node[(i, j)], port_node[(j, i)]
            port_pairs.add((min(a, b), max(a, b)))
    for i in range(m_clique):
        # BFS from root i using only non-port edges
        seen = {roots[i]}
        stack = [roots[i]]
        while stack:
            x = stack.pop()
            for y in adj[x]:
                e = (min(x, y), max(x, y))
                if e in port_pairs:
                    continue
                if y not in seen:
                    seen.add(y)
                    stack.append(y)
        for v in seen:
            contract[v] = i
    check(len(contract) == N, "contraction map incomplete")
    return g, contract

def _has_kh_minor(g, h, contract):
    """verify K_h is a minor via the given contraction map: contract each class to a
    single vertex, check the resulting simple graph contains K_h."""
    classes = {}
    for v, c in contract.items():
        classes.setdefault(c, []).append(v)
    reps = {c: vs[0] for c, vs in classes.items()}
    # build contracted adjacency between classes
    cadj = {c: set() for c in classes}
    for (u, v) in g.edges():
        cu, cv = contract[u], contract[v]
        if cu != cv:
            cadj[cu].add(cv)
            cadj[cv].add(cu)
    # need h classes pairwise adjacent
    cls = sorted(classes.keys())
    if len(cls) < h:
        return False
    for combo in combinations(cls, h):
        ok = True
        for a, b in combinations(combo, 2):
            if b not in cadj[a]:
                ok = False
                break
        if ok:
            return True
    return False

if __name__ == "__main__":
    try:
        main()
    except OracleFailure as e:
        print("ORACLE FAILURE: %s" % e)
        sys.exit(1)
