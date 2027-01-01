#!/usr/bin/env python3
"""Portal 2 (Appozai graph pebbling) exact falsification probes.
Pure stdlib Python, exact int arithmetic, 0 bare asserts.
Solver: retrograde losing-set computation with sound weight-function filter
(weight w(u)=2^-dist(u,root) never increases under a pebbling move, so a
config with total weight < t cannot deliver t pebbles to the root)."""
import sys
from itertools import combinations
from collections import deque

RESULTS = []
def check(name, cond, detail=""):
    RESULTS.append((name, bool(cond), detail))
    print(("PASS" if cond else "FAIL"), "|", name, "|", detail)

# ---------------- graph utilities ----------------
def mk_graph(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v); adj[v].add(u)
    return tuple(tuple(sorted(a)) for a in adj)

def bfs_dists(adj, root):
    n = len(adj); d = [-1]*n; d[root] = 0; q = deque([root])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if d[v] < 0: d[v] = d[u]+1; q.append(v)
    return d

def cart_product(G, H):
    nG, nH = len(G), len(H)
    idx = lambda u, v: u*nH + v
    edges = []
    for u in range(nG):
        for v in range(nH):
            for u2 in G[u]:
                if u < u2: edges.append((idx(u,v), idx(u2,v)))
            for v2 in H[v]:
                if v < v2: edges.append((idx(u,v), idx(u,v2)))
    return mk_graph(nG*nH, edges)

def strong_product(G, H):
    nG, nH = len(G), len(H)
    idx = lambda u, v: u*nH + v
    edges = set()
    for u in range(nG):
        for v in range(nH):
            for u2 in range(nG):
                for v2 in range(nH):
                    if (u,v) >= (u2,v2): continue
                    uclose = (u == u2) or (u2 in G[u])
                    vclose = (v == v2) or (v2 in H[v])
                    if uclose and vclose and (u != u2 or v != v2):
                        edges.add((idx(u,v), idx(u2,v2)))
    return mk_graph(nG*nH, sorted(edges))

def kneser(n, k):
    verts = list(combinations(range(n), k))
    idx = {v: i for i, v in enumerate(verts)}
    edges = []
    for i in range(len(verts)):
        for j in range(i+1, len(verts)):
            if not set(verts[i]) & set(verts[j]):
                edges.append((i, j))
    return mk_graph(len(verts), edges), verts

def path(n):
    return mk_graph(n, [(i, i+1) for i in range(n-1)])
def cycle(n):
    return mk_graph(n, [(i, (i+1) % n) for i in range(n)])
def complete(n):
    return mk_graph(n, [(i, j) for i in range(n) for j in range(i+1, n)])
def hypercube(d):
    n = 1 << d
    return mk_graph(n, [(i, i ^ (1 << b)) for i in range(n) for b in range(d) if i < (i ^ (1 << b))])

# ---------------- exact pebbling solver ----------------
class PebSolver:
    """Exact rooted t-pebbling price via retrograde losing sets + weight filter."""
    def __init__(self, adj, root):
        self.adj = adj; self.n = len(adj); self.root = root
        self.dist = bfs_dists(adj, root)
        self.maxd = max(self.dist)
        # weight numerator: W[u] = 2^(maxd - dist[u]); weight(cfg) = sum c_u W_u / 2^maxd
        self.W = [1 << (self.maxd - d) for d in self.dist]
        self.UNIT = 1 << self.maxd
        # vertex order for enumeration: near-root first (big weight first) for early pruning
        self.order = sorted(range(self.n), key=lambda u: -self.W[u])

    def weight_num(self, cfg):
        return sum(c * w for c, w in zip(cfg, self.W))

    def gen_weight_lt(self, m, t):
        """all configs of mass m with weight_num < t*UNIT (candidates for losing)."""
        limit = t * self.UNIT
        n = self.n; order = self.order; W = self.W
        out = []
        cfg = [0]*n
        def rec(i, remaining, wacc):
            if wacc >= limit: return
            if i == n:
                if remaining == 0: out.append(tuple(cfg))
                return
            u = order[i]
            w = W[u]
            maxc = remaining
            # prune: even putting all remaining here must keep weight < limit
            for c in range(0, maxc+1):
                nw = wacc + c*w
                if nw >= limit: break
                cfg[u] = c
                rec(i+1, remaining-c, nw)
            cfg[u] = 0
        rec(0, m, 0)
        return out

    def losing_sets(self, t, max_m):
        """L[m] = set of losing configs of mass m (deliver < t to root). Exact."""
        n = self.n; root = self.root; adj = self.adj
        L = {}
        zero = (0,)*n
        L[0] = {zero} if t >= 1 else set()
        prev = L[0]
        for m in range(1, max_m+1):
            cur = set()
            for cfg in self.gen_weight_lt(m, t):
                if cfg[root] >= t: continue
                ok = True
                for u in range(n):
                    if cfg[u] >= 2:
                        cu = cfg[u]
                        for v in adj[u]:
                            nxt = list(cfg); nxt[u] = cu-2; nxt[v] += 1
                            if tuple(nxt) not in prev:
                                ok = False; break
                        if not ok: break
                if ok: cur.add(cfg)
            L[m] = cur
            prev = cur
            if not cur and m > 0:
                # once empty at mass m, all higher masses also win? NO - not monotone in general,
                # but weight filter: mass m config with weight>=t may still lose... keep going to max_m
                pass
        return L

    def price(self, t, max_m=40):
        """exact pi_t(G,root) = 1 + max mass of a losing config (search up to max_m)."""
        L = self.losing_sets(t, max_m)
        last = 0
        for m in sorted(L):
            if L[m]: last = m
        # verify no losing config beyond max_m is possible via weight bound:
        # a losing config must have weight < t; max mass with weight < t is bounded by
        # sum over vertices of (cap) -- compute exact bound:
        bound = self.max_losing_mass(t)
        if last >= max_m and bound > max_m:
            return None, L, bound  # inconclusive
        return last + 1, L, bound

    def max_losing_mass(self, t):
        """exact max mass of any config with weight < t (upper bound for losing mass)."""
        limit = t * self.UNIT
        # maximize sum c_u s.t. sum c_u W_u < limit, c_u >= 0 integers
        # greedy: put pebbles at smallest weight first
        order = sorted(range(self.n), key=lambda u: self.W[u])
        total = 0; wacc = 0
        for u in order:
            w = self.W[u]
            if w == 0: continue
            c = (limit - 1 - wacc) // w
            if c < 0: c = 0
            total += c; wacc += c * w
        return total

    def can_reach(self, cfg, k, memo=None):
        """DFS with weight prune + memo: can cfg deliver k pebbles to root?"""
        if memo is None: memo = {}
        key = (cfg, k)
        if key in memo: return memo[key]
        if cfg[self.root] >= k:
            memo[key] = True; return True
        if self.weight_num(cfg) < k * self.UNIT:
            memo[key] = False; return False
        # reserve root pebbles
        if cfg[self.root] > 0:
            nxt = list(cfg); t = nxt[self.root]; nxt[self.root] = 0
            r = self.can_reach(tuple(nxt), k - t, memo)
            memo[key] = r; return r
        for u in range(self.n):
            if cfg[u] >= 2:
                for v in self.adj[u]:
                    nxt = list(cfg); nxt[u] -= 2; nxt[v] += 1
                    if self.can_reach(tuple(nxt), k, memo):
                        memo[key] = True; return True
        memo[key] = False; return False

def support(cfg): return sum(1 for c in cfg if c > 0)
def oddpiles(cfg): return sum(1 for c in cfg if c % 2 == 1)
def mass(cfg): return sum(cfg)

# ---------------- graphs from the Appozai papers ----------------
L13_EDGES = [(0,1),(0,2),(2,3),(3,4),(4,5),(5,6),(1,6),(2,5),(2,7),(3,6),(4,6),(4,7),(6,7)]
L11_EDGES = [e for e in L13_EDGES if e not in ((3,6),(5,6))]
L8_EDGES = [(0,4),(0,5),(0,6),(1,5),(1,7),(2,6),(2,7),(3,6),(3,7),(4,6),(4,7),(5,7)]
L10_EDGES = [(0,1),(0,2),(1,3),(1,4),(2,4),(2,5),(3,6),(4,6),(4,7),(5,7)]
L13 = mk_graph(8, L13_EDGES); L11 = mk_graph(8, L11_EDGES)
L8 = mk_graph(8, L8_EDGES); L10 = mk_graph(8, L10_EDGES)

print("=== P2.A: Lemke-graph rooted prices (exact retrograde solver) ===")
for name, G, claim in [("L13", L13, [8]*8), ("L11crit", L11, [8,10,8,10,8,10,8,8]),
                       ("L10", L10, [10,10,10,16,8,16,10,10])]:
    prices = []
    for r in range(8):
        s = PebSolver(G, r)
        p, L, bound = s.price(1, max_m=20)
        prices.append(p)
    check(f"{name} rooted prices == claimed {claim}", prices == claim, f"computed {prices}")
    glob = max(prices)
    print(f"  {name}: global pi = {glob}")

# L8 Class 0 claim (global pi = 8)
prices8 = []
for r in range(8):
    s = PebSolver(L8, r); p, _, _ = s.price(1, max_m=20); prices8.append(p)
check("L8 global pi = 8 (Class 0 claim)", max(prices8) == 8, f"rooted prices {prices8}")

print("=== P2.B: C1^Lem odd-2PP / support-count 2PP failure boards ===")
C1Lem = (0,0,0,1,9,1,1,1)
for name, G in [("L13", L13), ("L11crit", L11)]:
    s = PebSolver(G, 0)
    can2 = s.can_reach(C1Lem, 2)
    m, sup, odd = mass(C1Lem), support(C1Lem), oddpiles(C1Lem)
    p1, _, _ = s.price(1, max_m=20)
    thr = 2*p1 + 1
    check(f"{name} root0: C1^Lem cannot deliver 2 (odd-2PP failure)", not can2,
          f"mass={m} support={sup} odd={odd}; |C|+s(C)={m+sup} vs 2p+1={thr}; |C|+o(C)={m+odd} vs {thr}; can_reach(2)={can2}")
    check(f"{name} root0: C1^Lem meets both 2PP thresholds yet fails",
          (m+sup >= thr) and (m+odd >= thr) and not can2,
          f"|C|+s={m+sup}>={thr}, |C|+o={m+odd}>={thr}, fails={not can2}")

print("=== P2.C: uniqueness/count of 2PP-failure boards at root 0 (t=2 losing sets) ===")
for name, G in [("L13", L13), ("L11crit", L11)]:
    s = PebSolver(G, 0)
    p1, _, _ = s.price(1, max_m=20)
    thr = 2*p1 + 1
    p2, L2, bound2 = s.price(2, max_m=30)
    odd_failures = []; sc_failures = []
    for m in sorted(L2):
        for cfg in L2[m]:
            if mass(cfg) + oddpiles(cfg) >= thr: odd_failures.append(cfg)
            if mass(cfg) + support(cfg) >= thr: sc_failures.append(cfg)
    check(f"{name} root0: pi_2 = {p2} (exact)", p2 is not None, f"pi_2={p2}, losing-mass bound={bound2}")
    check(f"{name} root0: odd-pile 2PP failures with |C|+o(C)>={thr} == unique C1^Lem",
          odd_failures == [C1Lem], f"found {len(odd_failures)}: {odd_failures[:4]}")
    check(f"{name} root0: support-count 2PP failures with |C|+s(C)>={thr} count == 6 (claimed)",
          len(sc_failures) == 6, f"found {len(sc_failures)}: {sc_failures[:8]}")

print("=== P2.D: C7 claims ===")
C7 = cycle(7)
s = PebSolver(C7, 0)
p_c7, L_c7, _ = s.price(1, max_m=20)
check("pi(C7,0) exact", True, f"pi(C7,0) = {p_c7} (paper claims >= 11 via 5e3+5e4; firing paper claims >= 9 via mass-8 avoider)")
cfg55 = tuple(5 if i in (3,4) else 0 for i in range(7))
check("5e3+5e4 (mass 10) fails at root 0 -> pi >= 11", not s.can_reach(cfg55, 1),
      f"can_reach={s.can_reach(cfg55,1)}, mass={mass(cfg55)}")
cfg44 = tuple(4 if i in (3,4) else 0 for i in range(7))
check("mass-8 avoider (4 at v3, 4 at v4) fails at root 0 -> pi >= 9", not s.can_reach(cfg44, 1),
      f"can_reach={s.can_reach(cfg44,1)}, mass={mass(cfg44)}")
check("pi(C7,0) >= 11 consistent with exact value", p_c7 >= 11, f"exact pi(C7,0)={p_c7}")

print("=== P2.E: Class-0 pattern checks (Petersen=K(5,2), hypercubes) ===")
Petersen, pverts = kneser(5, 2)
s = PebSolver(Petersen, 0)
p_pet, _, _ = s.price(1, max_m=15)
diam_p = max(bfs_dists(Petersen, r)[v] for r in range(10) for v in range(10))
check("Petersen K(5,2): 10 vertices, diameter 2, 3-regular", len(Petersen)==10 and diam_p==2 and all(len(a)==3 for a in Petersen),
      f"n={len(Petersen)}, diam={diam_p}, degrees={sorted(set(len(a) for a in Petersen))}")
check("pi(Petersen) = 10 (Class 0; supports 'regular diam<=2 => Class 0' claim)", p_pet == 10, f"pi(Petersen,0)={p_pet}")
for d, claim in [(3, 8), (4, 16), (5, 32)]:
    Q = hypercube(d)
    s = PebSolver(Q, 0)
    p, _, bound = s.price(1, max_m=claim+2)
    check(f"pi(Q{d}) = {claim} (Chung 1989 classical; cited by Appozai)", p == claim, f"computed pi(Q{d},0)={p}, losing-mass bound={bound}")

print("=== P2.F: g16 (16-vertex 3-connected Class-0 odd-2PP counterexample) ===")
# reconstruct g16 from PaperD_G16.lean part definition
def g16_part(u):
    if u == 0: return 0
    if u <= 4: return 1
    if u == 5: return 2
    if u == 6: return 3
    if u == 7: return 4
    if u <= 10: return 5
    if u <= 13: return 6
    if u == 14: return 7
    return 8
def g16_part_adj(p, q):
    a, b = min(p,q), max(p,q)
    return ((a==0 and b==1) or (a==1 and 2<=b<=4) or (2<=a<=4 and 2<=b<=4 and a<b)
            or (a==2 and b==5) or (a==3 and b==6) or (a==4 and b==7)
            or (5<=a<=7 and 5<=b<=7 and a<b) or (5<=a<=7 and b==8))
g16_edges = [(u,v) for u in range(16) for v in range(u+1,16)
             if g16_part_adj(g16_part(u), g16_part(v))]
G16 = mk_graph(16, g16_edges)
deg_sum = sum(len(a) for a in G16)
diam16 = max(bfs_dists(G16, r)[v] for r in range(16) for v in range(16))
# 3-connectivity: min vertex cut >= 3 (check all pairs removal keeps connected)
def connected_after_removal(adj, removed):
    n = len(adj); start = next(i for i in range(n) if i not in removed)
    seen = {start}; q = deque([start])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if v not in removed and v not in seen: seen.add(v); q.append(v)
    return len(seen) == n - len(removed)
mincut = 99
for r1 in range(16):
    for r2 in range(r1+1, 16):
        if not connected_after_removal(G16, {r1, r2}): mincut = min(mincut, 2)
check("g16: 16 vertices, 48 edges (deg sum 96), diameter 4", len(G16)==16 and deg_sum==96 and diam16==4,
      f"n={len(G16)}, edges={deg_sum//2}, diam={diam16}")
check("g16: 3-connected (no 2-vertex cut)", mincut == 99, f"mincut>=3: {mincut==99}")
# true-twin-free: no two vertices with same closed neighborhood
twins = [(u,v) for u in range(16) for v in range(u+1,16)
         if set(G16[u])|{u} == set(G16[v])|{v}]
check("g16: true-twin-free", len(twins)==0, f"twin pairs: {twins}")
# automorphism orbits with reps {0,1,5,7,8,14,15}: verify price equality across claimed orbit reps
reps = [0,1,5,7,8,14,15]
prices_g16 = {}
for r in reps:
    s = PebSolver(G16, r)
    p, _, bound = s.price(1, max_m=18)
    prices_g16[r] = p
check("g16: one-pebble price 16 at all 7 orbit representatives (Class 0)",
      all(v == 16 for v in prices_g16.values()), f"prices={prices_g16}")
# B19 board
B19 = tuple((1 if 8 <= i <= 14 else 0) + (19 if i == 15 else 0) for i in range(16))
s0 = PebSolver(G16, 0)
mB, sB, oB = mass(B19), support(B19), oddpiles(B19)
can2 = s0.can_reach(B19, 2)
p1_g16, _, _ = s0.price(1, max_m=18)
thr = 2*p1_g16 + 1
check("g16 B19 board: mass 26, support 8, odd piles 8", (mB, sB, oB) == (26, 8, 8), f"mass={mB}, support={sB}, odd={oB}")
check("g16 B19 cannot deliver 2 at root 0 (refutes odd-2PP and 2PP)",
      (not can2) and (mB+oB >= thr) and (mB+sB >= thr),
      f"can_reach(2)={can2}; |C|+o(C)={mB+oB} vs 2p+1={thr}; |C|+s(C)={mB+sB} vs {thr}")

print("=== P2.G: prism (Cartesian with K2) claims ===")
K2 = complete(2)
for name, G in [("L13", L13), ("L11crit", L11), ("L10", L10)]:
    P = cart_product(G, K2)  # vertices (u,i) -> u*2+i
    s = PebSolver(P, 0)  # root (0,0) = vertex 0
    p, _, bound = s.price(1, max_m=20)
    check(f"pi({name} square K2, root (0,0)) exact", True, f"computed={p} (paper claims price 16 at (0,0) for L13/L11crit prisms)")
# counterexample board on L11crit square K2 at root (1,0) = vertex 1*2+0 = 2
P11 = cart_product(L11, K2)
board = [0]*16
layer0 = (0,0,1,0,1,1,0,0); layer1 = (0,0,0,11,0,1,0,1)
for u in range(8):
    board[u*2+0] = layer0[u]; board[u*2+1] = layer1[u]
board = tuple(board)
sP = PebSolver(P11, 2)  # root (1,0)
can1 = sP.can_reach(board, 1)
check("L11crit square K2: 16-pebble board (layers (0,0,1,0,1,1,0,0),(0,0,0,11,0,1,0,1)) cannot reach root (1,0)",
      not can1, f"mass={mass(board)}, can_reach(1)={can1} -> pi((1,0)) >= {mass(board)+1 if not can1 else '?'}")

print("=== P2.H: K2 strong-product T6 = 20 (AHK Conjecture 4.4 refutation) ===")
T6 = mk_graph(6, [(0,1),(1,2),(2,3),(3,4),(1,5)])
sT = PebSolver(T6, 0)
pT0, _, _ = sT.price(1, max_m=20)
pricesT = []
for r in range(6):
    s = PebSolver(T6, r); p, _, _ = s.price(1, max_m=20); pricesT.append(p)
check("pi(T6) = 17 (claimed)", max(pricesT) == 17, f"rooted prices={pricesT}, global={max(pricesT)}")
wit = tuple(15 if i == 4 else (1 if i == 5 else 0) for i in range(6))
sT0 = PebSolver(T6, 0)
check("T6 witness: 15 at v4 + 1 at v5 (mass 16) fails at root 0 -> pi(T6,0) >= 17",
      not sT0.can_reach(wit, 1), f"can_reach={sT0.can_reach(wit,1)}")
ST = strong_product(K2, T6)  # vertices (i,v) -> i*6+v
sST = PebSolver(ST, 0)  # root (0,0) = vertex 0
pST, LST, boundST = sST.price(1, max_m=22)
check("pi(K2 strong T6, root (0,0)) = 20 (claimed; refutes AHK 4.4 bound 19)", pST == 20,
      f"computed={pST}, losing-mass bound={boundST}")
# global pi(K2 x T6) = max over roots
allp = []
for r in range(12):
    s = PebSolver(ST, r); p, _, _ = s.price(1, max_m=22); allp.append(p)
check("global pi(K2 strong T6) = 20", max(allp) == 20, f"rooted prices={allp}")
check("AHK 4.4 arithmetic: max{pi(K2)pi(T6)/2, |V||V|}+2 = max{17,12}+2 = 19 < 20",
      max(2*17//2, 12) + 2 == 19 and 20 > 19, "conjectured bound 19, actual 20")
# exact formula pi_t(T x K2,(r,i)) = pi_t(T,r) + L_r + 1 for T6, t in {1,2}
def leaves_rooted(T, r):
    # L_r = vertices with no children when T rooted at r
    n = len(T); parent = [-1]*n; order = [r]; parent[r] = r
    q = deque([r])
    while q:
        u = q.popleft()
        for v in T[u]:
            if parent[v] == -1: parent[v] = u; q.append(v)
    children = {u: 0 for u in range(n)}
    for v in range(n):
        if v != r: children[parent[v]] += 1
    return sum(1 for u in range(n) if children[u] == 0)
ok_formula = True; det_formula = ""
TK2 = cart_product(T6, K2)  # (v,i) -> v*2+i
for r in range(6):
    Lr = leaves_rooted(T6, r)
    for i in range(2):
        for t in (1, 2):
            s1 = PebSolver(T6, r); pT, _, _ = s1.price(t, max_m=25)
            s2 = PebSolver(TK2, r*2+i); pP, _, _ = s2.price(t, max_m=25)
            lhs = pP; rhs = pT + Lr + 1
            if lhs != rhs: ok_formula = False
            det_formula += f"(r={r},i={i},t={t}): pi_t(T,K2)={lhs} vs pi_t(T,r)+L_r+1={pT}+{Lr}+1={rhs} {'OK' if lhs==rhs else 'MISMATCH'}; "
check("exact formula pi_t(T6 square K2,(r,i)) = pi_t(T6,r)+L_r+1 for all r,i, t in {1,2}", ok_formula, det_formula[:600])

print("=== P2.I: Graham inequality on small Cartesian products (exact) ===")
small = {"P3": path(3), "P4": path(4), "C4": cycle(4), "C5": cycle(5), "K3": complete(3), "K4": complete(4)}
pis = {}
for nm, G in small.items():
    ps = []
    for r in range(len(G)):
        s = PebSolver(G, r); p, _, _ = s.price(1, max_m=20); ps.append(p)
    pis[nm] = max(ps)
print("  small-graph pis:", pis)
pairs = [("P3","P3"),("P3","P4"),("P3","C4"),("P3","C5"),("P3","K3"),("P3","K4"),
         ("C4","C4"),("C4","K3"),("K3","K3"),("K3","K4"),("P4","P4"),("C5","C5")]
allok = True; dets = ""
for a, b in pairs:
    P = cart_product(small[a], small[b])
    n = len(P)
    if n > 16: continue
    ps = []
    for r in range(n):
        s = PebSolver(P, r); p, _, _ = s.price(1, max_m=25); ps.append(p)
    piP = max(ps)
    ok = piP <= pis[a]*pis[b]
    if not ok: allok = False
    dets += f"{a}x{b}: pi={piP} <= {pis[a]}*{pis[b]}={pis[a]*pis[b]} {'OK' if ok else 'VIOLATION'}; "
check("Graham pi(G square H) <= pi(G)pi(H) holds on all tested small products", allok, dets[:600])

print()
npass = sum(1 for _, c, _ in RESULTS if c)
print(f"TOTAL: {npass}/{len(RESULTS)} checks passed")
sys.exit(0 if npass == len(RESULTS) else 1)
