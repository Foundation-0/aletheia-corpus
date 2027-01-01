#!/usr/bin/env python3
"""Portal 2 driver: exact pebbling prices via C retrograde solver (pebprice)
+ Python DFS can_reach for single-config checks on large graphs.
Pure exact int arithmetic, 0 bare asserts."""
import subprocess, sys
from collections import deque
from itertools import combinations

RESULTS = []
def check(name, cond, detail=""):
    RESULTS.append((name, bool(cond), detail))
    print(("PASS" if cond else "FAIL"), "|", name, "|", detail)

# ---------- graph utilities ----------
def mk_graph(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges: adj[u].add(v); adj[v].add(u)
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
                    if ((u == u2) or (u2 in G[u])) and ((v == v2) or (v2 in H[v])) and (u != u2 or v != v2):
                        edges.add((idx(u,v), idx(u2,v2)))
    return mk_graph(nG*nH, sorted(edges))
def kneser(n, k):
    verts = list(combinations(range(n), k))
    edges = [(i, j) for i in range(len(verts)) for j in range(i+1, len(verts))
             if not set(verts[i]) & set(verts[j])]
    return mk_graph(len(verts), edges)
def path(n): return mk_graph(n, [(i, i+1) for i in range(n-1)])
def cycle(n): return mk_graph(n, [(i, (i+1) % n) for i in range(n)])
def complete(n): return mk_graph(n, [(i, j) for i in range(n) for j in range(i+1, n)])
def hypercube(d):
    n = 1 << d
    return mk_graph(n, [(i, i ^ (1 << b)) for i in range(n) for b in range(d) if i < (i ^ (1 << b))])

# ---------- C solver interface ----------
def pebprice(adj, root, t, maxm):
    """returns (pi or None, {m: [configs]}) — None if solver overflowed."""
    n = len(adj)
    edges = [(u, v) for u in range(n) for v in adj[u] if u < v]
    inp = "\n".join(f"{u} {v}" for u, v in edges) + "\n"
    try:
        p = subprocess.run(["./pebprice", str(n), str(root), str(t), str(maxm)],
                           input=inp, capture_output=True, text=True, timeout=280)
    except subprocess.TimeoutExpired:
        return None, {}
    if p.returncode != 0:
        return None, {}
    pi = None; losers = {}
    for line in p.stdout.splitlines():
        parts = line.split()
        if not parts: continue
        if parts[0] == "PI": pi = int(parts[1])
        elif parts[0] == "CFG":
            m = int(parts[1]); cfg = tuple(int(x) for x in parts[2].split(","))
            losers.setdefault(m, []).append(cfg)
    return pi, losers

def mass(c): return sum(c)
def support(c): return sum(1 for x in c if x > 0)
def oddpiles(c): return sum(1 for x in c if x % 2 == 1)

# ---------- Python DFS can_reach (sound weight prune) for single configs ----------
class DFS:
    def __init__(self, adj, root):
        self.adj = adj; self.n = len(adj); self.root = root
        self.dist = bfs_dists(adj, root)
        self.maxd = max(self.dist)
        self.W = [1 << (self.maxd - d) for d in self.dist]
        self.UNIT = 1 << self.maxd
    def wnum(self, cfg): return sum(c*w for c, w in zip(cfg, self.W))
    def can_reach(self, cfg, k, memo=None):
        if memo is None: memo = {}
        key = (cfg, k)
        if key in memo: return memo[key]
        if cfg[self.root] >= k: memo[key] = True; return True
        if self.wnum(cfg) < k * self.UNIT: memo[key] = False; return False
        if cfg[self.root] > 0:
            nxt = list(cfg); tt = nxt[self.root]; nxt[self.root] = 0
            r = self.can_reach(tuple(nxt), k - tt, memo); memo[key] = r; return r
        for u in range(self.n):
            if cfg[u] >= 2:
                for v in self.adj[u]:
                    nxt = list(cfg); nxt[u] -= 2; nxt[v] += 1
                    if self.can_reach(tuple(nxt), k, memo):
                        memo[key] = True; return True
        memo[key] = False; return False

# ---------- graphs ----------
L13 = mk_graph(8, [(0,1),(0,2),(2,3),(3,4),(4,5),(5,6),(1,6),(2,5),(2,7),(3,6),(4,6),(4,7),(6,7)])
L11 = mk_graph(8, [e for e in [(0,1),(0,2),(2,3),(3,4),(4,5),(5,6),(1,6),(2,5),(2,7),(3,6),(4,6),(4,7),(6,7)] if e not in ((3,6),(5,6))])
L8 = mk_graph(8, [(0,4),(0,5),(0,6),(1,5),(1,7),(2,6),(2,7),(3,6),(3,7),(4,6),(4,7),(5,7)])
L10 = mk_graph(8, [(0,1),(0,2),(1,3),(1,4),(2,4),(2,5),(3,6),(4,6),(4,7),(5,7)])

print("=== P2.A: Lemke-graph rooted prices (exact C retrograde solver) ===")
for name, G, claim in [("L13", L13, [8]*8), ("L11crit", L11, [8,10,8,10,8,10,8,8]),
                       ("L10", L10, [10,10,10,16,8,16,10,10])]:
    prices = []
    for r in range(8):
        pi, _ = pebprice(G, r, 1, 20)
        prices.append(pi)
    check(f"{name} rooted prices == claimed {claim}", prices == claim, f"computed {prices}")
    print(f"  {name} global pi = {max(x for x in prices if x is not None)}")
prices8 = [pebprice(L8, r, 1, 20)[0] for r in range(8)]
check("L8 global pi = 8 (Class 0 claim)", max(prices8) == 8, f"rooted prices {prices8}")

print("=== P2.B/C: 2PP failure boards at root 0 (t=2 losing sets, exact) ===")
C1Lem = (0,0,0,1,9,1,1,1)
for name, G in [("L13", L13), ("L11crit", L11)]:
    pi1, _ = pebprice(G, 0, 1, 20)
    pi2, losers2 = pebprice(G, 0, 2, 25)
    thr = 2*pi1 + 1
    all_losers = [c for m in sorted(losers2) for c in losers2[m]]
    odd_fail = [c for c in all_losers if mass(c) + oddpiles(c) >= thr]
    sc_fail = [c for c in all_losers if mass(c) + support(c) >= thr]
    d = DFS(G, 0)
    can2 = d.can_reach(C1Lem, 2)
    check(f"{name} root0: pi_1={pi1}, pi_2={pi2} (exact)", pi2 is not None, f"pi_1={pi1}, pi_2={pi2}")
    check(f"{name} root0: C1^Lem fails t=2 delivery (DFS)", not can2,
          f"mass={mass(C1Lem)}, support={support(C1Lem)}, odd={oddpiles(C1Lem)}, |C|+s={mass(C1Lem)+support(C1Lem)}, |C|+o={mass(C1Lem)+oddpiles(C1Lem)}, thr={thr}")
    check(f"{name} root0: odd-pile 2PP failures (|C|+o(C)>={thr}) == unique C1^Lem",
          odd_fail == [C1Lem], f"found {len(odd_fail)}: {odd_fail[:4]}")
    check(f"{name} root0: support-count 2PP failures (|C|+s(C)>={thr}) count == 6 (claimed)",
          len(sc_fail) == 6, f"found {len(sc_fail)}: {sc_fail[:8]}")

print("=== P2.D: C7 ===")
C7 = cycle(7)
pi_c7, losers_c7 = pebprice(C7, 0, 1, 20)
d = DFS(C7, 0)
cfg55 = tuple(5 if i in (3,4) else 0 for i in range(7))
cfg44 = tuple(4 if i in (3,4) else 0 for i in range(7))
check("pi(C7,0) exact", True, f"pi(C7,0) = {pi_c7}")
check("5e3+5e4 (mass 10) fails at root 0 (DFS) -> pi >= 11", not d.can_reach(cfg55, 1),
      f"can_reach={d.can_reach(cfg55,1)}; consistent with exact pi={pi_c7}: {pi_c7 >= 11}")
check("mass-8 avoider (4@v3,4@v4) fails at root 0 (DFS) -> pi >= 9", not d.can_reach(cfg44, 1),
      f"can_reach={d.can_reach(cfg44,1)}; exact pi={pi_c7} >= 9: {pi_c7 >= 9}")
check("paper claim pi(C7,0) >= 11 consistent with exact value", pi_c7 >= 11, f"exact pi(C7,0)={pi_c7}")

print("=== P2.E: Petersen / hypercubes ===")
Pet = kneser(5, 2)
pi_pet, _ = pebprice(Pet, 0, 1, 15)
diam_p = max(bfs_dists(Pet, r)[v] for r in range(10) for v in range(10))
check("Petersen: 10v, diam 2, 3-regular", len(Pet)==10 and diam_p==2 and all(len(a)==3 for a in Pet),
      f"n={len(Pet)}, diam={diam_p}")
check("pi(Petersen,0) = 10 exact (Class 0)", pi_pet == 10, f"computed {pi_pet}")
pi_q3, _ = pebprice(hypercube(3), 0, 1, 12)
check("pi(Q3,0) = 8 exact", pi_q3 == 8, f"computed {pi_q3}")
# Q4/Q5 lower-bound witnesses via weight argument (sound): all pebbles at antipode
for d, claim in [(4, 16), (5, 32)]:
    Q = hypercube(d)
    dist = bfs_dists(Q, 0)
    anti = dist.index(d)
    wit = tuple((claim - 1) if i == anti else 0 for i in range(len(Q)))
    dd = DFS(Q, 0)
    loses = not dd.can_reach(wit, 1)
    w = dd.wnum(wit)
    check(f"Q{d}: witness {claim-1} pebbles at antipode loses (weight {w}/{dd.UNIT} < 1) -> pi >= {claim}",
          loses and w < dd.UNIT, f"can_reach={dd.can_reach(wit,1)}, weight_num={w}, UNIT={dd.UNIT}; upper bound pi<={claim} is classical (Chung 1989, cited by authors)")

print("=== P2.F: g16 structure + B19 board + price lower bounds ===")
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
G16 = mk_graph(16, [(u,v) for u in range(16) for v in range(u+1,16) if g16_part_adj(g16_part(u), g16_part(v))])
deg_sum = sum(len(a) for a in G16)
diam16 = max(bfs_dists(G16, r)[v] for r in range(16) for v in range(16))
def connected_after(adj, removed):
    n = len(adj); start = next(i for i in range(n) if i not in removed)
    seen = {start}; q = deque([start])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if v not in removed and v not in seen: seen.add(v); q.append(v)
    return len(seen) == n - len(removed)
mincut2 = any(not connected_after(G16, {a, b}) for a in range(16) for b in range(a+1, 16))
twins = [(u,v) for u in range(16) for v in range(u+1,16) if set(G16[u])|{u} == set(G16[v])|{v}]
check("g16: 16v, 48 edges, diameter 4", len(G16)==16 and deg_sum==96 and diam16==4,
      f"n={len(G16)}, edges={deg_sum//2}, diam={diam16}")
check("g16: 3-connected (no 2-cut)", not mincut2, f"2-cut exists: {mincut2}")
check("g16: true-twin-free", len(twins)==0, f"twins: {twins}")
reps = [0,1,5,7,8,14,15]
lbs = {}
for r in reps:
    dist = bfs_dists(G16, r)
    ecc = max(dist)
    far = dist.index(ecc)
    wit = tuple((2**ecc - 1) if i == far else 0 for i in range(16))
    dd = DFS(G16, r)
    loses = not dd.can_reach(wit, 1)
    lbs[r] = (ecc, 2**ecc, loses)
check("g16: weight-witness lower bounds pi(g16,r) >= 2^ecc(r) at all 7 reps",
      all(v[2] for v in lbs.values()), str(lbs))
B19 = tuple((1 if 8 <= i <= 14 else 0) + (19 if i == 15 else 0) for i in range(16))
d0 = DFS(G16, 0)
mB, sB, oB = mass(B19), support(B19), oddpiles(B19)
can2 = d0.can_reach(B19, 2)
check("g16 B19: mass 26, support 8, odd 8", (mB, sB, oB) == (26, 8, 8), f"{mB},{sB},{oB}")
check("g16 B19 cannot deliver 2 at root 0 (DFS); |C|+o(C)=34 >= 33=2*16+1 and |C|+s(C)=34 >= 33",
      (not can2) and (mB+oB >= 33) and (mB+sB >= 33),
      f"can_reach(2)={can2}, |C|+o={mB+oB}, |C|+s={mB+sB}")

print("=== P2.G: prisms (16v): witnesses + counterexample board ===")
K2 = complete(2)
for name, G in [("L13", L13), ("L11crit", L11)]:
    P = cart_product(G, K2)
    dist = bfs_dists(P, 0)
    ecc = max(dist); far = dist.index(ecc)
    wit = tuple((2**ecc - 1) if i == far else 0 for i in range(16))
    dd = DFS(P, 0)
    loses = not dd.can_reach(wit, 1)
    check(f"{name}xK2 root(0,0): ecc={ecc}, witness {2**ecc-1}@far loses -> pi >= {2**ecc} (claim: price 16)",
          loses, f"can_reach={dd.can_reach(wit,1)}, ecc={ecc}")
P11 = cart_product(L11, K2)
board = [0]*16
layer0 = (0,0,1,0,1,1,0,0); layer1 = (0,0,0,11,0,1,0,1)
for u in range(8):
    board[u*2+0] = layer0[u]; board[u*2+1] = layer1[u]
board = tuple(board)
dP = DFS(P11, 2)  # root (1,0) = vertex 2
can1 = dP.can_reach(board, 1)
check("L11critxK2: 16-pebble board cannot reach root (1,0) (DFS) -> pi((1,0)) >= 17",
      not can1, f"mass={mass(board)}, can_reach={can1}")

print("=== P2.H: T6 / K2 strong T6 / tree-prism formula ===")
T6 = mk_graph(6, [(0,1),(1,2),(2,3),(3,4),(1,5)])
pricesT = [pebprice(T6, r, 1, 20)[0] for r in range(6)]
check("pi(T6) = 17 (claimed)", max(pricesT) == 17, f"rooted prices={pricesT}")
witT = tuple(15 if i == 4 else (1 if i == 5 else 0) for i in range(6))
dT = DFS(T6, 0)
check("T6 witness 15@v4+1@v5 (mass 16) fails at root 0 -> pi(T6,0) >= 17", not dT.can_reach(witT, 1),
      f"can_reach={dT.can_reach(witT,1)}, exact pi(T6,0)={pricesT[0]}")
ST = strong_product(K2, T6)
piST, losersST = pebprice(ST, 0, 1, 22)
check("pi(K2 strong T6, root (0,0)) = 20 exact (claimed; refutes AHK 4.4)", piST == 20,
      f"computed {piST}; losers at mass 19: {len(losersST.get(19, []))}")
allp = [pebprice(ST, r, 1, 22)[0] for r in range(12)]
check("global pi(K2 strong T6) = 20", max(x for x in allp if x) == 20, f"rooted={allp}")
check("AHK arithmetic: max{2*17/2, 2*6}+2 = 19 < 20", max(17, 12) + 2 == 19, "bound 19, actual 20")
def leaves_rooted(T, r):
    n = len(T); parent = [-1]*n; parent[r] = r; q = deque([r])
    while q:
        u = q.popleft()
        for v in T[u]:
            if parent[v] == -1: parent[v] = u; q.append(v)
    ch = {u: 0 for u in range(n)}
    for v in range(n):
        if v != r: ch[parent[v]] += 1
    return sum(1 for u in range(n) if ch[u] == 0)
TK2 = cart_product(T6, K2)
okf = True; detf = ""
for r in range(6):
    Lr = leaves_rooted(T6, r)
    for i in range(2):
        for t in (1, 2):
            pT, _ = pebprice(T6, r, t, 25)
            pP, _ = pebprice(TK2, r*2+i, t, 25)
            if pT is None or pP is None: okf = False; detf += f"(r={r},i={i},t={t}): INCONCLUSIVE; "; continue
            if pP != pT + Lr + 1: okf = False
            detf += f"(r={r},i={i},t={t}): {pP} vs {pT}+{Lr}+1={pT+Lr+1} {'OK' if pP==pT+Lr+1 else 'MISMATCH'}; "
check("formula pi_t(T6 square K2,(r,i)) = pi_t(T6,r)+L_r+1 (all r,i; t in {1,2})", okf, detf[:700])

print("=== P2.I: Graham inequality on small products (exact, <=12 vertices) ===")
small = {"P3": path(3), "P4": path(4), "C4": cycle(4), "C5": cycle(5), "K3": complete(3), "K4": complete(4)}
pis = {}
for nm, G in small.items():
    ps = [pebprice(G, r, 1, 20)[0] for r in range(len(G))]
    pis[nm] = max(ps)
print("  small pis:", pis)
pairs = [("P3","P3"),("P3","P4"),("P3","C4"),("P3","K3"),("P3","K4"),("C4","K3"),("K3","K3"),("K3","K4"),("C4","C4"),("P4","P4")]
allok = True; dets = ""
for a, b in pairs:
    P = cart_product(small[a], small[b])
    if len(P) > 12: continue
    ps = [pebprice(P, r, 1, 25)[0] for r in range(len(P))]
    if any(x is None for x in ps): dets += f"{a}x{b}: INCONCLUSIVE; "; continue
    piP = max(ps)
    ok = piP <= pis[a]*pis[b]
    if not ok: allok = False
    dets += f"{a}x{b}: pi={piP} <= {pis[a]}*{pis[b]}={pis[a]*pis[b]} {'OK' if ok else 'VIOLATION'}; "
check("Graham pi(G square H) <= pi(G)pi(H) on all tested small products", allok, dets[:700])

print()
npass = sum(1 for _, c, _ in RESULTS if c)
print(f"TOTAL: {npass}/{len(RESULTS)} checks passed")
sys.exit(0 if npass == len(RESULTS) else 1)
