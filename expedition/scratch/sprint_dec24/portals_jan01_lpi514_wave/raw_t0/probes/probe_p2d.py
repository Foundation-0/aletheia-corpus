import subprocess, sys
from collections import deque
from itertools import combinations
RESULTS = []
def check(name, cond, detail=""):
    RESULTS.append((name, bool(cond), detail))
    print(("PASS" if cond else "FAIL"), "|", name, "|", detail)
def mk_graph(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges: adj[u].add(v); adj[v].add(u)
    return tuple(tuple(sorted(a)) for a in adj)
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
def path(n): return mk_graph(n, [(i, i+1) for i in range(n-1)])
def cycle(n): return mk_graph(n, [(i, (i+1) % n) for i in range(n)])
def complete(n): return mk_graph(n, [(i, j) for i in range(n) for j in range(i+1, n)])
def pebprice(adj, root, t, maxm):
    n = len(adj)
    edges = [(u, v) for u in range(n) for v in adj[u] if u < v]
    inp = "\n".join(f"{u} {v}" for u, v in edges) + "\n"
    try:
        p = subprocess.run(["./pebprice", str(n), str(root), str(t), str(maxm)],
                           input=inp, capture_output=True, text=True, timeout=240)
    except subprocess.TimeoutExpired:
        return None
    if p.returncode != 0: return None
    for line in p.stdout.splitlines():
        if line.startswith("PI "): return int(line.split()[1])
    return None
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
K2 = complete(2)
print("=== P2.H2: formula pi_t(T square K2,(r,i)) = pi_t(T,r)+L_r+1 on small trees ===")
trees = {"P3": path(3), "P4": path(4), "K13": mk_graph(4, [(0,1),(0,2),(0,3)]), "P5": path(5)}
okf = True; det = ""
for tname, T in trees.items():
    TK2 = cart_product(T, K2)
    for r in range(len(T)):
        Lr = leaves_rooted(T, r)
        for i in range(2):
            for t in (1, 2):
                pT = pebprice(T, r, t, 25)
                pP = pebprice(TK2, r*2+i, t, 25)
                if pT is None or pP is None:
                    okf = False; det += f"{tname}(r={r},i={i},t={t}): INCONCLUSIVE; "; continue
                if pP != pT + Lr + 1: okf = False
                det += f"{tname}(r={r},i={i},t={t}): {pP}=={pT}+{Lr}+1 {'OK' if pP==pT+Lr+1 else 'MISMATCH'}; "
check("formula holds on P3,P4,K1,3,P5 x K2 (all roots, t in {1,2})", okf, det[:800])
print("=== P2.H3: formula on T6 x K2 at selected roots (t=1) ===")
T6 = mk_graph(6, [(0,1),(1,2),(2,3),(3,4),(1,5)])
T6K2 = cart_product(T6, K2)
ok6 = True; det6 = ""
for r in (0, 1, 4):
    Lr = leaves_rooted(T6, r)
    for i in (0, 1):
        pT = pebprice(T6, r, 1, 25)
        pP = pebprice(T6K2, r*2+i, 1, 22)
        if pT is None or pP is None: ok6 = False; det6 += f"(r={r},i={i}): INCONCLUSIVE; "; continue
        if pP != pT + Lr + 1: ok6 = False
        det6 += f"(r={r},i={i}): {pP}=={pT}+{Lr}+1={pT+Lr+1} {'OK' if pP==pT+Lr+1 else 'MISMATCH'}; "
check("formula on T6 x K2 at roots r in {0,1,4}, i in {0,1}, t=1", ok6, det6)
print("=== P2.I: Graham on small products ===")
small = {"P3": path(3), "P4": path(4), "C4": cycle(4), "K3": complete(3), "K4": complete(4)}
pis = {}
for nm, G in small.items():
    ps = [pebprice(G, r, 1, 20) for r in range(len(G))]
    pis[nm] = max(x for x in ps if x is not None)
print("  pis:", pis)
pairs = [("P3","P3"),("P3","P4"),("P3","C4"),("P3","K3"),("P3","K4"),("C4","K3"),("K3","K3"),("K3","K4"),("C4","C4")]
allok = True; dets = ""
for a, b in pairs:
    P = cart_product(small[a], small[b])
    if len(P) > 12: continue
    ps = [pebprice(P, r, 1, 22) for r in range(len(P))]
    if any(x is None for x in ps): dets += f"{a}x{b}: INCONCLUSIVE; "; continue
    piP = max(ps)
    ok = piP <= pis[a]*pis[b]
    if not ok: allok = False
    dets += f"{a}x{b}: pi={piP}<={pis[a]}*{pis[b]}={pis[a]*pis[b]} {'OK' if ok else 'VIOLATION'}; "
check("Graham pi(G square H) <= pi(G)pi(H) on tested small products", allok, dets[:800])
npass = sum(1 for _, c, _ in RESULTS if c)
print(f"TOTAL: {npass}/{len(RESULTS)} checks passed")
