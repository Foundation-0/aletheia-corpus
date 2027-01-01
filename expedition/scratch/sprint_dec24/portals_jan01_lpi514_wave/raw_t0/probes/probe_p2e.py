import subprocess, sys
from collections import deque
RESULTS = []
def check(name, cond, detail=""):
    RESULTS.append((name, bool(cond), detail))
    print(("PASS" if cond else "FAIL"), "|", name, "|", detail)
def mk_graph(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges: adj[u].add(v); adj[v].add(u)
    return tuple(tuple(sorted(a)) for a in adj)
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
def path(n): return mk_graph(n, [(i, i+1) for i in range(n-1)])
def complete(n): return mk_graph(n, [(i, j) for i in range(n) for j in range(i+1, n)])
def pebprice(adj, root, t, maxm):
    n = len(adj)
    edges = [(u, v) for u in range(n) for v in adj[u] if u < v]
    inp = "\n".join(f"{u} {v}" for u, v in edges) + "\n"
    try:
        p = subprocess.run(["./pebprice", str(n), str(root), str(t), str(maxm)],
                           input=inp, capture_output=True, text=True, timeout=200)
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
print("=== P2.H2b: formula pi_t(T STRONG K2,(r,i)) = pi_t(T,r)+L_r+1 (correct product) ===")
trees = {"P3": path(3), "P4": path(4), "K13": mk_graph(4, [(0,1),(0,2),(0,3)]), "P5": path(5)}
okf = True; det = ""
for tname, T in trees.items():
    TK2 = strong_product(T, K2)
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
check("formula (STRONG product) holds on P3,P4,K1,3,P5 x K2 (all roots, t in {1,2})", okf, det[:900])
print("=== P2.H3b: formula on T6 STRONG K2, all roots, t=1 ===")
T6 = mk_graph(6, [(0,1),(1,2),(2,3),(3,4),(1,5)])
T6K2 = strong_product(T6, K2)
ok6 = True; det6 = ""
for r in range(6):
    Lr = leaves_rooted(T6, r)
    for i in (0, 1):
        pT = pebprice(T6, r, 1, 25)
        pP = pebprice(T6K2, r*2+i, 1, 22)
        if pT is None or pP is None: ok6 = False; det6 += f"(r={r},i={i}): INCONCLUSIVE; "; continue
        if pP != pT + Lr + 1: ok6 = False
        det6 += f"(r={r},i={i}): {pP}=={pT}+{Lr}+1={pT+Lr+1} {'OK' if pP==pT+Lr+1 else 'MISMATCH'}; "
check("formula on T6 STRONG K2, all 6 roots x 2 copies, t=1", ok6, det6)
npass = sum(1 for _, c, _ in RESULTS if c)
print(f"TOTAL: {npass}/{len(RESULTS)} checks passed")
