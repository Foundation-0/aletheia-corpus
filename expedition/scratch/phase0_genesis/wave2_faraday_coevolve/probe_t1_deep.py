import random, math

# =========================================================================
# PART 1: DEEP DISSECTION OF TERRITORY 1A: v12_e01_m1 & GENERAL GRAPHS
# =========================================================================
def step_v12_e01_m1(adj, s):
    # adj: dict of (u,v) -> +1 (u->v) or -1 (v->u), u < v
    n = len(s)
    h = [0]*n
    for (u,v), d in adj.items():
        # d=+1 means u->v: for u, out-neighbor v contributes +d*(2s_v-1); for v, in-neighbor u contributes -d*(2s_u-1)
        h[u] += d * (2*s[v] - 1)
        h[v] -= d * (2*s[u] - 1)
    ns = [1 if h[i] > 0 else (0 if h[i] < 0 else s[i]) for i in range(n)]
    nadj = {}
    for (u,v), d in adj.items():
        if ns[u] == 0 and ns[v] == 0:
            nadj[(u,v)] = -d
        else:
            nadj[(u,v)] = d
    return nadj, ns

def test_graph_family(name, edges, n, trials=80):
    rng = random.Random(42)
    pers = {}
    maxT = 0
    sample_cyc = None
    for k in range(trials):
        adj = {e: (1 if rng.random()<0.5 else -1) for e in edges}
        s = [rng.randint(0,1) for _ in range(n)]
        seen = {}
        hist_s = []
        hist_flips = []
        t = 0
        while t < 600:
            key = (tuple(s), tuple(adj[e] for e in edges))
            if key in seen:
                p = t - seen[key]
                tr = seen[key]
                pers[p] = pers.get(p, 0) + 1
                maxT = max(maxT, tr)
                if sample_cyc is None and p >= 8:
                    sample_cyc = (tr, p, hist_s[tr:], hist_flips[tr:])
                break
            seen[key] = t
            hist_s.append("".join(map(str, s)))
            nadj, ns = step_v12_e01_m1(adj, s)
            flips = sum(1 for e in edges if nadj[e] != adj[e])
            hist_flips.append(flips)
            adj, s = nadj, ns
            t += 1
        else:
            pers[-1] = pers.get(-1, 0) + 1
    print(f"[{name:18s}] n={n:2d} m={len(edges):3d} maxT={maxT:3d} pers={dict(sorted(pers.items()))}")
    if sample_cyc:
        tr, p, hs, hf = sample_cyc
        print(f"   sample P={p} (tr={tr}): s={hs[:16]} flips={hf[:16]}")

print("=== TERRITORY 1A: v12_e01_m1 ON ARBITRARY GRAPHS ===")
# K_6, K_8, K_10, K_12, K_16, K_20
for n in [6, 8, 10, 12, 16, 20]:
    edges = [(i,j) for i in range(n) for j in range(i+1,n)]
    test_graph_family(f"K_{n}", edges, n, trials=60 if n<=12 else 30)

# Petersen graph (3-regular, n=10, m=15)
pet = [(0,1),(1,2),(2,3),(3,4),(4,0), (5,7),(7,9),(9,6),(6,8),(8,5), (0,5),(1,6),(2,7),(3,8),(4,9)]
pet = [(min(u,v),max(u,v)) for u,v in pet]
test_graph_family("Petersen (3-reg)", pet, 10, trials=100)

# Q_3 cube (3-regular, n=8, m=12)
q3 = [(i, i^(1<<b)) for i in range(8) for b in range(3) if i < (i^(1<<b))]
test_graph_family("Cube Q_3 (3-reg)", q3, 8, trials=100)

# K_{3,3} (3-regular bipartite, n=6, m=9)
k33 = [(i, 3+j) for i in range(3) for j in range(3)]
test_graph_family("K_{3,3} (3-reg)", k33, 6, trials=100)

# K_{5,5} (5-regular bipartite, n=10, m=25)
k55 = [(i, 5+j) for i in range(5) for j in range(5)]
test_graph_family("K_{5,5} (5-reg)", k55, 10, trials=100)

# Cycle C_8 (2-regular -> even degree!)
c8 = [(i, (i+1)%8) for i in range(8)]
c8 = [(min(u,v),max(u,v)) for u,v in c8]
test_graph_family("Cycle C_8 (2-reg)", c8, 8, trials=100)

# 3x4 Torus (4-regular -> even degree!)
t34 = []
for r in range(3):
    for c in range(4):
        u = r*4+c
        for v in [((r+1)%3)*4+c, r*4+((c+1)%4)]:
            e = (min(u,v), max(u,v))
            if e not in t34: t34.append(e)
test_graph_family("Torus 3x4 (4-reg)", t34, 12, trials=80)

# Random non-regular odd-degree graph? Wait: a tree! Path P_6, Star S_5, Random tree!
p6 = [(i,i+1) for i in range(5)]
test_graph_family("Path P_6", p6, 6, trials=100)

# Random general graph G(10, 0.5)
rng = random.Random(999)
g10 = [(i,j) for i in range(10) for j in range(i+1,10) if rng.random() < 0.5]
test_graph_family("Rand G(10,0.5)", g10, 10, trials=100)

# Also check WHY v10_e0b_m0 got period 4 on K_4..K_10:
print("\n=== CHECKING v10_e0b_m0 (IS IT TRIVIAL?) ===")
def step_v10_e0b_m0(edges, n, adj, s):
    indeg = [0]*n; outdeg = [0]*n
    for (u,v), d in adj.items():
        if d == 1: outdeg[u]+=1; indeg[v]+=1
        else:      outdeg[v]+=1; indeg[u]+=1
    ns = [1 if indeg[i]>outdeg[i] else (0 if indeg[i]<outdeg[i] else s[i]) for i in range(n)]
    nadj = {}
    for (u,v), d in adj.items():
        ts = s[u] if d==1 else s[v]
        hs = s[v] if d==1 else s[u]
        nadj[(u,v)] = d if (ts==1 and hs==0) else -d
    return nadj, ns

edges6 = [(i,j) for i in range(6) for j in range(i+1,6)]
adj = {e: (1 if rng.random()<0.5 else -1) for e in edges6}
s = [rng.randint(0,1) for _ in range(6)]
for t in range(12):
    print(f"  t={t:2d} s={''.join(map(str,s))} #1s={sum(s)} e_pos={sum(1 for v in adj.values() if v==1)}")
    adj, s = step_v10_e0b_m0(edges6, 6, adj, s)
