import random

# =========================================================================
# DEEP ADVERSARIAL CHECK OF T1A (v12_e01_m1):
# 1. Check ALL 2^{6+4} = 1024 states of K_4, ALL 2^{1+2} = 8 of K_2,
#    ALL 2^{3+4} = 128 of Star S_4 (3 leaves + 1 center, ALL degs odd: 1,1,1,3!),
#    ALL 2^{5+4} = 512 of K_4-minus-1-edge? No, degs 2,2,3,3 (even!).
#    ALL 2^{9+6} = 32768 states of K_{3,3} (3-regular, n=6)!
#    ALL 2^{9+6} = 32768 states of Triangular Prism (3-regular, n=6)!
# 2. Check adversarial weird odd-degree graphs:
#    - Barbell (two K_4's joined by 3 edges? No, two K_5's? K_5 has deg 4; add 1 matching between two K_5's -> 5-regular n=10!)
#    - Star S_{2k} (center deg 2k-1, leaves deg 1) for k=2,3,4,5!
#    - Random odd-degree trees (every internal node has odd degree, leaves deg 1)!
#    - Disconnected unions!
# 3. ALSO check if there is ANY 2-step or 4-step algebraic reduction to static Goles!
# =========================================================================

def step_t1(edges, n, adj, s):
    h = [0]*n
    for idx, (u, v) in enumerate(edges):
        d = adj[idx]
        h[u] += d * s[v]
        h[v] -= d * s[u]
    ns = tuple(1 if h[i] > 0 else (-1 if h[i] < 0 else s[i]) for i in range(n))
    nadj = tuple(-adj[idx] if (ns[u] == -1 and ns[v] == -1) else adj[idx] for idx, (u, v) in enumerate(edges))
    return nadj, ns

def exhaustive_check(name, n, edges):
    m = len(edges)
    N = 1 << (n + m)
    pers = {}
    s_pers = {}
    maxT = 0
    for code in range(N):
        s = tuple(1 if ((code >> i) & 1) else -1 for i in range(n))
        adj = tuple(1 if ((code >> (n + j)) & 1) else -1 for j in range(m))
        seen = {}
        traj = []
        t = 0
        while True:
            key = (s, adj)
            if key in seen:
                tr = seen[key]
                p = t - tr
                pers[p] = pers.get(p, 0) + 1
                maxT = max(maxT, tr)
                # also find minimal period of vertex spin sequence s alone!
                scyc = [traj[k][0] for k in range(tr, t)]
                sp = p
                for d in range(1, p+1):
                    if p % d == 0 and all(scyc[i] == scyc[i % d] for i in range(p)):
                        sp = d; break
                s_pers[sp] = s_pers.get(sp, 0) + 1
                break
            seen[key] = t
            traj.append(key)
            adj, s = step_t1(edges, n, adj, s)
            t += 1
    print(f"[EXHAUSTIVE {name:16s}] n={n} m={m} N={N:5d} maxT={maxT:2d} | full_P={dict(sorted(pers.items()))} | spin_P={dict(sorted(s_pers.items()))}")

# 1. K_2
exhaustive_check("K_2", 2, [(0,1)])
# 2. Star S_4 (center 0, leaves 1,2,3 -> degs 3,1,1,1)
exhaustive_check("Star S_4", 4, [(0,1),(0,2),(0,3)])
# 3. K_4 (degs 3,3,3,3)
exhaustive_check("K_4", 4, [(i,j) for i in range(4) for j in range(i+1,4)])
# 4. Double-star (2 centers deg 3 joined by 1 edge + 2 leaves each -> n=6, m=5, degs 3,3,1,1,1,1)
exhaustive_check("DoubleStar6", 6, [(0,1),(0,2),(0,3),(1,4),(1,5)])
# 5. K_{3,3} (n=6, m=9, 3-regular -> N=32768!)
exhaustive_check("K_{3,3}", 6, [(i, 3+j) for i in range(3) for j in range(3)])
# 6. Triangular Prism (n=6, m=9, 3-regular -> N=32768!)
prism = [(0,1),(1,2),(0,2), (3,4),(4,5),(3,5), (0,3),(1,4),(2,5)]
exhaustive_check("Prism_6", 6, prism)

# WAIT A SECOND! Check if ANY odd-degree graph with DIFFERENT weights w_e (positive integer weights on edges!)
# ALSO satisfies {8, 16}, OR ONLY unweighted {+1,-1}?!
print("\n=== WEIGHTED SKEW-SYMMETRIC TEST (w_e in {1, 3, 5}) ===")
rng = random.Random(2027)
for gname, n, edges in [("K_6 weighted", 6, [(i,j) for i in range(6) for j in range(i+1,6)]),
                        ("K_8 weighted", 8, [(i,j) for i in range(8) for j in range(i+1,8)])]:
    pers = {}
    for trial in range(100):
        # odd weights so sum is always odd when deg is odd!
        w = [rng.choice([1, 3, 5, 7]) for _ in edges]
        adj = [rng.choice([-1, 1]) for _ in edges]
        s = [rng.choice([-1, 1]) for _ in range(n)]
        seen = {}
        t = 0
        while t < 500:
            key = (tuple(s), tuple(adj))
            if key in seen:
                p = t - seen[key]
                pers[p] = pers.get(p, 0) + 1
                break
            seen[key] = t
            h = [0]*n
            for idx, (u,v) in enumerate(edges):
                h[u] += w[idx] * adj[idx] * s[v]
                h[v] -= w[idx] * adj[idx] * s[u]
            ns = [1 if h[i] > 0 else (-1 if h[i] < 0 else s[i]) for i in range(n)]
            adj = [-adj[idx] if (ns[u]==-1 and ns[v]==-1) else adj[idx] for idx, (u,v) in enumerate(edges)]
            s = ns
            t += 1
        else:
            pers[-1] = pers.get(-1, 0) + 1
    print(f"  {gname}: pers={dict(sorted(pers.items()))}")

# WAIT A SECOND! Check if ANY asymmetric edge-flip rule works or ONLY (-1,-1) / (+1,+1)!
# Also check: WHAT HAPPENS TO THE GAUGE VARIABLE u_i(t) OR PRODUCT A(t)s(t)?
# Check whether s_i(t) on a P=8 cycle ALWAYS satisfies some exact relation with s_i(t+4)!
print("\n=== INSPECTING ALL DISTINCT P=8 AND P=16 CYCLES ON K_4 & PRISM_6 ===")
for name, n, edges in [("K_4", 4, [(i,j) for i in range(4) for j in range(i+1,4)]), ("Prism_6", 6, prism)]:
    m = len(edges)
    seen_cycs = set()
    for trial in range(300):
        s = tuple(rng.choice([-1, 1]) for _ in range(n))
        adj = tuple(rng.choice([-1, 1]) for _ in range(m))
        seen = {}; traj = []
        t = 0
        while True:
            key = (s, adj)
            if key in seen:
                cyc = traj[seen[key]:]
                p = len(cyc)
                # check if s(t) == -s(t+2) or similar!
                # Check: for each vertex i, what are the possible length-8 binary patterns of s_i(t)?
                pats = set()
                for i in range(n):
                    pat = "".join("+" if cyc[k][0][i] > 0 else "-" for k in range(p))
                    # canonical rotation
                    cpat = min(pat[r:]+pat[:r] for r in range(p))
                    pats.add((p, cpat))
                for item in pats: seen_cycs.add(item)
                break
            seen[key] = t; traj.append(key)
            adj, s = step_t1(edges, n, adj, s)
            t += 1
    print(f"  {name} distinct single-vertex spin trajectories on cycles:")
    for p, cpat in sorted(seen_cycs):
        print(f"    P={p:2d}: {cpat}")
