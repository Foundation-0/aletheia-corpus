import random, math

# =========================================================================
# 1. CHECK T1A: SYNCHRONOUS (m=0) vs GAUSS-SEIDEL (m=1) + LARGE n=50 TEST!
#    ALSO CHECK IF THERE IS A HIDDEN LYAPUNOV FUNCTION FOR T1A (m=1, e=0x1)!
# =========================================================================
print("=== 1. T1A: SYNCHRONOUS (m=0) vs GAUSS-SEIDEL (m=1) ON REAL-WEIGHTED K_8 & PETERSEN ===")
def test_t1_modes(gname, n, edges, trials=30):
    for mode in [0, 1]:
        rng = random.Random(123)
        pers = {}; over = 0; maxT = 0
        for k in range(trials):
            w = [rng.uniform(0.5, 2.5) + 1e-7*(idx+1) for idx in range(len(edges))]
            adj = [rng.choice([-1,1]) for _ in edges]
            s = [rng.choice([-1,1]) for _ in range(n)]
            seen = {}
            for t in range(500):
                key = (tuple(s), tuple(adj))
                if key in seen:
                    p = t - seen[key]
                    pers[p] = pers.get(p, 0) + 1
                    maxT = max(maxT, seen[key])
                    break
                seen[key] = t
                h = [0.0]*n
                for idx, (u,v) in enumerate(edges):
                    val = w[idx]*adj[idx]
                    h[u] += val*s[v]; h[v] -= val*s[u]
                ns = [1 if h[i]>0 else -1 for i in range(n)]
                su = s if mode == 0 else ns
                adj = [-adj[idx] if (su[u]==-1 and su[v]==-1) else adj[idx] for idx, (u,v) in enumerate(edges)]
                s = ns
            else: over += 1
        print(f"  {gname:10s} mode={mode} ({'SYNC' if mode==0 else 'GS  '}): over={over:2d}/{trials} maxT={maxT:3d} pers={dict(sorted(pers.items())[:10])}")

pet = [(min(u,v),max(u,v)) for u,v in [(0,1),(1,2),(2,3),(3,4),(4,0),(5,7),(7,9),(9,6),(6,8),(8,5),(0,5),(1,6),(2,7),(3,8),(4,9)]]
k8 = [(i,j) for i in range(8) for j in range(i+1,8)]
test_t1_modes("K_8", 8, k8, 30)
test_t1_modes("Petersen", 10, pet, 30)

# Large n=40 & n=60 test of T1A (m=1, e=0x1)!
print("\n=== 1b. T1A LARGE-n STRESS TEST (n=40, 60 random real-weighted graphs!) ===")
WF = (1, 1, -1, 1, 1, -1, -1, -1)
for n in [40, 60]:
    rng = random.Random(2027 + n)
    pers = {}; spers = {}; wf_bad = 0; maxT = 0
    for trial in range(15):
        edges = [(i,j) for i in range(n) for j in range(i+1,n) if j==i+1 or rng.random() < 0.25]
        w = [rng.uniform(0.2, 5.0) + 1e-8*(idx+1) for idx in range(len(edges))]
        adj = [rng.choice([-1,1]) for _ in edges]
        s = [rng.choice([-1,1]) for _ in range(n)]
        seen = {}; traj = []
        for t in range(1000):
            key = (tuple(s), tuple(adj))
            if key in seen:
                tr = seen[key]; p = t - tr
                pers[p] = pers.get(p, 0) + 1
                maxT = max(maxT, tr)
                scyc = [traj[j][0] for j in range(tr, t)]
                sp = min(d for d in range(1, p+1) if p%d==0 and all(scyc[i]==scyc[i%d] for i in range(p)))
                spers[sp] = spers.get(sp, 0) + 1
                if sp != 8: wf_bad += 1
                else:
                    for i in range(n):
                        seq = tuple(scyc[j][i] for j in range(8))
                        if not any(all(seq[j]==WF[(j+ph)%8] for j in range(8)) for ph in range(8)):
                            wf_bad += 1; break
                break
            seen[key] = t; traj.append(key)
            h = [0.0]*n
            for idx, (u,v) in enumerate(edges):
                val = w[idx]*adj[idx]
                h[u] += val*s[v]; h[v] -= val*s[u]
            ns = [1 if h[i]>0 else -1 for i in range(n)]
            adj = [-adj[idx] if (ns[u]==-1 and ns[v]==-1) else adj[idx] for idx, (u,v) in enumerate(edges)]
            s = ns
        else: pers[-1] = pers.get(-1, 0) + 1
    print(f"  n={n}: maxT={maxT} wf_bad={wf_bad} full_P={dict(sorted(pers.items()))} spin_P={dict(sorted(spers.items()))}")

# =========================================================================
# 2. GUILLOTINE CHECK ON T2 P={3,9} TREE COMBINATOR (LOCAL 3-NODE TRAP?)
#    AND W1 RING SEMI-THUE (000->001, 110->001) & (001->110, 101->010)!
# =========================================================================
print("\n=== 2. GUILLOTINE CHECK ON T2 P={3,9} TREE RULE 1 ===")
def preorder_rule1(t):
    # R: 0(0(x,y), z) -> 1(y, 1(x,z)), L: 1(x, 0(y,z)) -> 0(0(x,z), y)
    if t is None: return None, False
    c, L, R = t
    if c == 0 and L is not None and L[0] == 0:
        _, x, y = L; return (1, y, (1, x, R)), True
    if c == 1 and R is not None and R[0] == 0:
        _, y, z = R; return (0, (0, L, z), y), True
    nL, ok = preorder_rule1(L)
    if ok: return (c, nL, R), True
    nR, ok = preorder_rule1(R)
    if ok: return (c, L, nR), True
    return t, False

# Find a period-9 cycle on n=6 and check how many nodes actually change!
def gen_rand_tree(n, rng):
    if n == 0: return None
    l = rng.randint(0, n-1)
    return (rng.randint(0,1), gen_rand_tree(l, rng), gen_rand_tree(n-1-l, rng))
rng = random.Random(7)
for _ in range(500):
    t = gen_rand_tree(6, rng)
    seen = {}; traj = []
    for step in range(50):
        if t in seen:
            p = step - seen[t]
            if p == 9:
                print(f"  Found n=6 P=9 tree cycle (tr={seen[t]}):")
                for k in range(seen[t], step):
                    print(f"    t={k-seen[t]}: {traj[k]}")
                break
            break
        seen[t] = step; traj.append(t)
        t, ok = preorder_rule1(t)
        if not ok: break
    else: continue
    if p == 9: break

print("\n=== 2b. GUILLOTINE CHECK ON W1 (000->001, 110->001) & (001->110, 101->010) ===")
for nm, a0, b0, a1, b1, L in [
    ("000->001,110->001", 0, 1, 6, 1, 8),
    ("001->110,101->010", 1, 6, 5, 2, 7),
]:
    s = 0b0101100 % (1 << L)
    seen = {}; traj = []
    for t in range(100):
        if s in seen:
            print(f"  {nm} L={L}: tr={seen[s]} P={t-seen[s]} first 12 cycle states:")
            for k in range(seen[s], min(t, seen[s]+12)):
                print(f"    {traj[k]:0{L}b}")
            break
        seen[s] = t; traj.append(s)
        for i in range(L):
            w = ((s>>i)&1) | (((s>>((i+1)%L))&1)<<1) | (((s>>((i+2)%L))&1)<<2)
            rep = b0 if w==a0 else (b1 if w==a1 else -1)
            if rep >= 0:
                for b in range(3):
                    pos = (i+b)%L
                    if (rep>>b)&1: s |= (1<<pos)
                    else: s &= ~(1<<pos)
                break

# =========================================================================
# 3. QUICK CHECK: DOES M3B-1/2 GENERALIZE TO HIGHER ORDER d=5 MEDIAN?
# =========================================================================
print("\n=== 3. M3B HIGHER-ORDER ODD d=5 MEDIAN+SGN CHECK ===")
def med(arr):
    s = sorted(arr)
    return s[len(s)//2]
def sgnd(x): return 1.0 if x>1e-12 else (-1.0 if x<-1e-12 else 0.0)
for d in [3, 5]:
    for lag in range(1, d):
        rng = random.Random(42)
        pers = {}; fails = 0; nonint = 0
        for k in range(60):
            v = [rng.uniform(-50, 50) + 1e-6*(i+1.414) for i in range(d)]
            hist = v[:]
            found = -1
            for t in range(600):
                nxt = v[-1] - med(v) + sgnd(v[-1] - v[-1-lag])
                if abs(nxt) > 1e8: break
                v = v[1:] + [nxt]
                hist.append(nxt)
                for j in range(max(0, len(hist)-d-50), len(hist)-d):
                    if all(abs(hist[j+i]-v[i])<1e-8 for i in range(d)):
                        found = (len(hist)-d) - j
                        cyc = hist[j:len(hist)-d]
                        if any(abs(x-round(x))>1e-6 for x in cyc): nonint += 1
                        break
                if found > 0: break
            if found < 0: fails += 1
            else: pers[found] = pers.get(found, 0) + 1
        print(f"  d={d} lag={lag}: fails={fails:2d}/60 nonint={nonint:2d} pers={dict(sorted(pers.items())[:8])}")
