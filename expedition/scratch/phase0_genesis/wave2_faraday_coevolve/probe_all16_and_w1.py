import random, math

# =========================================================================
# 1. ALL 16 ERULES OF T1A ON REAL-WEIGHTED K_8, C_8, PETERSEN, Q_3, G(12,0.4)
# =========================================================================
print("=== 1. ALL 16 ERULES OF T1A (SKEW-MAJORITY + EDGE REVERSAL) ON 5 GRAPH FAMILIES ===")
graphs = [
    ("K_8", 8, [(i,j) for i in range(8) for j in range(i+1,8)]),
    ("C_8", 8, [(i,(i+1)%8) for i in range(8)]),
    ("Pet", 10, [(min(u,v),max(u,v)) for u,v in [(0,1),(1,2),(2,3),(3,4),(4,0),(5,7),(7,9),(9,6),(6,8),(8,5),(0,5),(1,6),(2,7),(3,8),(4,9)]]),
    ("Q_3", 8, [(i, i^(1<<b)) for i in range(8) for b in range(3) if i < (i^(1<<b))]),
]
rng0 = random.Random(314)
g12 = [(i,j) for i in range(12) for j in range(i+1,12) if rng0.random() < 0.4]
graphs.append(("G12", 12, g12))

for erule in range(16):
    summary = []
    for gname, n, edges in graphs:
        rng = random.Random(42 + erule)
        pers = set(); over = 0
        for k in range(25):
            w = [rng.uniform(0.5, 2.5) + 1e-7*(idx+1) for idx in range(len(edges))]
            adj = [rng.choice([-1,1]) for _ in edges]
            s = [rng.choice([-1,1]) for _ in range(n)]
            seen = {}
            for t in range(400):
                key = (tuple(s), tuple(adj))
                if key in seen: pers.add(t - seen[key]); break
                seen[key] = t
                h = [0.0]*n
                for idx, (u,v) in enumerate(edges):
                    val = w[idx]*adj[idx]
                    h[u] += val*s[v]; h[v] -= val*s[u]
                ns = [1 if h[i]>0 else -1 for i in range(n)]
                nadj = []
                for idx, (u,v) in enumerate(edges):
                    d = adj[idx]
                    ts = (1 if ns[u]>0 else 0) if d==1 else (1 if ns[v]>0 else 0)
                    hs = (1 if ns[v]>0 else 0) if d==1 else (1 if ns[u]>0 else 0)
                    pat = (ts << 1) | hs
                    nadj.append(-d if ((erule >> pat) & 1) else d)
                adj, s = nadj, ns
            else: over += 1
        ps = sorted(pers)
        if len(ps) > 5: ps_str = f"[{ps[0]}..{ps[-1]}]({len(ps)})"
        else: ps_str = str(ps)
        if over: ps_str += f"+{over}ov"
        summary.append(f"{gname}:{ps_str}")
    print(f"  e=0x{erule:x} ({erule:04b}): " + " | ".join(summary))

# =========================================================================
# 2. CHECK TOP W1 RING SEMI-THUE HITS UP TO L=13!
# =========================================================================
print("\n=== 2. CHECK TOP W1 RING SEMI-THUE HITS (L=6..12) ===")
def test_w1(a0, b0, a1, b1):
    res = []
    for L in range(6, 13):
        N = 1 << L
        pers = set(); cycs = 0; maxT = 0
        for s0 in range(N):
            s = s0; seen = {}; t = 0
            while s not in seen:
                seen[s] = t
                mv = False
                for i in range(L):
                    w = ((s>>i)&1) | (((s>>((i+1)%L))&1)<<1) | (((s>>((i+2)%L))&1)<<2)
                    rep = b0 if w==a0 else (b1 if w==a1 else -1)
                    if rep >= 0:
                        for b in range(3):
                            pos = (i+b)%L
                            if (rep>>b)&1: s |= (1<<pos)
                            else: s &= ~(1<<pos)
                        mv = True; break
                if not mv: break
                t += 1
            if s in seen and mv:
                cycs += 1; pers.add(t - seen[s])
            if t > maxT: maxT = t
        res.append(f"L{L}:T={maxT},C={cycs},P={sorted(pers)[:5]}")
    print(f"  ({a0:03b}->{b0:03b}, {a1:03b}->{b1:03b}): " + " | ".join(res))

for rules in [(0,3,6,1), (0,1,6,1), (1,6,5,2), (0,3,5,2), (3,0,4,3), (1,3,5,2)]:
    test_w1(*rules)

# =========================================================================
# 3. CHECK M3B-1 SCALING LAW T(S) vs S (exact exponent!) & HIGHER-ORDER MEDIAN+SGN!
# =========================================================================
print("\n=== 3. M3B-1 EXACT CONTRACTION EXPONENT & HIGHER-ORDER MEDIAN+SGN ===")
def med3(a,b,c): return a+b+c-min(a,b,c)-max(a,b,c)
def sgn(x): return 1.0 if x>1e-12 else (-1.0 if x<-1e-12 else 0.0)
for mode, nm in [(0, "sgn(x_t-x_{t-1})"), (1, "sgn(x_t-x_{t-2})")]:
    print(f"  Mode {nm}:")
    for p10 in [1, 2, 3, 4, 5]:
        sc = float(10**p10)
        rng = random.Random(100 + p10)
        ts = []
        for k in range(30):
            a, b, c = rng.uniform(-sc, sc)+0.12345, rng.uniform(-sc, sc)+0.23456, rng.uniform(-sc, sc)+0.34567
            for t in range(10000):
                # check when it becomes exact integer with |x| <= 15
                if abs(a-round(a))<1e-9 and abs(b-round(b))<1e-9 and abs(c-round(c))<1e-9 and max(abs(a),abs(b),abs(c))<=15:
                    ts.append(t); break
                m = med3(c,b,a)
                nxt = c - m + (sgn(c-b) if mode==0 else sgn(c-a))
                a, b, c = b, c, nxt
        avg_t = sum(ts)/len(ts) if ts else -1
        max_t = max(ts) if ts else -1
        print(f"    sc=1e{p10}: n={len(ts)}/30 avgT={avg_t:7.1f} maxT={max_t:5d} ratio_max/sqrt(sc)={max_t/math.sqrt(sc):.3f}")
