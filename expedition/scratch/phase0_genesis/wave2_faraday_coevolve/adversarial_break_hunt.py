import random, math
from fractions import Fraction

# =========================================================================
# 1. ADVERSARIAL BREAK-HUNT ON MIRACLE 3 (M3B-1 & M3B-2)
#    (a) Exhaustive integer cube [-15..15]^3 (29,791 triples!)
#    (b) Extreme aspect ratios (0, eps, M), (M, M+eps, M+2*eps), exact ties!
# =========================================================================
print("=== 1. ADVERSARIAL BREAK-HUNT ON M3B-1 & M3B-2 ===")
def med3(a,b,c): return a+b+c-min(a,b,c)-max(a,b,c)
def sgni(x): return 1 if x > 0 else (-1 if x < 0 else 0)
def sgnd(x): return 1.0 if x > 0.0 else (-1.0 if x < 0.0 else 0.0)

for mode, nm in [(0, "M3B-1: x_t-med+sgn(x_t-x_{t-1})"), (1, "M3B-2: x_t-med+sgn(x_t-x_{t-2})")]:
    # Exhaustive integer cube [-12..12]^3 = 15,625 triples!
    cycs = {}
    maxT = 0
    for a0 in range(-12, 13):
        for b0 in range(-12, 13):
            for c0 in range(-12, 13):
                a, b, c = a0, b0, c0
                seen = {}; traj = []
                for t in range(500):
                    st = (a, b, c)
                    if st in seen:
                        tr = seen[st]; p = t - tr
                        seq = tuple(traj[j][0] for j in range(tr, t))
                        mrot = min(seq[i:]+seq[:i] for i in range(p))
                        cycs[(p, mrot)] = cycs.get((p, mrot), 0) + 1
                        if tr > maxT: maxT = tr
                        break
                    seen[st] = t; traj.append(st)
                    m = med3(c, b, a)
                    nxt = c - m + (sgni(c - b) if mode == 0 else sgni(c - a))
                    a, b, c = b, c, nxt
    print(f"\n[{nm}] Exhaustive Z^3 cube [-12..12]^3 (15,625 pts): maxT={maxT}, #distinct cycles={len(cycs)}")
    for (p, rot), cnt in sorted(cycs.items()):
        print(f"  P={p:2d} (cnt={cnt:5d}): {list(rot)}")

    # Extreme aspect ratio adversarial real tests!
    adv = [
        (0.0, 1e-6, 1000.0),
        (1000.0, 1000.0 - 1e-6, 1000.0 - 2e-6),
        (1000.0, 1000.0 + 1e-6, 1000.0 + 2e-6),
        (1e5, 1e5 - 1e-5, 1e5 - 2e-5),
        (-1e4, 0.0, 1e4),
        (math.pi, math.pi, math.e),
        (math.pi, math.e, math.e),
        (math.pi, math.e, math.pi),
        (1e-9, 2e-9, 3e-9),
        (0.0, 0.0, 1e-9),
        (0.0, 1e-9, 0.0),
        (1e-9, 0.0, 0.0),
    ]
    print(f"  Adversarial real stress ({len(adv)} extreme triples):")
    for a0, b0, c0 in adv:
        a, b, c = a0, b0, c0
        hist = [a, b, c]
        found = -1; tr = 0; is_int = False
        for t in range(3000):
            m = med3(c, b, a)
            nxt = c - m + (sgnd(c - b) if mode == 0 else sgnd(c - a))
            a, b, c = b, c, nxt
            hist.append(nxt)
            for j in range(max(0, len(hist)-45), len(hist)-3):
                if abs(hist[j]-a)<1e-11 and abs(hist[j+1]-b)<1e-11 and abs(hist[j+2]-c)<1e-11:
                    tr = j; found = (len(hist)-3) - j
                    cyc = hist[j:len(hist)-3]
                    is_int = all(abs(v - round(v)) < 1e-9 for v in cyc)
                    break
            if found > 0: break
        print(f"    ({a0:.2g},{b0:.2g},{c0:.2g}) -> tr={tr:4d} P={found:2d} int={is_int}")

# =========================================================================
# 2. EXACT MATRIX IDENTITY M_w == I_d CHECK FOR M1 AT d=5 AND d=7 (EXACT FRACTIONS!)
# =========================================================================
print("\n=== 2. EXACT FRACTION & MATRIX IDENTITY M_w == I_d FOR M1 AT d=5, 7 ===")
def matmul_d(A, B, d):
    return [[sum(A[i][k]*B[k][j] for k in range(d)) for j in range(d)] for i in range(d)]
def make_A(d, sign):
    M = [[0]*d for _ in range(d)]
    for i in range(d-1): M[i][i+1] = 1
    for j in range(d): M[d-1][d-1-j] = sign * ((-1)**j)
    return M

for d in [3, 5, 7]:
    Ap = make_A(d, 1); Am = make_A(d, -1)
    Id = [[1 if i==j else 0 for j in range(d)] for i in range(d)]
    rng = random.Random(2027 + d)
    ok_id = 0; tot = 20 if d <= 5 else 8
    pers = []
    for k in range(tot):
        v0 = [Fraction(rng.randint(-500, 500), 1009 + 2*i) for i in range(d)]
        v = v0[:]
        M = [row[:] for row in Id]
        for t in range(1, 3000):
            s = sum(((-1)**j) * v[d-1-j] for j in range(d))
            if v[-1] > 0:
                nxt = s; M = matmul_d(Ap, M, d)
            else:
                nxt = -s; M = matmul_d(Am, M, d)
            v = v[1:] + [nxt]
            if v == v0:
                pers.append(t)
                if M == Id: ok_id += 1
                break
    print(f"  d={d}: exact Fraction orbits={len(pers)}/{tot}, M_w == I_{d}: {ok_id}/{len(pers)}, periods={pers}")

# =========================================================================
# 3. QUICK CHECK OF W1 (001->110, 101->010) AT L=13, 14, 15 (TRIVIAL OR DEEP?)
# =========================================================================
print("\n=== 3. CHECK W1 (001->110, 101->010) AT L=13,14,15 (SAMPLE) ===")
for L in [12, 13, 14, 15]:
    rng = random.Random(99 + L)
    pers = set()
    for _ in range(100):
        s = rng.randrange(1, (1<<L)-1)
        seen = {}; t = 0
        while s not in seen:
            seen[s] = t
            for i in range(L):
                w = ((s>>i)&1) | (((s>>((i+1)%L))&1)<<1) | (((s>>((i+2)%L))&1)<<2)
                rep = 6 if w==1 else (2 if w==5 else -1)
                if rep >= 0:
                    for b in range(3):
                        pos = (i+b)%L
                        if (rep>>b)&1: s |= (1<<pos)
                        else: s &= ~(1<<pos)
                    break
            t += 1
        pers.add(t - seen[s])
    print(f"  L={L:2d}: pers={sorted(pers)}")

# =========================================================================
# 4. T1A MECHANISM CHECK: INSPECT 2-STEP & GAUGE-INVARIANT QUANTITIES ALONG TRANSIENT!
# =========================================================================
print("\n=== 4. T1A (v12_e01_m1) CHECK: DOES TRIANGLE FRUSTRATION OSCILLATE ON ATTRACTOR? ===")
rng = random.Random(42)
edges = [(0,1),(1,2),(0,2)]
w = [1.1, 1.37, 1.73]
adj = [1, 1, 1] # frustrated product = 1*1*(-1) = -1 (Wait: (0->1, 1->2, 2->0) has A01=+1, A12=+1, A20=+1, so A02=-1!)
s = [1, -1, 1]
for t in range(16):
    # A_{01} * A_{12} * A_{20} = adj[0] * adj[1] * (-adj[2])
    frust = adj[0] * adj[1] * (-adj[2])
    h = [w[0]*adj[0]*s[1] + w[2]*adj[2]*s[2],
         -w[0]*adj[0]*s[0] + w[1]*adj[1]*s[2],
         -w[2]*adj[2]*s[0] - w[1]*adj[1]*s[1]]
    ns = [1 if x > 0 else -1 for x in h]
    nadj = [-adj[idx] if (ns[u]==-1 and ns[v]==-1) else adj[idx] for idx,(u,v) in enumerate(edges)]
    print(f"  t={t:2d}: s={''.join('+' if x>0 else '-' for x in s)} A={adj} tri_prod={frust:+d} |h|_1={sum(abs(x) for x in h):.3f}")
    adj, s = nadj, ns
