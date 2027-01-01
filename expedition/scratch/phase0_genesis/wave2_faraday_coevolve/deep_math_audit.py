import random, math
from fractions import Fraction

# =========================================================================
# 1. TERRITORY 1A: REAL-WEIGHTED ARBITRARY GRAPHS TEST + MECHANISM AUDIT!
# =========================================================================
print("=== 1. T1A CO-EVOLVING SKEW-MAJORITY WITH POSITIVE REAL WEIGHTS ON ARBITRARY GRAPHS ===")
def test_weighted_t1(name, n, edges, trials=80):
    rng = random.Random(2027)
    pers = {}
    spers = {}
    waveforms = set()
    maxT = 0
    for k in range(trials):
        # Incommensurable positive weights in (0.5, 2.5)
        w = [rng.uniform(0.5, 2.5) + 1e-7 * math.sqrt(idx + 2) for idx in range(len(edges))]
        adj = [rng.choice([-1, 1]) for _ in edges]
        s = [rng.choice([-1, 1]) for _ in range(n)]
        seen = {}
        traj = []
        t = 0
        while t < 800:
            key = (tuple(s), tuple(adj))
            if key in seen:
                tr = seen[key]
                p = t - tr
                pers[p] = pers.get(p, 0) + 1
                maxT = max(maxT, tr)
                scyc = [traj[j][0] for j in range(tr, t)]
                # vertex spin minimal period
                sp = p
                for d in range(1, p+1):
                    if p % d == 0 and all(scyc[i] == scyc[i % d] for i in range(p)):
                        sp = d; break
                spers[sp] = spers.get(sp, 0) + 1
                # single-vertex waveforms (over sp steps)
                for i in range(n):
                    wf = "".join("+" if scyc[j][i] > 0 else "-" for j in range(sp))
                    cwf = min(wf[r:]+wf[:r] for r in range(sp))
                    waveforms.add((sp, cwf))
                break
            seen[key] = t
            traj.append(key)
            h = [0.0]*n
            for idx, (u, v) in enumerate(edges):
                val = w[idx] * adj[idx]
                h[u] += val * s[v]
                h[v] -= val * s[u]
            ns = [1 if h[i] > 0 else -1 for i in range(n)]
            adj = [-adj[idx] if (ns[u]==-1 and ns[v]==-1) else adj[idx] for idx, (u, v) in enumerate(edges)]
            s = ns
            t += 1
        else:
            pers[-1] = pers.get(-1, 0) + 1
    print(f"  [{name:16s}] n={n:2d} m={len(edges):2d} maxT={maxT:3d} | full_P={dict(sorted(pers.items()))} | spin_P={dict(sorted(spers.items()))} | wfs={sorted(waveforms)[:5]}")

test_weighted_t1("Triangle K_3", 3, [(0,1),(1,2),(0,2)], 100)
test_weighted_t1("Cycle C_4", 4, [(0,1),(1,2),(2,3),(0,3)], 100)
test_weighted_t1("Cycle C_5", 5, [(0,1),(1,2),(2,3),(3,4),(0,4)], 100)
test_weighted_t1("Cycle C_7", 7, [(i,(i+1)%7) for i in range(7)], 100)
test_weighted_t1("Cycle C_8", 8, [(i,(i+1)%8) for i in range(8)], 100)
test_weighted_t1("K_5 (even deg!)", 5, [(i,j) for i in range(5) for j in range(i+1,5)], 100)
test_weighted_t1("K_7 (even deg!)", 7, [(i,j) for i in range(7) for j in range(i+1,7)], 100)
test_weighted_t1("K_9 (even deg!)", 9, [(i,j) for i in range(9) for j in range(i+1,9)], 60)
test_weighted_t1("Torus 3x3", 9, list({(min(r*3+c, nr*3+nc), max(r*3+c, nr*3+nc)) for r in range(3) for c in range(3) for nr,nc in [((r+1)%3,c),(r,(c+1)%3)]}), 80)
rng0 = random.Random(314)
g12 = [(i,j) for i in range(12) for j in range(i+1,12) if rng0.random() < 0.4]
test_weighted_t1("Rand G(12,0.4)", 12, g12, 80)
# Tree with mixed degrees (path P_7!)
test_weighted_t1("Path P_7", 7, [(i,i+1) for i in range(6)], 100)
# Star S_5 (center deg 4, leaves deg 1)
test_weighted_t1("Star S_5", 5, [(0,1),(0,2),(0,3),(0,4)], 100)

# =========================================================================
# 2. CHECK STATIC GOLES WAVEFORM & TEST HIDDEN GAUGE/LYAPUNOV ON T1A!
# =========================================================================
print("\n=== 2. COMPARE WITH STATIC SKEW-SYMMETRIC GOLES & CHECK CONJUGACY ===")
# Wait: In T1A, look at the edge flip: A_{ij}(t+1) = A_{ij}(t) * f(s_i(t+1), s_j(t+1))
# where f(-1,-1) = -1 else +1.
# WAIT A SECOND!! CHECK THIS ALGEBRAIC IDENTITY!!
# On a cycle where EVERY vertex i has waveform ++-++--- with phase phi_i in Z/8Z:
# Wait: what is the relationship between s_i(t) and s_i(t+4)?
# Let's print the 8 phases of ++-++--- and check if s_i(t) can be written via a 4-periodic variable!
wf = [1, 1, -1, 1, 1, -1, -1, -1]
print("Waveform w(t) = ++-++---:")
for t in range(8):
    print(f"  t={t}: w(t)={wf[t]:+d}, w(t+4)={wf[(t+4)%8]:+d}, prod={wf[t]*wf[(t+4)%8]:+d}")
# Check ALL 8x8 pairs of phases (p, q): how many times is w(t+p)==-1 AND w(t+q)==-1 over t=0..7?!
print("Parity of (-1,-1) coincidences between phase p and phase q over 8 ticks:")
for p in range(8):
    row = []
    for q in range(8):
        cnt = sum(1 for t in range(8) if wf[(t+p)%8]==-1 and wf[(t+q)%8]==-1)
        row.append(cnt)
    print(f"  p={p}: {row}")

# =========================================================================
# 3. TERRITORY 3A: M1 CONE DECOMPOSITION & HIGHER-ORDER GENERALIZATION!
# =========================================================================
print("\n=== 3. T3A M1 HIGHER-ORDER GENERALIZATION x_{t+1} = sgn(x_t)*(x_t - x_{t-1} + ... + (-1)^{d-1} x_{t-d+1}) ===")
for d in [2, 3, 4, 5, 6]:
    rng = random.Random(555)
    pers = {}
    fails = 0
    for k in range(300):
        v0 = [rng.gauss(0, 10) for _ in range(d)]
        v = v0[:]
        found = -1
        for t in range(1, 500):
            s = sum(((-1)**j) * v[d-1-j] for j in range(d))
            nxt = s if v[-1] > 0 else -s
            if abs(nxt) > 1e9: break
            v = v[1:] + [nxt]
            if all(abs(v[i]-v0[i]) < 1e-7 * max(1.0, max(abs(x) for x in v0)) for i in range(d)):
                found = t; break
        if found < 0: fails += 1
        else: pers[found] = pers.get(found, 0) + 1
    print(f"  order d={d}: fails={fails}/300 pers={dict(sorted(pers.items())[:12])}")

# Check M1 symbolic words structure!
print("\n=== 3b. M1 FOUR SYMBOLIC WORDS & MATRIX EIGENVALUES ===")
w36 = "+++---++-" * 4
w44 = "+++--++-+++----++-+++---++-+++---++-+++---+-"
w52 = "+++--++-+++----++-+++---++-+++---+-+++--++-+++----+-"
# Notice w52 has period 26 in signs?! Let's check!
print("w44 half-eq?", w44[:22] == w44[22:], "w52 half-eq?", w52[:26] == w52[26:])
# Check minimal period of the sign word vs matrix!
def min_str_per(s):
    for d in range(1, len(s)+1):
        if len(s) % d == 0 and s == s[:d] * (len(s)//d):
            return d, s[:d]
print("w36 sign min period:", min_str_per(w36))
print("w44 sign min period:", min_str_per(w44))
print("w52 sign min period:", min_str_per(w52))

def matmul(A, B):
    return [[sum(A[i][k]*B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
Ap = [[0,1,0],[0,0,1],[1,-1,1]]
Am = [[0,1,0],[0,0,1],[-1,1,-1]]
I3 = [[1,0,0],[0,1,0],[0,0,1]]
def word_mat(w):
    M = I3
    for ch in w: M = matmul(Ap if ch=='+' else Am, M)
    return M
for nm, w in [("w36_block9", min_str_per(w36)[1]), ("w44_full", w44), ("w52_block26", min_str_per(w52)[1])]:
    M = word_mat(w)
    tr = M[0][0]+M[1][1]+M[2][2]
    # Check order of M
    P = I3; ordM = -1
    for k in range(1, 20):
        P = matmul(M, P)
        if P == I3: ordM = k; break
    print(f"  {nm:12s} (len {len(w):2d}): trace={tr:+d}, ord={ordM}, M={M}")

# =========================================================================
# 4. TERRITORY 3B: MECHANISM OF M3B-1/2 TRANSIENT SCALING & IRRATIONAL ERASURE
# =========================================================================
print("\n=== 4. T3B M3B-1 (x_t - med + sgn(x_t - x_{t-1})) TRANSIENT DISSECTION ===")
def med3(a,b,c): return a+b+c-min(a,b,c)-max(a,b,c)
def sgn(x): return 1.0 if x>1e-12 else (-1.0 if x<-1e-12 else 0.0)
a, b, c = 100.12345, -73.67891, 41.31415
for t in range(45):
    m = med3(c, b, a)
    nxt = c - m + sgn(c - b)
    if t < 35:
        tag = "ZERO!" if abs(c - m) < 1e-12 else ("c-b" if abs(m-b)<1e-12 else "c-a")
        print(f"  t={t:2d}: ({a:8.3f}, {b:8.3f}, {c:8.3f}) -> nxt={nxt:8.3f} [{tag}]")
    a, b, c = b, c, nxt

# =========================================================================
# 5. TERRITORY 2: CHECK RULE C INVARIANT FORMULA!
# =========================================================================
print("\n=== 5. T2 RULE C (0(1(x,y),z)->1(x,0(y,z)), 1(x,1(y,z))->0(1(x,z),y)) INVARIANT FORMULA ===")
# Does Rule C conserve a simple recursive function f(T) of the tree?
# Wait: test on ALL n=4 trees whether S*(T) is a simple function of T!
def step_R(t):
    out = []
    if t is None: return out
    lab, L, R = t
    if lab == 0 and L is not None and L[0] == 1:
        _, x, y = L; z = R
        out.append((1, x, (0, y, z)))
    for nL in step_R(L): out.append((lab, nL, R))
    for nR in step_R(R): out.append((lab, L, nR))
    return out
def step_L(t):
    out = []
    if t is None: return out
    lab, L, R = t
    if lab == 1 and R is not None and R[0] == 1:
        _, y, z = R; x = L
        out.append((0, (1, x, z), y))
    for nL in step_L(L): out.append((lab, nL, R))
    for nR in step_L(R): out.append((lab, L, nR))
    return out
def spins(t): return 0 if t is None else t[0] + spins(t[1]) + spins(t[2])
def nf_spin_C(t, memo):
    if t in memo: return memo[t]
    nxts = step_R(t) + step_L(t)
    if not nxts: memo[t] = spins(t); return memo[t]
    memo[t] = nf_spin_C(nxts[0], memo)
    return memo[t]
# Check if nf_spin_C(t) depends ONLY on parity of something or on (nf_spin_C(L), nf_spin_C(R), lab)!
def gen(n):
    if n == 0: yield None; return
    for l in range(n):
        for tl in gen(l):
            for tr in gen(n-1-l):
                yield (0, tl, tr); yield (1, tl, tr)
memoC = {}
# Check if S*(T) == parity or mod 2 of spins(T)?
diffs = set()
mod2_same = 0; tot = 0
for n in range(1, 6):
    for t in gen(n):
        tot += 1
        s0 = spins(t); sf = nf_spin_C(t, memoC)
        if (s0 - sf) % 2 == 0: mod2_same += 1
        diffs.add((n, s0, sf))
print(f"Rule C: spins(T) - S*(T) even: {mod2_same}/{tot}")
# Check on n=3: print all (t, spins(t), S*(t)) where S*(t) != spins(t)
for t in gen(3):
    s0 = spins(t); sf = nf_spin_C(t, memoC)
    if s0 != sf:
        print(f"  n=3: spin {s0} -> {sf} | T={t}")
