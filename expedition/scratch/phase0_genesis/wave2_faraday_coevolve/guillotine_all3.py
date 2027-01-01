import random, math
from fractions import Fraction

# =========================================================================
# BRUTAL GUILLOTINE CHECK 1: Territory 3A (M1 & M2)
# Exact rational arithmetic + Symbolic Itinerary + Matrix Group Analysis!
# =========================================================================
print("=== GUILLOTINE 1: EXACT RATIONAL & MATRIX DISSECTION OF M1 & M2 ===")
# M1: x_{t+1} = sgn(x_t) * (x_t - x_{t-1} + x_{t-2})
# Companion matrices:
# A+ (x_t > 0): [[0,1,0],[0,0,1],[1,-1,1]]   det = +1
# A- (x_t < 0): [[0,1,0],[0,0,1],[-1,1,-1]]  det = -1
def matmul(A, B):
    return [[sum(A[i][k]*B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]

Ap = [[0,1,0],[0,0,1],[1,-1,1]]
Am = [[0,1,0],[0,0,1],[-1,1,-1]]
I3 = [[1,0,0],[0,1,0],[0,0,1]]

# Check orders of Ap, Am, and products!
def mat_order(M, limit=100):
    P = I3
    for k in range(1, limit+1):
        P = matmul(M, P)
        if P == I3: return k
    return -1

print("M1: ord(A+) =", mat_order(Ap), "ord(A-) =", mat_order(Am))
print("M1: ord(A+ A-) =", mat_order(matmul(Ap, Am)), "ord(A+ A+ A-) =", mat_order(matmul(Ap, matmul(Ap, Am))))

# Run M1 in EXACT Fraction arithmetic on 200 rational/quasi-irrational triples!
# Check the EXACT product of companion matrices along each orbit!
rng = random.Random(101)
m1_words = {}
for k in range(300):
    v0 = [Fraction(rng.randint(-5000, 5000), 1009),
          Fraction(rng.randint(-5000, 5000), 1013),
          Fraction(rng.randint(-5000, 5000), 1019)]
    if any(x == 0 for x in v0): continue
    a, b, c = v0
    word = []
    M = I3
    hit0 = False
    for t in range(100):
        if c == 0: hit0 = True; break
        if c > 0:
            word.append('+')
            M = matmul(Ap, M)
            nxt = c - b + a
        else:
            word.append('-')
            M = matmul(Am, M)
            nxt = -(c - b + a)
        a, b, c = b, c, nxt
        if [a, b, c] == v0:
            w = "".join(word)
            # canonical rotation
            cw = min(w[i:]+w[:i] for i in range(len(w)))
            key = (len(w), cw, M == I3)
            m1_words[key] = m1_words.get(key, 0) + 1
            break
    else:
        if not hit0:
            print("M1 EXACT FAIL:", v0)

print(f"M1 exact Fraction orbits (300 trials): {len(m1_words)} distinct symbolic orbits:")
for (L, cw, is_id), cnt in sorted(m1_words.items()):
    # Check if M == I3 or if M just fixes v0!
    print(f"  P={L:2d} M==I:{str(is_id):5s} cnt={cnt:3d} word={cw}")

# Check M2 in EXACT Fraction arithmetic!
# M2: x_{t+1} = -x_{t-2} if x_t > x_{t-1} else x_t - x_{t-1} + x_{t-2}
B1 = [[0,1,0],[0,0,1],[-1,0,0]]  # det = -1 (x_t > x_{t-1})
B0 = [[0,1,0],[0,0,1],[1,-1,1]]  # det = +1 (x_t <= x_{t-1})
print("\nM2: ord(B1) =", mat_order(B1), "ord(B0) =", mat_order(B0))
m2_words = {}
for k in range(300):
    v0 = [Fraction(rng.randint(-5000, 5000), 1009),
          Fraction(rng.randint(-5000, 5000), 1013),
          Fraction(rng.randint(-5000, 5000), 1019)]
    a, b, c = v0
    word = []
    M = I3
    for t in range(100):
        if c > b:
            word.append('1')
            M = matmul(B1, M)
            nxt = -a
        else:
            word.append('0')
            M = matmul(B0, M)
            nxt = c - b + a
        a, b, c = b, c, nxt
        if [a, b, c] == v0:
            w = "".join(word)
            cw = min(w[i:]+w[:i] for i in range(len(w)))
            key = (len(w), cw, M == I3)
            m2_words[key] = m2_words.get(key, 0) + 1
            break
    else:
        print("M2 EXACT FAIL:", v0)
print(f"M2 exact Fraction orbits (300 trials): {len(m2_words)} distinct symbolic orbits:")
for (L, cw, is_id), cnt in sorted(m2_words.items()):
    print(f"  P={L:2d} M==I:{str(is_id):5s} cnt={cnt:3d} word={cw}")

# =========================================================================
# BRUTAL GUILLOTINE CHECK 2: Territory 1A (v12_e01_m1)
# Check Lyapunov energy, edge-flip parity, AND why period is ALWAYS in {8, 16}!
# =========================================================================
print("\n=== GUILLOTINE 2: T1A v12_e01_m1 MECHANISM & LYAPUNOV PROBE ===")
def step_t1(adj, s):
    n = len(s)
    h = [0]*n
    for (u,v), d in adj.items():
        h[u] += d * s[v]
        h[v] -= d * s[u]
    ns = [1 if h[i] > 0 else (-1 if h[i] < 0 else s[i]) for i in range(n)]
    nadj = {e: (-d if (ns[e[0]] == -1 and ns[e[1]] == -1) else d) for e, d in adj.items()}
    return nadj, ns, h

# Check static Goles energy E(t) = sum_i |h_i(t)| = s(t+1)^T A(t) s(t) on K_8 and Petersen!
for name, n, edges in [
    ("K_8", 8, [(i,j) for i in range(8) for j in range(i+1,8)]),
    ("Petersen", 10, [(min(u,v),max(u,v)) for u,v in [(0,1),(1,2),(2,3),(3,4),(4,0),(5,7),(7,9),(9,6),(6,8),(8,5),(0,5),(1,6),(2,7),(3,8),(4,9)]]),
]:
    rng = random.Random(7)
    adj = {e: (1 if rng.random()<0.5 else -1) for e in edges}
    s = [1 if rng.random()<0.5 else -1 for _ in range(n)]
    Es = []
    diffs = []
    for t in range(30):
        nadj, ns, h = step_t1(adj, s)
        E = sum(abs(x) for x in h)
        Es.append(E)
        adj, s = nadj, ns
    print(f"  {name} |h|_1 trajectory (30 steps): {Es}")

# Check WHAT HAPPENS TO THE GAUGE-TRANSFORMED MATRIX B_{ij}(t) = s_i(t) * s_j(t) * A_{ij}(t)!!
# WAIT A SECOND! Check if A(t) vs s(t) has a hidden relation on the 8-cycle and 16-cycle!
rng = random.Random(42)
n = 8
edges = [(i,j) for i in range(8) for j in range(i+1,8)]
# Find a P=16 orbit on Cube Q_3!
q3 = [(i, i^(1<<b)) for i in range(8) for b in range(3) if i < (i^(1<<b))]
for trial in range(100):
    adj = {e: (1 if rng.random()<0.5 else -1) for e in q3}
    s = [1 if rng.random()<0.5 else -1 for _ in range(8)]
    seen = {}
    traj = []
    for t in range(200):
        key = (tuple(s), tuple(adj[e] for e in q3))
        if key in seen:
            p = t - seen[key]
            if p == 16:
                cyc = traj[seen[key]:]
                print(f"\nFound Q_3 P=16 cycle (tr={seen[key]}):")
                # Compare s[t] vs s[t+4] vs s[t+8] and A[t] vs A[t+4] vs A[t+8]!
                for dt in [1,2,4,8]:
                    s_eq = sum(1 for t0 in range(16) if cyc[t0][0] == cyc[(t0+dt)%16][0])
                    s_neg = sum(1 for t0 in range(16) if cyc[t0][0] == tuple(-x for x in cyc[(t0+dt)%16][0]))
                    a_eq = sum(1 for t0 in range(16) if cyc[t0][1] == cyc[(t0+dt)%16][1])
                    a_neg = sum(1 for t0 in range(16) if cyc[t0][1] == tuple(-x for x in cyc[(t0+dt)%16][1]))
                    print(f"  shift dt={dt:2d}: s==s:{s_eq:2d} s==-s:{s_neg:2d} | A==A:{a_eq:2d} A==-A:{a_neg:2d}")
                # Check edge flip parity over 4 steps and 8 steps!
                for e_idx in range(len(q3)):
                    fl4 = [cyc[t0][1][e_idx] != cyc[(t0+4)%16][1][e_idx] for t0 in range(4)]
                    fl8 = cyc[0][1][e_idx] != cyc[8][1][e_idx]
                    if fl8:
                        print(f"  edge {q3[e_idx]} flips over 8 steps! s_u={[cyc[t0][0][q3[e_idx][0]] for t0 in range(8)]} s_v={[cyc[t0][0][q3[e_idx][1]] for t0 in range(8)]}")
                break
            break
        seen[key] = t
        traj.append(key)
        adj, s, _ = step_t1(adj, s)
    else: continue
    if p == 16: break

# Check same for a P=8 orbit on K_8!
for trial in range(20):
    adj = {e: (1 if rng.random()<0.5 else -1) for e in edges}
    s = [1 if rng.random()<0.5 else -1 for _ in range(8)]
    seen = {}; traj = []
    for t in range(200):
        key = (tuple(s), tuple(adj[e] for e in edges))
        if key in seen:
            p = t - seen[key]
            if p == 8:
                cyc = traj[seen[key]:]
                print(f"\nFound K_8 P=8 cycle (tr={seen[key]}):")
                for dt in [1,2,4]:
                    s_eq = sum(1 for t0 in range(8) if cyc[t0][0] == cyc[(t0+dt)%8][0])
                    s_neg = sum(1 for t0 in range(8) if cyc[t0][0] == tuple(-x for x in cyc[(t0+dt)%8][0]))
                    a_eq = sum(1 for t0 in range(8) if cyc[t0][1] == cyc[(t0+dt)%8][1])
                    a_neg = sum(1 for t0 in range(8) if cyc[t0][1] == tuple(-x for x in cyc[(t0+dt)%8][1]))
                    print(f"  shift dt={dt:2d}: s==s:{s_eq:2d} s==-s:{s_neg:2d} | A==A:{a_eq:2d} A==-A:{a_neg:2d}")
                # Check if s[t+2] == -s[t] or s[t+4] == ...
                for t0 in range(8):
                    print(f"  t={t0}: s={''.join('+' if x>0 else '-' for x in cyc[t0][0])} #(-1)={sum(1 for x in cyc[t0][0] if x<0)}")
                break
            break
        seen[key] = t; traj.append(key)
        adj, s, _ = step_t1(adj, s)
    else: continue
    if p == 8: break
