import math

print("=== 1. C1 2-ADIC ESCAPE RAY CHECK (IS alpha_2 RATIONAL OR IRRATIONAL?!) ===")
# Start from (c, 4v, -2v) with c, v odd, lift c mod 2^k for v = 1!
# Wait: by homogeneity of C1 under odd scaling, (c, 4v, -2v) mod 2^k only depends on c/v mod 2^k!
# Let v = 1, search for c mod 2^k that achieves maximal bounces!
def step_c1(x0, x1, x2):
    return (x0 // 2 - x1 - x2) if (x0 % 2 == 0) else (x0 + x1)

def c1_bounces_mod(c, v, max_steps=400):
    x2, x1, x0 = c, 4*v, -2*v
    bnc = 0
    for t in range(max_steps):
        if x0 == -x1 and x2 == 2*x0 and (x0 & 1):
            return bnc, t
        if (x1 & 1) and (x0 & 1) and (((x0 + x1) // 2) & 1) == 0:
            bnc += 1
        nx = step_c1(x0, x1, x2)
        x2, x1, x0 = x1, x0, nx
    return -1, max_steps

# Lift c mod 2^k for v = 1!
cands = [1]
for bit in range(1, 31):
    new_cands = []
    best_b = -1
    mod = 1 << bit
    scored = []
    for base in cands:
        for add in (0, 1 << (bit - 1)):
            c = base + add
            # Test with c (and c - mod so also negative?)
            b, tr = c1_bounces_mod(c, 1)
            scored.append((b, c))
            if b > best_b: best_b = b
    cands = [c for b, c in scored if b == best_b][:16]
    if bit % 3 == 0:
        print(f"  bit={bit:2d} (mod 2^{bit:2d}): maxBounces={best_b:2d}, #best={len(cands)}, sample c={cands[0]}")

# Check if the 2-adic limit c_lim satisfies a small rational equation p*c + q = 0 mod 2^30!
c_lim = cands[0]
mod30 = 1 << 30
print(f"  c_lim mod 2^30 = {c_lim} (hex {hex(c_lim)})")
# Lattice reduction / small p, q check: |p|, |q| <= 1000
found_rat = []
for q in range(1, 500):
    p = (c_lim * q) % mod30
    if p > mod30 // 2: p -= mod30
    if abs(p) < 500:
        found_rat.append((p, q))
print(f"  Small rationals p/q == c_lim mod 2^30: {found_rat[:5]}")
# Also test negative/signed integer triples (p, 4q, -2q) if any found!
for p, q in found_rat[:3]:
    b, tr = c1_bounces_mod(p, q, 2000)
    print(f"    TEST EXACT TRIPLE ({p}, {4*q}, {-2*q}): bounces={b}, tr={tr}")

# Check if c_lim is a root of a low-degree polynomial (especially 2*x^3 - x^2 + 2*x + 2 or similar!)
# Wait: trace ONE bounce map on (c, v) algebraically!
print("\n=== 1B. EXACT 1-BOUNCE LINEAR MATRIX OF C1 ON (c, v) ===")
# Starting at (c, 4v, -2v), print the parity word for (c_lim, 1)!
x2, x1, x0 = c_lim, 4, -2
pword = []
for t in range(32):
    pword.append(x0 & 1)
    nx = step_c1(x0, x1, x2)
    x2, x1, x0 = x1, x0, nx
print(f"  Parity word from (c_lim, 4, -2): {''.join(map(str, pword))}")

print("\n=== 2. T1 FRICKE SCALAR TRACE MAP u_{t+1} = 2 + u_{t-1}^2 (u_t - 2)^2 (u_{t-1}^2 - u_t - 2) ===")
for p in [3, 5, 7, 11, 13, 17, 19]:
    # Enumerate ALL (u0, u1) in F_p^2
    pers = {}
    maxT = 0
    for u0 in range(p):
        for u1 in range(p):
            a, b = u0, u1
            seen = {}
            t = 0
            while (a, b) not in seen:
                seen[(a, b)] = t
                c = (2 + (a*a) * ((b-2)**2) * (a*a - b - 2)) % p
                a, b = b, c
                t += 1
            P = t - seen[(a, b)]
            T = seen[(a, b)]
            if T > maxT: maxT = T
            pers[P] = pers.get(P, 0) + 1
    print(f"  F_{p:2d} (p^2={p*p:3d}): maxT={maxT:2d} trace_periods={sorted(pers.items())}")

print("\n=== 3. T1 EXACT CONJUGATION ORDER ON PSL(2,5), PSL(2,7), PSL(2,11) ===")
# On PSL(2,7), check the actual matrix orbit of a P=8 pair (A, B) with tr(A)=tr(B)=3, tr(AB)=4!
p = 7
def mmul(X, Y, p):
    return ((X[0]*Y[0]+X[1]*Y[2])%p, (X[0]*Y[1]+X[1]*Y[3])%p, (X[2]*Y[0]+X[3]*Y[2])%p, (X[2]*Y[1]+X[3]*Y[3])%p)
def minv(X, p): return (X[3]%p, (-X[1])%p, (-X[2])%p, X[0]%p)
def comm(X, Y, p): return mmul(mmul(X, Y, p), mmul(minv(X, p), minv(Y, p), p), p)
def meq_proj(X, Y, p): return X == Y or X == tuple((-v)%p for v in Y)

# Find a pair with tr(A)=tr(B)=3, tr(AB)=4 in SL(2,7)
mats = [(a,b,c,d) for a in range(p) for b in range(p) for c in range(p) for d in range(p) if (a*d-b*c)%p == 1]
found = False
for A in mats:
    if (A[0]+A[3])%p != 3: continue
    for B in mats:
        if (B[0]+B[3])%p != 3: continue
        AB = mmul(A, B, p)
        if (AB[0]+AB[3])%p == 4:
            # trace orbit!
            x, y = A, B
            print("  PSL(2,7) fixed-trace (u=3,v=4) orbit:")
            for t in range(10):
                tr_x = (x[0]+x[3])%p; tr_y = (y[0]+y[3])%p; xy = mmul(x,y,p); tr_xy = (xy[0]+xy[3])%p
                # check relation to (A, B)
                eqA = meq_proj(x, A, p); eqB = meq_proj(y, B, p)
                print(f"    t={t}: tr=(u={tr_x},{tr_y},v={tr_xy}) eq(A,B)=({eqA},{eqB}) x={x} y={y}")
                c = comm(x, y, p)
                x, y = mmul(mmul(x, c, p), minv(x, p), p), c
            found = True
            break
    if found: break

print("\n=== 4. VERIFY EXACT 2l x 2l BLOCK REDUCTION FOR K(H[K_t]) ===")
# Verify SNF(L(H[K_t])) == SNF( ((d+1)t I_l)^(t-2) + [[(d+1)t I, 0], [-(I+A), t L_H]] )!
from dissect_m2_signed import snf_exact
def verify_block(name, adj, ts=(2,3,4)):
    l = len(adj); d = sum(adj[0])
    for t in ts:
        # Full blowup
        V = l * t
        M = [[0]*V for _ in range(V)]
        for i in range(l):
            for j in range(l):
                if i==j or adj[i][j]:
                    for a in range(t):
                        for b in range(t): M[i*t+a][j*t+b] = -1
        for u in range(V): M[u][u] = (d+1)*t - 1
        s_full = sorted(snf_exact(M))
        # Block matrix B(H, t) of size 2l x 2l
        B = [[0]*(2*l) for _ in range(2*l)]
        for i in range(l):
            B[i][i] = (d+1)*t
            B[l+i][l+i] = t * d
            B[l+i][i] = -1
            for j in range(l):
                if adj[i][j]:
                    B[l+i][j] = -1
                    B[l+i][l+j] = -t
        s_B = snf_exact(B)
        s_pred = sorted([(d+1)*t]*(l*(t-2)) + s_B)
        # Note: full M has one 0 eigenvalue (snf_exact omits 0s), B also has one 0 eigenvalue!
        assert s_full == s_pred, f"MISMATCH on {name} t={t}!"
    print(f"  {name}: 100% EXACT MATCH across t={ts}")

def cycle(l): return [[1 if (i-j)%l in (1, l-1) else 0 for j in range(l)] for i in range(l)]
def petersen():
    A = [[0]*10 for _ in range(10)]
    for i in range(5):
        for u,v in [(i,(i+1)%5),(i,5+i),(5+i,5+(i+2)%5)]: A[u][v]=A[v][u]=1
    return A
def Kmm(m):
    A = [[0]*(2*m) for _ in range(2*m)]
    for i in range(m):
        for j in range(m): A[i][m+j]=A[m+j][i]=1
    return A
verify_block("C_5", cycle(5), (2,3,4,5))
verify_block("C_6", cycle(6), (2,3,4,5))
verify_block("C_9", cycle(9), (2,3,4))
verify_block("Petersen", petersen(), (2,3,4))
verify_block("K_4,4", Kmm(4), (2,3,4))
