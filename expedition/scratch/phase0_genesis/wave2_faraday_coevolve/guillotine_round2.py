import random, math

# =========================================================================
# 1. GUILLOTINE CHECK ON T2 RULE C (IS S*(T) A 2-LINE HOMOMORPHISM?)
# =========================================================================
def step_R(t):
    if t is None: return []
    lab, L, R = t; out = []
    if lab == 0 and L is not None and L[0] == 1:
        _, x, y = L; out.append((1, x, (0, y, R)))
    for nL in step_R(L): out.append((lab, nL, R))
    for nR in step_R(R): out.append((lab, L, nR))
    return out
def step_L(t):
    if t is None: return []
    lab, L, R = t; out = []
    if lab == 1 and R is not None and R[0] == 1:
        _, y, z = R; out.append((0, (1, L, z), y))
    for nL in step_L(L): out.append((lab, nL, R))
    for nR in step_L(R): out.append((lab, L, nR))
    return out
def spins(t): return 0 if t is None else t[0] + spins(t[1]) + spins(t[2])
memo = {}
def nf_rs(t):
    if t in memo: return memo[t]
    nxts = step_R(t) + step_L(t)
    if not nxts: res = (t[0], spins(t))
    else: res = nf_rs(nxts[0])
    memo[t] = res; return res

def pred_hom(t):
    if t is None: return (0, 0)
    c, L, R = t
    rL, sL = pred_hom(L)
    rR, sR = pred_hom(R)
    if c == 0:
        return (rL, sL + sR)
    else:
        return (1, 1 + sL + sR - rR)

def gen(n):
    if n == 0: yield None; return
    for l in range(n):
        for tl in gen(l):
            for tr in gen(n-1-l):
                yield (0, tl, tr); yield (1, tl, tr)

viol = 0; tot = 0
for n in range(1, 6):
    for t in gen(n):
        tot += 1
        if nf_rs(t) != pred_hom(t): viol += 1
print(f"GUILLOTINE CHECK Rule C 2-line homomorphism: violations = {viol}/{tot}")

# =========================================================================
# 2. DISSECT M1 (x_{t+1} = sgn(x_t) * sum_{j=0}^{d-1} (-1)^j x_{t-j})!
#    CHECK WHAT THE (d+1)-STEP MAP T^{d+1} DOES & CHECK FOR HIDDEN INVARIANTS!
# =========================================================================
print("\n=== M1 DISSECTION: WHAT DOES T^4 DO ON R^3 AND T^6 DO ON R^5? ===")
# On d=3: S_t = x_t - x_{t-1} + x_{t-2}. Compute values of |x_t|, sum x_t^2, etc. along P=44 and P=52!
for nm, init in [("P=36", [-10.122, -8.334, 11.155]), ("P=44", [19.509, -10.299, -7.146]), ("P=52", [1.406, 10.77, -5.378])]:
    a, b, c = init
    xs = [a, b, c]
    for t in range(60):
        nxt = (c - b + a) if c > 0 else -(c - b + a)
        a, b, c = b, c, nxt
        xs.append(nxt)
    # Check distinct absolute values |x_t| along the entire orbit!
    uabs = sorted({round(abs(v), 3) for v in xs})
    print(f"  {nm}: #distinct |x_t| = {len(uabs)}, vals={uabs}")
    # Check Q(x_{t-2}, x_{t-1}, x_t) = ? Look at x_t + x_{t-2} or x_t - x_{t-1}!
    # Check pairwise sums |x_t + x_{t-2}|, |x_t - x_{t-1}|, |x_t + x_{t-1}|!
    s1 = sorted({round(abs(xs[i] - xs[i-1]), 3) for i in range(1, len(xs))})
    s2 = sorted({round(abs(xs[i] + xs[i-2]), 3) for i in range(2, len(xs))})
    print(f"        #distinct |x_t - x_{{t-1}}| = {len(s1)} (first 8: {s1[:8]})")
    print(f"        #distinct |x_t + x_{{t-2}}| = {len(s2)} (first 8: {s2[:8]})")
    # Check T^4 trajectory (every 4th triple)!
    print(f"        T^{{4k}} (first 6):", [(round(xs[4*k],2), round(xs[4*k+1],2), round(xs[4*k+2],2)) for k in range(6)])

# ALSO check if a QUADRATIC FORM x^T Q x is preserved along M1!
# Wait: for A+ = [[0,1,0],[0,0,1],[1,-1,1]] and A- = [[0,1,0],[0,0,1],[-1,1,-1]]:
# Can ANY non-zero quadratic form Q satisfy A-^T Q A- = Q?
# NO!! Because A- has a real eigenvalue -1.83929 with |lambda| > 1!!
# Any positive-definite Q CANNOT be preserved by A-!
# WAIT A SECOND! Check if |x_t| or any piecewise-linear / quadratic invariant exists on T^4!
print("\n=== CHECK IF M1 ON d=3 PRESERVES ANY QUADRATIC FORM ALONG PERIOD-44 ORBIT ===")
# Solve linear system v_t^T Q v_t = const for 6 unknowns (q00,q11,q22,q01,q02,q12) over the 44 points!
a, b, c = 1.41421356, -2.71828182, -0.57721566
pts = [(a,b,c)]
for t in range(60):
    nxt = (c - b + a) if c > 0 else -(c - b + a)
    a, b, c = b, c, nxt
    pts.append((a,b,c))
# Gaussian elimination on rows [x^2, y^2, z^2, xy, xz, yz, -1]
rows = [[x*x, y*y, z*z, x*y, x*z, y*z, -1.0] for (x,y,z) in pts[:44]]
# Compute rank of 44x7 matrix via simple row reduction
M = [r[:] for r in rows]
rank = 0
for col in range(7):
    piv = max(range(rank, len(M)), key=lambda r: abs(M[r][col]))
    if abs(M[piv][col]) < 1e-7: continue
    M[rank], M[piv] = M[piv], M[rank]
    pv = M[rank][col]
    for r in range(rank+1, len(M)):
        f = M[r][col] / pv
        for j in range(col, 7): M[r][j] -= f * M[rank][j]
    rank += 1
print(f"  Rank of quadratic-invariant system over P=44 orbit (out of 7): {rank} (7 means NO global quadratic invariant!)")

# =========================================================================
# 3. DISSECT T1A (v12_e01_m1): CHECK IF ANY SIMPLE LYAPUNOV EXISTS OR WHY ++-++---!
# =========================================================================
print("\n=== T1A DEEP CHECK: ALL 16 EDGE RULES ON REAL-WEIGHTED K_5 & K_6 ===")
edges5 = [(i,j) for i in range(5) for j in range(i+1,5)]
for erule in range(1, 15):
    rng = random.Random(42)
    pers = set()
    over = 0
    for k in range(30):
        w = [rng.uniform(0.5, 2.5) + 1e-7*(idx+1) for idx in range(len(edges5))]
        adj = [rng.choice([-1,1]) for _ in edges5]
        s = [rng.choice([-1,1]) for _ in range(5)]
        seen = {}
        for t in range(300):
            key = (tuple(s), tuple(adj))
            if key in seen: pers.add(t - seen[key]); break
            seen[key] = t
            h = [0.0]*5
            for idx, (u,v) in enumerate(edges5):
                val = w[idx]*adj[idx]
                h[u] += val*s[v]; h[v] -= val*s[u]
            ns = [1 if h[i]>0 else -1 for i in range(5)]
            nadj = []
            for idx, (u,v) in enumerate(edges5):
                d = adj[idx]
                ts = (1 if ns[u]>0 else 0) if d==1 else (1 if ns[v]>0 else 0)
                hs = (1 if ns[v]>0 else 0) if d==1 else (1 if ns[u]>0 else 0)
                pat = (ts << 1) | hs
                nadj.append(-d if ((erule >> pat) & 1) else d)
            adj, s = nadj, ns
        else: over += 1
    if over == 0 and len(pers) <= 4:
        print(f"  erule=0x{erule:x} (bits {erule:04b}): K_5 weighted pers={sorted(pers)}")
