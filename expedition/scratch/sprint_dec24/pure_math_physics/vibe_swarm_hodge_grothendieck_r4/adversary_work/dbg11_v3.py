import sys, importlib.util
sys.argv = ["x", "none"]
exec(open("verify_v3_independent.py").read().split("# ------------------------------------------------------------ main")[0])
spec = importlib.util.spec_from_file_location("v3mod", "../vector3_coxeter_g2.py")
v3 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(v3)
import random
rng = random.Random(555)
ONE = v3.mk((1,1,1))
def rnd27():
    return tuple(v3.F(rng.randint(-2,2)) for _ in range(27))
def odot(a,b):
    s = v3.F(0)
    for x,y in zip(a,b): s = s + x*y
    return s
def oconj(a): return (a[0],) + tuple(-c for c in a[1:])
def slot_perm(X, perm):
    d, x = v3.slots(X)
    M = v3.jmat(d, x)
    N = [[M[perm[i]][perm[j]] for j in range(3)] for i in range(3)]
    nd = tuple(N[i][i][0] for i in range(3))
    return v3.mk(nd, N[1][2], N[0][2], N[0][1])
perms = [(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)]
# LINCHPIN: are slot perms automorphisms of the jordan product? (my jordan27 == theirs)
badauto = 0
for _ in range(20):
    X = rnd27(); Y = rnd27()
    for p in perms:
        lhs, _ = jordan27(slot_perm(X,p), slot_perm(Y,p))
        rhs, _ = jordan27(X, Y)
        if lhs != slot_perm(rhs, p): badauto += 1
print("slot-perm automorphism failures (my jordan27, 120 tests):", badauto)
# same with their jordan
badauto2 = 0
for _ in range(20):
    X = rnd27(); Y = rnd27()
    for p in perms:
        if v3.jordan(slot_perm(X,p), slot_perm(Y,p)) != slot_perm(v3.jordan(X,Y), p):
            badauto2 += 1
print("slot-perm automorphism failures (their jordan, 120 tests):", badauto2)
# explicit invariance failure example for their jnorm
X = rnd27()
for p in perms:
    a = v3.jnorm(X); b = v3.jnorm(slot_perm(X,p))
    if a != b:
        print("example: perm", p, " jnorm(X) =", a, " jnorm(perm X) =", b)
        break
# true norm (detorder) and its polarization adjoint: adjugate identity
def norm_true(X):
    d, x = v3.slots(X)
    n = d[0]*d[1]*d[2]
    for i in range(3):
        n = n - d[i]*odot(x[i], x[i])
    return n + 2*omul(omul(x[2],x[0]),oconj(x[1]))[0]
def sharp_true(X):
    Ne = []
    for j in range(27):
        e = [v3.F(0)]*27; e[j] = v3.F(1)
        Ne.append(norm_true(tuple(e)))
    out = []
    for j in range(27):
        ep = list(X); ep[j] = ep[j] + 1
        em = list(X); em[j] = em[j] - 1
        lin = (norm_true(tuple(ep)) - norm_true(tuple(em))) * v3.F(1,2) - Ne[j]
        g = 1 if j < 3 else 2
        out.append(lin * v3.F(1, g))
    return tuple(out)
badadj = 0
badjsharp = 0
for _ in range(10):
    X = rnd27()
    P, _ = jordan27(X, sharp_true(X))
    if P != tuple(norm_true(X)*c for c in ONE): badadj += 1
    if v3.jsharp(X) != sharp_true(X): badjsharp += 1
print("true-norm adjugate identity X o X# = N ONE failures:", badadj, "of 10")
print("their jsharp != true adjoint count:", badjsharp, "of 10")
# Hessian ranks with the TRUE norm vs their jnorm
def hess_rank(normf, X):
    grid = [(s,t) for s in range(4) for t in range(4)]
    Mon = []
    for (s,t) in grid:
        row = []
        for a in range(4):
            for b in range(4):
                row.append(v3.F(s)**a * v3.F(t)**b)
        Mon.append(row)
    Minv = mat_inv_frac(Mon)
    H = [[v3.F(0)]*27 for _ in range(27)]
    for i in range(27):
        for j in range(27):
            vals = []
            for (s,t) in grid:
                Y = list(X)
                Y[i] = Y[i] + v3.F(s)
                Y[j] = Y[j] + v3.F(t)
                vals.append(normf(tuple(Y)))
            coeffs = [sum(Minv[p][q]*vals[q] for q in range(16)) for p in range(16)]
            H[i][j] = coeffs[5]
    return rank_frac(H)
for name, X in (("E1", v3.mk((1,0,0))), ("rank2", v3.mk((1,1,0))), ("ONE", ONE)):
    print("Hessian rank at", name, ": true norm", hess_rank(norm_true, X),
          " their jnorm", hess_rank(v3.jnorm, X))
