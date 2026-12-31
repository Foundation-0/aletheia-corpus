import sys, importlib.util
sys.argv = ["x", "none"]
exec(open("verify_v3_independent.py").read().split("# ------------------------------------------------------------ main")[0])
spec = importlib.util.spec_from_file_location("v3mod", "../vector3_coxeter_g2.py")
v3 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(v3)
import random
rng = random.Random(999)
ONE = v3.mk((1,1,1))
def rnd27():
    return tuple(v3.F(rng.randint(-2,2)) for _ in range(27))
def odot(a,b):
    s = v3.F(0)
    for x,y in zip(a,b): s = s + x*y
    return s
def oconj(a): return (a[0],) + tuple(-c for c in a[1:])
def base_terms(X):
    d, x = v3.slots(X)
    n = d[0]*d[1]*d[2]
    for i in range(3):
        n = n - d[i]*odot(x[i], x[i])
    return n, d, x
def norm_theirs(X):
    n, d, x = base_terms(X)
    return n + 2*omul(omul(x[0],x[1]),x[2])[0]
def norm_bAEZ(X):  # 2Re(x2 x1 x0)
    n, d, x = base_terms(X)
    return n + 2*omul(omul(x[2],x[1]),x[0])[0]
def norm_detorder(X):  # 2Re(x2 x0 conj(x1))
    n, d, x = base_terms(X)
    return n + 2*omul(omul(x[2],x[0]),oconj(x[1]))[0]
def norm_CH(X):
    X2 = v3.jordan(X, X); X3 = v3.jordan(X, X2)
    T = v3.jtr(X); S = (T*T - v3.jtr(X2)) * v3.F(1,2)
    R = v3.jsub(v3.jadd(X3, v3.jscale(S, X)), v3.jscale(T, X2))
    return R, R[0]
def slot_perm(X, perm):
    d, x = v3.slots(X)
    M = v3.jmat(d, x)
    N = [[M[perm[i]][perm[j]] for j in range(3)] for i in range(3)]
    nd = tuple(N[i][i][0] for i in range(3))
    return v3.mk(nd, N[1][2], N[0][2], N[0][1])
perms = [(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)]
# is R always a multiple of ONE?
badmult = 0
for _ in range(20):
    X = rnd27()
    R, nch = norm_CH(X)
    if any(R[i] != R[0]*ONE[i] for i in range(27)): badmult += 1
print("R not a multiple of ONE:", badmult, "of 20")
# invariance of each candidate
cands = [("theirs", norm_theirs), ("bAEZ", norm_bAEZ), ("detorder", norm_detorder)]
inv = {name: 0 for name, _ in cands}
invCH = 0
for _ in range(20):
    X = rnd27()
    R, nch = norm_CH(X)
    for p in perms:
        Y = slot_perm(X, p)
        for name, f in cands:
            if f(Y) != f(X): inv[name] += 1
        R2, nch2 = norm_CH(Y)
        if nch2 != nch: invCH += 1
print("invariance failures (of 120):", inv, " N_CH:", invCH)
# CH check for each candidate
ch = {name: 0 for name, _ in cands}
for _ in range(20):
    X = rnd27()
    X2 = v3.jordan(X, X); X3 = v3.jordan(X, X2)
    T = v3.jtr(X); S = (T*T - v3.jtr(X2)) * v3.F(1,2)
    R = v3.jsub(v3.jadd(X3, v3.jscale(S, X)), v3.jscale(T, X2))
    for name, f in cands:
        R2 = v3.jsub(R, v3.jscale(f(X), ONE))
        if any(c != 0 for c in R2): ch[name] += 1
print("CH failures (of 20):", ch)
# basic values
print("N(ONE): theirs", norm_theirs(ONE), "bAEZ", norm_bAEZ(ONE), "detorder", norm_detorder(ONE))
print("N(E1): theirs", norm_theirs(v3.mk((1,0,0))), "bAEZ", norm_bAEZ(v3.mk((1,0,0))))
# hand example values
X = v3.mk((0,0,0), v3.ounit(1), v3.ounit(2), v3.ounit(3))
R, nch = norm_CH(X)
print("hand example: theirs", norm_theirs(X), "bAEZ", norm_bAEZ(X), "detorder", norm_detorder(X), "N_CH", nch)
# equality rates on random inputs
eq = {name: 0 for name, _ in cands}
for _ in range(20):
    X = rnd27()
    R, nch = norm_CH(X)
    for name, f in cands:
        if f(X) == nch: eq[name] += 1
print("candidate == N_CH count (of 20):", eq)
