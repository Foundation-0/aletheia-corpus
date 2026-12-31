import sys, importlib.util
sys.argv = ["x", "none"]
exec(open("verify_v3_independent.py").read().split("# ------------------------------------------------------------ main")[0])
spec = importlib.util.spec_from_file_location("v3mod", "../vector3_coxeter_g2.py")
v3 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(v3)
import random
rng = random.Random(77)
ONE = v3.mk((1,1,1))
def rnd27():
    return tuple(v3.F(rng.randint(-2,2)) for _ in range(27))
def rndH():
    v = [v3.F(0)]*8
    for i in (0,1,2,3):
        v[i] = v3.F(rng.randint(-2,2))
    return tuple(v)
def rndXH():
    d = tuple(v3.F(rng.randint(-2,2)) for _ in range(3))
    return v3.mk(d, rndH(), rndH(), rndH())
def slot_perm(X, perm):
    d, x = v3.slots(X)
    M = v3.jmat(d, x)
    N = [[M[perm[i]][perm[j]] for j in range(3)] for i in range(3)]
    nd = tuple(N[i][i][0] for i in range(3))
    return v3.mk(nd, N[1][2], N[0][2], N[0][1])
# 1) norm invariance under slot perms (automorphisms of their product)
badinv = 0
for _ in range(20):
    X = rnd27()
    for perm in ((1,2,0),(2,0,1),(0,2,1),(2,1,0),(1,0,2)):
        if v3.jnorm(slot_perm(X, perm)) != v3.jnorm(X):
            badinv += 1
print("jnorm invariance failures under 5 slot perms x 20 inputs:", badinv)
# 2) X o X# == N ONE on quaternionic (associative) inputs
badxx = 0
for _ in range(20):
    X = rndXH()
    P = v3.jordan(X, v3.jsharp(X))
    if P != v3.jscale(v3.jnorm(X), ONE): badxx += 1
print("X o X# == N ONE failures on quaternionic inputs:", badxx)
# 3) m_X(X) == 0 on quaternionic inputs (fixed loop, no continue)
badm = 0
for _ in range(20):
    X = rndXH()
    X2 = v3.jordan(X, X)
    X3 = v3.jordan(X, X2)
    T = v3.jtr(X)
    S = (T*T - v3.jtr(X2)) * v3.F(1,2)
    R = v3.jsub(v3.jadd(X3, v3.jscale(S, X)), v3.jscale(T, X2))
    R = v3.jsub(R, v3.jscale(v3.jnorm(X), ONE))
    if any(c != 0 for c in R): badm += 1
print("m_X(X)==0 failures on quaternionic inputs:", badm)
# 4) same on general octonionic inputs for reference
badm2 = 0
badxx2 = 0
for _ in range(20):
    X = rnd27()
    X2 = v3.jordan(X, X)
    X3 = v3.jordan(X, X2)
    T = v3.jtr(X)
    S = (T*T - v3.jtr(X2)) * v3.F(1,2)
    R = v3.jsub(v3.jadd(X3, v3.jscale(S, X)), v3.jscale(T, X2))
    R = v3.jsub(R, v3.jscale(v3.jnorm(X), ONE))
    if any(c != 0 for c in R): badm2 += 1
    if v3.jordan(X, v3.jsharp(X)) != v3.jscale(v3.jnorm(X), ONE): badxx2 += 1
print("general inputs: m_X(X) failures:", badm2, " X o X# failures:", badxx2)
# 5) hand example again
X = v3.mk((0,0,0), v3.ounit(1), v3.ounit(2), v3.ounit(3))
X2 = v3.jordan(X, X); X3 = v3.jordan(X, X2)
T = v3.jtr(X); S = (T*T - v3.jtr(X2)) * v3.F(1,2)
R = v3.jsub(v3.jadd(X3, v3.jscale(S, X)), v3.jscale(T, X2))
R = v3.jsub(R, v3.jscale(v3.jnorm(X), ONE))
print("hand example residual:", R[0], " jnorm:", v3.jnorm(X))
