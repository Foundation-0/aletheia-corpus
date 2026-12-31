import sys, importlib.util
sys.argv = ["x", "none"]
exec(open("verify_v3_independent.py").read().split("# ------------------------------------------------------------ main")[0])
spec = importlib.util.spec_from_file_location("v3mod", "../vector3_coxeter_g2.py")
v3 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(v3)
import random
rng = random.Random(31415)
ONE = v3.mk((1,1,1))
def rnd27():
    return tuple(v3.F(rng.randint(-2,2)) for _ in range(27))
def odot(a,b):
    s = v3.F(0)
    for x,y in zip(a,b): s = s + x*y
    return s
def oconj(a): return (a[0],) + tuple(-c for c in a[1:])
# candidate true norm (Baez formula mapped to their layout):
# N_B = d0 d1 d2 - d0|x0|^2 - d1|x1|^2 - d2|x2|^2 + 2 Re(x2 x1 x0)
def norm_B(X):
    d, x = v3.slots(X)
    n = d[0]*d[1]*d[2]
    for i in range(3):
        n = n - d[i]*odot(x[i], x[i])
    n = n + 2*omul(omul(x[2], x[1]), x[0])[0]
    return n
# polarization adjoint of norm_B via gradient (T-gram is diag(1,1,1,2..2))
def sharp_B(X):
    # lin_j = (N(X+e_j) - N(X-e_j))/2 - N(e_j); (X#)_j = lin_j / G_jj
    out = []
    Ne = []
    for j in range(27):
        e = [v3.F(0)]*27; e[j] = v3.F(1)
        Ne.append(norm_B(tuple(e)))
    for j in range(27):
        ep = list(X); ep[j] = ep[j] + 1
        em = list(X); em[j] = em[j] - 1
        lin = (norm_B(tuple(ep)) - norm_B(tuple(em))) * v3.F(1,2) - Ne[j]
        g = 1 if j < 3 else 2
        out.append(lin * v3.F(1, g))
    return tuple(out)
def slot_perm(X, perm):
    d, x = v3.slots(X)
    M = v3.jmat(d, x)
    N = [[M[perm[i]][perm[j]] for j in range(3)] for i in range(3)]
    nd = tuple(N[i][i][0] for i in range(3))
    return v3.mk(nd, N[1][2], N[0][2], N[0][1])
perms = [(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)]
# Test 1: invariance of norm_B and of their jnorm under slot perms
badB = 0; badJ = 0
for _ in range(20):
    X = rnd27()
    for p in perms:
        if norm_B(slot_perm(X, p)) != norm_B(X): badB += 1
        if v3.jnorm(slot_perm(X, p)) != v3.jnorm(X): badJ += 1
print("slot-perm invariance failures: norm_B:", badB, " their jnorm:", badJ, "(of 120 each)")
# Test 2: norm_B vs N_CH
badch = 0; badeq = 0
for _ in range(20):
    X = rnd27()
    X2 = v3.jordan(X, X); X3 = v3.jordan(X, X2)
    T = v3.jtr(X); S = (T*T - v3.jtr(X2)) * v3.F(1,2)
    R = v3.jsub(v3.jadd(X3, v3.jscale(S, X)), v3.jscale(T, X2))
    nch = R[0]
    if norm_B(X) != nch: badeq += 1
    R2 = v3.jsub(R, v3.jscale(norm_B(X), ONE))
    if any(c != 0 for c in R2): badch += 1
print("norm_B != N_CH:", badeq, "of 20;  CH failures with norm_B:", badch, "of 20")
# Test 3: X o X#_B == norm_B * ONE
badxx = 0
for _ in range(10):
    X = rnd27()
    P = v3.jordan(X, sharp_B(X))
    if P != v3.jscale(norm_B(X), ONE): badxx += 1
print("X o X#_B == N_B ONE failures:", badxx, "of 10")
# Test 4: basic values
print("norm_B(ONE) =", norm_B(ONE), " norm_B(E1) =", norm_B(v3.mk((1,0,0))),
      " their jnorm(ONE) =", v3.jnorm(ONE))
# Test 5: mismatch rate their jnorm vs norm_B
badm = 0
for _ in range(20):
    X = rnd27()
    if v3.jnorm(X) != norm_B(X): badm += 1
print("their jnorm != norm_B:", badm, "of 20")
# hand example
X = v3.mk((0,0,0), v3.ounit(1), v3.ounit(2), v3.ounit(3))
print("hand example: norm_B =", norm_B(X), " their jnorm =", v3.jnorm(X))
