import sys, importlib.util
sys.argv = ["x", "none"]
exec(open("verify_v3_independent.py").read().split("# ------------------------------------------------------------ main")[0])
spec = importlib.util.spec_from_file_location("v3mod", "../vector3_coxeter_g2.py")
v3 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(v3)
import random
rng = random.Random(2718)
ONE = v3.mk((1,1,1))
def rnd27():
    return tuple(v3.F(rng.randint(-2,2)) for _ in range(27))
def odot(a,b):
    s = v3.F(0)
    for x,y in zip(a,b): s = s + x*y
    return s
def oconj(a): return (a[0],) + tuple(-c for c in a[1:])
def omul(a,b): return v3.omul(a,b)
def norm_true(X):
    d, x = v3.slots(X)
    n = d[0]*d[1]*d[2]
    for i in range(3):
        n = n - d[i]*odot(x[i], x[i])
    return n + 2*omul(omul(x[2],x[0]),oconj(x[1]))[0]
def norm_theirs(X):
    d, x = v3.slots(X)
    n = d[0]*d[1]*d[2]
    for i in range(3):
        n = n - d[i]*odot(x[i], x[i])
    return n + 2*omul(omul(x[0],x[1]),x[2])[0]
def sharp_formula(X):
    X2, _ = jordan27(X, X)
    T = jtr(X)
    S = (T*T - jtr(X2)) * F(1,2)
    return jadd(jsub(X2, jscale(T, X)), jscale(S, ONE))
def sharp_grad(normf, X):
    Ne = []
    for j in range(27):
        e = [F(0)]*27; e[j] = F(1)
        Ne.append(normf(tuple(e)))
    out = []
    for j in range(27):
        ep = list(X); ep[j] = ep[j] + 1
        em = list(X); em[j] = em[j] - 1
        lin = (normf(tuple(ep)) - normf(tuple(em))) * F(1,2) - Ne[j]
        g = 1 if j < 3 else 2
        out.append(lin * F(1, g))
    return tuple(out)
# 1) formula-sharp vs gradient adjoint of norm_true
b1 = 0
for _ in range(8):
    X = rnd27()
    if sharp_formula(X) != sharp_grad(norm_true, X): b1 += 1
print("formula-sharp != grad(norm_true):", b1, "of 8")
# 2) their jsharp vs gradient adjoint of their jnorm
b2 = 0
for _ in range(8):
    X = rnd27()
    if v3.jsharp(X) != sharp_grad(norm_theirs, X): b2 += 1
print("their jsharp != grad(their jnorm):", b2, "of 8")
# 3) formula-sharp vs their jsharp
b3 = 0
for _ in range(8):
    X = rnd27()
    if sharp_formula(X) != v3.jsharp(X): b3 += 1
print("formula-sharp != their jsharp:", b3, "of 8")
# 4) adjugate identity for formula-sharp with norm_true
b4 = 0
for _ in range(8):
    X = rnd27()
    P, _ = jordan27(X, sharp_formula(X))
    if P != tuple(norm_true(X)*c for c in ONE): b4 += 1
print("X o formula-sharp == norm_true ONE failures:", b4, "of 8")
# 5) build dataset84 under three machineries and compare on the blind dirs
def make_machinery(normf, sharpf):
    def cross(X, Y):
        return jsub(jsub(sharpf(jadd(X,Y)), sharpf(X)), sharpf(Y))
    def cup3(X, Y, Z):
        return T_j(cross(X, Y), Z)
    def star(X, Y):
        Z = cross(X, Y)
        return jsub(jscale(jtr(Z)*F(1,2), ONE), Z)
    def chart(A, B, C):
        return [ONE, A, B, C, star(A,B), star(B,C), star(C,A)]
    def dataset(V):
        out = []
        for i, j, k in combinations_with_replacement(range(7), 3):
            out.append(cup3(V[i], V[j], V[k]))
        return tuple(out)
    return chart, dataset
def their_jsharp_mine(X):
    d, x = v3.slots(X)
    out = [F(0)]*27
    for i in range(3):
        out[i] = d[(i+1)%3]*d[(i+2)%3] - odot(x[i], x[i])
    for i in range(3):
        u = oconj(omul(x[(i+1)%3], x[(i+2)%3]))
        base = 3 + 8*i
        for t in range(8):
            out[base+t] = u[t] - d[i]*x[i][t]
    return tuple(out)
chartT, dataT = make_machinery(norm_true, sharp_formula)
chartH, dataH = make_machinery(norm_theirs, their_jsharp_mine)
A0 = v3.mk((1,0,-1))
B0 = v3.mk((0,0,0), v3.ounit(0), v3.ounit(0), v3.ounit(1))
C0 = v3.mk((0,0,0), v3.ounit(2), v3.ounit(4), v3.ounit(6))
def perturb(X, j, t):
    Y = list(X); Y[j] = Y[j] + F(t); return tuple(Y)
d0T = dataT(chartT(A0,B0,C0))
d0H = dataH(chartH(A0,B0,C0))
d0Their = v3.dataset84(v3.chart(A0,B0,C0))
print("base table: true-mach == their-module:", d0T == d0Their,
      " their-mach(mine) == their-module:", d0H == d0Their,
      " true-mach == their-mach(mine):", d0T == d0H)
for j in (6,16,26):
    for name, chart, data in (("TRUE", chartT, dataT), ("THEIRS", chartH, dataH)):
        even = True
        for t in range(1,8):
            dp = data(chart(A0,B0,perturb(C0,j,t)))
            dm = data(chart(A0,B0,perturb(C0,j,-t)))
            if dp != dm: even = False
        d1 = data(chart(A0,B0,perturb(C0,j,1)))
        d0 = data(chart(A0,B0,C0))
        moved = sum(1 for i in range(84) if d1[i] != d0[i])
        print("dir j=%d machinery %s: even=%s moved=%d" % (j, name, even, moved))
