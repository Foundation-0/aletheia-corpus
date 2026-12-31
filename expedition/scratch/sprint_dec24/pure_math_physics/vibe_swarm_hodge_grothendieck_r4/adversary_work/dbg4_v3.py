import sys, importlib.util
sys.argv = ["x", "none"]
exec(open("verify_v3_independent.py").read().split("# ------------------------------------------------------------ main")[0])
spec = importlib.util.spec_from_file_location("v3mod", "../vector3_coxeter_g2.py")
v3 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(v3)
e = v3.ounit
X = v3.mk((0,0,0), e(1), e(2), e(3))
ONE = v3.mk((1,1,1))
X2 = v3.jordan(X, X)
print("X2 == 2*ONE + X:", X2 == v3.jadd(v3.jscale(v3.F(2), ONE), X))
print("jnorm(X) =", v3.jnorm(X))
X3 = v3.jordan(X, X2)
T = v3.jtr(X)
S = (T*T - v3.jtr(X2)) * v3.F(1,2)
R = v3.jsub(v3.jadd(X3, v3.jscale(S, X)), v3.jscale(T, X2))
R = v3.jsub(R, v3.jscale(v3.jnorm(X), ONE))
print("CH residual X3 - T X2 + S X - N ONE == 0:", all(c == 0 for c in R), " R[0:3] =", R[0:3])
# characteristic polynomial N(t*ONE - X)
for t in (0,1,2,3):
    Z = v3.jsub(v3.jscale(v3.F(t), ONE), X)
    print("N(tONE - X) at t=%d:" % t, v3.jnorm(Z))
# polarization check of their jsharp against their jnorm, random points
import random
rng = random.Random(5)
bad = 0
for _ in range(20):
    A = tuple(v3.F(rng.randint(-2,2)) for _ in range(27))
    B = tuple(v3.F(rng.randint(-2,2)) for _ in range(27))
    lin = (v3.jnorm(v3.jadd(A,B)) - v3.jnorm(v3.jsub(A,B))) * v3.F(1,2) - v3.jnorm(B)
    if v3.T_j(v3.jsharp(A), B) != lin: bad += 1
print("their jsharp polarization failures:", bad)
# and my formula sharp
bad2 = 0
for _ in range(20):
    A = tuple(v3.F(rng.randint(-2,2)) for _ in range(27))
    B = tuple(v3.F(rng.randint(-2,2)) for _ in range(27))
    lin = (v3.jnorm(v3.jadd(A,B)) - v3.jnorm(v3.jsub(A,B))) * v3.F(1,2) - v3.jnorm(B)
    if v3.T_j(sharp27(A), B) != lin: bad2 += 1
print("my formula sharp polarization failures:", bad2)
