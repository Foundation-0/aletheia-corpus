import sys, importlib.util
sys.argv = ["x", "none"]
exec(open("verify_v3_independent.py").read().split("# ------------------------------------------------------------ main")[0])
spec = importlib.util.spec_from_file_location("v3mod", "../vector3_coxeter_g2.py")
v3 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(v3)
import random
rng = random.Random(11)
def rnd27():
    return tuple(v3.F(rng.randint(-2,2)) for _ in range(27))
ONE = v3.mk((1,1,1))
# 1) full polarization: N(X+tY) = N(X) + t T(X#,Y) + t^2 T(X,Y#) + t^3 N(Y)
badfull = 0
for _ in range(20):
    X = rnd27(); Y = rnd27()
    for t in (1,2,3):
        lhs = v3.jnorm(v3.jadd(X, v3.jscale(v3.F(t), Y)))
        rhs = (v3.jnorm(X) + v3.F(t)*v3.T_j(v3.jsharp(X), Y)
               + v3.F(t*t)*v3.T_j(X, v3.jsharp(Y)) + v3.F(t**3)*v3.jnorm(Y))
        if lhs != rhs: badfull += 1
print("full polarization failures (60 tests):", badfull)
# 2) X jordan X# == N(X) ONE ?
badxx = 0
for _ in range(20):
    X = rnd27()
    P = v3.jordan(X, v3.jsharp(X))
    if P != v3.jscale(v3.jnorm(X), ONE): badxx += 1
print("X o X# == N ONE failures (20 tests):", badxx)
# 3) generic minimum polynomial m_X(X) == 0 ?
badm = 0
for _ in range(20):
    X = rnd27()
    X2 = v3.jordan(X, X)
    X3 = v3.jordan(X, X2)
    T = v3.jtr(X)
    S = (T*T - v3.jtr(X2)) * v3.F(1,2)
    R = v3.jsub(v3.jadd(X3, v3.jscale(S, X)), v3.jscale(T, X2))
    R = v3.jsub(R, v3.jscale(v3.jnorm(X), ONE))
    if any(c != 0 for c in R): badm += 1
print("m_X(X) == 0 failures (20 tests):", badm)
# 4) characteristic polynomial N(t ONE - X) = t^3 - T t^2 + S t - N ?
badc = 0
for _ in range(20):
    X = rnd27()
    X2 = v3.jordan(X, X)
    T = v3.jtr(X)
    S = (T*T - v3.jtr(X2)) * v3.F(1,2)
    N = v3.jnorm(X)
    for t in (0,1,2,3):
        lhs = v3.jnorm(v3.jsub(v3.jscale(v3.F(t), ONE), X))
        rhs = v3.F(t)**3 - v3.F(t*t)*T + v3.F(t)*S - N
        if lhs != rhs: badc += 1
print("char poly failures (80 tests):", badc)
# 5) T(X#, X) == 3N and cup3(X,X,X) == 6N
bad6 = 0
for _ in range(20):
    X = rnd27()
    if v3.T_j(v3.jsharp(X), X) != 3*v3.jnorm(X): bad6 += 1
    if v3.cup3(X, X, X) != 6*v3.jnorm(X): bad6 += 1
print("T(X#,X)=3N / cup3=6N failures (40 tests):", bad6)
