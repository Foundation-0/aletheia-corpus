import sys, importlib.util
sys.argv = ["x", "none"]
exec(open("verify_v3_independent.py").read().split("# ------------------------------------------------------------ main")[0])
spec = importlib.util.spec_from_file_location("v3mod", "../vector3_coxeter_g2.py")
v3 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(v3)
import random
rng = random.Random(4242)
def rnd27():
    return tuple(F(rng.randint(-2, 2)) for _ in range(27))
X = rnd27(); Y = rnd27()
# compare omul
bad = 0
for _ in range(200):
    a = tuple(F(rng.randint(-3,3)) for _ in range(8))
    b = tuple(F(rng.randint(-3,3)) for _ in range(8))
    if omul(a,b) != v3.omul(a,b): bad += 1
print("omul mismatches:", bad)
# compare jordan
mine, _ = jordan27(X, Y)
theirs = v3.jordan(X, Y)
print("jordan equal:", mine == theirs)
if mine != theirs:
    for i in range(27):
        if mine[i] != theirs[i]:
            print("  first diff at", i, mine[i], theirs[i])
            break
# compare jnorm
print("norm_dir:", norm_dir(X), " their jnorm:", v3.jnorm(X))
# compare T
print("T_j:", T_j(X,Y), " their T_j:", v3.T_j(X,Y), " T_direct:", T_direct(X,Y), " their T_direct:", v3.T_direct(X,Y))
# compare cup3
print("my cup3:", cup3(X,Y,X), " their cup3:", v3.cup3(X,Y,X), " their cup3_fast:", v3.cup3_fast(X,Y,X))
# compare sharp
print("my sharp == their jsharp:", sharp27(X) == v3.jsharp(X))
# check X jordan ONE = X
P, _ = jordan27(X, ONE27)
print("X jordan ONE == X:", P == X)
