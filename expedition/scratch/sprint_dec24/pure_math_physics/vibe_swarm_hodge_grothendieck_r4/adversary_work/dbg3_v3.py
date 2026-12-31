import sys, importlib.util
sys.argv = ["x", "none"]
exec(open("verify_v3_independent.py").read().split("# ------------------------------------------------------------ main")[0])
spec = importlib.util.spec_from_file_location("v3mod", "../vector3_coxeter_g2.py")
v3 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(v3)
import random
rng = random.Random(999)
def rnd27():
    return tuple(F(rng.randint(-2, 2)) for _ in range(27))
# broad jordan comparison
bad = 0
for _ in range(50):
    X = rnd27(); Y = rnd27()
    if jordan27(X, Y)[0] != v3.jordan(X, Y): bad += 1
print("jordan mismatches over 50 pairs:", bad)
# CH investigation
for trial in range(3):
    X = rnd27()
    nch, R = norm_ch(X)
    nd = norm_dir(X)
    ismult = all(R[i] == R[0] * ONE27[i] for i in range(27))
    print("trial", trial, "nch:", nch, "norm_dir:", nd, "R multiple of ONE:", ismult,
          "R == nd*ONE:", R == jscale(nd, ONE27), " their jnorm:", v3.jnorm(X))
    # alternative: maybe X3 should be jordan(X2, X)
    X2, _ = jordan27(X, X)
    X3b, _ = jordan27(X2, X)
    T = jtr(X)
    S = (T * T - jtr(X2)) * F(1, 2)
    Rb = jadd(jsub(X3b, jscale(T, X2)), jscale(S, X))
    print("   alt X3=X2jX: Rb==nd*ONE:", Rb == jscale(nd, ONE27), " Rb mult of ONE:", all(Rb[i] == Rb[0]*ONE27[i] for i in range(27)))
