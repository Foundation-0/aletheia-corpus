import sys, importlib.util
sys.argv = ["x", "none"]
exec(open("verify_v3_independent.py").read().split("# ------------------------------------------------------------ main")[0])
spec = importlib.util.spec_from_file_location("v3mod", "../vector3_coxeter_g2.py")
v3 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(v3)
import random
rng = random.Random(77)
# quaternion subalgebra span{1, e1, e2, e3}: indices 0,1,2,3
def rndH():
    v = [v3.F(0)]*8
    for i in (0,1,2,3):
        v[i] = v3.F(rng.randint(-2,2))
    return tuple(v)
def rndX():
    d = tuple(v3.F(rng.randint(-2,2)) for _ in range(3))
    return v3.mk(d, rndH(), rndH(), rndH())
# classical determinant via cofactor expansion (associative here)
def qdet(M):
    # M is 3x3 list of octonion tuples; associative subalgebra so order is fine
    def mul(a,b): return v3.omul(a,b)
    def sub(a,b): return tuple(x-y for x,y in zip(a,b))
    def add(a,b): return tuple(x+y for x,y in zip(a,b))
    t1 = mul(M[0][0], sub(mul(M[1][1],M[2][2]), mul(M[1][2],M[2][1])))
    t2 = mul(M[0][1], sub(mul(M[1][0],M[2][2]), mul(M[1][2],M[2][0])))
    t3 = mul(M[0][2], sub(mul(M[1][0],M[2][1]), mul(M[1][1],M[2][0])))
    return sub(add(t1,t3), t2)
bad = 0
badch = 0
for _ in range(20):
    X = rndX()
    M = v3.jmat(*v3.slots(X))
    det = qdet(M)
    # det must be real for Hermitian quaternionic matrices
    if any(c != 0 for c in det[1:]):
        print("det not real!", det); bad += 1; continue
    if det[0] != v3.jnorm(X):
        bad += 1
        if bad <= 3:
            print("MISMATCH: qdet =", det[0], " jnorm =", v3.jnorm(X))
    # CH on quaternionic inputs
    X2 = v3.jordan(X, X)
    X3 = v3.jordan(X, X2)
    T = v3.jtr(X)
    S = (T*T - v3.jtr(X2)) * v3.F(1,2)
    R = v3.jsub(v3.jadd(X3, v3.jscale(S, X)), v3.jscale(T, X2))
    R = v3.jsub(R, v3.jscale(v3.jnorm(X), v3.mk((1,1,1))))
    if any(c != 0 for c in R): badch += 1
print("qdet vs jnorm mismatches (20 quaternionic inputs):", bad)
print("CH residual failures on quaternionic inputs:", badch)
