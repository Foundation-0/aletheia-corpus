import sys, importlib.util
sys.argv = ["x", "none"]
exec(open("verify_v3_independent.py").read().split("# ------------------------------------------------------------ main")[0])
spec = importlib.util.spec_from_file_location("v3mod", "../vector3_coxeter_g2.py")
v3 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(v3)
import random
rng = random.Random(4242)
def rndH():
    v = [v3.F(0)]*8
    for i in (0,1,2,3):
        v[i] = v3.F(rng.randint(-2,2))
    return tuple(v)
def rndXH():
    d = tuple(v3.F(rng.randint(-2,2)) for _ in range(3))
    return v3.mk(d, rndH(), rndH(), rndH())
def odot(a,b):
    s = v3.F(0)
    for x,y in zip(a,b): s = s + x*y
    return s
def oconj(a): return (a[0],) + tuple(-c for c in a[1:])
def omul(a,b): return v3.omul(a,b)
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def norm_true(X):
    d, x = v3.slots(X)
    n = d[0]*d[1]*d[2]
    for i in range(3):
        n = n - d[i]*odot(x[i], x[i])
    return n + 2*omul(omul(x[2],x[0]),oconj(x[1]))[0]
def qdet(M):
    t1 = omul(M[0][0], sub(omul(M[1][1],M[2][2]), omul(M[1][2],M[2][1])))
    t2 = omul(M[0][1], sub(omul(M[1][0],M[2][2]), omul(M[1][2],M[2][0])))
    t3 = omul(M[0][2], sub(omul(M[1][0],M[2][1]), omul(M[1][1],M[2][0])))
    return sub(sub(t1,t2), tuple(-c for c in t3))
nonreal = 0; mismatch_true = 0; mismatch_theirs = 0; agree_rows = 0
for _ in range(20):
    X = rndXH()
    M = v3.jmat(*v3.slots(X))
    d = qdet(M)
    if any(c != 0 for c in d[1:]):
        nonreal += 1
        continue
    if d[0] != norm_true(X): mismatch_true += 1
    if d[0] != v3.jnorm(X): mismatch_theirs += 1
print("quaternionic inputs: nonreal dets:", nonreal, "of 20")
print("cofactor det != norm_true:", mismatch_true, " cofactor det != their jnorm:", mismatch_theirs)
# also check row-1 expansion agreement on quaternionic inputs
def qdet_row(M, r):
    tot = (v3.F(0),)*8
    for j in range(3):
        if j == r: continue
        rows = [i for i in range(3) if i != r]
        cols = [c for c in range(3) if c != j]
        m = [[M[i][k] for k in cols] for i in rows]
        md = sub(omul(m[0][0],m[1][1]), omul(m[0][1],m[1][0]))
        term = omul(M[r][j], md)
        if (r+j) % 2 == 1: term = tuple(-c for c in term)
        tot = tuple(a+b for a,b in zip(tot, term))
    return tot
bad = 0; nonreal2 = 0
for _ in range(20):
    X = rndXH()
    M = v3.jmat(*v3.slots(X))
    ds = [qdet_row(M, r) for r in range(3)]
    for d in ds:
        if any(c != 0 for c in d[1:]): nonreal2 += 1
    if not (ds[0] == ds[1] == ds[2]): bad += 1
print("row-expansion disagreements (quaternionic):", bad, " nonreal:", nonreal2, "of 60")
