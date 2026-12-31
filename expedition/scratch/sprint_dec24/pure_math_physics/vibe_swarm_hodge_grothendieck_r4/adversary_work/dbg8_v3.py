import sys, importlib.util
sys.argv = ["x", "none"]
exec(open("verify_v3_independent.py").read().split("# ------------------------------------------------------------ main")[0])
spec = importlib.util.spec_from_file_location("v3mod", "../vector3_coxeter_g2.py")
v3 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(v3)
import random
rng = random.Random(2024)
ONE = v3.mk((1,1,1))
def rnd27():
    return tuple(v3.F(rng.randint(-2,2)) for _ in range(27))
def omul(a,b): return v3.omul(a,b)
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def det_row(M, r):
    # cofactor expansion along row r, products in written order
    cols = [c for c in range(3) if c != r]
    total = (v3.F(0),)*8
    for j in range(3):
        if j == r: continue
        rows = [i for i in range(3) if i != r]
        # minor rows/cols
        m = [[M[i][k] for k in cols] for i in rows]
        # minor det (2x2): m[0][0]*m[1][1] - m[0][1]*m[1][0]
        md = sub(omul(m[0][0], m[1][1]), omul(m[0][1], m[1][0]))
        term = omul(M[r][j], md)
        sign = 1 if (r + j) % 2 == 0 else -1
        if sign < 0:
            term = tuple(-c for c in term)
        total = add(total, term)
    return total
nonreal = 0
disagree = 0
mismatch_jnorm = 0
mismatch_nch = 0
for trial in range(15):
    X = rnd27()
    M = v3.jmat(*v3.slots(X))
    dets = [det_row(M, r) for r in range(3)]
    for d in dets:
        if any(c != 0 for c in d[1:]): nonreal += 1
    if not (dets[0] == dets[1] == dets[2]): disagree += 1
    d0 = dets[0][0]
    jn = v3.jnorm(X)
    # N_CH
    X2 = v3.jordan(X, X); X3 = v3.jordan(X, X2)
    T = v3.jtr(X); S = (T*T - v3.jtr(X2)) * v3.F(1,2)
    R = v3.jsub(v3.jadd(X3, v3.jscale(S, X)), v3.jscale(T, X2))
    nch = R[0]
    if d0 != jn: mismatch_jnorm += 1
    if d0 != nch: mismatch_nch += 1
    if trial < 4:
        print("trial", trial, "det_row0 =", d0, " jnorm =", jn, " N_CH =", nch,
              " real:", all(c == 0 for c in dets[0][1:]),
              " rows agree:", dets[0] == dets[1] == dets[2])
print("nonreal dets:", nonreal, "of", 15*3)
print("row disagreements:", disagree, "of 15")
print("det != jnorm:", mismatch_jnorm, "of 15")
print("det != N_CH:", mismatch_nch, "of 15")
