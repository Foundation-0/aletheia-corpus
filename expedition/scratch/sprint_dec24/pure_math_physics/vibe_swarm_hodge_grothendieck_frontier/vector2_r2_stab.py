#!/usr/bin/env python3
"""Round-2 repair (v2, basis-coefficient fix): exact dim of
  g = {A in gl_27 : S_A = 0}  (expect 78 = dim e6(-26))
  Stab(c2) = {A in g : A c2 = 0} for c2 = 1, E1, E1+E2
via sparse exact Gaussian elimination mod p = 2^61-1 (zero floats).
Rows use BASIS COEFFICIENTS (change of basis from standard coords), not raw coords.
Also (A): oracle one-line kappa lock B(diag(1,1,0),diag(0,0,1)) = 1.
"""
from fractions import Fraction as Fr
from collections import defaultdict
import time

FANO = [(1,2,3),(1,4,5),(2,4,6),(3,4,7),(1,7,6),(2,5,7),(3,6,5)]
TAB = {}
for i in range(8):
    for j in range(8):
        if i == 0 or j == 0: s, k = 1, i+j
        elif i == j: s, k = -1, 0
        else:
            for line in FANO:
                if i in line and j in line:
                    k = next(a for a in line if a not in (i,j))
                    s = 1 if (line.index(j)-line.index(i)) % 3 == 1 else -1
                    break
        TAB[(i,j)] = (s, k)
def omul(x, y):
    z = [Fr(0)]*8
    for i in range(8):
        if x[i] == 0: continue
        for j in range(8):
            if y[j] == 0: continue
            s, k = TAB[(i,j)]
            z[k] += s*x[i]*y[j]
    return z
def odot(x, y): return sum(a*b for a, b in zip(x, y))
def oconj(x): return [x[0]] + [-c for c in x[1:]]
def E(i): return [Fr(1) if k == i else Fr(0) for k in range(8)]
S = [Fr(1,2)]*8
def basis_D8star(): return [E(i) for i in range(7)] + [S]
def jd(d1,d2,d3): return [Fr(d1),Fr(d2),Fr(d3)]+[Fr(0)]*24
def jslot(s,u):
    c=[Fr(0)]*27
    for a in range(8): c[3+(s-1)*8+a]=u[a]
    return c
def jdet(X):
    d1,d2,d3 = X[0],X[1],X[2]
    x1=X[3:11]; x2=X[11:19]; x3=X[19:27]
    return d1*d2*d3 - d1*odot(x1,x1) - d2*odot(x2,x2) - d3*odot(x3,x3) + 2*omul(omul(x1,x2),x3)[0]
def sc(v): return [Fr(v)]+[Fr(0)]*7
def jmat(X):
    d1,d2,d3 = X[0],X[1],X[2]
    x1=X[3:11]; x2=X[11:19]; x3=X[19:27]
    return [[sc(d1), x3, oconj(x2)],[oconj(x3), sc(d2), x1],[x2, oconj(x1), sc(d3)]]
def junmat(M): return [M[0][0][0],M[1][1][0],M[2][2][0]]+M[1][2]+M[2][0]+M[0][1]
def jmm(A,B):
    out=[[[Fr(0)]*8 for _ in range(3)] for _ in range(3)]
    for i in range(3):
        for j in range(3):
            acc=[Fr(0)]*8
            for k in range(3):
                p=omul(A[i][k],B[k][j]); acc=[a+b for a,b in zip(acc,p)]
            out[i][j]=acc
    return out
def jor(X,Y):
    MX,MY=jmat(X),jmat(Y)
    P=jmm(MX,MY); Q=jmm(MY,MX)
    R=[[[(a+b)/2 for a,b in zip(P[i][j],Q[i][j])] for j in range(3)] for i in range(3)]
    return junmat(R)
def jadd(X,Y): return [a+b for a,b in zip(X,Y)]

ob = basis_D8star()
B = [jd(1,0,0), jd(0,1,0), jd(0,0,1)] + [jslot(s,u) for s in (1,2,3) for u in ob]
n = 27

print("=== (A) one-line kappa lock ===", flush=True)
D110, D001 = jd(1,1,0), jd(0,0,1)
print(f"  B(diag(1,1,0),diag(0,0,1)) = {jdet(jadd(D110,D001))-jdet(D110)-jdet(D001)} (expect 1)", flush=True)

# ---- change of basis: coords -> basis coefficients ----
MB = [[B[i][q] for q in range(n)] for i in range(n)]   # MB[i][q] = coord q of b_i
def invert(M):
    nn = len(M)
    A = [row[:] + [Fr(1) if i==j else Fr(0) for j in range(nn)] for i, row in enumerate(M)]
    for c in range(nn):
        pr = next(i for i in range(c, nn) if A[i][c] != 0)
        A[c], A[pr] = A[pr], A[c]
        pv = A[c][c]
        A[c] = [v/pv for v in A[c]]
        for i in range(nn):
            if i != c and A[i][c] != 0:
                f = A[i][c]
                A[i] = [a - f*b for a, b in zip(A[i], A[c])]
    return [row[nn:] for row in A]
MBinv = invert(MB)   # MB^{-1}; coords v = MB^T . coef  =>  coef = (MB^{-1})^T . v
def to_basis_coeffs(v):
    return [sum(MBinv[q][p]*v[q] for q in range(n)) for p in range(n)]

# ---- tensor T on basis (exact) ----
N = [int(jdet(b)) for b in B]
def Nsum(idxs):
    c=[Fr(0)]*27
    for i in idxs:
        for k in range(27): c[k]+=B[i][k]
    v=jdet(c)
    if v.denominator != 1: raise ValueError("jdet not integral in Nsum")
    return int(v)
T = {}
for a in range(n):
    for b in range(a,n):
        for c in range(b,n):
            T[(a,b,c)] = Nsum((a,b,c))-Nsum((a,b))-Nsum((a,c))-Nsum((b,c))+N[a]+N[b]+N[c]
def Tget(a,b,c): return T.get(tuple(sorted((a,b,c))),0)
if not all(T[(a,a,a)] == 6*N[a] for a in range(n)): raise ValueError("T(a,a,a) != 6N(a)")

# ---- validate row formula on A = L_X (traceless X must be in ker) ----
X = jd(1,-1,0)
Acols = [jor(X, B[i]) for i in range(n)]           # coords of A b_i
Acoef = [to_basis_coeffs(Acols[i]) for i in range(n)]  # Acoef[i][p] = coef of b_p in A b_i
bad = 0
for i in range(n):
    for j in range(i, n):
        for k in range(j, n):
            v = sum(Acoef[i][p]*Tget(p,j,k) + Acoef[j][p]*Tget(i,p,k) + Acoef[k][p]*Tget(i,j,p) for p in range(n))
            if v != 0: bad += 1
print(f"  row-formula S_A(L_X) nonzero rows: {bad} (expect 0)", flush=True)

# ---- sparse elimination mod P ----
P = 2**61 - 1
def build_rows(c2coef=None):
    rows = []
    for i in range(n):
        for j in range(i, n):
            for k in range(j, n):
                row = defaultdict(int)
                for p in range(n):
                    t1 = Tget(p,j,k)
                    if t1: row[i*27+p] = (row[i*27+p]+t1) % P      # coef of At_{p,i}
                    t2 = Tget(i,p,k)
                    if t2: row[j*27+p] = (row[j*27+p]+t2) % P      # coef of At_{p,j}
                    t3 = Tget(i,j,p)
                    if t3: row[k*27+p] = (row[k*27+p]+t3) % P      # coef of At_{p,k}
                row = {c: v for c, v in row.items() if v}
                if row: rows.append(row)
    if c2coef is not None:
        for p in range(n):
            row = {}
            for i in range(n):
                if c2coef[i] % P: row[i*27+p] = c2coef[i] % P     # (A c2) coef at b_p: sum_i At_{p,i} c2coef_i
            row = {c: v for c, v in row.items() if v}
            if row: rows.append(row)
    return rows

def sparse_rank(rows, ncols, tlimit=240):
    t0 = time.time()
    rows = [dict(r) for r in rows]
    col_rows = defaultdict(list)
    for idx, row in enumerate(rows):
        for c in row: col_rows[c].append(idx)
    alive = [True]*len(rows)
    rank = 0
    for c in range(ncols):
        if time.time()-t0 > tlimit:
            print(f"  [time cap at col {c}, rank {rank}]", flush=True); return rank, False
        cands = [i for i in col_rows.get(c, []) if alive[i] and c in rows[i]]
        if not cands: continue
        bi = min(cands, key=lambda i: len(rows[i]))
        prow = rows[bi]
        inv = pow(prow[c], P-2, P)
        prow = {k: (v*inv) % P for k, v in prow.items()}
        rows[bi] = prow; alive[bi] = False; rank += 1
        for i in col_rows.get(c, []):
            if i == bi or not alive[i]: continue
            row = rows[i]
            if c not in row: continue
            f = row[c] % P
            if not f: continue
            newrow = {}
            for k in set(row) | set(prow):
                if k == c: continue
                nv = (row.get(k, 0) - f*prow.get(k, 0)) % P
                if nv: newrow[k] = nv
            rows[i] = newrow
            if not newrow: alive[i] = False
            for k in newrow: col_rows[k].append(i)
    return rank, True

ncols = 729
rows0 = build_rows(None)
print(f"  built {len(rows0)} rows, {sum(len(r) for r in rows0)} nonzeros", flush=True)
rank0, done = sparse_rank(rows0, ncols)
print(f"  rank{{S_A=0}} = {rank0} done={done} => dim g = {ncols-rank0} (expect 78)", flush=True)

for name, c2 in [("1 (rank3)", jd(1,1,1)), ("E1 (rank1)", jd(1,0,0)), ("E1+E2 (rank2)", jd(1,1,0))]:
    c2coef = [int(v) for v in to_basis_coeffs(c2)]
    if not all(Fr(v) == to_basis_coeffs(c2)[i] for i, v in enumerate(c2coef)): raise ValueError("basis-coeff roundtrip mismatch")
    rows = build_rows(c2coef)
    rank, done = sparse_rank(rows, ncols)
    print(f"  c2={name}: rank={rank} done={done} => dim Stab = {ncols-rank}, orbit dim = {rank-rank0 if done else '?'}", flush=True)
