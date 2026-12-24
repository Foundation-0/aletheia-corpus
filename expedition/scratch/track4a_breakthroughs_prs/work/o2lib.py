"""Exploration helpers for 2O (binary octahedral group), exact integer arithmetic."""
from __future__ import annotations
import sys, time
sys.path.insert(0, '.')
from verify_kromemint_n2_seam import smith_normal_form_diag, mat_mul_int, mat_add_int, mat_pow_int, prime_factors, require

# Element = 4-tuple of coordinates (q0,q1,q2,q3) of 2*q, each coordinate a+b*sqrt2 stored (a,b) ints.
def r2mul(x, y):
    return (x[0]*y[0] + 2*x[1]*y[1], x[0]*y[1] + x[1]*y[0])
def r2add(*xs):
    return (sum(x[0] for x in xs), sum(x[1] for x in xs))
def r2neg(x):
    return (-x[0], -x[1])
def r2half(x):
    require(x[0] % 2 == 0 and x[1] % 2 == 0, "half not integral")
    return (x[0] // 2, x[1] // 2)

def qmul(p, q):
    # (2p)(2q) = 4pq ; we want 2pq -> halve
    a0,a1,a2,a3 = p; b0,b1,b2,b3 = q
    m = r2mul
    c0 = r2add(m(a0,b0), r2neg(m(a1,b1)), r2neg(m(a2,b2)), r2neg(m(a3,b3)))
    c1 = r2add(m(a0,b1), m(a1,b0), m(a2,b3), r2neg(m(a3,b2)))
    c2 = r2add(m(a0,b2), r2neg(m(a1,b3)), m(a2,b0), m(a3,b1))
    c3 = r2add(m(a0,b3), m(a1,b2), r2neg(m(a2,b1)), m(a3,b0))
    return tuple(r2half(c) for c in (c0,c1,c2,c3))

Z0 = (0, 0)
def build_2o():
    els = []
    for ax in range(4):
        for s in (2, -2):
            v = [Z0]*4; v[ax] = (s, 0); els.append(tuple(v))
    for signs in __import__('itertools').product((1,-1), repeat=4):
        els.append(tuple((s, 0) for s in signs))
    for a in range(4):
        for b in range(a+1, 4):
            for sa in (1,-1):
                for sb in (1,-1):
                    v = [Z0]*4; v[a] = (0, sa); v[b] = (0, sb); els.append(tuple(v))
    return sorted(els)

G = build_2o()
IDX = {g:i for i,g in enumerate(G)}
E = ((2,0),Z0,Z0,Z0)
Z = ((-2,0),Z0,Z0,Z0)
N = len(G)
MUL = [[IDX[qmul(g,h)] for h in G] for g in G]
def order(i):
    cur = IDX[E]; k = 0
    while True:
        cur = MUL[i][cur]; k += 1
        if cur == IDX[E]: return k
def inv(i):
    for j in range(N):
        if MUL[i][j] == IDX[E]: return j
def perm(i):
    P = [[0]*N for _ in range(N)]
    for j in range(N):
        P[MUL[i][j]][j] = 1
    return P
I48 = [[1 if i==j else 0 for j in range(N)] for i in range(N)]
def diffm(i):
    P = perm(i); return [[P[r][c] - I48[r][c] for c in range(N)] for r in range(N)]
def sym_lap(i):
    return mat_add_int(mat_add_int(perm(i), perm(inv(i))), I48, -2)
zi = IDX[Z]
PAIRS = []
seen=set()
for i in range(N):
    if i not in seen:
        j = MUL[zi][i]; seen |= {i,j}; PAIRS.append((i,j))
def restrict(M, sign):
    h = len(PAIRS)
    return [[M[r][i] + sign*M[r][j] for (i,j) in PAIRS] for (r,_) in PAIRS]
