#!/usr/bin/env python3
"""Prototype (scratch): search for explicit exact SOS decomposition of S2*Q_CL."""
from fractions import Fraction
from itertools import product

# variables w,x,y,z -> exponents tuple (ew,ex,ey,ez)
def mono(*e): return tuple(e)
VARS = 4

def mul(a, b): return tuple(x + y for x, y in zip(a, b))

def poly_mul(p, q):
    r = {}
    for m1, c1 in p.items():
        for m2, c2 in q.items():
            m = mul(m1, m2)
            r[m] = r.get(m, Fraction(0)) + c1 * c2
    return {m: c for m, c in r.items() if c != 0}

def poly_add(p, q, s=Fraction(1)):
    r = dict(p)
    for m, c in q.items():
        r[m] = r.get(m, Fraction(0)) + s * c
    return {m: c for m, c in r.items() if c != 0}

def scale(p, k):
    return {m: c * k for m, c in p.items() if c * k != 0}

W, X, Y, Z = mono(1,0,0,0), mono(0,1,0,0), mono(0,0,1,0), mono(0,0,0,1)
def powv(v, k): return tuple(k*e for e in v)

Q = {}
Q[powv(W,4)] = Fraction(1)
Q[mul(powv(X,2), powv(Y,2))] = Fraction(1)
Q[mul(powv(Y,2), powv(Z,2))] = Fraction(1)
Q[mul(powv(Z,2), powv(X,2))] = Fraction(1)
Q[mul(mul(W,X), mul(Y,Z))] = Fraction(-4)
S2 = {powv(W,2): Fraction(1), powv(X,2): Fraction(1), powv(Y,2): Fraction(1), powv(Z,2): Fraction(1)}
S2Q = poly_mul(S2, Q)
print("S2*Q support size:", len(S2Q))
for m in sorted(S2Q): print("  ", m, S2Q[m])

# all degree-3 monomials
def deg(m): return sum(m)
cubics = [m for m in product(range(4), repeat=4) if deg(m) == 3]
support = set(S2Q.keys())
allowed = [m for m in cubics if mul(m, m) in support]
print("allowed cubic monomials:", len(allowed))

# valid pairs (i<j) whose product is in support
pairs = []
for i in range(len(allowed)):
    for j in range(i+1, len(allowed)):
        if mul(allowed[i], allowed[j]) in support:
            pairs.append((i, j))
print("valid pairs:", len(pairs))

# candidate squares: each pair (mi - mj)^2 scaled, plus singles mi^2
# unknown lambda per candidate; S2Q = sum lambda_k s_k^2  (linear in lambda)
cands = []  # each: poly (the square s_k^2)
for (i, j) in pairs:
    mi, mj = allowed[i], allowed[j]
    s = {mi: Fraction(1), mj: Fraction(-1)}
    cands.append(poly_mul(s, s))
for i in range(len(allowed)):
    m = allowed[i]
    cands.append({mul(m, m): Fraction(1)})

# equations over all degree-6 monomials
allm = sorted(set().union(*[set(c) for c in cands]) | support)
A = [[c.get(m, Fraction(0)) for c in cands] for m in allm]
b = [S2Q.get(m, Fraction(0)) for m in allm]

# exact Gaussian elimination to solve A lambda = b (underdetermined ok)
nrows, ncols = len(A), len(cands)
M = [row[:] + [bb] for row, bb in zip(A, b)]
piv = []
r = 0
for c in range(ncols):
    pr = None
    for i in range(r, nrows):
        if M[i][c] != 0:
            pr = i; break
    if pr is None: continue
    M[r], M[pr] = M[pr], M[r]
    pv = M[r][c]
    M[r] = [v / pv for v in M[r]]
    for i in range(nrows):
        if i != r and M[i][c] != 0:
            f = M[i][c]
            M[i] = [a - f*bb for a, bb in zip(M[i], M[r])]
    piv.append(c); r += 1
    if r == nrows: break
# check consistency
incons = any(all(v == 0 for v in row[:ncols]) and row[ncols] != 0 for row in M[r:])
print("consistent:", not incons, "rank:", r, "free:", ncols - r)
if not incons:
    lam = [Fraction(0)] * ncols
    for i, c in enumerate(piv):
        lam[c] = M[i][ncols]
    neg = [(k, v) for k, v in enumerate(lam) if v < 0]
    print("particular solution: negatives:", len(neg), "of", ncols)
    print("nonzero lambdas:", [(k, v) for k, v in enumerate(lam) if v != 0])
