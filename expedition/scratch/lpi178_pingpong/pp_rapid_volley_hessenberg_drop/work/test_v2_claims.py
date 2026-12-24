#!/usr/bin/env python3
"""Exact integer test harness for V2 falsification (no floats, explicit checks)."""
from fractions import Fraction
from itertools import product, permutations
from math import gcd, isqrt

RESULTS = []
def rec(ok, tag, detail=""):
    RESULTS.append((ok, tag, detail))
    print(("PASS" if ok else "FAIL"), tag, detail)

def cnorm(x, n):
    r = x % n
    return r if r <= n - r else n - r

def build_M(R, m):
    d = R + 1
    M = [[0]*d for _ in range(d)]
    for i in range(d):
        for j in range(d):
            if j == i + 1:
                M[i][j] = 1
            elif j <= i:
                k = i - j
                M[i][j] = ((-1)**k) * (m ** (R - k))
    return M

def det_bareiss(M):
    A = [list(row) for row in M]
    n = len(A)
    sign = 1
    prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            piv = None
            for r in range(k + 1, n):
                if A[r][k] != 0:
                    piv = r; break
            if piv is None:
                return 0
            A[k], A[piv] = A[piv], A[k]
            sign = -sign
        pivot = A[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j]*pivot - A[i][k]*A[k][j]) // prev
        prev = pivot
    return sign * A[n-1][n-1]

def inv_exact(M):
    n = len(M)
    A = [[Fraction(M[i][j]) for j in range(n)] + [Fraction(1 if i==j else 0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r; break
        if piv is None:
            return None
        A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        for j in range(2*n):
            A[col][j] /= pv
        for r in range(n):
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                for j in range(2*n):
                    A[r][j] -= fac * A[col][j]
    return [row[n:] for row in A]

def adj_from_inv(M):
    n = len(M)
    inv = inv_exact(M)
    dt = det_bareiss(M)
    return [[int(inv[i][j]*dt) for j in range(n)] for i in range(n)], inv, dt

def test_hessenberg_structure():
    pairs = [(R,m) for R in range(1,5) for m in range(2,7)]
    bad_gcd = []; bad_adj00 = []; bad_obstruction = []; bad_det = []
    bad_lambda_cert = []; bad_adj0R = []; bad_EM = []; bad_short = []
    for R, m in pairs:
        M = build_M(R, m); d = R + 1
        n = m**(R+1) + 1
        dt = det_bareiss(M)
        if dt != n**R:
            bad_det.append((R,m,dt,n**R))
        E = [[0]*d for _ in range(d)]; E[0][0] = 1
        for i in range(1,d):
            E[i][i-1] = 1; E[i][i] = m
        EM = [[sum(E[i][k]*M[k][j] for k in range(d)) for j in range(d)] for i in range(d)]
        okEM = all(EM[i][j]==0 for i in range(d) for j in range(d) if j<i) and \
               all(EM[i][i] == (m**R if i==0 else n) for i in range(d))
        if not okEM: bad_EM.append((R,m))
        adj, inv, dt2 = adj_from_inv(M)
        if adj[0][R] != (-1)**R:
            bad_adj0R.append((R,m,adj[0][R]))
        maxcol = max(sum(abs(inv[i][k]) for i in range(d)) for k in range(d))
        bound = Fraction(m**R - 1) * maxcol
        if not (bound < 2):  # floor(bound) <= 1
            bad_lambda_cert.append((R,m,str(bound)))
        # exhaustive coefficient check c in {-1,0,1}^d (valid when floor(bound)<=1)
        for c in product((-1,0,1), repeat=d):
            if all(x==0 for x in c): continue
            v = [sum(c[i]*M[i][j] for i in range(d)) for j in range(d)]
            if max(abs(x) for x in v) < m**R:
                bad_short.append((R,m,c,v)); break
        row0norm = max(abs(x) for x in M[0])
        if row0norm != m**R: rec(False, f"row0 norm R={R} m={m}")
        claimed = (m**R + 1)**(R-1)
        if adj[0][0] != claimed:
            bad_adj00.append((R,m,adj[0][0],claimed))
        g = gcd(n, m**R + 1)
        if g != 1:
            bad_gcd.append((R,m,g))
        if R >= 2:
            nonint = [(i,j,inv[i][j]*n) for i in range(d) for j in range(d) if (inv[i][j]*n).denominator != 1]
            if not nonint:
                bad_obstruction.append((R,m,None))
    rec(not bad_det, "Hessenberg det=(m^(R+1)+1)^R R=1..4 m=2..6", str(bad_det[:3]))
    rec(not bad_EM, "E*M upper triangular diag (m^R,n,...,n)", str(bad_EM[:3]))
    rec(not bad_adj0R, "adj(M)_{0,R}=(-1)^R R=1..4 m=2..6", str(bad_adj0R[:3]))
    rec(not bad_lambda_cert and not bad_short,
        "lambda_inf = m^R certified (floor bound<=1 + exhaustive {-1,0,1} vecs)",
        f"badcert={bad_lambda_cert[:2]} short={bad_short[:2]}")
    rec(len(bad_adj00)==0, "V1 subclaim adj_{0,0}=(m^R+1)^{(R-1)}", f"bad={bad_adj00[:5]}")
    rec(len(bad_gcd)==0, "V1 subclaim gcd(m^(R+1)+1,m^R+1)=1", f"bad={bad_gcd[:5]}")
    rec(len(bad_obstruction)==0, "Obstruction n*M^{-1} non-integral for R>=2", f"failures={bad_obstruction[:3]}")
    print("\n  adj(M)_{0,0} table vs V1 claim:")
    for R in range(1,5):
        for m in range(2,5):
            M=build_M(R,m); adj,inv,dt=adj_from_inv(M)
            print(f"    R={R} m={m}: adj00={adj[0][0]} claim={(m**R+1)**(R-1)} n*inv[0,1]={n if False else ''}")
    print("\n  Obstruction witness entry of n*M^{-1}:")
    for R in range(2,5):
        for m in range(2,5):
            M=build_M(R,m); d=R+1; n=m**(R+1)+1
            inv=inv_exact(M)
            # find canonical non-integer entry with smallest magnitude denominator
            w=None
            for i in range(d):
                for j in range(d):
                    q=inv[i][j]*n
                    if q.denominator!=1:
                        w=(i,j,str(q)); break
                if w: break
            # also print formula candidate -m^R? check inv[0][1]*n
            q01 = inv[0][1]*n
            print(f"    R={R} m={m}: first_nonint={w}  n*inv[0][1]={q01}")

def divisors(N):
    ds=[]; r=isqrt(N)
    for i in range(1,r+1):
        if N%i==0:
            ds.append(i)
            if i*i!=N: ds.append(N//i)
    return sorted(ds)

def hnf_lattices(N):
    """Unique upper row HNF: [[d1,a,b],[0,d2,c],[0,0,d3]], 0<=a<d2, 0<=b<d3, 0<=c<d3."""
    for d1 in divisors(N):
        for d2 in divisors(N//d1):
            d3 = N//(d1*d2)
            for a in range(d2):
                for b in range(d3):
                    for c in range(d3):
                        yield [[d1,a,b],[0,d2,c],[0,0,d3]]

def lambda_lt_witness(H, t):
    """Return nonzero lattice vector with sup-norm < t, else None."""
    d1,a,b = H[0]
    d2,c = H[1][1], H[1][2]
    d3 = H[2][2]
    xmax = (t-1)//d1
    for x in range(-xmax, xmax+1):
        v0 = x*d1
        ymax = (t-1 + abs(x*a))//d2
        for y in range(-ymax, ymax+1):
            v1 = x*a + y*d2
            zmax = (t-1 + abs(x*b) + abs(y*c))//d3
            for z in range(-zmax, zmax+1):
                if x==0 and y==0 and z==0: continue
                v2 = x*b + y*c + z*d3
                if abs(v0)<t and abs(v1)<t and abs(v2)<t:
                    return (v0,v1,v2)
    return None

def hnf_canonical(B):
    A = [row[:] for row in B]
    # triangularize columns via gcd-style Euclidean row ops
    for col in range(3):
        while True:
            nz = [r for r in range(col,3) if A[r][col] != 0]
            if not nz:
                break
            # pick smallest abs pivot
            piv = min(nz, key=lambda r: abs(A[r][col]))
            A[col], A[piv] = A[piv], A[col]
            if A[col][col] < 0:
                A[col] = [-x for x in A[col]]
            changed = False
            for r in range(col+1,3):
                if A[r][col] != 0:
                    q = A[r][col] // A[col][col]  # floor, remainder in [0, pivot)
                    for j in range(3):
                        A[r][j] -= q*A[col][j]
                    if A[r][col] != 0:
                        changed = True
            if not changed and all(A[r][col]==0 for r in range(col+1,3)):
                break
    # reduce entries above pivots, column by column ascending
    for j in range(1,3):
        pj = A[j][j]
        if pj == 0:
            continue
        for i in range(j):
            q = A[i][j] // pj  # floor -> remainder 0<=r<pj
            for k in range(3):
                A[i][k] -= q*A[j][k]
    return tuple(tuple(row) for row in A)
