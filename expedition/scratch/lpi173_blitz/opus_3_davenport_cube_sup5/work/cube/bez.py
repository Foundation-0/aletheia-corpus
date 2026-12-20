from fractions import Fraction as F
from math import gcd
exec(open('fam.py').read().split('C=lambda')[0])
# even family valid for all m?
for m in range(2,25):
    D=cof(even(m)); g=0
    for d in D: g=gcd(g,d)
    assert all(d>0 for d in D) and g==1, (m,D,g)
print("even family: positive cofactors, gcd 1 for m=2..24")
# polynomial Bezout u*a1 + w*a4 = 1 with deg<=2, over Q
def pmul(p,q):
    r=[F(0)]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q): r[i+j]+=a*b
    return r
a1=[0,1,-2,4]; a4=[-1,4,-6,4]
# unknowns u0,u1,u2,w0,w1,w2 ; equations coefficients deg 0..5
import itertools
rows=[]
for d in range(6):
    row=[]
    for i in range(3):
        row.append(F(a1[d-i]) if 0<=d-i<4 else F(0))
    for i in range(3):
        row.append(F(a4[d-i]) if 0<=d-i<4 else F(0))
    rows.append(row+[F(1 if d==0 else 0)])
n=6;A=rows
for c in range(n):
    p=next(r for r in range(c,6) if A[r][c]!=0); A[c],A[p]=A[p],A[c]
    for r in range(6):
        if r!=c:
            f=A[r][c]/A[c][c]; A[r]=[x-f*y for x,y in zip(A[r],A[c])]
sol=[A[i][n]/A[i][i] for i in range(n)]
print("u,w =",sol)
