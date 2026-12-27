# Search: A (2x2) Schur, A - B K Schur, x' = A x + B sat(-K x) has a nonzero cycle.
from fractions import Fraction as F
import itertools
def jury(t,d): return abs(t) < 1+d and d < 1
def solve2(M,b):
    D=M[0][0]*M[1][1]-M[0][1]*M[1][0]
    if D==0: return None
    return ((b[0]*M[1][1]-M[0][1]*b[1])/D,(M[0][0]*b[1]-M[1][0]*b[0])/D)
def mm(A,B): return [[sum(A[i][k]*B[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
best=[]
den=10
vals=[F(i,den) for i in range(-19,20)]
# companion form plant: x' = [[0,1],[-d,t]] x + (0,1) u ; u = -(k0,k1) x
import sys
pats=[p for n in (3,4,5,6,8) for p in itertools.product((1,-1),repeat=n) if p[0]==1 and p[-1]==-1]
odd=[(1,)*m+(-1,)*m for m in (2,3,4,5)]+[(1,-1)]
count=0
for d in [F(i,10) for i in range(-9,10)]:
  for t in [F(i,10) for i in range(-19,20)]:
    if not jury(t,d): continue
    A=[[F(0),F(1)],[-d,t]]
    for pat in odd:
        # cycle for u = pat
        n=len(pat)
        P=[[F(1),F(0)],[F(0),F(1)]]; b=(F(0),F(0))
        for u in pat:
            b=(b[1], -d*b[0]+t*b[1]+u); P=mm(A,P)
        x=solve2([[1-P[0][0],-P[0][1]],[-P[1][0],1-P[1][1]]],b)
        if x is None: continue
        xs=[]; y=x
        for u in pat:
            xs.append(y); y=(y[1],-d*y[0]+t*y[1]+u)
        # need k with -(k.x_i) * u_i >= 1 and jury for closed loop det d+k0, trace t-k1
        for d2 in [F(i,20) for i in range(-19,20)]:
            for t2 in [F(i,20) for i in range(-39,40)]:
                if not jury(t2,d2): continue
                k0=d2-d; k1=t-t2
                m=min(-(k0*a[0]+k1*a[1])*u for a,u in zip(xs,pat))
                if m>=1:
                    size=max(v.denominator for a in xs for v in a)
                    best.append((size,n,float(m),t,d,k0,k1,pat,xs))
best.sort(key=lambda r:(r[0],r[1],-r[2]))
print(len(best))
for r in best[:12]: print(r[0],r[1],r[2],[str(v) for v in r[3:7]],r[7],[(str(a),str(b)) for a,b in r[8]])
