import json
from collections import defaultdict
# sparse polys in variables (q, y) as dict {(i,j): coeff}
def P(d): return {k:v for k,v in d.items() if v}
def add(a,b):
    r=defaultdict(int)
    for k,v in a.items(): r[k]+=v
    for k,v in b.items(): r[k]+=v
    return P(r)
def neg(a): return {k:-v for k,v in a.items()}
def sub(a,b): return add(a,neg(b))
def mul(a,b):
    r=defaultdict(int)
    for (i,j),v in a.items():
        for (k,l),w in b.items(): r[(i+k,j+l)]+=v*w
    return P(r)
def c(n): return P({(0,0):n})
q={(1,0):1}; y={(0,1):1}
def pw(a,n):
    r=c(1)
    for _ in range(n): r=mul(r,a)
    return r
z=mul(y,y)
A=add(add(c(1),mul(pw(q,3),z)),mul(pw(q,6),pw(z,2)))
b=add(add(mul(pw(q,4),pw(z,2)),mul(add(q,c(1)),z)),c(-1))
def J(x): return mul(sub(mul(q,x),c(1)),sub(x,c(1)))
a=sub(mul(pw(q,3),z),c(1)); v=sub(mul(pw(q,4),z),c(1)); f=sub(mul(pw(q,10),pw(z,3)),c(1))
cc=add(add(add(add(mul(c(2),pw(q,5)),mul(c(-2),pw(q,4))),neg(pw(q,3))),mul(c(3),q)),c(1))
t=mul(cc,pw(y,3))
m=sub(mul(A,f),mul(v,t))
p=add(mul(mul(c(4),mul(q,a)), sub(mul(mul(A,sub(A,c(1))),f), mul(c(2),mul(mul(sub(A,c(1)),v),t)))), mul(mul(v,v),mul(t,t)))
H=add(mul(mul(mul(p,z),mul(add(q,c(1)),sub(mul(pw(q,2),z),c(1)))),mul(v,v)),
      mul(mul(c(4),a), add(sub(mul(mul(m,sub(m,v)),J(mul(q,z))), mul(c(2),mul(mul(mul(b,m),v),J(mul(pw(q,5),pw(z,2)))))), mul(mul(mul(b,add(b,c(1))),mul(v,v)),J(mul(pw(q,9),pw(z,3)))))))
G=mul(c(-2),H)
# shift q -> Q+2, y -> Y+1
from math import comb
def shift(poly, s0, s1):
    r=defaultdict(int)
    for (i,j),v in poly.items():
        for ii in range(i+1):
            for jj in range(j+1):
                r[(ii,jj)]+=v*comb(i,ii)*s0**(i-ii)*comb(j,jj)*s1**(j-jj)
    return P(r)
S=shift(G,2,1)
print('terms G',len(G),'shifted',len(S),'min coeff',min(S.values()),'all pos',all(v>0 for v in S.values()))
print('max deg q',max(i for i,j in S),'max deg y',max(j for i,j in S), 'max coeff bits', max(abs(v).bit_length() for v in S.values()))
M=json.load(open('../../meta01_universal_positivity_dual/coefficients.json'))
gap=M['gap']; print('meta01 gap entries',len(gap), str(gap[:3])[:200])
gd={(i,j):v for i,j,v in gap}
print('matches meta01 gap exactly:', gd==S)
dq=max(i for i,j in S); dy=max(j for i,j in S)
rows=[[S.get((i,j),0) for j in range(dy+1)] for i in range(dq+1)]
# trim trailing zeros per row
rows=[r[:max([k+1 for k,x in enumerate(r) if x]+[0])] for r in rows]
lean="[" + ",\n  ".join("["+", ".join(str(x) for x in r)+"]" for r in rows) + "]"
open('gap_rows.lean.txt','w').write(lean)
print('rows',len(rows))
