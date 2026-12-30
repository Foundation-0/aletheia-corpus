import sys; sys.path.insert(0,'.')
from collections import defaultdict
from math import comb
# polys in (q,z) as dict
def P(d): return {k:v for k,v in d.items() if v}
def add(a,b):
    r=defaultdict(int)
    for k,v in a.items(): r[k]+=v
    for k,v in b.items(): r[k]+=v
    return P(r)
def neg(a): return {k:-v for k,v in a.items()}
def sub(a,b): return add(a,neg(b))
OPS=[0]
def dims(a):
    if not a: return (0,0)
    return (max(i for i,j in a)+1, max(j for i,j in a)+1)
def mul(a,b):
    da=dims(a); db=dims(b); OPS[0]+=da[0]*da[1]*db[0]*db[1]
    r=defaultdict(int)
    for (i,j),v in a.items():
        for (k,l),w in b.items(): r[(i+k,j+l)]+=v*w
    return P(r)
def c(n): return P({(0,0):n})
q={(1,0):1}; z={(0,1):1}
def pw(a,n):
    r=c(1)
    for _ in range(n): r=mul(r,a)
    return r
A=add(add(c(1),mul(pw(q,3),z)),mul(pw(q,6),pw(z,2)))
b=add(add(mul(pw(q,4),pw(z,2)),mul(add(q,c(1)),z)),c(-1))
def J(x): return mul(sub(mul(q,x),c(1)),sub(x,c(1)))
a=sub(mul(pw(q,3),z),c(1)); v=sub(mul(pw(q,4),z),c(1)); f=sub(mul(pw(q,10),pw(z,3)),c(1))
cc=add(add(add(add(mul(c(2),pw(q,5)),mul(c(-2),pw(q,4))),neg(pw(q,3))),mul(c(3),q)),c(1))
# H = H0 + H1 t + H2 t^2, with m = Af - v t, p = 4qa(A(A-1)f - 2(A-1) v t) + v^2 t^2
# H = p*W + 4a( m(m-v) J1 - 2 b m v J5 + b(b+1) v^2 J9 ),  W = z(q+1)(q^2 z-1) v^2
OPS[0]=0
W=mul(mul(z,mul(add(q,c(1)),sub(mul(pw(q,2),z),c(1)))),mul(v,v))
J1=J(mul(q,z)); J5=J(mul(pw(q,5),pw(z,2))); J9=J(mul(pw(q,9),pw(z,3)))
Af=mul(A,f); v2=mul(v,v)
p0=mul(mul(c(4),mul(q,a)),mul(mul(A,sub(A,c(1))),f))
p1=mul(mul(c(-8),mul(q,a)),mul(sub(A,c(1)),v))
p2=v2
# m = Af - v t ; m(m-v) = (Af)(Af - v) + t( -v(Af) - v(Af - v)) + t^2 v^2
# m(m-v) = Af(Af-v) - t v (2Af - v) + t^2 v^2
# -2bmv J5 = -2 b v J5 Af + 2 b v^2 J5 t
# b(b+1)v^2 J9 : t^0
fourA=mul(c(4),a)
H0=add(mul(p0,W), mul(fourA, add(add(mul(mul(Af,sub(Af,v)),J1), mul(mul(c(-2),mul(mul(b,v),J5)),Af)), mul(mul(mul(b,add(b,c(1))),v2),J9))))
H1=add(mul(p1,W), mul(fourA, add(mul(neg(mul(v,sub(mul(c(2),Af),v))),J1), mul(mul(c(2),mul(b,v2)),J5))))
H2=add(mul(p2,W), mul(fourA, mul(v2,J1)))
print('ops for H0,H1,H2 in (q,z):',OPS[0], 'dims',dims(H0),dims(H1),dims(H2))
# combine: G(q,y) = -2(H0(q,y^2) + H1(q,y^2) cc y^3 + H2(q,y^2) cc^2 y^6)
def subz(h, extra):  # z -> y^2 then times y^extra
    return {(i,2*j+extra):v for (i,j),v in h.items()}
OPS[0]=0
G=mul(c(-2), add(add(subz(H0,0), subz(mul(H1,cc),3)), subz(mul(H2,mul(cc,cc)),6)))
print('combine ops',OPS[0])
def shift(poly, s0, s1):
    r=defaultdict(int)
    for (i,j),v in poly.items():
        for ii in range(i+1):
            for jj in range(j+1):
                r[(ii,jj)]+=v*comb(i,ii)*s0**(i-ii)*comb(j,jj)*s1**(j-jj)
    return P(r)
import json
S=shift(G,2,1)
M=json.load(open('../../meta01_universal_positivity_dual/coefficients.json'))
gd={(i,j):v for i,j,v in M['gap']}
print('matches meta01 gap:', gd==S, len(S))
