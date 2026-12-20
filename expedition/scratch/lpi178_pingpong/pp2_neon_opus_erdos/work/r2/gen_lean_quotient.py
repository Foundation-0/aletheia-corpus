"""Compute the cofactor K with  4(1-S)|Q|^2 - G^2 - RHS = K * (C^2+S^2-1)  (exact, dict polynomials) and print it as Lean."""
from fractions import Fraction as F
from collections import defaultdict
V = ['u1','u2','v1','v2','C','S']
def var(n): e=[0]*6; e[V.index(n)]=1; return {tuple(e):F(1)}
def const(c): return {(0,)*6:F(c)} if c else {}
def add(*ps):
    r=defaultdict(F)
    for p in ps:
        for k,c in p.items(): r[k]+=c
    return {k:c for k,c in r.items() if c}
def neg(p): return {k:-c for k,c in p.items()}
def mul(*ps):
    r={(0,)*6:F(1)}
    for p in ps:
        t=defaultdict(F)
        for k1,c1 in r.items():
            for k2,c2 in p.items(): t[tuple(a+b for a,b in zip(k1,k2))]+=c1*c2
        r={k:c for k,c in t.items() if c}
    return r
def sc(c,p): return {k:c*v for k,v in p.items()}
u1,u2,v1,v2,C,S=[var(n) for n in V]
z1=add(mul(C,C),neg(mul(S,S))); z2=sc(2,mul(C,S))
A1=add(u1,v1); A2=add(u2,v2)
B1=add(v1,mul(z1,u1),neg(mul(z2,u2))); B2=add(v2,mul(z1,u2),mul(z2,u1))
N=add(mul(u1,u1),mul(u2,u2),mul(v1,v1),mul(v2,v2))
G=add(mul(A1,A1),mul(A2,A2),mul(B1,B1),mul(B2,B2),neg(sc(2,mul(S,N))))
p1=add(mul(v1,v1),neg(mul(v2,v2))); p2=sc(2,mul(v1,v2))
Q1=add(mul(u1,u1),neg(mul(u2,u2)),sc(2,add(mul(u1,v1),neg(mul(u2,v2)))),mul(z1,p1),mul(z2,p2))
Q2=add(sc(2,mul(u1,u2)),sc(2,add(mul(u1,v2),mul(u2,v1))),mul(z1,p2),neg(mul(z2,p1)))
rew=add(mul(u1,v1),mul(u2,v2)); imw=add(mul(u2,v1),neg(mul(u1,v2)))
inner=add(mul(u1,u1),mul(u2,u2),neg(mul(v1,v1)),neg(mul(v2,v2)),sc(2,add(mul(C,imw),mul(S,rew))))
one_minus_S=add(const(1),neg(S))
RHS=sc(4,mul(S,one_minus_S,inner,inner))
P=add(sc(4,mul(one_minus_S,add(mul(Q1,Q1),mul(Q2,Q2)))),neg(mul(G,G)),neg(RHS))
# divide P by (C^2 + S^2 - 1): reduce C^e (e>=2)
quot=defaultdict(F); P=dict(P)
while True:
    ks=[k for k in P if k[4]>=2]
    if not ks: break
    k=max(ks,key=lambda k:k[4]); c=P.pop(k)
    k2=list(k); k2[4]-=2; k2=tuple(k2)
    quot[k2]+=c
    # P -= c*m*(C^2+S^2-1) with m = monomial k2 ; the C^2 term cancels the popped one
    kS=list(k2); kS[5]+=2; kS=tuple(kS)
    P[kS]=P.get(kS,F(0))-c; P[k2]=P.get(k2,F(0))+c
    P={a:b for a,b in P.items() if b}
remainder_zero = (len(P)==0)
def show(p):
    terms=[]
    for k,c in sorted(p.items()):
        mono='*'.join(f"{V[i]}^{e}" if e>1 else V[i] for i,e in enumerate(k) if e)
        cs = f"({c.numerator}/{c.denominator})" if c.denominator!=1 else f"({c.numerator})"
        terms.append(cs+('*'+mono if mono else ''))
    return ' + '.join(terms) if terms else '0'
print("REMAINDER_ZERO", remainder_zero, "terms", len(quot))
open('cofactor.txt','w').write(show({k:c for k,c in quot.items() if c}))
