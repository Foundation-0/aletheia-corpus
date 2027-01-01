"""Check each compressed GAP3 input and output without invoking GAP3.
Cyclotomic norms are exact. Newton's identities are evaluated in a prime field.
"""
from fractions import Fraction as F
from pathlib import Path
from math import gcd, lcm, isqrt, prod
from functools import reduce
import json
import numpy as np

if not __debug__:
    raise SystemExit("Assertions are required.")
p=65521
assert all(p%d for d in range(2,isqrt(p)+1))

def load(n,suffix):
    text=Path(f'G{n}.{suffix}').read_text().replace(chr(92)+chr(10),'')
    return json.loads(text)

def normal(v):
    den=lcm(*(x.denominator for x in v))
    a=[int(x*den) for x in v]
    g=gcd(*a)
    assert sum(a)==0 and g>0
    if next(x for x in a if x)<0: g=-g
    return tuple(x//g for x in a)

def dot(u,v):
    assert len(u)==len(v)
    return sum(x*y for x,y in zip(u,v))

def check(n):
    m,basis,sizes,ext,refs,idx,schur=load(n,"data")
    assert m in (1,3,4,5)
    assert all(len(b)==m for b in basis)
    # Reduction in the power basis of Z[zeta_m].
    def red(c):
        if m==1: return tuple(c)
        if m==4: return (c[0]-c[2],c[1]-c[3])
        return tuple(a-c[-1] for a in c[:-1])
    def times(u,v):
        w=[0]*m
        for i,x in enumerate(u):
            for j,y in enumerate(v): w[(i+j)%m]+=x*y
        return red(w)
    one=red([1]+[0]*(m-1))
    def sigma(u,k):
        w=[0]*m
        for j,x in enumerate(u): w[j*k%m]+=x
        return red(w)
    def norm(u):
        w=reduce(times,[sigma(u,k) for k in range(1,m+1) if gcd(k,m)==1],one)
        assert not any(w[1:])
        return abs(w[0])
    C=[None]+[red(a) for a in basis]
    N=len(idx)
    order=sum(sizes)
    assert order%p and len(sizes)==N==len(schur)
    assert len(set(C))==len(C)
    z=next(a for a in range(1,p) if pow(a,m,p)==1 and all(pow(a,k,p)!=1 for k in range(1,m)))
    def evaluate(s):
        values=[0]+[sum(x*pow(z,s*j,p) for j,x in enumerate(b))%p for b in C[1:]]
        return np.array(values,dtype=np.int64)[idx]
    X,Y=evaluate(1),evaluate(-1)
    size=np.array(sizes,dtype=np.int64)
    assert np.all((X*size%p@Y.T-order*np.eye(N,dtype=np.int64))%p==0)
    U=Y[np.array(ext)-1]
    rank=len(ext)-1
    dim=X[:,0].tolist()
    assert sum(x*x for x in dim)==order
    assert U[1,0]==rank and 2*rank<p
    e=len(refs)
    zeta=z if e==3 else p-1
    assert e==2 or (e==3 and m==3)
    assert [X[ext[1]-1,i-1] for i in refs]==[(rank-1+pow(zeta,j,p))%p for j in range(e)]
    mu=[]
    for i in range(N):
        counts=[sum(int(X[i,r-1])*pow(zeta,-j*k,p) for k,r in enumerate(refs))*pow(e,-1,p)%p for j in range(e)]
        assert sum(counts)==dim[i]
        mu.append(tuple(F(c,dim[i]) for c in counts))
    # Signed multiplicities have absolute value at most rank by Cauchy-Schwarz.
    M={}
    powers=[None]
    for d in range(1,11):
        v=np.zeros(N,dtype=np.int64)
        for j in range(1,min(rank,d)+1):
            v+=(-1)**(j-1)*U[j]*(d if j==d else powers[d-j])
        v%=p
        powers.append(v)
        M[d]=((X*(size*v%p)%p@Y.T)%p)*pow(order,-1,p)%p
    rational=lambda row: tuple(F(a,b) for a,b in row)
    S=[(rational(a),C[b],[(rational(v),degree,C[w]) for v,degree,w in factors]) for a,b,factors in schur]
    walls=set()
    for i,(a,b,factors) in enumerate(S):
        walls.update(normal(v) for v,_,_ in factors)
        sp=reduce(times,[w for _,_,w in factors],b)
        assert sp[0]*dim[i]==order and not any(sp[1:])
    assert len(walls)==(30 if e==3 else 1)
    if n==34:
        assert m==3
        for i,j in ((134,136),(135,137)):
            assert np.array_equal(X[i-1],Y[j-1])
            assert sigma(S[i-1][1],-1)==S[j-1][1]
            assert norm(S[i-1][1])==3
    cert=load(n,"out")
    assert len(cert)==(31 if e==3 else 1)
    expected={(0,)*e}
    if e==3: expected|=walls
    assert {tuple(h) for h,*_ in cert}==expected
    for h,v,P,D,forest in cert:
        assert all((dot(w,v)==0)==(tuple(h)==w) for w in walls)
        keys=[dot(u,v) for u in mu] if any(h) else mu
        components=list(range(N))
        for i,j,d,a in forest:
            i-=1
            j-=1
            assert 0<abs(a)<=rank and M[d][i,j]==a%p and keys[i]==keys[j]
            u,w=components[i],components[j]
            assert u!=w
            components=[u if r==w else r for r in components]
        def parts(keys):
            return sorted(sorted(j+1 for j,k in enumerate(keys) if k==key) for key in set(keys))
        assert parts(components)==sorted(sorted(b) for b in P)
        masks=[]
        for i,(a,b,factors) in enumerate(S,1):
            low=high=dot(a,v)
            scalar=b
            for u,d,t in factors:
                x=dot(u,v)
                low+=min(0,d*x)
                high+=max(0,d*x)
                if x==0: scalar=times(scalar,t)
            u=norm(scalar)
            assert u>0
            if u==1: masks.append(('unit',i))
            elif n==34 and 134<=i<=137:
                assert u==3
                masks.append(('pair',i%2))
            else: masks.append(('extremes',low,high))
        assert parts(masks)==sorted(sorted(b) for b in D)
        assert all(len({components[i-1] for i in b})==1 for b in D)
        if n==32 and not any(h):
            assert len(P)==79 and len(D)==85
            for b in D:
                if len(b)==1: continue
                assert len(b)<=3
                for i in b:
                    c=S[i-1][1]
                    assert any(any(x%norm(c) for x in times(C[t],sigma(c,-1))) for t in idx[i-1])
        print(n,h,len(P),len(D),len(forest),max(d for i,j,d,a in forest))
for n in range(29,38): check(n)
print("All 39 forests and Schur partitions checked.")
