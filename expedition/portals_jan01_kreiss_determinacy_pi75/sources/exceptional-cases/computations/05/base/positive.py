"""Exact nonvanishing test on all generators, for D6 and E6."""
from functools import lru_cache
from collections import Counter
import sys
cache=lru_cache(None)
g=sys.argv[1]
assert g in ('D6','E6')
n=6
N=range(n)
edges=[(0,2),(1,3),(2,3),(3,4),(4,5)] if g=='E6' else [(0,1),(1,2),(2,3),(3,4),(3,5)]
A=[tuple(2 if i==j else -int((min(i,j),max(i,j)) in edges) for j in N) for i in N]
def ip(x,y):return sum(a*b for a,b in zip(x,y))
def add(x,y,c=1):return tuple(a+c*b for a,b in zip(x,y))
def reflect(x,i):return add(x,A[i],-x[i])
def dual(x):return tuple(x[i] for i in [5,1,4,3,2,0]) if g=='E6' else x
delta=3 if g=='E6' else 4
rho=(1,)*n
B=[]
for i in N:
    b=[0]*n
    while True:
        for j in N:
            if ip(b,A[j])<delta*(i==j):
                b[j]+=1
                break
        else: break
    assert all(ip(b,A[j])==delta*(i==j) for j in N)
    B.append(tuple(b))
def sc(x):return tuple(ip(x,c) for c in B)
def norm(x):return ip(x,sc(x))
R=[tuple(int(j==i) for j in N) for i in N]
for r in R:
    for i in N:
        if ip(A[i],r)<0:
            u=list(r);u[i]+=1
            if tuple(u) not in R:R.append(tuple(u))
assert len(R)==(36 if g=='E6' else 30)
roots=[(r,tuple(ip(r,a) for a in A)) for r in R]
@cache
def dominant(x):
    for i in N:
        if x[i]<0:return dominant(reflect(x,i))
    return x
@cache
def mult(m,b):
    assert min(b)>=0
    if b==m:return 1
    z=sc(add(m,b,-1))
    if min(z)<0:return 0
    assert all(c%delta==0 for c in z)
    t=0
    for r,a in roots:
        h=ip(b,r)
        for k in range(1,1+min(p//q//delta for p,q in zip(z,r) if q)):
            s=dominant(add(b,a,k))
            t+=(h+2*k)*mult(m,s)
    d=norm(add(m,rho))-norm(add(b,rho))
    assert d>0
    a,b=divmod(2*delta*t,d)
    assert b==0 and a>0
    return a

def check(row):
    u,v,m=sorted(row,key=norm,reverse=True)
    x=add(u,rho);y=add(dual(v),rho)
    stack=[(x,1)];seen={x}
    coeff=0
    for t,sgn in stack:
        a=mult(m,dominant(add(y,t,-1)))
        if not a:continue
        coeff+=a*sgn
        for i in N:
            if t[i]<=0:continue
            w=reflect(t,i)
            if w not in seen:seen.add(w);stack.append((w,-sgn))
    assert coeff>0,(row,coeff)
    return coeff

P=set()
for line in open(sys.argv[2]):
    z=tuple(map(int,line.split()))
    assert len(z)==18 and min(z)>=0
    triple=[z[6*i:6*i+6] for i in range(3)]
    assert all(t%delta==0 for t in sc(add(add(*triple[:2]),triple[2])))
    P.add(min(tuple(sorted(triple)),tuple(sorted(dual(s) for s in triple))))
print(g,len(P),'unordered, up to duality',flush=True)
cnt=Counter(check(row) for row in P)
print('multiplicities',cnt,flush=True)
