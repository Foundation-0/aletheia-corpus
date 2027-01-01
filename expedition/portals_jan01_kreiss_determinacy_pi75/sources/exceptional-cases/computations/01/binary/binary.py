"""CM families using Adams links and rank-two Gaudin tests.
All input labels use the natural action on V. No group-library data required."""
import itertools as it, math
from collections import defaultdict,Counter
from functools import lru_cache
import numpy as np
p=65521
assert not any(p%i==0 for i in range(2,257))
def rootof(n):
    for x in range(2,p):
        t=pow(x,(p-1)//n,p)
        if all(pow(t,i,p)!=1 for i in range(1,n)):return t
w=rootof(60)
def z(i):return pow(w,i%60,p)
def cost(i):return (z(i)+z(-i))%p
def inv(x):return pow(int(x),-1,p)
types={16:10,17:20,18:30,19:60,20:6,21:12,22:4}
names=['1','2','3','4s','5','6','2g','3g','4']
dims=[1,2,3,4,5,6,2,3,4]
# Each multiset of eigenvalues evaluated on a diagonal lift with exponents j,-j
def expo(b):
    if b==8:return [1+7,1-7,-1+7,-1-7]
    j=b if b<6 else b-5
    return [(j-2*a)*(1 if b<6 else 7) for a in range(j+1)]
angles=[(0,1),(30,1),(15,30),(10,20),(20,20)]+[(6*i,12) for i in range(1,5)]
trace=lambda b,i:sum(z(i*m) for m in expo(b))%p
def inn(a,b,d):
    t=sum(n*trace(a,i)*trace(b,i)*cost(i*d) for i,n in angles)*inv(120)%p
    return t-p if t>p//2 else t
for a,b in it.product(range(9),repeat=2):assert inn(a,b,0)==2*(a==b)
@lru_cache(None)
def link(L,a,b,dl):
    return next((d for d in range(dl or L,61,L) if inn(a,b,d)),None)
def siglabel(b,k):return names[b]+'.'+str(k)
def bal(r):
    g=math.gcd(*r)
    if not g:return ()
    if next(x for x in r if x)<0:g=-g
    return tuple(x//g for x in r)
def diff(a,b):return bal([i-j for i,j in zip(a,b)])
def table(j):
    L=types[j]
    orders=[r for r in (2,3,5) if L%(2*r)==0]
    assert math.gcd(*(60//r for r in orders))>0
    A=[(b,k) for b in range(9) for k in range(expo(b)[0]%2,L,2)]
    assert sum(dims[b]**2 for b,k in A)==60*L
    E={}
    for b,k in A:
        row=[]
        for r in orders:
            count=Counter(((x+k)//2)%r for x in expo(b))
            row.extend((60//r)*(60//dims[b])*count[j] for j in range(r))
        E[b,k]=tuple(row)
    F={}
    for a in A:F.setdefault(E[a],[]).append(a)
    P=defaultdict(list)
    for a,b in it.combinations(F,2):P[diff(a,b)].append((a,b))
    return L,orders,A,E,F,P
def components(L,F,pairs):
    G={a:{a} for ab in pairs for a in ab}
    for a,b in pairs:
        if any(link(L,i,j,(k-l)%L) for (i,k),(j,l) in it.product(F[a],F[b])):
            C=G[a]|G[b]
            for x in C:G[x]=C
    left=[(x,y) for a,b in pairs if b not in G[a] for x,y in it.product(F[a],F[b])]
    return G,left
if __name__=='__main__':
 for j in types:
    L,orders,A,E,F,P=table(j)
    rem=[];changed=0; ext=set()
    for h,B in P.items():
        G,U=components(L,F,B)
        rem+=U
        changed+=any(len(c)>1 for c in G.values())
        if U:ext.add(h)
    print(j,L,orders,len(A),len(F),len(P),changed,len(ext),len(rem),Counter((a[0],b[0]) for a,b in rem).most_common(8))
