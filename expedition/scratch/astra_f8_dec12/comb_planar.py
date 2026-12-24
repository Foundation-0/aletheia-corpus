"""Independent five-hub calculation. Run from the solved-conjectures checkout."""
from itertools import combinations as choose, permutations, product
from fractions import Fraction as Q
from math import gcd
from functools import lru_cache
from subprocess import check_output
from collections import Counter
import re

def require(ok, data):
    if not ok:
        raise ArithmeticError(data)

def dot(a,b):
    return sum(map(int.__mul__,a,b))

def rank(rows):
    pivots={}
    for row in rows:
        for j in range(len(row)):
            if not row[j]:
                continue
            if j not in pivots:
                pivots[j]=row
                break
            p=pivots[j]
            row=[a*p[j]-b*row[j] for a,b in zip(row,p)]
    return len(pivots)

V=range(5)
edges=list(choose(V,2))
def idof(a,b):
    return edges.index(tuple(sorted([a,b])))
def vec(positive,negative):
    return tuple(positive.count(i)-negative.count(i) for i in range(10))
def switches():
    for i,j,k,l in permutations(V,4):
        if i<j and k<l and i<k and (i,j)!=(0,1):
            yield vec([idof(i,k),idof(j,l)],[idof(i,l),idof(j,k)])
mat=list(switches())
axes=[vec([j],[]) for j in range(10)]
normal=list(axes)

@lru_cache(None)
def face_dim(active):
    return 10-rank(normal[i] for i in range(len(normal)) if active>>i&1)

def clip(cone,plane,both):
    val={x:dot(plane,x) for x in cone}
    low={x for x in cone if val[x]<0}
    high={x for x in cone if val[x]>0}
    if not low or (both and not high):
        return {cone}
    cut=cone-high-low
    active={x:sum(1<<i for i,z in enumerate(normal) if not dot(x,z)) for x in cone}
    for u in low:
        for v in high:
            if face_dim(active[u]&active[v])!=2:
                continue
            w=[val[v]*a-val[u]*b for a,b in zip(u,v)]
            scale=gcd(*w)
            cut=cut|{tuple(x//scale for x in w)}
    ans={frozenset(high|cut)}
    if both:
        ans.add(frozenset(low|cut))
    return ans

cone=frozenset(axes)
for c in V:
    for a,b in edges:
        if c not in (a,b):
            t=vec([idof(a,c),idof(b,c)],[idof(a,b)])
            cone=next(iter(clip(cone,t,False)))
            normal.append(t)
require(len(cone)==25, 'orthant')
cells={cone}
for t in reversed(mat):
    cells=set().union(*(clip(s,t,True) for s in cells))
    normal.append(t)
rays=set().union(*cells)
require((len(cells),len(rays))==(426,100), 'fan')
# Only the numeric dual witness data are used from the source.
data=check_output(['git','show','b1bd20d2:results/planar-path-pairable-degree/exact-half.py'],text=True)
witnesses=re.findall(r'^([0-9]{10}) ([0-9]{9})$',data,re.MULTILINE)
cert=set()
price_slack=[]
for dist,p in witnesses:
    price=list(map(int,p))
    def d(a,b):
        return 0 if a==b else int(dist[idof(a,b)])
    for g in permutations(V):
        if set(g[:2])=={0,1}:
            cert.add(tuple(d(g[a],g[b]) for a,b in edges))
    for i,(a,b) in enumerate(edges[1:]):
        for j,(c,e) in enumerate(edges[1:]):
            require(min(d(a,c)+d(b,e),d(a,e)+d(b,c))<=price[i]+price[j],(dist,p))
    s=tuple(int(x)-y for x,y in zip(dist[1:],price))
    for i,j,k,l,m,n in product((17,23),repeat=6):
        require(dot(s,(2*i,2*j,2*k)*2+(l,m,n))>=0,('box',s))
    price_slack.append(s)
require(cert==rays,'coverage')
print('Planar half: orthant clipped by triangles',len(cone),'fan',len(cells),len(rays),'witnesses',len(witnesses),'corners',64*len(witnesses),flush=True)

def det(A):
    a=[list(r) for r in A]
    scale=1
    factor=1
    for i in range(len(a)-1):
        if not a[i][i]:
            j=next((j for j in range(i+1,len(a)) if a[j][i]),None)
            if j is None:return 0
            a[i],a[j]=a[j],a[i]
            factor=-factor
        for j in range(i+1,len(a)):
            for k in range(i+1,len(a)):
                a[j][k]=(a[i][i]*a[j][k]-a[i][k]*a[j][i])//scale
        scale=a[i][i]
    return factor*a[-1][-1]
J=[]
for n in range(1,6):
    hist=Counter()
    for subset in choose(mat,n):
        row=list(zip(*subset))
        for A in choose(row,n):
            hist[abs(det(A))]+=1
        if n in (3,4) and rank(r for r in row if sum(r)%2==0)==n:
            J.append(row)
    require(max(hist)==(2 if n in (3,4) else 1),hist)
    print('minors',n,sorted(hist.items()))
covers=[set(w) for w in choose(range(10),3) if len(set().union(*(set(edges[j]) for j in w)))==5]
bad=cases=0
for rows in J:
    even={i for i,r in enumerate(rows) if any(r) and sum(r)%2==0}
    odd={i for i,r in enumerate(rows) if sum(r)%2}
    ways=[tuple(dot(r,t) for r in rows) for t in product([-1,1],repeat=len(rows[0]))]
    for n in range(3):
        for top in choose(even,n):
            residual=even-set(top)
            for k in range(len(residual)+1):
                for bot in choose(residual,k):
                    cases+=1
                    if any(all(abs(x)<=2 and (i not in top or x<=0) and (i not in bot or x>=0)
                               for i,x in enumerate(w)) for w in ways):
                        continue
                    possible=[s for s in covers if s.issuperset(top) and s.isdisjoint(bot)]
                    require(not possible or any(all(j in s for s in possible) or all(j not in s for s in possible) for j in odd),('rounding',rows,top,bot))
                    bad+=1
require((len(J),cases,bad)==(54,5328,12),'rounding totals')
print('rounding',len(J),cases,bad)

def allsizes(n):
    # Sweep equal apex degrees and residual deficits at triangular vertices.
    H=(2*n+4)//5
    for s in range(H,(2*n-3*H+1)//2-1,-1):
        for a in range(H,0,-1):
            for b in range(a,0,-1):
                c=2*n-2*s-a-b
                if c>b:break
                if c<=0:continue
                for x in range(s//3+2,s//3-3,-1):
                    for y in range(s//3+2,s//3-3,-1):
                        z=s-x-y
                        X=(x,y,z)
                        T=tuple(2*t+n-2*s-d for t,d in zip(X,(a,b,c)))
                        h=tuple(X)+tuple(2*j for j in T)
                        if min(h)>0 and all(dot(cost,tuple(X[j] for j in p)*2 + (T[p[2]],T[p[1]],T[p[0]]))>=0 for p in permutations(range(3)) for cost in price_slack):
                            return X+T
absent=[]
for n in range(10,124,2):
    if allsizes(n) is None:absent.append(n)
print('missing sizes in search',absent)
print('base cases',[(n,allsizes(n)) for n in range(max(absent)+2,max(absent)+32,2)])

def signs(matching,demands):
    return sum(all(s[x]!=s[y] for x,y in matching) and all(s[x]==s[y] for x,y in demands)
               for s in product([0,1],repeat=12))
pairs=[(0,11),(1,5),(2,7),(3,8),(4,10),(6,9)]
for pattern in [0,1,2]:
    adjacent=[(i,i+1) for i in range(pattern%2,11,2) if pattern<2 or not 6<=i<=9]
    require(signs(adjacent,pairs[:5] if pattern==2 else pairs)==0,pattern)
print('new strip gadget: 3 x 4096 signs infeasible')
for m in range(18):
    if m%2==0:
        sides=[2*((m//2+i)//3) for i in range(3)]
    else:
        sides=[(m+i)//3 for i in range(3)]
    margins=[Q(m-3*s+4,2) for s in sides]
    bound=sum(Q(33,8)/(Q(33,8)+(z+2)**2) for z in margins)
    require(bound<1,(m,bound))
    if m<6: print('K4: m mod 6',m,'slacks',list(map(str,margins)), 'Cantelli',bound)
