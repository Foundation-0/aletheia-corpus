import sys
from itertools import combinations
from math import comb
sys.setrecursionlimit(10000)
def circ(n,D): return [[(i-j)%n in D or (j-i)%n in D for j in range(n)] for i in range(n)]
def maxcl(a):
    n=len(a);best=0
    def go(c,k):
        nonlocal best
        best=max(best,k)
        for i,v in enumerate(c): go([w for w in c[i+1:] if a[v][w]],k+1)
    go(list(range(n)),0); return best
def comp(a): return [[i!=j and not a[i][j] for j in range(len(a))] for i in range(len(a))]
for n,D in((5,{1}),(8,{1,4}),(13,{1,5}),(17,{1,2,4,8})):
    a=circ(n,D); print(n,D,maxcl(a),maxcl(comp(a)))
print("cubes13",sorted({x**3%13 for x in range(1,13)}),"sq13",sorted({x*x%13 for x in range(1,13)}),"sq17",sorted({x*x%17 for x in range(1,17)}))
# C4 search nodes
def c4(n,need,mindeg):
    es=[(i,j) for j in range(n) for i in range(j)]
    es=[(i,j) for i in range(n) for j in range(i+1,n)]
    rows=[0]*n; nodes=0; best=0
    last={}
    def go(i,need):
        nonlocal nodes
        nodes+=1
        if need==0: return False
        if need>len(es)-i: return True
        u,v=es[i]
        # min degree of finished rows
        if v==u+1 and u>0 and bin(rows[u-1]).count('1')<mindeg: return True
        if not any(rows[u]>>x&1 and rows[x]&rows[v] for x in range(n)):
            rows[u]|=1<<v; rows[v]|=1<<u
            r=go(i+1,need-1)
            rows[u]^=1<<v; rows[v]^=1<<u
            if not r: return False
        return go(i+1,need)
    r=go(0,need); return r,nodes
print("n6 need8",c4(6,8,0)); print("n7 need10",c4(7,10,0),c4(7,10,3)); print("n8 mindeg3",c4(8,12,3))
if len(sys.argv)>1: print("n8 need12",c4(8,12,0))
def schur(n,k):
    nodes=0
    def go(c):
        nonlocal nodes; nodes+=1
        if len(c)==n: return False
        m=len(c)+1
        return all(any(c[x-1]==a and c[m-x-1]==a for x in range(1,m)) or go(c+[a]) for a in range(k))
    return go([]),nodes
print(schur(14,3),schur(13,3),schur(5,2),schur(2,1))
for n in (4,5,6,7,8,10):
    e=0
    while 4*(e+1)**2-2*n*(e+1)<=n*n*(n-1): e+=1
    print(n,"kst bound",e)
