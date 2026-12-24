"""Concatenate two fourteen-row seeds under a row permutation; local search on the rectangle count."""
import json, random, sys
from itertools import combinations
from math import comb
from r3_collect import base, extra, ok, loads
k=7; V=14; K=42; N=182
seeds={int(a):b for a,b in json.load(open('r3_k7_seeds.json')).items()}
def formula2(n):
    a=base(n); e=extra(n)
    return N*comb(a,2)+(n*K-N*a)*a+e
def perm_cols(cols,p):
    return [sum(1<<p[i] for i in range(V) if (c>>i)&1) for c in cols]
def gram(cols):
    G=[[0]*V for _ in range(V)]
    for c in cols:
        on=[i for i in range(V) if (c>>i)&1]; off=[i for i in range(V) if not (c>>i)&1]
        for S in (on,off):
            for i in S:
                for j in S: G[i][j]+=1
    return G   # red+blue codegree combined not separable; use separate
def rg(cols,bit):
    G=[[0]*V for _ in range(V)]
    for c in cols:
        S=[i for i in range(V) if ((c>>i)&1)==bit]
        for i in S:
            for j in S: G[i][j]+=1
    return G
def cost(Rx,Bx,Ry,By,p):
    s=0
    for i in range(V):
        for j in range(i+1,V):
            s+=comb(Rx[i][j]+Ry[p[i]][p[j]],2)+comb(Bx[i][j]+By[p[i]][p[j]],2)
    return s
def attempt(a,b,tries,rng):
    x,y=seeds[a],seeds[b]; n=a+b; goal=formula2(n)
    Rx,Bx,Ry,By=rg(x,1),rg(x,0),rg(y,1),rg(y,0)
    for _ in range(tries):
        p=list(range(V)); rng.shuffle(p); c=cost(Rx,Bx,Ry,By,p)
        improved=True
        while improved and c>goal:
            improved=False
            for i,j in combinations(range(V),2):
                p[i],p[j]=p[j],p[i]; c2=cost(Rx,Bx,Ry,By,p)
                if c2<c: c=c2; improved=True
                else: p[i],p[j]=p[j],p[i]
        if c==goal:
            # inverse: column of y mapped so that row i of x meets row p[i] of y
            inv=[0]*V
            for i in range(V): inv[p[i]]=i
            cols=x+perm_cols(y,inv)
            if ok(n,cols): return cols
    return None
rng=random.Random(int(sys.argv[2]) if len(sys.argv)>2 else 1)
targets=[int(t) for t in sys.argv[1].split(',')]
out={}
for n in targets:
    for a in sorted(seeds):
        b=n-a
        if b<a or b not in seeds: continue
        r=attempt(a,b,40,rng)
        print(n,a,b,'found' if r else 'no',flush=True)
        if r: json.dump(r,open(f'r3_7_{n}.json','w')); break
