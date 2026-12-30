# simulated annealing for intersecting F ⊆ C([n],k) maximizing degrees on T=[k+2]; counterexample iff min_T d > C(n-2,k-2)
import sys, random, math
from math import comb
from itertools import combinations
def run(k,n,iters,seed,temp0=3.0):
    rnd=random.Random(seed)
    D=comb(n-2,k-2); T=k+2
    sets=list(combinations(range(n),k)); N=len(sets)
    masks=[sum(1<<x for x in s) for s in sets]
    idx={m:i for i,m in enumerate(masks)}
    full=(1<<n)-1
    # disjoint lists
    dis=[]
    for i,s in enumerate(sets):
        comp=[x for x in range(n) if x not in s]
        dis.append([idx[sum(1<<x for x in c)] for c in combinations(comp,k)])
    inF=[False]*N; block=[0]*N; deg=[0]*n
    def phi(d): return d if d<=D+1 else D+1+0.01*(d-D-1)
    def score(): return sum(phi(deg[i]) for i in range(T))
    def add(i):
        inF[i]=True
        for x in sets[i]: deg[x]+=1
        for j in dis[i]: block[j]+=1
    def rem(i):
        inF[i]=False
        for x in sets[i]: deg[x]-=1
        for j in dis[i]: block[j]-=1
    # weights for proposals: prefer sets meeting T a lot
    tw=[sum(1 for x in s if x<T) for s in sets]
    order=sorted(range(N),key=lambda i:-tw[i]-rnd.random())
    for i in order:
        if block[i]==0 and not inF[i]: add(i)
    cur=score(); best=(min(deg[:T]),cur,None)
    prop=[i for i in range(N) if tw[i]>=1]
    for it in range(iters):
        temp=temp0*(1-it/iters)+0.01
        i=rnd.choice(prop)
        if inF[i]: continue
        removed=[j for j in dis[i] if inF[j]]
        for j in removed: rem(j)
        add(i)
        added=[]
        # greedy fill among neighbors-of-removed
        cand=set()
        for j in removed:
            for l in dis[j]:
                if not inF[l] and block[l]==0: cand.add(l)
        for l in sorted(cand,key=lambda l:-tw[l]-rnd.random()):
            if block[l]==0 and not inF[l]: add(l); added.append(l)
        new=score()
        if new>=cur or rnd.random()<math.exp((new-cur)/temp):
            cur=new
            mn=min(deg[:T])
            if mn>best[0]: best=(mn,cur,[sets[j] for j in range(N) if inF[j]])
        else:
            for l in added: rem(l)
            rem(i)
            for j in removed: add(j)
    return best,D
if __name__=='__main__':
    k,n,iters,seeds=map(int,sys.argv[1:5])
    for s in range(seeds):
        (mn,sc,F),D=run(k,n,iters,s)
        print(k,n,'seed',s,'best min_T deg',mn,'D',D,'CE!!' if mn>D else '',flush=True)
        if mn>D:
            print(F); break
