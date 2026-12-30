# near-star SA: G intersecting k-family on V=[n-1] (z = n-1 removed). Point i in V is high iff g_i > h_i,
# h_i = #(k-1)-sets L ∋ i in V disjoint from some G in 𝒢.  Counterexample iff >= k+1 high points in V (z is then high too if d_z > D)
import sys, random, math
from math import comb
from itertools import combinations
def run(k,n,iters,seed,temp0):
    rnd=random.Random(seed); V=n-1
    ks=[frozenset(c) for c in combinations(range(V),k)]
    Ls=[frozenset(c) for c in combinations(range(V),k-1)]
    Lidx={L:j for j,L in enumerate(Ls)}
    # for each k-set G: list of L disjoint from G
    killed=[]
    for G in ks:
        rest=[x for x in range(V) if x not in G]
        killed.append([Lidx[frozenset(c)] for c in combinations(rest,k-1)])
    kidx={G:j for j,G in enumerate(ks)}
    cnt=[0]*len(Ls); h=[0]*V; g=[0]*V; inG=set()
    def add(j):
        inG.add(j)
        for x in ks[j]: g[x]+=1
        for l in killed[j]:
            if cnt[l]==0:
                for x in Ls[l]: h[x]+=1
            cnt[l]+=1
    def rem(j):
        inG.discard(j)
        for x in ks[j]: g[x]-=1
        for l in killed[j]:
            cnt[l]-=1
            if cnt[l]==0:
                for x in Ls[l]: h[x]-=1
    def score():
        e=sorted((g[i]-h[i] for i in range(V)),reverse=True)[:k+1]
        return sum(min(x,1) for x in e), e[-1]
    A=list(range(k+1))
    for c in combinations(A,k): add(kidx[frozenset(c)])
    cur,_=score(); best=-10**18; bestG=None
    for it in range(iters):
        temp=temp0*(1-it/iters)+1e-3
        if inG and rnd.random()<0.3:
            j=rnd.choice(list(inG)); rem(j); removed=[j]; added=None
        else:
            j=rnd.randrange(len(ks))
            if j in inG: continue
            removed=[m for m in inG if not (ks[m]&ks[j])]
            for m in removed: rem(m)
            add(j); added=j
        new,kth=score()
        if new>=cur or rnd.random()<math.exp((new-cur)/temp):
            cur=new
            if kth>best: best=kth; bestG=[tuple(sorted(ks[m])) for m in inG]
        else:
            if added is not None: rem(added)
            for m in removed: add(m)
    return best,bestG
if __name__=='__main__':
    k,n,iters,seed=map(int,sys.argv[1:5]); t0=float(sys.argv[5])
    best,G=run(k,n,iters,seed,t0)
    print(k,n,'seed',seed,'t0',t0,'best (k+1)-th largest g_i-h_i =',best,'CE-candidate' if best>0 else '',flush=True)
    if best>0: print(G)
