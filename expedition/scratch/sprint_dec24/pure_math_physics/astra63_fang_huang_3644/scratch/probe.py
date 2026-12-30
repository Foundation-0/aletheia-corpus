from itertools import combinations
from functools import lru_cache
import networkx as nx
A=nx.graph_atlas_g()
def find_clique(adj,limit,budget):
    best=[]
    def step(pool,stack):
        nonlocal budget,best
        budget-=1
        if len(stack)>len(best):best=stack
        if not pool or budget<0 or len(best)>=limit:return
        order=[]
        c=0
        left=pool
        while left:
            c+=1
            curr=left
            while curr:
                b=curr&-curr
                i=b.bit_length()-1
                order.append((i,c))
                curr&=~(b|adj[i])
                left^=b
        for i,c in reversed(order):
            if len(stack)+c<limit or budget<0 or len(best)>=limit:return
            step(pool&adj[i],stack+[i])
            pool^=1<<i
    step((1<<len(adj))-1,[])
    return best,budget
def seek(N,E,sub):
    e=len(E)
    d=e-len(sub[0])
    base=1<<d
    s=set()
    masks=[]
    for a in sub:
        x=((1<<e)-1)^sum(1<<k for k in a)
        masks.append(x)
        y=x
        while y:
            s.add(y)
            y=(y-1)&x
    s.add(0)
    if len(s)<=base:return
    # group adjacent by maximal deletions containing both
    items=sorted(s,key=lambda x:-x.bit_count())
    idx=dict(zip(items,range(len(items))))
    adj=[0]*len(items)
    for x in masks:
        inds=[]
        y=x
        while y:
            inds.append(idx[y])
            y=(y-1)&x
        inds.append(idx[0])
        b=sum(1<<i for i in inds)
        for i in inds:adj[i]|=b
    for i in range(len(items)):adj[i]^=1<<i
    sol,bud=find_clique(adj,base+1,1000)
    if len(sol)>base:return sorted(items[i] for i in sol)
def check(i):
    H=A[i]
    for G in A:
        if len(G)<len(H) or G.size()-H.size() not in range(2,7) or min(dict(G.degree).values())==0: continue
        E=sorted(G.edges())
        S=set()
        for p in nx.isomorphism.GraphMatcher(G,H).subgraph_monomorphisms_iter():
            S.add(tuple(j for j,(x,y) in enumerate(E) if x in p and y in p and H.has_edge(p[x],p[y])))
        if not S:continue
        sol=seek(len(G),E,sorted(S))
        if sol:
            print(i,G.name,E,sol,flush=True)
            return
    print(i,'end',flush=True)
if __name__=='__main__':
    import multiprocessing
    with multiprocessing.get_context("fork").Pool(6) as p:
        p.map(check,[15,16,17,38,44,14,11,32,31,35,37,41,43,98,105,106,36,42,40,30,34,104],chunksize=1)
