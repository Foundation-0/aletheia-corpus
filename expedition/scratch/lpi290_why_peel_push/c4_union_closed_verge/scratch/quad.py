import sys,time; sys.path.insert(0,'.'); sys.dont_write_bytecode=True
from bridge5_fibre_pricing import *
P=lambda *a,**k: print(*a,flush=True,**k)
half=Fr(1,2)
def rel(L):
    u=0
    for l in L:u|=l
    b=[i for i in range(12) if u>>i&1]; return tuple(sum(1<<j for j,i in enumerate(b) if l>>i&1) for l in L)
def conn(L):
    c=L[0]; 
    for _ in L:
        for l in L:
            if l&c: c|=l
    return all(l&c==l for l in L)
val={}
for k in (1,2,3):
    for L in all_systems(k): val[invariant(L)]=solve_lp(L,max(L).bit_length())['v']
Q=all_systems(4); P('quads',len(Q))
import collections
todo=[]; inh=0; disc=0
for L in Q:
    subs=[val[invariant(rel(L[:i]+L[i+1:]))] for i in range(4)]
    if max(subs)==half: inh+=1
    elif not conn(L): disc+=1
    else: todo.append((L,max(subs)))
P('inherit FC',inh,'disconnected non-inherited',disc,'to solve',len(todo))
for L,ms in todo:
    n=max(L).bit_length(); t=time.time(); 
    if n>8: P('skip',show(L),n); continue
    r=solve_lp(L,n); P(show(L),n,r['v'],float(r['v']),'best sub',ms,'gen',r['generated'],'nodes',r['nodes'],'%.1f'%(time.time()-t),[str(x) for x in r['w']])
