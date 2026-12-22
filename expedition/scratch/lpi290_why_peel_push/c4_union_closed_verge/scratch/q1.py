import sys,time; sys.path.insert(0,'.'); sys.dont_write_bytecode=True
from bridge5_fibre_pricing import *
half=Fr(1,2)
def rel(L):
    u=0
    for l in L:u|=l
    b=[i for i in range(12) if u>>i&1]; return tuple(sum(1<<j for j,i in enumerate(b) if l>>i&1) for l in L)
def conn(L):
    c=L[0]
    for _ in L:
        for l in L:
            if l&c: c|=l
    return all(l&c==l for l in L)
# known values of non-FC triples: every other triple is 1/2
bad={invariant(tuple(parse(t))) for t in ('123,234,456','123,234,567','123,456,367','123,456,678','123,456,789')}
todo=[L for L in all_systems(4) if conn(L) and all(invariant(rel(L[:i]+L[i+1:])) in bad for i in range(4))]
if len(sys.argv)<2: print(len(todo)); sys.exit()
L=todo[int(sys.argv[1])]; n=max(L).bit_length(); t=time.time()
r=solve_lp(L,n,log=lambda s: print(show(L),s,'%.1f'%(time.time()-t),flush=True))
print('RESULT',show(L),n,r['v'],'gen',r['generated'],'nodes',r['nodes'],'%.1f'%(time.time()-t),[str(x) for x in r['w']],flush=True)
