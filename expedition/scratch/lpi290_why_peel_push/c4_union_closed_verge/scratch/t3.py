import sys,time; sys.path.insert(0,'.'); sys.dont_write_bytecode=True
from bridge5_fibre_pricing import *
P=lambda *a,**k: print(*a,flush=True,**k)
def size(t): return 1+size(t[2])+size(t[3]) if t[0]==1 else 1
for k in (2,3):
    for L in all_systems(k):
        n=max(L).bit_length()
        if n>7: continue
        r=solve_lp(L,n); t=time.time(); c=r['oracle'].certificate(r['w'],r['v']); P(show(L),r['v'],size(c),'%.2f'%(time.time()-t))
