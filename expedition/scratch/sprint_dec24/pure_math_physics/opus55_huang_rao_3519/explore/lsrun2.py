import sys
from lsearch import run
k,n,iters,seed=map(int,sys.argv[1:5]); t0=float(sys.argv[5])
(mn,sc,F),D=run(k,n,iters,seed,temp0=t0)
print(k,n,'t0',t0,'seed',seed,'best',mn,'D',D,'ratio %.4f'%(mn/D),'CE' if mn>D else '',flush=True)
if mn>D and F: print(F)
