import sys
from lsearch import run
k,n,iters=map(int,sys.argv[1:4])
for t0 in [1.0,5.0,15.0]:
    for s in range(3):
        (mn,sc,F),D=run(k,n,iters,s,temp0=t0)
        print(k,n,'t0',t0,'seed',s,mn,D,'CE' if mn>D else '',flush=True)
