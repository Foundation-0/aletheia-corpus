from lift2 import *
from threadpoolctl import threadpool_limits
# sanity: reproduce known thresholds without labels; k=3 (49), 4c5p k=5 at 90
with threadpool_limits(6):
    l=Lift(5,3,forb(3))
    for fi in (48.9,49.1):r=run(l,1/fi,verb=False);print(fi,r['t'],r['it'])
    l=Lift(5,4,forb(5,4))
    for fi in (89,89.5,90):
        t0=time.time();r=run(l,1/fi,verb=False);print(fi,r['t'],len(r['cuts']),'%.1fs'%(time.time()-t0),flush=True)
