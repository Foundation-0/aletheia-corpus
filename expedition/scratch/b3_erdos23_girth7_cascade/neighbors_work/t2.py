from lift import *
import time
from threadpoolctl import threadpool_limits
l=Lift(5,4,F4)
for th in (4,8,16):
    with threadpool_limits(th):
        t=time.time();r=run(l,70,rounds=1,verb=False);print(th,r[0],time.time()-t,flush=True)
