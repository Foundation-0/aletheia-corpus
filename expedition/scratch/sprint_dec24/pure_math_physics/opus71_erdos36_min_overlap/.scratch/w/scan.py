import os
for v in("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS"):os.environ[v]="1"
import sys,time,numpy as np
from ref import *
seed=int(sys.argv[1]);T=float(sys.argv[2]);lo,hi=int(sys.argv[3]),int(sys.argv[4])
rng=np.random.default_rng(seed);t0=time.time();best={}
while time.time()-t0<T:
    N=int(rng.integers(lo,hi));x=(np.arange(N)+.5)/N*2-1
    sym=rng.random()<.35
    F=.5+.38*np.cos(np.pi*x)-.046*np.cos(2*np.pi*x)+.128*np.cos(3*np.pi*x)+rng.normal(size=N)*.15
    if sym:F=(F+F[::-1])/2
    F=fix(np.clip(F,0,1))
    F=fix(opt(F,[300,3000,3e4],120))
    if sym:F=(F+F[::-1])/2
    if sym and N%2: 
        v=Mall(F).max()
    elif Mall(F).max()<.3816 or sym:
        F,v,w,_=slp(F,sym,4,.02)
    else: v=Mall(F).max()
    k=(N,sym)
    if v<best.get(k,1):best[k]=v;np.save(f"g{N}_{int(sym)}_{seed}.npy",F)
for k,v in sorted(best.items(),key=lambda z:z[1])[:12]:print(round(v,7),k,flush=True)
