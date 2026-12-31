import os
for v in("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS"):os.environ[v]="1"
import sys,time,glob,numpy as np
from ref import *
seed=int(sys.argv[1]);T=float(sys.argv[2]);sym=int(sys.argv[3]);Ns=[int(a) for a in sys.argv[4].split(",")]
rng=np.random.default_rng(seed);t0=time.time()
def resample(F,N):
    n0=len(F);c=np.r_[0,np.cumsum(F)]/n0
    return np.clip(np.diff(np.interp(np.linspace(0,1,N+1),np.linspace(0,1,n0+1),c))*N,0,1)
pool=[]
for f in glob.glob("h%d_*.npy"%sym):
    F=np.load(f);pool.append((Mall(fix(F)).max(),fix(F)))
for f in glob.glob("g*_%d_*.npy"%sym):
    F=np.load(f);pool.append((Mall(fix(F)).max(),fix(F)))
pool.sort(key=lambda z:z[0]);pool=pool[:6]
best=pool[0][0]
while time.time()-t0<T:
    _,F=pool[int(rng.integers(len(pool)))]
    N=Ns[int(rng.integers(len(Ns)))]
    F=resample(F,N);x=(np.arange(N)+.5)/N*2-1
    amp=10**rng.uniform(-2,-.5)
    if rng.random()<.5:
        # smooth noise at random scale
        fr=rng.integers(1,40);p=sum(rng.normal()*np.cos(np.pi*fr*x*rng.uniform(.8,1.2)+rng.uniform(0,6.3)) for _ in range(3));F=F+amp*p*(1 if rng.random()<.5 else np.exp(-(x-rng.uniform(-1,1))**2/.02))
    else:F=F+amp*rng.normal(size=N)
    if sym:F=(F+F[::-1])/2
    F=fix(np.clip(F,0,1));F=fix(opt(F,[1000,1e4,1e5],150))
    if sym:F=(F+F[::-1])/2
    v=Mall(F).max()
    if v<best+1.2e-4 and N%2==0 or not sym and v<best+1.2e-4:F,v,w,_=slp(F,sym,8,.01)
    if v<pool[-1][0] and all(abs(v-p[0])>1e-8 for p in pool):
        pool.append((v,F));pool.sort(key=lambda z:z[0]);pool=pool[:8]
        if v<best:
            best=v;np.save(f"h{sym}_{seed}.npy",F);print(round(time.time()-t0),N,sym,v,flush=True)
