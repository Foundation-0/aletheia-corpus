import os
for v in("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS"):os.environ[v]="1"
import sys,time,glob,numpy as np
from ub import *
seed=int(sys.argv[1]);T=float(sys.argv[2]);N=int(sys.argv[3]);seeds=sys.argv[4:]
rng=np.random.default_rng(seed);t0=time.time();B=1e5
def resample(F,N):
    n0=len(F);c=np.r_[0,np.cumsum(F)]/n0
    return np.clip(np.diff(np.interp(np.linspace(0,1,N+1),np.linspace(0,1,n0+1),c))*N,0,1)
def al(F,b,it,k=2):
    lam=0;rho=30.
    for _ in range(k):
        def fun(x):
            v,gr,_,_=fg(x,b);c=x.mean()-.5
            return v+lam*c+rho*c*c/2, gr+(lam+rho*c)/N
        r=minimize(fun,F,jac=True,method="L-BFGS-B",bounds=[(0,1)]*N,options=dict(maxiter=it,maxcor=20,ftol=1e-13,gtol=1e-9))
        F=r.x;lam+=rho*(F.mean()-.5)
    return F
def sc(F):return fg(fix(F),B)[0]
pool=[]
for f in seeds:
    F=resample(np.load(f),N);F=fix(al(F,B,400));pool.append((sc(F),F))
pool.sort(key=lambda z:z[0]);best=pool[0][0];n=0;print("init",[round(p[0],7) for p in pool[:6]],flush=True)
x=(np.arange(N)+.5)/N*2-1
while time.time()-t0<T:
    n+=1
    F0=pool[min(int(rng.exponential(2.5)),len(pool)-1)][1]
    k=rng.integers(5);amp=10**rng.uniform(-2.,-.4)
    if k==0:F=F0+amp*np.convolve(rng.normal(size=N),np.ones(3)/3,"same")
    elif k==1:
        fr=rng.uniform(1,40);F=F0+amp*np.cos(np.pi*fr*x+rng.uniform(0,6.3))
    elif k==2:
        c=rng.uniform(-1,1);w=10**rng.uniform(-1.7,-.5);F=F0+amp*2*rng.normal()*np.exp(-((x-c)/w)**2)*np.cos(rng.uniform(0,60)*(x-c)+rng.uniform(0,6.3))
    elif k==3: # warp
        a=rng.normal()*.02*amp*5;u=np.clip(x+a*np.sin(np.pi*x*rng.integers(1,4))+rng.normal()*.002,-1,1);F=np.interp(u,x,F0)
    else: # crossover halves
        G=pool[int(rng.integers(len(pool)))][1];c=rng.uniform(-.7,.7);s=1/(1+np.exp(-(x-c)/.03));F=F0*(1-s)+s*(G if rng.random()<.5 else G[::-1])
    F=fix(np.clip(F,0,1));F=al(F,2e3,40,1);F=fix(F);F=al(F,2e4,80,1);F=al(fix(F),B,150,2);F=fix(F);v=sc(F)
    if v<pool[0][0]+1.5e-5: F=fix(al(F,B,600,2));v=sc(F)
    if v<pool[-1][0] or len(pool)<14:
        if all(abs(v-p[0])>3e-8 for p in pool):
            pool.append((v,F));pool.sort(key=lambda z:z[0]);pool=pool[:14]
        if v<best-1e-8:
            best=v;np.save(f"H{seed}.npy",F);print(round(time.time()-t0),n,k,"smooth",round(v,8),"max",round(Mall(F).max(),8),flush=True)
print("end",n,flush=True)
