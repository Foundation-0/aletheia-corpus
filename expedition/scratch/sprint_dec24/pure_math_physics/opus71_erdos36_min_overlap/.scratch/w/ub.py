import os
for v in("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS"):os.environ[v]="2"
import numpy as np, sys, time
from scipy.optimize import minimize
from numpy.fft import rfft,irfft
def Mall(F):
    N=len(F);L=2*N
    a=rfft(F,L);g=rfft(1-F,L)
    r=irfft(np.conj(a)*g,L)*2/N   # index k: sum F_i G_{i+k}
    return r  # k mod 2N
def fg(F,beta):
    N=len(F);L=2*N;h=2/N
    a=rfft(F,L);g=rfft(1-F,L)
    r=irfft(np.conj(a)*g,L)*h
    m=r.max();w=np.exp(beta*(r-m));s=w.sum();val=m+np.log(s)/beta;w/=s
    W=rfft(w)
    # d/dF_i: sum_k w_k G_{i+k} - sum_k w_k F_{i-k}
    gr=irfft(np.conj(W)*g-W*a,L)[:N]*h
    return val,gr,r,w
def opt(F,betas,it=400):
    N=len(F)
    lam=0
    for b in betas:
        rho=50.
        for _ in range(3):
            def fun(x):
                v,gr,_,_=fg(x,b);c=x.mean()-.5
                return v+lam*c+rho*c*c/2, gr+(lam+rho*c)/N
            r=minimize(fun,F,jac=True,method="L-BFGS-B",bounds=[(0,1)]*N,options=dict(maxiter=it,maxcor=30,ftol=1e-15,gtol=1e-10))
            F=r.x;lam+=rho*(F.mean()-.5)
    return F
def fix(F):
    lo,hi=-1,1
    for _ in range(80):
        m=(lo+hi)/2
        if np.clip(F+m,0,1).mean()>.5:hi=m
        else:lo=m
    return np.clip(F+lo,0,1)
if __name__=="__main__":
    rng=np.random.default_rng(int(sys.argv[1]));best=1
    for t in range(int(sys.argv[2])):
        N=200;x=(np.arange(N)+.5)/N*2-1
        F=np.full(N,.5)
        for j in range(1,7):F+=rng.normal()*.5/j*np.cos(np.pi*j*x)+rng.normal()*.3/j*np.sin(np.pi*j*x)
        F=np.clip(F,0,1)
        F=fix(opt(F,[100,1000,10000,1e5]))
        v=Mall(F).max()
        if v<best:
            best=v;np.save(f"s{sys.argv[1]}.npy",F)
        asym=min(abs(F-F[::-1]).max(),9)
        c=[2*np.mean(F*np.cos(np.pi*j*x)) for j in(1,2,3)];d=[2*np.mean(F*np.sin(np.pi*j*x)) for j in(1,2,3)]
        print(t,round(v,7),round(asym,3),np.round(c,3),np.round(d,3),flush=True)
