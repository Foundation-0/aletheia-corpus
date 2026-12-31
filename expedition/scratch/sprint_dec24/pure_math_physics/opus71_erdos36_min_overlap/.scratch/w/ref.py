import os
for v in("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS"):os.environ[v]="1"
import sys,time,numpy as np
from scipy.optimize import linprog
from ub import *
def slp(F,sym=False,T=50,delta=.02,margin=2e-4,verbose=False):
    N=len(F);h=2/N;t0=time.time()
    idx=np.arange(N)
    best=Mall(F).max();w=None
    while time.time()-t0<T and delta>1e-9:
        r=Mall(F);m=r.max()
        act=np.where(r>m-max(margin,3*delta*.05))[0]
        if sym:act=act[act<=N]
        G=1-F
        A=np.zeros((len(act),N))
        for a,k in enumerate(act):
            ks=k if k<N else k-2*N
            i=idx+ks;ok=(i>=0)&(i<N);A[a,ok]+=G[i[ok]]
            i=idx-ks;ok=(i>=0)&(i<N);A[a,ok]-=F[i[ok]]
        A*=h
        n=N
        if sym:
            A=A[:,:N//2]+A[:,:N//2-1:-1];n=N//2
        c=np.r_[np.zeros(n),1]
        x=F[:n]
        res=linprog(c,A_ub=np.c_[A,-np.ones(len(act))],b_ub=-r[act],A_eq=np.r_[np.ones(n),0][None],b_eq=[0],
            bounds=[(max(-delta,-a),min(delta,1-a)) for a in x]+[(None,None)],method="highs")
        if res.status!=0:delta/=2;continue
        d=res.x[:n]
        if sym:d=np.r_[d,d[::-1]]
        F2=np.clip(F+d,0,1);v=Mall(F2).max()
        if v<best-1e-14:
            pred=m-res.fun;gain=best-v
            F=F2;best=v;w=(act,-res.ineqlin.marginals)
            if gain>.5*pred:delta*=1.6
        else:delta/=3
    return F,best,w,delta
if __name__=="__main__":
    src,N,sym,out,T=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),sys.argv[4],float(sys.argv[5])
    F=np.load(src);n0=len(F)
    # exact-average resample
    c=np.r_[0,np.cumsum(F)]/n0
    e=np.interp(np.linspace(0,1,N+1),np.linspace(0,1,n0+1),c);F=np.clip(np.diff(e)*N,0,1)
    if sym:
        F=(F+F[::-1])/2
    F=fix(F)
    F=fix(opt(F,[3000,3e4,3e5],300)); 
    if sym:F=(F+F[::-1])/2
    v0=Mall(F).max()
    F,b,w,dl=slp(F,bool(sym),T)
    np.save(out,F);
    if w: np.savez(out+"_w",act=w[0],w=w[1])
    print(src,N,sym,"smooth",v0,"slp",b,"delta",dl,flush=True)
