import numpy as np, ctypes, os
from fast import ev
LL=ctypes.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)),'libnl.so'))
q=lambda x:x.ctypes.data_as(ctypes.c_void_p)
def nls(ra,pr,z,b,lk,w,g0,U,ts,sfirst,tot,tol=1e-3):
    B,K=U.shape;n=w.shape[0];s=len(z);A=lambda x,t=float:np.ascontiguousarray(x,t)
    fl=np.empty((B,K,s));y=np.empty((B,n));a=[A(ra,np.int32),A(pr,np.int32),A(z),A(b),A(lk),A(w),A(g0),A(U),A(ts),A(sfirst,np.int32),A(tot)]
    bad=LL.solve(B,n,s,q(a[0]),q(a[1]),q(a[2]),q(a[3]),q(a[4]),q(a[5]),q(a[6]),K,q(a[7]),q(a[8]),len(sfirst),q(a[9]),q(a[10]),ctypes.c_double(tol),q(fl),q(y));return fl,y,bad
def defeas(fun,lo,hi,pop,it,seed=0,x0=None,tmax=1e9):
    """DE with feasibility-first ranking. fun returns (objective to minimise, violation>=0)"""
    import time;t0=time.time();rng=np.random.default_rng(seed);lo=np.array(lo,float);hi=np.array(hi,float);d=len(lo)
    X=lo+(hi-lo)*rng.random((pop,d))
    if x0 is not None:x0=np.atleast_2d(x0);X[:len(x0)]=x0
    sc=lambda X:(lambda f,v:np.where(np.isfinite(f)&np.isfinite(v),np.where(v>0,1e4+v,f),1e9))(*fun(X))
    F=sc(X)
    for t in range(it):
        if time.time()-t0>tmax:break
        i1,i2=rng.integers(pop,size=(2,pop));pb=np.argsort(F)[rng.integers(max(2,pop//8),size=pop)]
        Fm=rng.uniform(.3,.95,size=(pop,1));V=X+Fm*(X[pb]-X)+Fm*(X[i1]-X[i2]);cr=rng.random((pop,d))<rng.uniform(.3,1,size=(pop,1));V=np.where(cr,V,X)
        V=np.where((V<lo)|(V>hi),(X+np.clip(V,lo,hi))/2,V);FV=sc(V);b=FV<F;X[b]=V[b];F[b]=FV[b]
    i=np.argmin(F);return X[i],F[i]
