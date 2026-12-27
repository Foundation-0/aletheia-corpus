import numpy as np
from lin import *
RT=0.025693
def ginv(x,b=0.5): return 2*np.arcsinh(x/2)   # beta=1/2
def evalwave(Gst, z, lk, b, U, ts, I, Jn):
    """Gst (...,S) step free energies at U=0 (RT units); U (...,K) in RT/F units; ts (...,K). returns J per step mean flux, elec power(RT)"""
    K=U.shape[-1]; Ws=[];ks=[]
    for k in range(K):
        st=Gst+z*U[...,k,None]
        kp=np.exp(np.clip(lk-b*st,-300,300)); km=np.exp(np.clip(lk+(1-b)*st,-300,300))
        ks.append((kp,km,st)); Ws.append(gen(kp,km,I,Jn,max(max(I),max(Jn))+1))
    ps,occ,pe=periodic(Ws,[ts[...,k] for k in range(K)])
    T=ts.sum(-1)
    fl=np.stack([ks[k][0]*occ[k][...,I]-ks[k][1]*occ[k][...,Jn] for k in range(K)],-2)
    return fl/T[...,None,None], ps, occ
def de(fun,lo,hi,pop=200,it=300,seed=0,x0=None):
    rng=np.random.default_rng(seed); lo=np.array(lo,float);hi=np.array(hi,float);d=len(lo)
    X=lo+(hi-lo)*rng.random((pop,d))
    if x0 is not None:
        x0=np.atleast_2d(x0); X[:len(x0)]=x0
    F=fun(X)
    for t in range(it):
        i1,i2=rng.integers(pop,size=(2,pop)); 
        order=np.argsort(F); pb=order[rng.integers(max(2,pop//8),size=pop)]
        Fm=rng.uniform(.3,.9,size=(pop,1))
        V=X+Fm*(X[pb]-X)+Fm*(X[i1]-X[i2])
        cr=rng.random((pop,d))<rng.uniform(.3,1,size=(pop,1)); V=np.where(cr,V,X)
        V=np.where((V<lo)|(V>hi),lo+(hi-lo)*rng.random((pop,d))*1.0,V) if t<it//2 else np.clip(V,lo,hi)
        FV=fun(V); b=FV<F; X[b]=V[b];F[b]=FV[b]
    i=np.argmin(F); return X[i],F[i]
