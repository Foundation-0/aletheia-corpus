import numpy as np, ctypes, os
from numpy.ctypeslib import ndpointer as P
L=ctypes.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)),'liblin.so'))
def ev(I,J,n,st,lk,b,ts):
    """st (N,K,S) step free energies/RT, ts (N,K): returns fl(N,K,S) time averaged, occ"""
    N,K,S=st.shape; I=np.array(I,np.int32);J=np.array(J,np.int32)
    kp=np.exp(np.clip(lk-b*st,-250,250)).copy(); km=np.exp(np.clip(lk+(1-b)*st,-250,250)).copy()
    ts=np.ascontiguousarray(ts,float); fl=np.empty((N,K,S));occ=np.empty((N,K,n))
    q=lambda x:x.ctypes.data_as(ctypes.c_void_p)
    L.evalb(N,n,K,S,q(I),q(J),q(kp),q(km),q(ts),q(fl),q(occ))
    return fl,occ
def de(fun,lo,hi,pop=200,it=300,seed=0,x0=None):
    rng=np.random.default_rng(seed); lo=np.array(lo,float);hi=np.array(hi,float);d=len(lo)
    X=lo+(hi-lo)*rng.random((pop,d))
    if x0 is not None: x0=np.atleast_2d(x0); X[:len(x0)]=x0
    F=fun(X)
    for t in range(it):
        i1,i2=rng.integers(pop,size=(2,pop)); order=np.argsort(F); pb=order[rng.integers(max(2,pop//8),size=pop)]
        Fm=rng.uniform(.3,.95,size=(pop,1)); V=X+Fm*(X[pb]-X)+Fm*(X[i1]-X[i2])
        cr=rng.random((pop,d))<rng.uniform(.3,1,size=(pop,1)); V=np.where(cr,V,X)
        out=(V<lo)|(V>hi); V=np.where(out,(X+np.clip(V,lo,hi))/2,V)
        FV=fun(V); b=FV<F; X[b]=V[b];F[b]=FV[b]
    i=np.argmin(F); return X[i],F[i]
