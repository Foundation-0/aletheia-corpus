import numpy as np
# linear cyclic network: states 0..n-1 ; steps list (i,j)
def phi(A,b): return np.exp(b*A)-np.exp(-(1-b)*A)
def gen(kp,km,I,J,n):
    # kp,km shape (...,S); returns W (...,n,n) columns = from
    W=np.zeros(kp.shape[:-1]+(n,n))
    for s,(i,j) in enumerate(zip(I,J)):
        W[...,j,i]+=kp[...,s]; W[...,i,i]-=kp[...,s]
        W[...,i,j]+=km[...,s]; W[...,j,j]-=km[...,s]
    return W
def expint(W,t):
    """E=exp(Wt), S=int_0^t exp(Wu)du, componentwise nonnegative scaling and squaring"""
    n=W.shape[-1]; I=np.eye(n)
    q=np.max(-np.diagonal(W,axis1=-2,axis2=-1),axis=-1)
    qt=q*t
    s=np.maximum(0,np.ceil(np.log2(np.maximum(qt,1e-300)/0.25))).astype(int)
    h=t/2.0**s
    B=(W+q[...,None,None]*I)*h[...,None,None]  # >=0
    qh=(q*h)[...,None,None]
    # exp(Wh)=e^{-qh} sum B^k/k!  ; S = int_0^h
    T=np.broadcast_to(I,W.shape).copy(); E=T.copy()
    for k in range(1,14):
        T=T@B/k; E=E+T
    E=E*np.exp(-qh)
    # S via Gauss-Legendre of exp(W u) small h: series integral of W powers (|Wh|<=.5)
    Wh=W*h[...,None,None]; T=np.broadcast_to(I,W.shape).copy(); S=T.copy()
    for k in range(1,16):
        T=T@Wh/(k+1); S=S+T
    S=S*h[...,None,None]
    m=s.max() if s.size else 0
    for it in range(m):
        act=(it<s)[...,None,None]
        S2=S+E@S; E2=E@E
        E2=E2/E2.sum(axis=-2,keepdims=True)
        S=np.where(act,S2,S);E=np.where(act,E2,E)
    return E,S
def periodic(Ws,ts):
    """Ws list of (...,n,n), ts list of (...,) ; returns starts p_k and mean occupations per phase"""
    n=Ws[0].shape[-1]
    ES=[expint(W,t) for W,t in zip(Ws,ts)]
    M=ES[0][0]
    for E,S in ES[1:]: M=E@M
    # stationary vector of stochastic M by GTH
    p=gth(M)
    out=[];ps=[]
    for E,S in ES:
        ps.append(p); out.append((S@p[...,None])[...,0]); p=(E@p[...,None])[...,0]
    return ps,out,p
def gth(M):
    A=np.swapaxes(M,-1,-2).copy(); n=A.shape[-1]
    for k in range(n-1,0,-1):
        s=A[...,k,:k].sum(-1)
        A[...,:k,k]/=s[...,None]
        A[...,:k,:k]+=A[...,:k,k,None]*A[...,k,None,:k]
    p=np.zeros(A.shape[:-1]); p[...,0]=1
    for k in range(1,n):
        p[...,k]=(p[...,:k]*A[...,:k,k]).sum(-1)
    return p/p.sum(-1,keepdims=True)
