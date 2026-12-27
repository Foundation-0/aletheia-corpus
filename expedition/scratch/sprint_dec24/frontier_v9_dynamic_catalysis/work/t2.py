import numpy as np, sys
from opt import *
# Model1: steps * -> I1 -> I2 -> *, scaling G2=al*G1+de ; z electrons ; equal k (lk=0)
I=[0,1,2];Jn=[1,2,0]; b=.5
def run(z,al,de_,lk,lam,s=None,dyn=True,K=2,seed=0):
    z=np.array(z,float); lk=np.array(lk,float)
    # reference G_rxn at U=0 := 0 ; total diss = -sum flux*step
    def ladder(G1): 
        G2=al*G1+de_; return np.stack([G1,G2-G1,-G2],-1)
    def stat(X):
        G1,U=X[:,0],X[:,1]
        fl,_,_=evalwave(ladder(G1),z,lk,b,U[:,None],np.ones((len(X),1)),I,Jn)
        J=fl[:,0].mean(-1); st=ladder(G1)+z*U[:,None]
        S=-(fl[:,0]*st).sum(-1)/J
        return np.where(J>1e-200,S-lam*np.log(np.maximum(J,1e-300)),1e9),J,S
    x,F=de(lambda X:stat(X)[0],[-60,-120],[60,20],it=300,seed=seed)
    _,Js,Ss=stat(x[None]);
    res=[(Js[0],Ss[0],x)]
    def dy(X):
        G1=X[:,0];U=X[:,1:1+K]; w=np.exp(X[:,1+K:1+2*K]); T=np.exp(X[:,1+2*K]); ts=w/w.sum(1,keepdims=True)*T[:,None]
        fl,_,_=evalwave(ladder(G1),z,lk,b,U,ts,I,Jn)
        Jm=fl.sum(1); J=Jm.mean(-1); st=ladder(G1)[:,None,:]+z*U[...,None]
        S=-(fl*st).sum((1,2))/J
        bad=(J<=1e-200)|(np.abs(Jm-J[:,None]).max(1)>1e-4*np.abs(J))
        return np.where(bad,1e9,S-lam*np.log(np.maximum(J,1e-300))),J,S
    if dyn:
        x0=np.concatenate([[x[0]],[x[1]]*K,[0]*K,[0]])
        x2,F2=de(lambda X:dy(X)[0],[-60]+[-160]*K+[-8]*K+[-8],[60]+[40]*K+[0]*K+[40],pop=250,it=500,seed=seed)
        _,Jd,Sd=dy(x2[None]); res.append((Jd[0],Sd[0],x2))
        res.append((F,F2))
    return res
def free(J,lk):
    # min sum g(J/(k m)) over theta
    from scipy.optimize import minimize
    def f(y):
        t=np.exp(y-np.max(y)); t/=t.sum(); m=np.sqrt(t[I]*t[Jn])
        return ginv(J/(np.exp(np.array(lk,float))*m)).sum()
    return min(minimize(f,y0,method='Nelder-Mead',options=dict(maxiter=4000,xatol=1e-9,fatol=1e-10)).fun for y0 in (np.zeros(3),np.array([1.,-1,0])))
if __name__=='__main__':
  for z,name in (((1,1,1),'z111'),((1,1,0),'z110'),((0,1,5),'z015'),((.5,-.25,-.25),'bind-ish')):
    for al,de_ in ((1,15),(1,-15),(0.5,15),(0.5,-15),(2,15),(2,-15),(.8,0)):
        lam=8.
        r=run(z,al,de_,[0,0,0],lam)
        (Js,Ss,xs),(Jd,Sd,xd),(F,F2)=r
        fs=free(Js,[0,0,0]); fd=free(Jd,[0,0,0])
        print(name,al,de_,'static J %.2e S %.1f free %.1f | dyn J %.2e S %.1f free %.1f | gain(RT at const lam) %.2f'%(Js,Ss,fs,Jd,Sd,fd,F-F2), np.round(xd,2),flush=True)
