import numpy as np, sys
from opt import *
I=[0,1,2];Jn=[1,2,0]; b=.5
from scipy.optimize import minimize
def ladder(G1,al,de_):
    G2=al*G1+de_; return np.stack([G1,G2-G1,-G2],-1)
def free(J,lk):
    def f(y):
        t=np.exp(y-np.max(y)); t/=t.sum(); m=np.sqrt(t[I]*t[Jn])
        return ginv(J/(np.exp(np.array(lk,float))*m)).sum()
    return min(minimize(f,y0,method='Nelder-Mead',options=dict(maxiter=4000,xatol=1e-9,fatol=1e-10)).fun for y0 in (np.zeros(3),np.array([1.,-1,0])))
def solve(z,al,de_,lk,J0,s=None,K=2,seed=0,Gam=0.,pop=160,it=300):
    """min total dissipation subject to J>=J0. z: response of steps to U. s: response of steps to a second knob (binding), optional"""
    z=np.array(z,float); lk=np.array(lk,float)
    def ev(L,S,ts):  # S (...,K,3) step shifts
        Ws=[];ks=[]
        KK=S.shape[1]
        for k in range(KK):
            st=L+S[:,k]; kp=np.exp(np.clip(lk-b*st,-200,200)); km=np.exp(np.clip(lk+(1-b)*st,-200,200)); ks.append((kp,km,st)); Ws.append(gen(kp,km,I,Jn,3))
        ps,occ,pe=periodic(Ws,[ts[:,k] for k in range(KK)])
        T=ts.sum(1); fl=np.stack([ks[k][0]*occ[k][:,I]-ks[k][1]*occ[k][:,Jn] for k in range(KK)],1)/T[:,None,None]
        Jm=fl.sum(1);J=Jm.mean(1); D=-sum((fl[:,k]*ks[k][2]).sum(1) for k in range(KK))
        ok=(J>1e-250)&(np.abs(Jm-J[:,None]).max(1)<1e-5*np.abs(J))
        return J,D/np.where(ok,J,1),ok
    def pen(J,S,ok): return np.where(ok, S+50*np.maximum(0,np.log(J0/np.maximum(J,1e-250))),1e6)
    def st(X): return ev(ladder(X[:,0],al,de_), X[:,1][:,None,None]*z, np.ones((len(X),1)))
    x,F=de(lambda X:pen(*st(X)),[-60,-80],[60,60],pop=80,it=250,seed=seed)
    if s is None:
        def dy(X):
            U=X[:,1:1+K]; w=np.exp(X[:,1+K:1+2*K]);T=np.exp(X[:,1+2*K]);ts=w/w.sum(1,keepdims=True)*T[:,None]
            return ev(ladder(X[:,0],al,de_),U[...,None]*z,ts)
        def obj(X):
            J,S,ok=dy(X); dU=X[:,1:1+K].max(1)-X[:,1:1+K].min(1)
            return pen(J,S+Gam*dU**2/np.exp(X[:,1+2*K])/np.maximum(J,1e-250),ok)
        lo=[-60]+[-80]*K+[-9]*K+[-8-np.log(J0)]; hi=[60]+[60]*K+[0]*K+[14-np.log(J0)]
        x0=np.concatenate([[x[0]],[x[1]]*K,[0]*K,[-np.log(J0)]])
        x2,F2=de(obj,lo,hi,pop=pop,it=it,seed=seed,x0=x0)
    else:
        s=np.array(s,float)
        def dy(X):
            V=X[:,1:1+K]; U=X[:,1+K]; w=np.exp(X[:,2+K:2+2*K]);T=np.exp(X[:,2+2*K]);ts=w/w.sum(1,keepdims=True)*T[:,None]
            return ev(ladder(X[:,0]*0,al,de_),V[...,None]*s+U[:,None,None]*z,ts)
        lo=[0]+[-60]*K+[-80]+[-9]*K+[-8-np.log(J0)]; hi=[1]+[60]*K+[60]+[0]*K+[14-np.log(J0)]
        x0=np.concatenate([[0],[x[0]]*K,[x[1]],[0]*K,[-np.log(J0)]])
        def obj(X):
            J,S,ok=dy(X); return pen(J,S,ok)
        x2,F2=de(obj,lo,hi,pop=pop,it=it,seed=seed,x0=x0)
    return F,F2,free(J0,lk),x,x2
if __name__=='__main__':
  for z,name in (((1,1,1),'U z111'),((1,1,0),'U z110'),((0,1,5),'U z015')):
    for al,de_ in ((1,15),(1,-15),(0.5,15),(0.5,-15),(2,15),(2,-15)):
      for J0 in (1e-2,1e1):
        F,F2,fr,x,x2=solve(z,al,de_,[0,0,0],J0)
        print(name,al,de_,J0,'line %.2f dyn %.2f free %.2f recovered %.3f'%(F,F2,fr,(F-F2)/max(F-fr,1e-9)),np.round(x,1),np.round(x2,2),flush=True)
