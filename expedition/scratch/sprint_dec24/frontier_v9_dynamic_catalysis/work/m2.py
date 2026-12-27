import sys,time
from fast import *
RT=0.0256926; I=[0,1,2,0,3];Jn=[1,2,0,3,0]
class Net: pass
def mk(kind):
    o=Net()
    if kind=='C': # CO2 -> CO like
        o.z=np.array([1,1,0,1,1.]);o.lk=np.log([10,10,1e4,10,10]);o.b=np.array([.5,.5,1,.5,.5]);o.n=2;o.E=-0.11
        o.al,o.de,o.ah,o.dh=1.3,-0.5,0.6,0.1
    else:
        o.z=np.array([0,1,5,1,1.]);o.lk=np.log([1e3,10,10,10,10]);o.b=np.array([0,.5,.1,.5,.5]);o.n=6;o.E=0.056
        o.al,o.de,o.ah,o.dh=1.2,0.9,0.7,-0.3
    return o
def lad(o,G):
    G2=o.al*G+o.de;GH=o.ah*G+o.dh
    return np.stack([G,G2-G,-o.n*o.E-G2,GH,-GH],-1)
eN=1.602e-19*1.5e15
def met(o,U,fl,f,Cdl,hard=1.0):
    Jp=fl[...,2].sum(1);Jh=np.maximum(fl[...,4],0).sum(1);Jc=np.maximum(-fl[...,4],0).sum(1); i=(fl*o.z).sum(-1); P=(i*(1.229-U)).sum(1)+Jc*2*1.229
    dU=U.max(1)-U.min(1); cap=hard*Cdl*1e-6*dU**2/eN*f*(U.shape[1]>1)
    use=Jp*o.n*(1.229-o.E); FE=o.n*Jp/(o.n*np.abs(Jp)+2*np.maximum(Jh,0)+1e-300)
    P=np.where(P+cap>0,P,np.inf)
    return Jp,FE,use/(P+cap),cap,Jh,P
def run(o,mode,J0,Cdl,K,par=0.,seeds=(0,1),pop=300,it=600):
    """mode eta: max eta_G at TOF>=J0 ; FE: max FE at TOF>=J0, eta>=par ; TOF: max TOF at eta>=par"""
    def obj(m):
        Jp,FE,eta,*_=m; ok=(Jp>1e-30)&np.isfinite(eta)&(eta>0)
        lj=np.log(np.maximum(Jp,1e-30))
        if mode=='eta': v=-eta+0.5*np.maximum(0,np.log(J0)-lj)
        elif mode=='FE': v=-FE+0.5*np.maximum(0,np.log(J0)-lj)+20*np.maximum(0,par-eta)
        else: v=-lj+300*np.maximum(0,par-eta)
        return np.where(ok,v,1e6)
    def S(X):
        U=X[:,1:2]; st=(lad(o,X[:,0])+U*o.z)[:,None,:]/RT; fl,_=ev(I,Jn,4,st,o.lk,o.b,np.ones((len(X),1)));return met(o,U,fl,0,0)
    xs,Fs=de(lambda X:obj(S(X)),[-3,-3],[3,.3],pop=100,it=300)
    def D(X):
        U=X[:,1:K+1];w=np.exp(X[:,K+1:2*K+1]);T=np.exp(X[:,2*K+1]);ts=w/w.sum(1,keepdims=True)*T[:,None]
        st=(lad(o,X[:,0])[:,None,:]+U[...,None]*o.z)/RT; fl,_=ev(I,Jn,4,st,o.lk,o.b,ts);return met(o,U,fl,1/T,Cdl)
    B=(1e9,None)
    for sd in seeds:
        x0=np.concatenate([[xs[0]],[xs[1]]*K,[0]*K,[0]]) if sd%2 else None
        r=de(lambda X:obj(D(X)),[-3]+[-3]*K+[-12]*K+[-14],[3]+[1.]*K+[0]*K+[6],pop=pop,it=it,seed=sd,x0=x0)
        if r[1]<B[0]:B=(r[1],r[0])
    return S(xs[None]),xs,D(B[1][None]),B[1]
if __name__=='__main__':
    part=int(sys.argv[1]);t=time.time()
    cs=[(k,'eta',J,C,0) for k in 'CN' for J in (1e-3,1e-1,1) for C in (0,20)]+[(k,'TOF',0,C,e) for k in 'CN' for C in (0,20) for e in (.4,.6)]+[(k,'FE',J,20,0.3) for k in 'CN' for J in (1e-2,1.)]
    for k,mode,J,C,par in cs[part::4]:
        o=mk(k); s,xs,d,xd=run(o,mode,J,C,2,par=par)
        print(k,mode,J,C,par,'STAT J %.3g FE %.3f eta %.3f |'%tuple(v[0] for v in s[:3]),'DYN J %.3g FE %.3f eta %.3f cap %.2g|'%tuple(v[0] for v in d[:4]),np.round(xs,3),np.round(xd,3),'f=%.3g'%np.exp(-xd[-1]),flush=True)
    print('t',time.time()-t)
