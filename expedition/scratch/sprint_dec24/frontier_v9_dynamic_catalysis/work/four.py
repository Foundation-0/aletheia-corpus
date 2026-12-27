import sys,time,json
from nlpy import *; from base import *
O=setN([1e3,1e2,1e3,1e3,10],1.3,.6,.6,.1); KSP=1e6
def score(o,U,fl,ts,C,nb):
    # fl (B,K,S) mean flux per phase
    Jpk=sum(fl[...,5*b+2] for b in range(nb));h=sum(fl[...,5*b+4] for b in range(nb));Jp=Jpk.sum(1)
    hp=np.maximum(h,0).sum(1);hc=np.maximum(-h,0).sum(1);z=np.concatenate([o.z]*nb+[[0]]*(fl.shape[-1]-5*nb));i=(fl*z).sum(-1)
    P=(i*(1.229-U)).sum(1)+hc*2*1.229;cap=0
    if U.shape[1]>1:cap=.5*C*1e-6/eN*((U-np.roll(U,1,1))**2).sum(1)/ts.sum(1)
    use=o.n*(1.229-o.E)*Jp;Pt=P+cap;eta=np.where(Pt>0,use/Pt,-1.);eta=np.where((eta>1)|(Jp<1e-9),-1,eta)
    return Jp,o.n*Jp/(o.n*np.abs(Jp)+2*hp+1e-300),eta,cap+0*Jp
def split(X,off,K):
    U=X[:,off:off+K];w=np.exp(X[:,off+K:off+2*K]);T=np.exp(X[:,off+2*K]);return U,w/w.sum(1,keepdims=True)*T[:,None]
def single(X,o=O,C=20.,K=2):
    if K==1:U,ts=X[:,1:2],np.ones((len(X),1))
    else:U,ts=split(X,1,K)
    fl,_=ev(I,Jn,4,(lad(o,X[:,0])[:,None,:]+U[...,None]*o.z)/RT,o.lk,o.b,ts);return score(o,U,fl,ts,C,1)
ra=[[i,-1] for i in I]+[[i+4,-1] for i in I]+[[2,4]];pr=[[j,-1] for j in Jn]+[[j+4,-1] for j in Jn]+[[0,6]]
def dual(X,o=O,C=20.,K=2,ksp=KSP):
    GA,GB,x=X[:,0],X[:,1],X[:,2]
    if K==1:U,ts=X[:,3:4],np.ones((len(X),1))
    else:U,ts=split(X,3,K)
    g=np.concatenate([lad(o,GA),lad(o,GB),(o.al*(GB-GA))[:,None]],1)/RT
    fl,y,bad=nls(ra,pr,np.r_[o.z,o.z,0],np.r_[o.b,o.b,.5],np.r_[o.lk,o.lk,np.log(ksp)],np.zeros((8,8)),g,U/RT,ts,[0,4],np.stack([x,1-x],1));return score(o,U,fl,ts,C,2)
def ob(sc,eta):
    def f(X):
        with np.errstate(all='ignore'):
            J,FE,e,c=sc(X);return -np.log(np.maximum(J,1e-12)),np.where(np.isfinite(e),np.maximum(0,eta-e)+(J<1e-9),9.)
    return f
Ub=([-1.6]*2,[.5]*2)
def go(kind,eta,tmax,seed=0,o=O,C=20.):
    if kind=='s1':x,F=defeas(ob(lambda X:single(X,o,C,1),eta),[-1.5,-1.5],[1.5,.3],120,300,seed,tmax=tmax);r=single(x[None],o,C,1)
    if kind=='d1':
        xs=go('s1',eta,tmax/8,seed,o,C)[0];x,F=defeas(ob(lambda X:single(X,o,C,2),eta),[-1.5]+Ub[0]+[-10]*2+[-10],[1.5]+Ub[1]+[0]*2+[6],200,1500,seed,x0=np.r_[xs[0],xs[1],xs[1],0,0,-3],tmax=tmax*7/8);r=single(x[None],o,C,2)
    if kind=='s2':x,F=defeas(ob(lambda X:dual(X,o,C,1),eta),[-1.5,-1.5,.01,-1.5],[1.5,1.5,.99,.3],120,600,seed,tmax=tmax);r=dual(x[None],o,C,1)
    if kind=='d2':
        xs=go('d1',eta,tmax/4,seed,o,C)[0];x,F=defeas(ob(lambda X:dual(X,o,C,2),eta),[-1.5,-1.5,.01]+Ub[0]+[-10]*2+[-10],[1.5,1.5,.99]+Ub[1]+[0]*2+[6],100,3000,seed,x0=np.r_[xs[0],xs[0]+.02,.5,xs[1:]],tmax=tmax*3/4);r=dual(x[None],o,C,2)
    return x,[float(v[0]) for v in r]
if __name__=='__main__':
    kind=sys.argv[1];etas=[float(v) for v in sys.argv[2].split(',')];sd=int(sys.argv[3]);tm=float(sys.argv[4])
    for eta in etas:
        x,r=go(kind,eta,tm/len(etas),sd);print(kind,eta,'TOF %.4g FE %.3f eta %.3f cap %.3g'%tuple(r),np.round(x,3),flush=True)
