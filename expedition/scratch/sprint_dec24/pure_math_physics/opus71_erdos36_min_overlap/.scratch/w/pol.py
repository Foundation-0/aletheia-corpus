from bb import *
from scipy.optimize import minimize
class Pol:
    def __init__(s,P,nX=4000,nT=2000):
        s.P=P;s.X=(np.arange(nX)+.5)/nX*4-2;s.dX=4/nX;s.T=(np.arange(nT)+.5)/nT*2-1;s.dT=2/nT
        s.CX=np.cos(np.outer(P.xi,s.X));s.SX=np.sin(np.outer(P.xi,s.X));s.CT=np.cos(np.outer(P.xi,s.T));s.ST=np.sin(np.outer(P.xi,s.T))
        s.isS=np.array([m in P.S for m in P.fr]);s.Si=[P.ix[m] for m in P.S]
    def run(s,C,r,it=300):
        P=s.P;nf=len(P.fr);c=C["c"];Om=P.Om;kT=len(s.T)//2;cS=np.array([c[1+2*j:3+2*j] for j in range(len(P.S))])
        z0=C["z"].copy()
        def unpack(v):
            return v[0],v[1],v[2],v[3:3+nf],v[3+nf:3+2*nf],v[3+2*nf:3+4*nf].reshape(nf,2),v[3+4*nf:]
        def fun(v):
            u0,u1,u2,p,q,z,g=unpack(v);z=z.copy();z[s.Si]=cS
            ps=u0+u1*s.X+u2*s.X**2+p@s.CX+q@s.SX;on=ps>0;I=ps[on].sum()*s.dX
            ca=p*P.s-2*p*z[:,0];sb=-q*P.s-2*p*z[:,1]
            ca[s.Si]+=g[1::2];sb[s.Si]+=g[2::2];e=-2*u1+4*u2*c[0]+g[0]
            Ph=e*s.T+ca@s.CT+sb@s.ST;idx=np.argpartition(Ph,kT)[:kT];lam=Ph[idx].max()
            L=Ph[idx].sum()*s.dT   # = lam - J when mass exact =1
            wl=(p[s.Si]*(r[1::2]**2+r[2::2]**2)).sum()-2*u2*r[0]**2
            sg=np.sqrt(g*g+1e-10)
            K=u0+2/3*u2+(p*(z**2).sum(1)).sum()-2*u2*c[0]**2-g@c-wl-(sg*r).sum()
            V=K+L-Om*I
            a=s.CT[:,idx].sum(1)*s.dT;b=s.ST[:,idx].sum(1)*s.dT;Eb=s.T[idx].sum()*s.dT
            iX=s.X[on]
            dI0=on.sum()*s.dX;dI1=iX.sum()*s.dX;dI2=(iX**2).sum()*s.dX;dIp=s.CX@on*s.dX;dIq=s.SX@on*s.dX
            G=np.zeros_like(v);GI=np.zeros_like(v)
            GI[0]=dI0;GI[1]=dI1;GI[2]=dI2;GI[3:3+nf]=dIp;GI[3+nf:3+2*nf]=dIq
            G[0]=1;G[1]=-2*Eb;G[2]=2/3-2*c[0]**2+4*c[0]*Eb+2*r[0]**2
            gp=(z**2).sum(1)+P.s*a-2*z[:,0]*a-2*z[:,1]*b
            gp[s.Si]-=r[1::2]**2+r[2::2]**2
            G[3:3+nf]=gp;G[3+nf:3+2*nf]=-P.s*b
            gz=np.zeros((nf,2));gz[:,0]=2*p*z[:,0]-2*p*a;gz[:,1]=2*p*z[:,1]-2*p*b;gz[s.Si]=0
            G[3+2*nf:3+4*nf]=gz.ravel()
            gg=np.zeros(P.nd);gg[0]=Eb;gg[1::2]=a[s.Si];gg[2::2]=b[s.Si];G[3+4*nf:]=gg-c-r*g/sg
            G=G-Om*GI
            return -V/I,-(G/I-V/I**2*GI)
        v0=np.r_[C["u0"],C["u1"],C["u2"],C["p"],C["q"],z0.ravel(),C["g"]]
        # scaling
        sc=np.r_[1,.3,.3,np.full(nf,.03),np.full(nf,.03),np.full(2*nf,.3),np.full(P.nd,.03)]
        bd=[(None,None)]*3+[(None,None) if a else (None,-1e-9) for a in s.isS]+[(None,None)]*(3*nf+P.nd)
        bd=[(l/k if l is not None else None,h/k if h is not None else None) for (l,h),k in zip(bd,sc)]
        def f2(y):
            v,g=fun(y*sc);return v*1e3,g*sc*1e3
        R=minimize(f2,v0/sc,jac=True,method="L-BFGS-B",bounds=bd,options=dict(maxiter=it,maxcor=40,ftol=1e-13,gtol=1e-9,maxls=40))
        u0,u1,u2,p,q,z,g=unpack(R.x*sc)
        D=P.finish(dict(u1=u1,u2=u2,p=p,q=q,c=c,g=g,z=z))
        return D,-R.fun/1e3,R.nit
if __name__=="__main__":
    S=[2];Om=.3806
    for K,H,nf,nM in((24,0,120,600),(36,0,120,600),(36,19,160,640),(48,24,200,800)):
        fr=sorted(set(list(range(1,K+1))+[m+.5 for m in range(1,H)]))
        P=Prob(fr,S,nf,nM,Om);pl=Pol(P);c=np.array([0,.3905,0]);d=np.array([1e-4]*3)
        C=P.clean(P.solve(c-d,c+d)[0]);print(K,H,"start",Om+C["V"])
        for it in(200,400,800):
            t=time.time();D,vv,n=pl.run(C,d,it);print("   ",it,n,Om+D["V"],Om+vv,round(time.time()-t,2),flush=True)
