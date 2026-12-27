from four import *
import four
def singleNL(X,o,C,K,kT=0.,wHH=0.,wHA=0.):
    if K==1:U,ts=X[:,1:2],np.ones((len(X),1))
    else:U,ts=split(X,1,K)
    G=X[:,0];L=lad(o,G);GH=o.ah*G+o.dh;g=np.concatenate([L,(-2*GH)[:,None]],1)/RT
    w=np.zeros((4,4));w[3,3]=wHH;w[3,1]=w[1,3]=w[3,2]=w[2,3]=wHA
    fl,y,bad=nls([[i,-1] for i in I]+[[3,3]],[[j,-1] for j in Jn]+[[0,0]],np.r_[o.z,0],np.r_[o.b,.5],np.r_[o.lk,np.log(max(kT,1e-30))],w/RT,g,U/RT,ts,[0],np.ones((len(X),1)))
    Jp=fl[...,2].sum(1);m=fl.sum(1);viol=np.maximum(np.abs(m[:,0]-m[:,2]),np.abs(m[:,1]-m[:,2]))/np.maximum(np.abs(Jp),1e-300);hb=np.abs(m[:,3]-m[:,4]-2*m[:,5])/np.maximum(np.abs(m[:,3]),1e-300);h=fl[...,4]+fl[...,5];hp=np.maximum(h,0).sum(1);hc=np.maximum(-h,0).sum(1);i=(fl[...,:5]*o.z).sum(-1);P=(i*(1.229-U)).sum(1)+hc*2*1.229;cap=0*Jp
    if K>1:cap=.5*C*1e-6/eN*((U-np.roll(U,1,1))**2).sum(1)/ts.sum(1)
    use=o.n*(1.229-o.E)*Jp;Pt=P+cap;eta=np.where(Pt>0,use/Pt,-1.);diss=P-use-hp*2*1.229;eta=np.where((eta>1)|(Jp<1e-9)|(viol>1e-3)|(hb>1e-3)|(diss<0),-1,eta);return Jp,o.n*Jp/(o.n*np.abs(Jp)+2*hp+1e-300),eta,cap
base=dict(k=[1e3,1e2,1e3,1e3,10],s=(1.3,.6,.6,.1),C=20.,nl={})
def V(**kw):
    d={**base,**kw};return d
def kk(i,v):
    a=list(base['k']);a[i]=v;return a
CASES={'base':V(),'C60':V(C=60.),'C20_sites3e14':V(C=100.),'kHey1':V(k=kk(4,1.)),'kHey100':V(k=kk(4,100.)),'kHey1000':V(k=kk(4,1000.)),
 'kVol100':V(k=kk(3,100.)),'kVol1e4':V(k=kk(3,1e4)),'kN2_10':V(k=kk(0,10.)),'kN2_1e5':V(k=kk(0,1e5)),'k2_10':V(k=kk(1,10.)),'k3_10':V(k=kk(2,10.)),
 'alpha1':V(s=(1.0,.6,.6,.1)),'delta0.9':V(s=(1.3,.9,.6,.1)),'H_weak':V(s=(1.3,.6,.6,.4)),'H_strong':V(s=(1.3,.6,.6,-.2)),
 'Tafel1':V(nl=dict(kT=1.)),'Tafel100':V(nl=dict(kT=1e2)),'Tafel1e4':V(nl=dict(kT=1e4)),'Frumkin':V(nl=dict(wHH=.2,wHA=.1))}
def solve_case(name,eta,tmax,seed=0):
    c=CASES[name];o=setN(c['k'],*c['s']);nl=c['nl'];C=c['C']
    f=(lambda K:(lambda X:singleNL(X,o,C,K,**nl))) if nl else (lambda K:(lambda X:single(X,o,C,K)))
    xs,_=defeas(ob(f(1),eta),[-1.5,-1.5],[1.5,.3],100,250,seed,tmax=tmax*.2);rs=[float(v[0]) for v in f(1)(xs[None])]
    x0=np.array([np.r_[xs[0],xs[1],xs[1],0,0,-3],[-0.375,0.072,-0.29,-2.87,-4.086,-3.72],[-0.421,0.058,-0.197,-3.826,-4.935,-2.2]])
    xd,_=defeas(ob(f(2),eta),[-1.5]+Ub[0]+[-10]*2+[-11],[1.5]+Ub[1]+[0]*2+[6],140,2000,seed,x0=x0,tmax=tmax*.8);rd=[float(v[0]) for v in f(2)(xd[None])]
    return rs,rd,xs,xd
if __name__=='__main__':
    p=int(sys.argv[1]);names=list(CASES)[p::4]
    for nm in names:
        rs,rd,xs,xd=solve_case(nm,.5,48/len(names));print('%-14s stat %.3g FE %.2f | pulsed %.3g FE %.2f eta %.3f cap %.2g | x%.3g'%(nm,rs[0],rs[1],rd[0],rd[1],rd[2],rd[3],rd[0]/rs[0]),np.round(xs,3),np.round(xd,2),'f=%.3g'%np.exp(-xd[-1]),flush=True)
