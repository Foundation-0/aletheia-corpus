"""Stage I of the conventional two-stage baseline: coil-free vacuum QA (Landreman-Paul style) with the SAME A, iota, well."""
from lab import *
from multiprocessing import Pool
TIK=3e-4
def go(a):
    tag,M,N,off,np_,nt,well,A=a; t0=time.time(); nfp=2
    an=nae1([1,.173,.0168,.00101],[0,-.159,-.0165,-.000985],2,.632); fn=surffun(an,1/A)
    base=surffun(an,1e-9)
    ph=np.pi/nfp*(np.arange(np_)+.5)/np_; th=2*pi*np.arange(nt)/nt; PH,TH=[v.ravel() for v in np.meshgrid(ph,th,indexing='ij')]
    s=fn(PH,TH); c=base(PH,TH); u=s-c; pts=s+off*u/np.linalg.norm(u,axis=1)[:,None]
    sf=[Surf(nfp,M,N),Surf(nfp,max(3,M-2),N)]
    xs=[np.concatenate([[an['iota']],f.fit(surffun(an,r))]) for f,r in zip(sf,(1/A,1/A/2))]
    p=Problem(nfp,[TF(),Mono(pts)],sf,dict(vols=[2*pi**2/A**2,2*pi**2/A**2/4],well=well,wQS=3.,wB=30.,dcs=0.))
    x=np.concatenate([[1.],[0.],np.zeros(len(pts))]+xs); m=np.ones(p.n,bool); m[0]=m[1]=False
    # tiny Tikhonov on sources through closure
    base_res=p.residual
    def res(x,jac=True):
        o=base_res(x,jac); r,J=o if jac else (o,None); q=x[2:2+len(pts)]*TIK
        r=np.append(r,q)
        if not jac: return r
        T=np.zeros((len(q),p.n)); T[np.arange(len(q)),2+np.arange(len(q))]=TIK; return r,np.vstack([J,T])
    p.residual=res
    x,f=p.lm(x,2000,mask=m,verbose=int(sys.argv[1]) if len(sys.argv)>1 else 0,tmax=40,tol=1e-6)
    pickle.dump(dict(M=M,N=N,x=x,pts=pts,o=p.o,A=A,isf=p.isf),open('PL_%s.pkl'%tag,'wb')); return tag+' f=%.2e '%f+p.fmt(p.info)+' |q|=%.2f %.0fs'%(abs(x[2:2+len(pts)]).max(),time.time()-t0)
JOBS=[('c6',6,6,.4,8,12,.003,6.),('b7',7,7,.35,10,14,.003,6.),('c7',7,7,.4,9,14,.003,6.)]
if __name__=='__main__':
    with Pool(3) as P:
        for r in P.imap_unordered(go,JOBS): print(r,flush=True)
