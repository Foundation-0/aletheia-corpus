import sys; sys.path.insert(0,'.')
from opt import *; from nae1 import *
PY=1
nfp=2
# orientation test
c=circ_init(4,nfp,3,64); pr=Problem(nfp,[a for a,_ in c],[],{})
g=[a.geo(p[1:]) for a,p in c]; print('B at (1,0,0):',pr.field(np.array([[1.,0,0],[0.7,0.7,0]]),g,[p[0] for _,p in c],False))
a=nae1([1,.155,.0102],[0,-.154,-.0111],2,.64); print(a['iota'])
sf=[Surf(nfp,4,4),Surf(nfp,3,4)]
fun=[surffun(a,r) for r in (1/8.,1/16.)]
xs=[np.concatenate([[a['iota']],s.fit(f)]) for s,f in zip(sf,fun)]
p=Problem(nfp,[a for a,_ in c],sf,dict(vols=[2*pi**2/36,2*pi**2/144],well=0.01,dcs=.25,kmax=2.2,dcc=.25,Lmax=3))
x=np.concatenate([p_ for _,p_ in c]+xs); x=x+1e-3*np.random.default_rng(0).normal(size=len(x))
t=time.time(); r,J=p.residual(x); print('time',time.time()-t,r.shape,J.shape,p.fmt(p.info), p.info['V'])
rng=np.random.default_rng(1); v=rng.normal(size=len(x)); e=1e-6
rp,rm=p.residual(x+e*v,False),p.residual(x-e*v,False)
fd=(rp-rm)/2/e if len(rp)==len(rm)==len(r) else None
if fd is not None: 
    er=abs(fd-J@v); print('jac err',er.max(),abs(fd).max(), er.argmax())
