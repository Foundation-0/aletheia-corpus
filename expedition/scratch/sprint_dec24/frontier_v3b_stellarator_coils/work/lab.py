import sys; sys.path.insert(0,'.')
from opt import *; from nae1 import *; import pickle, fast, os
Problem.field=fast.field
def save(tag,pr,x,**k): pickle.dump(dict(shapes=[(c.kind,getattr(c,'M',0)) for c in pr.coils],surf=[(f.M,f.N) for f in pr.surfs],o=pr.o,x=x,nfp=pr.nfp,**k),open('L_%s.pkl'%tag,'wb'))
def mk(kind,M,nq=64): return Fourier(M,nq) if kind=='mod' else Planar(M,nq) if kind=='planar' else Ring(nq)
def load(tag,**o):
    d=pickle.load(open('L_%s.pkl'%tag,'rb')); oo=dict(d['o']); oo.update(o)
    return Problem(d['nfp'],[mk(*s) for s in d['shapes']],[Surf(d['nfp'],*s) for s in d['surf']],oo), d['x']
def addrings(p,x,rings):
    cs=list(p.coils)+[Ring(64) for _ in rings]; i=p.isf[0]
    x=np.concatenate([x[:i]]+[[0.,R,Z] for R,Z in rings]+[x[i:]]); return Problem(p.nfp,cs,p.surfs,p.o),x
def start(nc,M=6,A=6.,nfp=2,o={},seed=0,r=.55):
    c=circ_init(nc,nfp,M,64,r=r); a=nae1([1,.155,.0102],[0,-.154,-.0111],2,.64)
    sf=[Surf(nfp,5,5),Surf(nfp,3,5)]
    xs=[np.concatenate([[a['iota']],s.fit(surffun(a,r))]) for s,r in zip(sf,(1/A,1/A/2))]
    oo=dict(vols=[2*pi**2/A**2,2*pi**2/A**2/4],kmax=5.,dcs=.25,dcc=.1,well=.003,wJr=.01); oo.update(o)
    p=Problem(nfp,[q for q,_ in c],sf,oo); x=np.concatenate([q for _,q in c]+xs); rng=np.random.default_rng(seed)
    nco=p.isf[0]
    if seed: x[:nco]+=.01*rng.normal(size=nco)
    m=np.zeros(p.n,bool); m[:nco]=True
    x,f=p.lm(x,30,mask=m,verbose=0); return p,x
def nonplan(p,x):
    out=[]
    for c,(J,q) in zip(p.coils,p.split(x)[0]):
        if c.kind=='mod': X=c.geo(q)[0]; X=X-X.mean(0); out.append(np.linalg.svd(X,compute_uv=False)[2]/np.sqrt(len(X)))
    return out
def report(tag,p,x,f,t0):
    p.residual(x,False); rg=[[round(float(v),3) for v in np.append(J,q)] for c,(J,q) in zip(p.coils,p.split(x)[0]) if c.kind=='ring']
    return '%-14s f=%.2e %s lk=%d np=%s %s %.0fs'%(tag,f,p.fmt(p.info),max(map(abs,p.links(x)),default=0),','.join('%.3f'%v for v in nonplan(p,x)),rg if rg else '',time.time()-t0)
def sweep(p,x,key,vals,tag,cap=14.,tol=1e-5):
    out=[]
    for v in vals:
        t0=time.time(); p.o[key]=v; x,f=p.lm(x,3000,verbose=0,tmax=cap,tol=tol); tg='%s_%s%g'%(tag,key,v); save(tg,p,x,f=f); out.append(report(tg,p,x,f,t0)); print(out[-1],flush=True)
    return x
def truesurf(p,x,M=6,N=6,tmax=15,fr=(1.,.25)):
    """given coils, solve the actual Boozer surfaces only (volume-labelled); returns problem,x"""
    sf=[Surf(p.nfp,M,N),Surf(p.nfp,max(3,M-2),N)]; cs,ss=p.split(x)
    pe=np.concatenate([np.concatenate([[J],q]) for J,q in cs]); xs=[]
    for f,(io,d),f0 in zip(sf,ss,p.surfs):
        X0=lambda ph,th: f0.basis(ph,th)[0]@d; xs+=[[io],f.fit(X0)]
    o=dict(p.o); v=o['vols'][0]; o.update(vols=[v*fr[0],v*fr[1]],well=None,fixR0=False,fixiota=False,wQS=0.,wcc=0.,wcs=0.,wB=30.,kmax=1e9,Lmax=1e9,dcc=0.,dcs=0.,wpl=0.)
    q=Problem(p.nfp,p.coils,sf,o); y=np.concatenate([pe]+xs); m=np.zeros(q.n,bool); m[q.isf[0]:]=True
    y,f=q.lm(y,60,mask=m,verbose=0,tmax=tmax,tol=1e-6); q.residual(y,False); return q,y
