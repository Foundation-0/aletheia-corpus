import sys; sys.path.insert(0,'[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v6_universal_cert_metatheory/explore')
from b import run
from multiprocessing import Pool
KW=dict(H=12.,dt=1/200,n=.25,Te=.5,rho=.35,Imax=1.6)
def ev(a):
    p0,K,d0,e,Kx=a
    r=[run(V=V,X=X,u=lambda d,y,E:p0+K*(d0-d),Er=lambda d,y,E:e+Kx*(d-d0),**KW) for V in(.98,1.02) for X in(.47,.53)]+[run(V=1.,X=.5,u=lambda d,y,E:p0+K*(d0-d),Er=lambda d,y,E:e+Kx*(d-d0),**KW)]
    return a,[q['J'] for q in r],[q['Im'] for q in r],any(q['trig'] for q in r),max(p0+K*(d0-.5),p0+K*(d0+.05))
if __name__=='__main__':
    c=[(p,K,d0,e,Kx) for p in(1.36,1.4,1.44,1.48) for K in(.0,.5,1.,2.) for d0 in(.75,.8,.85) for e in(1.05,1.1,1.14) for Kx in (0,)]
    with Pool(6) as P: R=P.map(ev,c)
    R=[r for r in R if not r[3]]; R.sort(key=lambda r:-min(r[1]))
    for r in R[:14]: print(r)
    print([ev((1.2,0,.8,1.05,0)),ev((1.0,0,.8,1.05,0))])
