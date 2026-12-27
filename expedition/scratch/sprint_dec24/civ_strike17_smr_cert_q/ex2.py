from explore import *
import smr_engine as e
from concurrent.futures import ProcessPoolExecutor as P
e.LIM['wet_min']=Fraction(1,1000)
def one(a):
    A,C,b,h,w=a
    e.LIM['wet_min']=Fraction(1,1000)
    p=num(dict(BASE if w=='b' else UPGRADE,Ahx=A,C=C)); 
    for k in b: p[k]=Fraction(b[k])
    g=make_grid(200*3600,h); U,L,x=safe_tube(p,p,g); n=len(U)-1; r=fail_tube(p,p['eta'],g)
    return a,'safe',f(Fraction(g[n],3600)),[f(v) for v in x],f(Fraction(U[n],NODE)),'fail',(f(Fraction(g[len(r[0])-1],3600)),r[1]) if r else None
def go(L):
    import multiprocessing as m
    with m.get_context('fork').Pool(16) as ex:
        for r in ex.imap(one,L): print(*r,flush=True)
if __name__=='__main__':
    go([(A,C,b,600,w) for A in ('10','14','20') for C in ('150000','250000') for w in 'bu' for b in ({},{'Rf':'1/5'})])
