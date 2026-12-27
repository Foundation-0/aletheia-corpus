from explore import *
def one(a):
    kv,h=a
    p=num(dict(BASE,**kv)); g=make_grid(72*3600,h); U,L,x=safe_tube(p,p,g); n=len(U)-1; r=fail_tube(p,p['eta'],g)
    return kv,'safe',f(Fraction(g[n],3600)),[f(v) for v in x],'fail',(f(Fraction(g[len(r[0])-1],3600)),r[1]) if r else None
if __name__=='__main__':
    import multiprocessing as m
    L=[({'M1':'160000','c0':'%d/100'%c},600) for c in (4,20,25,30,35,40,45,50)]+[({'M1':str(M)},600) for M in range(128000,142000,2000)]+[({'M1':'160000','K':k},600) for k in ('1/2','3/5','7/10','4/5','1')]
    with m.get_context('fork').Pool(16) as ex:
        for r in ex.imap(one,L): print(*r,flush=True)
