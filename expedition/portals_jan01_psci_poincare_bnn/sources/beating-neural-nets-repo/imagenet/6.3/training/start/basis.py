"""Separate the covariance used to find hard examples from the final fit."""
from compact import *
def basis(cache,mu,y,cnt,U,S,w0):
    # Probes use the same fit statistics, except for the columns indicated.
    H=Scatter(cache,mu,y,cnt,U,S,w0)
    z=H.response(w0)
    H.insert(z,knots=(2,8),degree=3)
    return H
def solve_at(H,beta,positive,negative,degree=3):
    # Apply a rank-1000 change in the between-class term to every right-hand side.
    d=beta-H.beta
    regs=list(positive if isinstance(positive,tuple) else [positive]*degree)
    pairs=H.pos[:degree].copy()
    for g,p in zip(negative,H.neg[0]):
        if g:
            regs.append(g)
            pairs.append(p)
    if not pairs:return fit.adjust(H.w0,H.S,H.cnt,d)
    Q,V=zip(*pairs)
    if d:
        w=fit.adjust(H.w0,H.S,H.cnt,d)
        V=[support.adjust_center(w,H.S,H.cnt,d,v) for v in V]
    else:w=H.w0
    return constrained(w,Q,V,regs)[0]
def train_system(name,lam,final,load=''):
    cache,mu,y,cnt,q=dataset(final,name)
    U,S,w0=system(cache,mu,cnt,lam=lam,load=load)
    return basis(cache,mu,y,cnt,U,S,w0),q
def inspect(key,name,lam):
    H,q=train_system(name,lam,False,'axis' if name=='detail' and lam==4. else '')
    ref=np.load('starter.npz')['top5']
    tests=[
        ('ref',.65,150.,(10.,4.),3),
        ('nopos',.65,150.,(10.,4.),0),
        ('noneg',.65,150.,(0,0),3),
        ('weak',.65,45.,(10.,4.),3),
        ('one',.65,150.,(10.,4.),1),
        ('two',.65,150.,(10.,4.),2),
        ('flat',0.,150.,(10.,4.),3),
        ('half',.4,150.,(10.,4.),3),
        ('mild',.8,150.,(10.,4.),3),
        ('inside',.95,150.,(10.,4.),3),
        ('pure',1.,150.,(10.,4.),3),
        ('first',.65,150.,(10.,0.),3),
        ('second',.65,150.,(0.,4.),3),
        ('soft',.65,150.,(7.,2.5),3),
        ('softin',.95,150.,(7.,2.5),3)]
    for j in range(0,len(tests),3):
        g=tests[j:j+3]
        ws=[solve_at(H,b,p,n,k) for _,b,p,n,k in g]
        z=allscore(H.cache,H.mu,ws)
        for i,((tag,*_),w) in enumerate(zip(g,ws)):
            a=z[:,i].contiguous()
            sd=radius(a,H.y)
            for exp in [1.,1.75]:
                v=predict(a,sd,H.y,mult(q,w.half()),exp)
                pair(key+tag+str(exp),ref,v)
            if tag=='ref':
                ref=ranks(v)
        del ws,z,a
        log('compared',j,t.cuda.max_memory_allocated()/1e9)
if __name__=='__main__':inspect(sys.argv[1],sys.argv[2],float(sys.argv[3]))
