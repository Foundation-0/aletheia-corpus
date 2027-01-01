"""Alternatives for the shared covariance prior, with a fixed decision protocol."""
from basis import *
from estimators import calibrated
from leverage import fixed,influence
import gc

def equations(cache,mu,y,cnt,lam,shape):
    parts=both(blocked.strips,cache,mu)
    G,S=blocked.combine(parts)
    del parts
    blocked.sync()
    t.cuda.empty_cache()
    if shape=='flat':
        factor=t.ones_like(mu)
    else:
        power,scope=shape.split('_')
        factor=blocked.penalty(G,S,cnt,float(power),scope)
    log("merged",lam,shape)
    U=blocked.factor(G,factor*lam)
    base=blocked.solve(U,S)
    err=blocked.residual(U,base,S)
    log("residual",err)
    assert err<.001
    w0=fit.adjust(base,S,cnt,.65)
    H=Scatter(cache,mu,y,cnt,U,S,w0)
    idx=H.insert(H.response(w0))
    return H,idx

def solve_model(cache,mu,y,cnt,lam=4.,shape="flat",beta=.65,pos=45.,g0=10.,g1=4.,degree=3,correct=False):
    H,idx=equations(cache,mu,y,cnt,lam,shape)
    w,coef,first=fixed(H,idx,beta,pos,[g0,g1],degree)
    assert w.isfinite().all()
    b=None
    if correct:b=influence(H,idx,coef,first,beta)
    par,mag,sd,x=compress(cache,mu,y,H.U,w)
    return par,mag,sd,x,b

def variants(tag,cache,mu,y,cnt,q,recipe):
    cfg,d=t.load("localimage.pt",map_location='cpu',weights_only=True)
    par,mag,sd,z,b=solve_model(cache,mu,y,cnt,**recipe,correct=True)
    # Save sufficient training responses locally on the seat for density probes.
    log('solved',tag)
    logits=mult(q,decision.expand(par).T)
    ref=np.load("C-expected.npz")['top5']
    def compare(name,v):return pair(tag+name,ref,v)
    v=logits*mag/sd**1.75
    compare('std',v)
    compare('table',predict(z,sd,y,logits*mag))
    best=None
    for name,adj,params in [
            ('primary',0,dict(floor=.25)),('mid',0,dict(floor=.5)),
            ('bias',1.,dict(floor=.25)),('biasm',1.,dict(floor=.5)),
            ('gain',0,dict(floor=.25,exp=1.35)),
            ('gainm',1.,dict(floor=.5,exp=1.35)),
            ('strong',0,dict(floor=.25,strength=.5)),
            ('weak',0,dict(floor=.5,strength=.2))]:
        a,c=calibrated(par,mag,sd,z+adj*b,y,**params)
        p=compare(name,decision.rank(logits*a['gain'],a,c))
        estimate=(int((p[:,0]==s.y[dev]).sum()),int((p==s.y[dev,None]).any(1).sum()))
        if best is None or estimate>best[0]:best=estimate,p,a,c,adj,params
    measure,p,a,c,adj,params=best
    log('probe',tag,measure,adj,params)
    output('trial'+tag,'recognizer.py',dict(cfg,**c),d,a)
    np.savez_compressed(tag+'-expected.npz',row=dev,top5=p)
    with open(tag+'-recipe.json','x') as f:json.dump(dict(recipe=recipe,adjust=adj,post=params),f,indent=1)
    log('done',tag)

def sweep(cases):
    cache,mu,y,cnt,q=dataset(False,"localimage")
    for case in cases:
        tag,lam,shape=case.split(',')
        variants(tag,cache,mu,y,cnt,q,dict(lam=float(lam),shape=shape))
        gc.collect()
        blocked.sync()
        t.cuda.empty_cache()
        log('sweep',tag,t.cuda.max_memory_allocated()/1.e9)

if __name__=='__main__':sweep(sys.argv[1:])
