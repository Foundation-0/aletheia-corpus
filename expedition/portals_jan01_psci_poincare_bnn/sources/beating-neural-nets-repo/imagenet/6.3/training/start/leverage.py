"""Does selection suppress a hard negative in its own calibration sample?"""
from basis import *
from localfit import make

def fixed(H,idx,beta,pos,negative,degree):
    # Same columns as basis.solve_at, also return the small-system coefficients.
    cols=H.pos[:degree]+H.neg[0]
    Q,V=zip(*cols)
    delta=beta-H.beta
    w=fit.adjust(H.w0,H.S,H.cnt,delta)
    if delta:V=[support.adjust_center(w,H.S,H.cnt,delta,v) for v in V]
    fitted,coeff=constrained(w,Q,V,[pos]*degree+list(negative))
    return fitted,coeff[:,degree:],w

def influence(H,idx,coef,w,beta):
    # Estimate average diagonal of the shared regularized projection using
    # 1024 actual fit observations. Keep group membership / multipliers fixed.
    u=fit.unitblocks(H.cache[0][0][:1024].cuda(),H.mu)
    v=correction(H.U,u.T.float(),w,H.S,H.cnt,beta)
    h=(u.T*v).sum(0).mean()
    log('hat diagonal',float(h))
    bias=t.zeros(len(H.y),1000,device=H.y.device)
    for k,(j,l) in enumerate([(0,2),(2,8)]):
        q=idx[:,j:l]
        norm=t.bincount(q.flatten(),minlength=1000).float().clamp_min(1).rsqrt()
        a=norm[q]
        M=mean_part(q,a,H.y,H.cnt)
        bias.scatter_add_(1,q,(norm*coef[:,k])[q])
        for z in range(0,len(idx),32768):
            s=slice(z,z+32768)
            bias[s].sub_(M[H.y[s]]*coef[:,k])
    return bias*(h/(1-h))

def train(name,lam,beta,pos,g0,g1,degree,final=False):
    cache,mu,y,cnt,q=dataset(final,name)
    U,S,w0=system(cache,mu,cnt,lam=lam)
    H=Scatter(cache,mu,y,cnt,U,S,w0)
    idx=H.insert(H.response(w0))
    w,c,wbase=fixed(H,idx,beta,pos,[g0,g1],degree)
    b=influence(H,idx,c,wbase,beta)
    del H,S,w0,wbase
    par,mag,sd,x=compress(cache,mu,y,U,w)
    return y,cnt,q,par,mag,sd,x,b

def experiment(tag,name,lam,beta,pos,g0,g1,degree):
    y,cnt,q,par,mag,sd,x,b=train(name,lam,beta,pos,g0,g1,degree)
    logits=mult(q,decision.expand(par).T)
    print('mean correction at maximum',float((b/sd).max(1).values.mean()))
    ref=None
    for a in [0.,.5,1.,1.5]:
        z=x+a*b
        for key,opts in [('basic',make()),('raw',make(exp=1.)),('freq',make(eta=0.)),
                         ('mode',make(strength=.35)),('sat',make(strength=.35,upper=8.,restore=6.)),
                         ('solo',make(strength=.35,eta=0.)),('s0',make(strength=.35,freq=0.,eta=0.))]:
            p,c=postfit(par,mag,sd,z,y,**opts)
            v=decision.rank(logits*p['gain'],p,c)
            if ref is None:ref=ranks(v)
            pair(tag+'lev'+str(a)+key,ref,v)
        log("done",a)
if __name__=='__main__':
    experiment(sys.argv[1],sys.argv[2],*map(float,sys.argv[3:8]),int(sys.argv[8]))
