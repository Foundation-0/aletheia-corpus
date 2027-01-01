"""Restricted Gaussian density ratio for the rivals of a particular candidate."""
from likelihood import setup
from common import *
def fit_modes(x,y,neg,width=48,r=4,restore=0.):
    # x has zero at target, normalized on non-targets. Estimate the nuisance
    # distribution from images where the candidate is among the strongest mistakes.
    n=t.bincount(y)
    means=t.zeros(1000,1000,device=x.device)
    for k in range(0,len(x),65536):
        g=t.zeros_like(x[k:k+65536]).scatter_(1,y[k:k+65536,None],1.)
        means.add_(t.mm(g.half().T,x[k:k+65536].half(),out_dtype=t.float32))
    means/=n[:,None]
    means.diagonal().fill_(-t.inf)
    select=means.topk(width).indices
    def profile(ids,cl):
        o=cl.argsort(stable=True)
        count=t.bincount(cl,minlength=1000)
        # Conditional moments with the true coordinate missing in the null.
        idx=ids[o]
        low=count.cumsum(0)-count
        av=[];cov=[]
        counts=count.tolist()
        for st in range(0,1000,100):
            h=slice(st,st+100)
            cols=select[h]
            m=count[h]
            a=t.arange(max(counts[h]),device=idx.device)
            ix=idx[(low[h,None]+a[None]).clamp_max(len(ids)-1)]
            z=x[ix[:,:,None],cols[:,None,:]]
            truth=y[ix][:,:,None]==cols[:,None,:]
            ok=(a[None,:]<m[:,None])[:,:,None]
            if restore:z.masked_fill_(truth,restore)
            else:ok=ok&(~truth)
            w=ok.float().expand_as(z)
            v=(z*w).sum(1)/w.sum(1).clamp_min(1.)
            u=(z-v[:,None])*w
            g=(u.mT@u)/(w.mT@w).clamp_min(1.)
            av.append(v)
            cov.append(g)
        return t.cat(av),t.cat(cov)
    ids=t.arange(len(y),device=y.device)
    u,P=profile(ids,y)
    v,Q=profile(ids[:,None].expand_as(neg).flatten(),neg.flatten())
    # Both conditionals share a diagonal floor. Model the leading modes
    # of within-class variation in a small set of related coordinates.
    var=.5*(P+Q).diagonal(dim1=1,dim2=2).clamp_min(.05)+.25
    def component(M):
        whitened=M/var.sqrt()[:,:,None]/var.sqrt()[:,None,:]
        val,vec=t.linalg.eigh(whitened)
        return val[:,-r:].clamp_min(1.),vec[:,:,-r:].contiguous()
    return select,u,v,var,component(P),component(Q)
def density(q,params,k=25):
    ids,u,v,var,A,B=params
    a,h=q.topk(k)
    z=q.gather(1,ids[h].flatten(1)).view(len(q),k,-1)
    def part(m,comp):
        val,V=comp
        delta=(z-m[h])/var[h].sqrt()
        mag=delta.square().sum(2)
        score=t.matmul(delta.unsqueeze(2),V[h]).squeeze(2)
        diag=(score.square()*(1-1/val[h])).sum(2)
        lin=-.5*mag
        ll=lin+.5*(diag-val[h].log().sum(2))
        return lin,ll
    x,p=part(u,A)
    b,n=part(v,B)
    return [t.zeros_like(q).scatter_(1,h,a.clamp(-10,10)) for a in (x-b,p-n)]
def main():
    x,y,z,par,base=setup()
    ref=ranks(base)
    neg=x.topk(4).indices
    plain=z-par['freq']
    for mode,upper,restore in [('censor',4.,0.),('sat',3.,3.),('full',8.,6.)]:
        p=fit_modes(x.clamp(-2,upper),y,neg,32,3,restore)
        log(mode)
        # Distributions of rival coordinates when this class is plausible.
        d=density(z.clamp(-2,upper),p)
        for name,f in zip(['diag','mode'],d):
            for a in [.03,.10,.25]:
                pair(mode+name+'r'+str(a),ref,plain+f*a)
                pair(mode+name+'b'+str(a),ref,base+f*a)
    log('end')
if __name__=='__main__':main()
