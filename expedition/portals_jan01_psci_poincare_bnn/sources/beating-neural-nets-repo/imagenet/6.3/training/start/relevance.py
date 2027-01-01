"""Probe how the density model should choose its observed coordinates."""
from calibrate import inputs,context
from compact import reduce_density
from common import *
import decision

def focused(x,y,neg,width=64,r=5,restore=0.,which="mean",floor=.25):
    # x has zero at target, normalized on non-targets. Estimate the nuisance
    # distribution from images where the candidate is among the strongest mistakes.
    n=t.bincount(y)
    means=t.zeros(1000,1000,device=x.device)
    for k in range(0,len(x),65536):
        g=t.zeros_like(x[k:k+65536]).scatter_(1,y[k:k+65536,None],1.)
        means.add_(t.mm(g.half().T,x[k:k+65536].half(),out_dtype=t.float32))
    means/=n[:,None]
    means=relevance(means,x,y,neg,which)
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
    var=.5*(P+Q).diagonal(dim1=1,dim2=2).clamp_min(.05)+floor
    def component(M):
        whitened=M/var.sqrt()[:,:,None]/var.sqrt()[:,None,:]
        val,vec=t.linalg.eigh(whitened)
        return val[:,-r:].clamp_min(1.),vec[:,:,-r:].contiguous()
    return select,u,v,var,component(P),component(Q)
def relevance(m,x,y,neg,which):
    if which=='mean':return m
    sd=x.std(0)
    if which=='norm':return m/sd
    a=t.zeros_like(m)
    c=t.zeros_like(m)
    for j in range(0,len(x),32768):
        z=x[j:j+32768]
        g=t.zeros_like(z).scatter_(1,neg[j:j+32768],1.)
        v=t.zeros_like(z).scatter_(1,y[j:j+32768,None],1.)
        a+=t.mm(g.T.half(),z.half(),out_dtype=t.float32)
        c+=t.mm(g.T.half(),v.half(),out_dtype=t.float32)
    b=a/(c.sum(1,True)-c).clamp_min(1)
    if which=='null':return b/sd
    if which=='both':return (b+m)/sd
    if which=='abs':return (b-m).abs()/sd
    if which=='positive':return (m-b)/sd
    if which=='mixed':return ((b-m).abs()+.4*(b+m))/sd
    raise ValueError(which)

def check():
    code='act1add'
    sd,tst,y,raw=inputs(code)
    x,q,p=context(raw,y,tst,sd)
    v=q-p['freq']
    ref=np.load("pair_act1addskiprich.npz")["after"]
    def run(x,q,v,tag,axis='mean',d=64,r=5,floor=.25,restore=0.,g=.35):
        u=x.topk(4).indices
        # Preserve the non-target ranks before clipping ties.
        a=focused(x.clamp(-2,4),y,u,d,r,restore,axis,floor)
        coef=reduce_density(a)
        for z in coef.values():assert z.isfinite().all()
        mem=sum(z.numel()*z.element_size() for z in coef.values())
        print('parameter bytes',mem)
        h=decision.likelihood(q,coef,4.)
        pair('relevance'+tag,ref,v+g*h)
        log(tag)
    for axis in ['mean','norm','null','both','abs','positive','mixed']:
        run(x,q,v,axis,axis)
    for d,r in [(64,8),(96,5),(96,3),(40,12)]:run(x,q,v,str(d)+'x'+str(r),d=d,r=r)
    for floor in [.0,.10,.5,1.]:run(x,q,v,'floor'+str(floor),floor=floor)
    for rr in [2.,4.]:run(x,q,v,'restore'+str(rr),restore=rr)
    for pwr in [1.,1.35,2.]:
        xx,zz,pp=context(raw,y,tst,sd,pwr)
        run(xx,zz,zz-pp['freq'],'power'+str(pwr))
    log("end")
if __name__=='__main__':check()
