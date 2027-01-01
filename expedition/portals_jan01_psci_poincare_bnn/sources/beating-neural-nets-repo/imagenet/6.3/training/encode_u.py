"""Fixed bit budget across residual coordinates. Mixed binary and four-level codes."""
from metric import *
pwidth=193
def scaleplan(w,nlow=48,power=.8,separate=True):
    # Factor group RMS into one scale per class x word and one per residual.
    a=w.view(-1,pwidth,1000)
    group=a.square().mean(1).sqrt()
    sigma=group.square().mean(0).sqrt()
    rms=(a/group[:,None,:]).square().mean(2).sqrt().clamp_min(.05)
    low=rms.square().mean(0).argsort()[:nlow]
    rel=group/sigma
    group=(rel*80).round_().clamp_(1,255).byte().T.contiguous()
    if not separate:rms=rms.square().mean(0,True).sqrt().expand_as(rms)
    step=rms.pow(power)
    step[:,low]*=1.55
    factor=(step*48).round_().clamp_(1,255).byte()
    return dict(scale=group,step=factor,low=low.short()),sigma
def codes(w,U,nlow=48,power=.8,separate=True,coefficient=1.07,step=512,collect=False):
    p,sigma=scaleplan(w,nlow,power,separate)
    multiplier=sigma*coefficient
    sz=p['scale'].half()*(1./80.)
    z=sz.T[:,None,:]*p['step'].half()[:,:,None]*(1./48.)
    z=z.view(-1,1000)
    size=z.float()*multiplier
    maxcode=w.new_ones(pwidth)
    maxcode[p['low'].long()]=0
    maxcode=maxcode.repeat(w.size(0)//pwidth)[:,None]
    q=t.empty_like(w)
    levels=t.empty_like(w,dtype=t.uint8)
    for j in reversed(range(len(U))):
        v=U[j].to(0)
        h=j*blocked.B; n=len(v)
        rhs=v[:,n:]@(w[h+n:]-q[h+n:]) if h+n<len(w) else t.zeros_like(w[h:])
        for st in reversed(range(0,n,step)):
            en=min(n,st+step)
            dv=t.linalg.solve_triangular(v[st:en,st:en],rhs[st:en],upper=True)
            r=slice(h+st,h+en)
            k=maxcode[r]
            val=((w[r]+dv)/size[r]).floor().clamp(-k-1,k)+.5
            levels[r]=(val+k+.5).byte()
            q[r]=val*size[r]
            if st:rhs[:st].addmm_(v[:st,st:en],w[r]-q[r])
        del v,rhs
    approx=levels.float()-maxcode-.5
    out=z*approx.half()
    if collect:return p,multiplier,levels,out
    return out,multiplier

