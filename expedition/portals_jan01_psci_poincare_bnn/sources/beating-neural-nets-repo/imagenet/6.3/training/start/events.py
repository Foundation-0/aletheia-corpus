"""Joint local event models. One diagonal mixture, residuals in canonical order."""
import sys,math
import torch as t
import numpy as np
sys.path.append("seed")
import fast as M

def attach(c,p,mode,whole=None):
    if 'haar' not in mode:
        return M.marks(c,p)
    # Orthogonal contrasts across the four local quadrants.
    r,g,b=c.unbind(-1)
    u=t.stack([(r+g+b)/3,2*(r-g),1.5*(.5*(r+g)-b)],-1)
    m=u.mean(2)
    a,b,e,f=u.unbind(2)
    h=t.cat([a+b-e-f,a-b+e-f,a-b-e+f],2)/48
    if whole is None:whole=m.mean(1,True)
    return t.cat([m/50.,h,(m-whole)/50.,(p*4).expand(len(c),-1,-1)],2)

def sides(h,c,r,d,p,mode,whole=None):
    for side in range(2):
        if side:
            h=M.flipped(h)
            r=M.flipped(r)
            c=c.view(*c.shape[:-2],2,2,3).flip(-2).reshape_as(c)
        a=(h.half()@d['pc']).float()+d['pcbias']
        b=(r.half()@d['spc']).float()+d['spcbias']
        m=(attach(c,p,mode,whole)-d['offset'])*d['scale']
        yield t.cat([a,m,b],2).clamp_(-4.,4.)
def field(rgb,cfg,d,axes):
    h,c,p,r=M.detail(rgb,cfg,axes)
    rad=t.maximum(p[:,0]*.5+.125,p[:,1].abs())
    wt=(1.6-2*rad)[None,:,None]**cfg["weight"]
    return sides(h,c,r,d,p,cfg['mode']),wt

def likelihood(z,d):
    sub=z.index_select(2,d['select'])
    x=t.cat([sub,sub.square()],2).half()
    return (x@d['coef']).float()+d['bias']
def pool(stack,weight,cfg,d):
    if 'both' in cfg['mode']:
        z1,z2=stack
        a,b=likelihood(z1,d),likelihood(z2,d)
        f=2*(a.logsumexp(2,keepdim=True)-b.logsumexp(2,keepdim=True)).sigmoid()
        return M.stats(z1,a.softmax(2)*weight*f,d,z1.size(1))+M.stats(z2,b.softmax(2)*weight*(2-f),d,z2.size(1))
    total=0.
    for z in stack:
        w=likelihood(z,d).softmax(2)
        total=total+M.stats(z,w.mul_(weight),d,z.size(1))
    return total
def finish(a,cfg):
    y=a.sign()*a.abs().sqrt()
    y=y/y.norm(dim=-1,keepdim=True).clamp_min_(1.e-6).sqrt_()
    return M.unit(y.flatten(1))
def observe(rgb,cfg,d,axes):
    stack,weight=field(rgb,cfg,d,axes)
    return finish(pool(stack,weight,cfg,d),cfg)
def selection(mode):
    ids=list(range(46))
    if 'wide' in mode:ids+=list(range(84,96))
    if 'rgb' in mode:ids+=list(range(46,49))
    if 'edge' in mode:ids+=list(range(49,58))
    return ids

def learn(mode,k,n,count=128):
    import lab as L,stage
    cfg=dict(dim=46,route=46,color=1,position=1,ctx='surround',side=32,k=k,cell=3,
             sizes=(288,204,144,102,72,51,36),weight=2.,mode=mode)
    L.setup()
    ts=L.tick()
    h,c,p,r=stage.gather(n,cfg,count,stage.rawblocks)
    h[::2],c[::2],r[::2]=stage.rev(h[::2],c[::2],r[::2],cfg['ctx'])
    extra=attach(c.view(n,count,4,3),p.view(n,count,3),mode).flatten(0,1)
    d=L.makepc(h,46)
    d.update({'s'+key:v for key,v in L.makepc(r,32).items()})
    d.update(offset=extra.mean(0),scale=1/extra.std(0).clamp_min(.2))
    z=stage.addside(stage.project(h,extra,d),r,d)
    ids=selection(mode)
    d['select']=t.tensor(ids,device=z.device)
    x=z[:,ids].contiguous()
    rest=sorted(set(range(96))-set(ids))
    print('PC',mode,k,len(h),x.shape,L.span(ts))
    g=L.fitmix(x,k,iters=15)
    # Fill out the unused conditional moments in their original locations.
    a=0.;b=0.
    for u in z.split(65536):
        w=stage.posterior(u[:,ids],g)
        v=u[:,rest]
        a=a+w.sum(0)[:,None]
        b=b+w.T@t.cat([v,v.square()],1)
    m,v=(b/a.clamp_min(1)).chunk(2,1)
    for key,other in [('mu',m),('inv',(v-m.square()).clamp_min(.14).rsqrt())]:
        out=z.new_empty(k,96)
        out[:,ids]=g[key];out[:,rest]=other
        g[key]=out
    d.update(g)
    print("learned",mode,L.span(ts))
    return cfg,d
