"""Compressed deployment arithmetic shared with the training-time comparison."""
import torch as t

def expand(par):
    bits=par['packed']
    shift=t.arange(4,device=bits.device,dtype=t.uint8)*2
    q=((bits>>shift[None,:,None])&3).flatten(1).half()-1.5
    scale=par['scale'].half()*(1./80.)
    q.view(1000,-1,193).mul_(scale[:,:,None])
    return q

def likelihood(q,par,upper,k=25):
    ids=q.topk(k).indices
    select=par['other'][ids].long()
    u=q.clamp(-2.,upper).gather(1,select.flatten(1)).view(len(q),k,-1)
    inv=par['norm'][ids].float()
    def part(mean,basis):
        d=(u-par[mean][ids].float())*inv
        component=(d.unsqueeze(-1)*par[basis][ids].float()).sum(2)
        return component.square().sum(2)-d.square().sum(2)
    score=.5*(part('mp','vp')-part('mn','vn')+par['det'][ids])
    return t.zeros_like(q).scatter_(1,ids,score.clamp_(-10.,10.))

def rank(score,par,cfg):
    z=score/score.std(1,keepdim=True).clamp_min(1.e-8)
    v=z-par['freq']
    if 'table' in par:
        a,h=v.topk(10)
        c=par['table'][h[:,:,None],h[:,None,:]].float()
        v.scatter_(1,h,a+c.sum(2)*cfg["eta"])
    if 'other' in par:
        v=v+cfg['strength']*likelihood(z,par,cfg['upper'])
    return v

def classify(q,par,cfg):
    w=expand(par)
    raw=t.mm(q,w.T,out_dtype=t.float32)*par['gain']
    return rank(raw,par,cfg)
