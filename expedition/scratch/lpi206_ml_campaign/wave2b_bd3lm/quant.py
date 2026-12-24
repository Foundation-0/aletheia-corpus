import torch
def fit4(w,v):
    # One independent weight per input channel. Diagonal empirical Gram plus ridge.
    g=w.reshape(len(w),-1,32)
    v=v.reshape(1,-1,32)
    v=v+.01*v.mean()
    s0=torch.maximum(g.amax(-1)/7,-g.amin(-1)/8).clamp_min_(1e-7)
    err=torch.full_like(s0,float('inf'))
    for factor in (1.,.92,.83):
        s=s0*factor
        c=(g/s[...,None]).round_().clamp_(-8,7)
        s=((g*c*v).sum(-1)/(c.square()*v).sum(-1).clamp_min_(1e-20)).clamp_min_(1e-7).half().float()
        c=(g/s[...,None]).round_().clamp_(-8,7)
        d=((g-c*s[...,None]).square()*v).sum(-1)
        sel=d<err
        best=torch.where(sel,s,s0 if factor==1. else best)
        err=torch.minimum(err,d)
    code=(g/best[...,None]).round_().clamp_(-8,7).reshape_as(w).to(torch.uint8)&15
    return code[:,::2]|(code[:,1::2]<<4),best.half()
def fit8(w):
    g=w.view(len(w),-1,128)
    s=(g.abs().amax(-1)/127).clamp_min_(1e-7).half()
    return (g/s.float()[...,None]).round_().clamp_(-127,127).to(torch.int8).view_as(w),s
def unpack(c,s):
    if c.dtype==torch.uint8:
        c=torch.stack((c&15,c>>4),-1).flatten(1).to(torch.int8)
        c=(c<<4)>>4
    return (c.view(*s.shape,-1).float()*s.float()[...,None]).view_as(c)
