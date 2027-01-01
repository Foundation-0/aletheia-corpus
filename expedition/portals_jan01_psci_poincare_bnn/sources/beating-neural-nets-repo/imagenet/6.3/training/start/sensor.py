"""Training implementation of the variable-aspect joint observations."""
import torch as t
t.set_grad_enabled(False)
import sys,os
sys.path.append('seed')
import fast as M
from color import marks

def residuals(z,post,d):
    a=t.bmm(post.transpose(1,2),t.cat([z,z.square()],2).half(),out_dtype=t.float32)
    mass=post.sum(1,dtype=t.float32).unsqueeze(-1)
    m,v=a.chunk(2,2)
    u=d['mu'];inv=d['inv'];prior=d['prior']
    diff=(m-u*mass)*inv
    var=(v-2*m*u+mass*(u.square()-inv.reciprocal().square()))*inv.square()
    return t.cat([mass-z.size(1)*prior,diff,.707107*var],2)/prior.sqrt()

def weights(q,coef,bias,w):
    a=q@coef
    return ((a.float()+bias).softmax(-1)*w).half()

def observe(rgb,cfg,d,axes,fn=weights):
    h,c,p,r=M.detail(rgb,cfg,axes)
    rad=t.maximum(p[:,0]*.5+.125,p[:,1].abs())
    center=(1.6-2*rad)[None,:,None]**cfg["weight"]
    total=0.
    for side in range(2):
        if side:
            h=M.flipped(h)
            r=M.flipped(r)
            c=c.view(*c.shape[:-2],2,2,3).flip(-2).reshape_as(c)
        a=(h.half()@d['pc']).float()+d['pcbias']
        b=(r.half()@d['spc']).float()+d['spcbias']
        m=(marks(c,p,cfg['mode'])-d['offset'])*d['scale']
        z=t.cat([a,m,b],2).clamp_(-4.,4.)
        u=z.index_select(2,d['select'])
        q=t.cat([u,u.square()],2).half()
        post=fn(q,d['coef'],d['bias'],center)
        total=total+residuals(z,post,d)
        del post
    y=total.sign()*total.abs().sqrt()
    y=y/y.norm(dim=-1,keepdim=True).clamp_min_(1.e-6).sqrt_()
    return M.unit(y.flatten(1))
