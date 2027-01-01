"""Single-picture classifier. All arrays apart from the loaded statistics are temporary."""
import os
import math
import numpy as np
import torch as t
from PIL import Image

def crop(rgb):
    h,w=rgb.shape[:2]
    a=min(h,w)
    l,r=(w-a)//2,(h-a)//2
    box=(l,r,l+a,r+a)
    return np.array(Image.fromarray(rgb).resize((288,288),Image.Resampling.BILINEAR,box=box))

def unit(x):
    return x/x.norm(dim=-1,keepdim=True).clamp_min(1.e-8)

def triangle(src,dst,dev):
    u=(t.arange(dst,device=dev,dtype=t.float32)+.5)*(src/dst)
    v=t.arange(src,device=dev,dtype=t.float32)+.5
    a=(1-(u[:,None]-v[None,:]).abs()/(src/dst)).clamp_min_(0)
    return (a/a.sum(1,True)).half()

def resize(z,m):
    """Use separable weights on square, channels-last arrays."""
    b,h,_,c=z.shape
    n=len(m)
    a=(m@z.reshape(b,h,h*c)).view(b*n,h,c)
    return (m@a).view(b,n,n,c)

def directions(x):
    p=x.mean(-1).float()
    dx=p.roll(-1,2)-p.roll(1,2)
    dy=p.roll(-1,1)-p.roll(1,1)
    dx[:,:,0]=dx[:,:,-1]=dy[:,0]=dy[:,-1]=0
    mag=(dx.square()+dy.square()).sqrt_()
    phi=t.atan2(dy,dx).mul_(4/math.pi).add_(8)
    i=phi.int()
    frac=(phi-i)*mag
    a=x.new_zeros((*p.shape,8))
    a.scatter_(3,(i%8).long()[...,None],(mag-frac).half()[...,None])
    a.scatter_(3,((i+1)%8).long()[...,None],frac.half()[...,None])
    return a

def windows(z,gap):
    b,m,_,d=z.shape
    if gap!=1:
        pad=(gap-1)*3//2
        idx=t.arange(-pad,m+pad,device=z.device).clamp_(0,m-1)
        z=z.index_select(1,idx).index_select(2,idx)
    a=z.unfold(1,3*gap+1,1).unfold(2,3*gap+1,1)
    return a[...,::gap,::gap].permute(0,1,2,4,5,3).reshape(b,(m-3)**2,16*d)

def descriptor(h):
    return (h/(h.sum(-1,True)+32)).sqrt_()

def patches(rgb,cfg):
    b,s=rgb.shape[:2]
    dev=rgb.device
    source=rgb.half()
    hs=[];colors=[];coords=[];wide=[]
    for n in cfg['sizes']:
        m=n//cfg['cell']
        x=source if s==n else resize(source,triangle(s,n,dev))
        u=resize(t.cat([directions(x),x],3),triangle(n,m,dev)).float()
        h=u[...,:8]
        hs.append(descriptor(windows(h,1)))
        c=windows(u[...,8:],1).view(b,-1,2,2,2,2,3).mean((3,5))
        colors.append(c.reshape(b,-1,4,3))
        g=(t.arange(m-3,device=dev)+2.)/m-.5
        dx=g.repeat(m-3).abs()*2-.25
        coords.append(t.stack([dx,g.repeat_interleave(m-3),t.full_like(dx,math.log2(n/144)/4)],1))
        r=t.arange(m,device=dev,dtype=t.float32)
        filt=(2.25-(r[:,None]-r[None,:]).abs()).clamp_min_(0)
        v=resize(h.half(),(filt/filt.sum(1,True)).half()).float()
        wide.append(descriptor(windows(v,3)))
    return t.cat(hs,1),t.cat(colors,1),t.cat(coords),t.cat(wide,1)

def flipped(h):
    # Horizontal reversal maps signed angle bin k to (4-k) modulo 8.
    return h.view(*h.shape[:-1],4,4,8).flip([-2,-1]).roll(5,-1).reshape_as(h)

def marks(c,p):
    rgb=c.mean(2)
    r,g,b=rgb.unbind(2)
    co=t.stack([rgb.mean(2)-115,2*(r-g),1.5*(.5*(r+g)-b)],2)
    return t.cat([co/50.,(c-rgb[:,:,None]).flatten(2)/32.,(p*4).expand(len(c),-1,-1)],2)

def stats(z,w,d,npatch):
    # Standardized first and second residuals with occupancy.
    e=w.sum(1).unsqueeze(-1)
    v=t.cat([z,z.square()],2)
    a=t.bmm(w.transpose(1,2).half(),v.half(),out_dtype=t.float32)
    first,second=a.chunk(2,2)
    u=d['mu']
    inv=d['inv']
    p=d['prior']
    mean=(first-u*e)*inv
    var=(second-2*first*u+e*(u.square()-inv.reciprocal().square()))*inv.square()
    return t.cat([e-npatch*p,mean,.707107*var],2)/p.sqrt()

def observe(rgb,cfg,d):
    h,c,p,r=patches(rgb,cfg)
    radius=t.maximum(p[:,0]*.5+.125,p[:,1].abs())
    weight=(1.6-2*radius)[None,:,None]
    total=0.
    for side in range(2):
        if side:
            h=flipped(h)
            r=flipped(r)
            c=c.view(*c.shape[:-2],2,2,3).flip(-2).reshape_as(c)
        a=(h.half()@d['pc']).float()+d['pcbias']
        b=(r.half()@d['spc']).float()+d['spcbias']
        m=(marks(c,p)-d['offset'])*d['scale']
        z=t.cat([a,m,b],2).clamp_(-4.,4.)
        route=z[:,:,:cfg['route']]
        q=t.cat([route,route.square()],2).half()
        # Posterior of a diagonal Gaussian mixture over local shape.
        w=t.softmax((q@d['coef']).float()+d['bias'],dim=-1)
        total=total+stats(z,w.mul_(weight),d,h.size(1))
    y=total.sign()*total.abs().sqrt()
    y=y/y.norm(dim=-1,keepdim=True).clamp_min_(1.e-6).sqrt_()
    return unit(y.flatten(1))

def code(x):
    return (x*(16*math.sqrt(x.size(1)))).round().clamp_(-127,127).to(t.int8)

def expand(bytes_):
    return t.stack([bytes_&15,bytes_>>4],2).flatten(1).half()-7

def score(q,info):
    w=expand(info['packed'])
    return t.mm(q,w.T,out_dtype=t.float32)*info['gain']

class Recognizer:
    def __init__(self,state):
        self.cfg,self.d,self.info=state
        # Reserve some extra bytes for the numeric configuration too.
        self.resident_bytes=int(4096+sum(a.untyped_storage().nbytes()
            for group in (self.d,self.info) for a in group.values()))

    @t.inference_mode()
    def __call__(self,rgb):
        x=t.from_numpy(crop(rgb)).to(self.info['gain'].device).unsqueeze(0)
        v=code(observe(x,self.cfg,self.d))
        q=unit(v.float()-self.info['center']).half()
        return score(q,self.info).topk(5).indices[0].tolist()

@t.inference_mode()
def load(directory):
    state=t.load(os.path.join(directory,'data.pt'),map_location='cuda:0',weights_only=True)
    return Recognizer(state)
