"""Hand-designed descriptors, a diagonal Gaussian mixture and pooled statistics."""
import math, torch as t
import numpy as np
from PIL import Image

def unit(x,eps=1.e-8):
    return x/x.norm(dim=-1,keepdim=True).clamp_min(eps)

def triangle(src,dst,dev):
    a=(t.arange(dst,device=dev,dtype=t.float32)+.5)*(src/dst)
    b=t.arange(src,device=dev,dtype=t.float32)+.5
    f=(1-(a[:,None]-b[None,:]).abs()/max(1.,src/dst)).clamp_min_(0)
    return (f/f.sum(1,True)).half()

def square_sum(x,M):
    b,s,_,c=x.shape
    d=len(M)
    x=(M@x.view(b,s,s*c)).view(b*d,s,c)
    return (M@x).view(b,d,d,c)

def gradients(x):
    # Soft assignment to signed 45-degree bins.
    p=x.mean(-1).float()
    dx=p.roll(-1,2)-p.roll(1,2)
    dy=p.roll(-1,1)-p.roll(1,1)
    dx[:,:,0]=dx[:,:,-1]=dy[:,0]=dy[:,-1]=0
    mag=(dx.square()+dy.square()).sqrt_()
    u=t.atan2(dy,dx).mul_(4/math.pi).add_(8)
    k=u.long()
    r=(u-k)*mag
    a=x.new_zeros((*p.shape,8))
    a.scatter_(3,(k%8)[...,None],(mag-r).half()[...,None])
    a.scatter_(3,((k+1)%8)[...,None],r.half()[...,None])
    return a

def blocks(c,m=4):
    n=c.size(1)-m+1
    return c.unfold(1,m,1).unfold(2,m,1).permute(0,1,2,4,5,3).reshape(c.size(0),n*n,-1)

def local(rgb,cfg):
    b=rgb.size(0)
    s=rgb.size(1)
    orig=rgb.half().contiguous()
    ds=[]
    coords=[]
    rawcols=[]
    for n in cfg['sizes']:
        x=orig if n==s else square_sum(orig,triangle(s,n,rgb.device))
        m=n//cfg['cell']
        z=square_sum(t.cat([gradients(x),x],3),triangle(n,m,rgb.device)).float()
        h=blocks(z[...,:8])
        # RootSIFT with contrast floor.
        h=(h/(h.sum(-1,True)+32.)).sqrt_()
        ds.append(h)
        col=blocks(z[...,8:]).view(b,-1,4,4,3)
        col=col.view(b,-1,2,2,2,2,3).mean((3,5))
        rawcols.append(col.reshape(b,-1,4,3))
        g=(t.arange(m-3,device=rgb.device)+2.)/m-.5
        xx=g.repeat(m-3)
        coords.append(t.stack((xx.abs()*2-.25,g.repeat_interleave(m-3),t.full_like(xx,math.log2(n/144)/4)),1))
    h=t.cat(ds,1)
    pos=t.cat(coords,0)
    color=t.cat(rawcols,1)
    return h,color,pos

def more(col,pos,cfg):
    b=col.size(0)
    center=col.mean(2)
    fun=[]
    if cfg['color']:
        y=center.mean(2)
        r,g,bl=center.unbind(2)
        co=t.stack((y-115,(r-g)*2,(.5*(r+g)-bl)*1.5),2)
        diff=col-center.unsqueeze(2)
        fun=[co/50.,diff.flatten(2)/32.]
    if cfg['position']:
        fun.append((pos*4).expand(b,-1,-1))
    if fun: return t.cat(fun,2)
    return center[:,:,:0]

def project(h,extra,d):
    z=(h.half()@d['pc']).float()+d['pcbias']
    if extra.size(-1):
        z=t.cat([z,(extra-d['offset'])*d['scale']],-1)
    return z.clamp_(-4,4)

def posterior(x,d):
    # GMM quadratic discriminants
    a=t.cat((x,x.square()),-1).half()
    u=(a@d['coef']).float()
    u.add_(d['bias'])
    return t.softmax(u,dim=-1)

def weights(col,pos,mode):
    if mode==0: return None
    # Color deviation relative to a frame around this picture.
    c=col.mean(2)
    p=t.stack([pos[:,0]*.5+.125,pos[:,1].abs()],1).amax(1)
    mask=(p>.375).float()
    mu=((c*mask[None,:,None]).sum(1,True)/mask.sum())
    dev=(c-mu).square().mean(2)
    border=((dev*mask[None,:]).sum(1,True)/mask.sum())
    strength=((dev+400)/(border+400)).sqrt().clamp_(.35,2.5)
    return (strength*(1.6-2*p)[None,:])[:,:,None]

def encode(rgb,cfg,d,mode=0):
    h,col,pos=local(rgb,cfg)
    z=project(h,more(col,pos,cfg),d)
    w=posterior(z,d)
    adj=weights(col,pos,mode)
    if adj is not None: w.mul_(adj)
    return moments(z,w,d)

def moments(z,w,d):
    e=w.sum(1).unsqueeze(-1)
    v=t.cat([z,z.square()],2)
    f=t.bmm(w.transpose(1,2).half(),v.half(),out_dtype=t.float32)
    m,v=f.chunk(2,2)
    u=d['mu']
    inv=d['inv']
    a=(m-u*e)*inv
    b=(v-2*m*u+e*(u.square()-inv.reciprocal().square()))*inv.square()
    a=t.cat(((e-w.size(1)*d['prior']),a,.707107*b),2)
    a=a/d['prior'].sqrt()
    return a

def power(a,p=.5):
    return unit((a.sign()*a.abs().pow(p)).flatten(1))
