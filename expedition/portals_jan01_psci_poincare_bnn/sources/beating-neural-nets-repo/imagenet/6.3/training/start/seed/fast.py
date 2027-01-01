"""One statistical recognizer for a single RGB photograph."""
import math
import os
import numpy as np
from PIL import Image
import torch as t

def unit(x):
    return x/x.norm(dim=-1,keepdim=True).clamp_min(1.e-8)

def triangle(src,dst,dev):
    u=(t.arange(dst,device=dev,dtype=t.float32)+.5)*(src/dst)
    v=t.arange(src,device=dev,dtype=t.float32)+.5
    a=(1-(u[:,None]-v[None,:]).abs()/(src/dst)).clamp_min_(0)
    return (a/a.sum(1,True)).half()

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

def descriptor(h):
    return (h/(h.sum(-1,True)+32)).sqrt_()

def rectangle(im,short,zoom=1.):
    w,h=im.size
    u=min(w,h)
    units=min(9,6*max(w,h)//u)
    v=u*units/6
    x,y=(v,u) if w>=h else (u,v)
    x,y=x*zoom,y*zoom
    l=(w-x)*.5
    top=(h-y)*.5
    if units==6 and zoom==1.:
        l,top=int(l),int(top)
    long=short*units//6
    size=(long,short) if w>=h else (short,long)
    return np.asarray(im.resize(size,Image.Resampling.BILINEAR,box=(l,top,l+x,top+y)))
def scalemap(src,dst,step,dev):
    # Keep step identical on both axes. Crop fractional unused margins.
    u=(t.arange(dst,device=dev,dtype=t.float32)+.5)*step+(src-dst*step)*.5
    v=t.arange(src,device=dev,dtype=t.float32)+.5
    a=(1-(u[:,None]-v[None,:]).abs()/step).clamp_min_(0)
    return (a/a.sum(1,True)).half()
def resample(z,a,b):
    n,h,w,c=z.shape
    y=(a@z.reshape(n,h,w*c)).view(n*len(a),w,c)
    return (b@y).view(n,len(a),len(b),c)
def grid(z,gap):
    n,h,w,c=z.shape
    if gap!=1:
        pad=(gap-1)*3//2
        r=t.arange(-pad,h+pad,device=z.device).clamp_(0,h-1)
        s=t.arange(-pad,w+pad,device=z.device).clamp_(0,w-1)
        z=z.index_select(1,r).index_select(2,s)
    a=z.unfold(1,3*gap+1,1).unfold(2,3*gap+1,1)
    return a[...,::gap,::gap].permute(0,1,2,4,5,3).reshape(n,(h-3)*(w-3),16*c)
def smooth(m,dev):
    r=t.arange(m,device=dev,dtype=t.float32)
    a=(2.25-(r[:,None]-r[None,:]).abs()).clamp_min_(0)
    return (a/a.sum(1,True)).half()


# The same 1D resampling operators occur in many scales and both axes.
# Keep only nonzero entries and allocate any dense work matrices per call.
def sparse(a):
    i=a.flatten().nonzero().flatten()
    return a.shape,i,a.flatten().index_select(0,i)

def dense(op):
    shape,idx,v=op
    out=v.new_zeros(shape)
    out.view(-1).scatter_(0,idx,v)
    return out

def prepare(cfg,device):
    axes={}
    s=cfg['sizes'][0]
    ds=cfg['cell']
    nbytes=0
    for u in range(6,10):
        for n in cfg['sizes']:
            l=s*u//6
            m=(n*l//s)//ds
            ops=(sparse(scalemap(l,m*ds,s/n,device)),sparse(triangle(m*ds,m,device)),
                 sparse(smooth(m,device)))
            g=(t.arange(m-3,device=device)+2.)/m-.5
            coord=(g,g.abs()*2-.25)
            axes[l,n]=ops,coord
            nbytes+=sum(x.untyped_storage().nbytes() for _,i,v in ops for x in (i,v))
            nbytes+=sum(x.untyped_storage().nbytes() for x in coord)
    return axes,nbytes

def detail(rgb,cfg,axes):
    b,h,w=rgb.shape[:3]
    source=rgb.half()
    hs=[];colors=[];coords=[];wide=[]
    for n in cfg['sizes']:
        top,gy=axes[h,n]
        left,gx=axes[w,n]
        m1=len(gy[0])+3
        m2=len(gx[1])+3
        if n==min(h,w) and h==m1*cfg['cell'] and w==m2*cfg['cell']:
            x=source
        else:
            x=resample(source,dense(top[0]),dense(left[0]))
        u=resample(t.cat([directions(x),x],3),dense(top[1]),dense(left[1])).float()
        z=u[...,:8]
        hs.append(descriptor(grid(z,1)))
        c=grid(u[...,8:],1).view(b,-1,2,2,2,2,3).mean((3,5))
        colors.append(c.reshape(b,-1,4,3))
        y,x=t.meshgrid(gy[0],gx[1],indexing='ij')
        coords.append(t.stack([x,y,t.full_like(x,math.log2(n/144)/4)],2).view(-1,3))
        v=resample(z.half(),dense(top[2]),dense(left[2])).float()
        wide.append(descriptor(grid(v,3)))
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

def observe(rgb,cfg,d,axes):
    h,c,p,r=detail(rgb,cfg,axes)
    radius=t.maximum(p[:,0]*.5+.125,p[:,1].abs())
    weight=(1.6-2*radius)[None,:,None]**cfg["weight"]
    if cfg.get("repoint",2.)!=2.:
        u=(1.6-2*radius)[None,:,None]**cfg["repoint"]
        weight=u*(weight.sum()/u.sum())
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


def expand(info):
    b=info['packed']
    # A two-bit word contains four groups along the dimension axis.
    if b.ndim==3 and b.size(1)==1:
        shifts=t.arange(0,8,2,device=b.device,dtype=t.uint8)
        w=((b>>shifts[None,:,None])&3).flatten(1).half()-1.5
        if "scale" in info:
            w.view(1000,-1,193).mul_(info["scale"][:,:,None])
        return w
    if b.ndim==3:
        # A group of eight signed three-bit values uses two low-bit bytes and one high-bit byte.
        lo=b[:,:2].unsqueeze(1)
        hi=b[:,2].unsqueeze(1)
        shifts=t.arange(0,8,2,device=b.device,dtype=t.uint8)
        low=((lo>>shifts[None,:,None,None])&3).flatten(1,2)
        shift=t.arange(8,device=b.device,dtype=t.uint8)
        index=(low+(((hi>>shift[None,:,None])&1)<<2)).flatten(1)
        if "levels" in info:
            return info["levels"].half().index_select(0,index.view(-1).int()).view_as(index)
        return index.half()-3.5
    return t.stack([b&15,b>>4],2).flatten(1).half()-7

def adjust(score,info,count=10,rate=0.):
    if 'freq' not in info:
        return score
    v=score/score.std(1,keepdim=True).clamp_min(1.e-8)-info['freq']
    if 'table' in info:
        a,g=v.topk(count)
        # Evidence from the identities of the other high-scoring categories.
        c=info['table'][g[:,:,None],g[:,None,:]].float()
        if rate:
            # Likelihood over rivals, excluding the candidate itself.
            z=(a[:,None,:]*rate).expand_as(c).clone()
            z.diagonal(dim1=1,dim2=2).fill_(-t.inf)
            effect=(c*z.softmax(2)).sum(2)*(count-1)
        else:
            effect=c.sum(2)
        v.scatter_(1,g,a+effect*info['eta'])
    return v

def score(q,info,count=10,rate=0.):
    w=expand(info)
    s=t.mm(q,w.T,out_dtype=t.float32)*info['gain']
    return adjust(s,info,count,rate)

class Recognizer:
    def __init__(self,state):
        self.cfg,self.d,self.info=state
        self.axes,extra=prepare(self.cfg,self.info["gain"].device)
        self.resident_bytes=int(32768+extra+sum(a.untyped_storage().nbytes()
            for group in (self.d,self.info) for a in group.values()))

    @t.inference_mode()
    def __call__(self,rgb):
        pic=rectangle(Image.fromarray(rgb),self.cfg['sizes'][0],self.cfg.get("zoom",1.))
        x=t.from_numpy(pic.copy()).to(self.info['gain'].device).unsqueeze(0)
        v=code(observe(x,self.cfg,self.d,self.axes))
        q=unit(v.float()-self.info['center']).half()
        return score(q,self.info,self.cfg.get("count",10),self.cfg.get("rate",0.)).topk(5).indices[0].tolist()

@t.inference_mode()
def load(directory):
    state=t.load(os.path.join(directory,'data.pt'),map_location='cuda:0',weights_only=True)
    return Recognizer(state)
