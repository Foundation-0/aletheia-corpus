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

def marks(c,p,mode,whole=None):
    r,g,b=c.unbind(-1)
    light=(r+g+b)/3.
    x=2*(r-g)
    y=1.5*(.5*(r+g)-b)
    if 'norm' in mode or 'root' in mode:
        # Local intensity normalization with a floor on dark areas.
        scale=(120/(light+24)).clamp_max(3.)
        if 'root' in mode:scale=scale.sqrt()
        x=x*scale;y=y*scale
        light=20*(light+9).sqrt()
    u=t.stack([light,x,y],-1)
    m=u.mean(2)
    a,b,e,f=u.unbind(2)
    dif=t.cat([a+b-e-f,a-b+e-f,a-b-e+f],2)/48
    contrast=(m-m.mean(1,True))/50.
    if 'chroma' in mode:
        sat=(m[:,:,1:].square().sum(2,True)+4).sqrt()
        contrast=t.cat([sat/50,m[:,:,1:]/(sat+10)],2)
    if 'rot' in mode:
        # Normal and tangential to the local chroma vector.
        d=m[:,:,1:]
        rad=d/(d.square().sum(2,True)+100).sqrt()
        h=dif.view(*d.shape[:2],3,3)
        diff=h[:,:,:,1:]
        ab=(diff*rad[:,:,None]).sum(3)
        side=(diff*rad.flip(2)[:,:,None]*d.new_tensor([1.,-1.])).sum(3)
        dif=t.cat([h[:,:,:,0],ab,side],2)
    if 'global' in mode:contrast=m.mean(1,True).expand_as(m)/50
    return t.cat([m/50.,dif,contrast,(p*4).expand(len(c),-1,-1)],2)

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
    h,c,p,r=detail(rgb,cfg,axes)
    rad=t.maximum(p[:,0]*.5+.125,p[:,1].abs())
    center=(1.6-2*rad)[None,:,None]**cfg["weight"]
    total=0.
    for side in range(2):
        if side:
            h=flipped(h)
            r=flipped(r)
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
    return unit(y.flatten(1))
def code(x):
    return (x*(16*math.sqrt(x.size(1)))).round().clamp_(-127,127).to(t.int8)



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
class Recognizer:
    def __init__(self,state):
        self.cfg,self.d,self.par=state
        self.device=self.par['gain'].device
        self.axes,geo=prepare(self.cfg,self.device)
        self.resident_bytes=int(32768+geo+sum(
            x.untyped_storage().nbytes() for obj in (self.d,self.par) for x in obj.values()
        ))

    @t.inference_mode()
    def __call__(self,rgb):
        p=rectangle(Image.fromarray(rgb),self.cfg['sizes'][0])
        x=t.from_numpy(p.copy()).to(self.device).unsqueeze(0)
        u=observe(x,self.cfg,self.d,self.axes)
        q=unit(code(u).float()-self.par['center']).half()
        score=classify(q,self.par,self.cfg)
        if not score.isfinite().all().item():
            raise ValueError("nonfinite discriminant")
        return score.topk(5).indices[0].tolist()

@t.inference_mode()
def load(directory):
    state=t.load(os.path.join(directory,'data.pt'),map_location='cuda:0',weights_only=True)
    return Recognizer(state)
