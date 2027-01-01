"""Side information at a different spatial extent than the assignment."""
from vision import *
from path2 import reflect

def subgrid(x,stride):
    # n x n windows anchored at the same half-cell as a 4x4 patch.
    # For stride 3: centres at -4.5,-1.5,1.5,4.5, relative to patch centre.
    b,m,_,d=x.shape
    h=(stride-1)*3//2
    i=t.arange(-h,m+h,device=x.device).clamp_(0,m-1)
    u=x.index_select(1,i).index_select(2,i)
    u=u.unfold(1,3*stride+1,1).unfold(2,3*stride+1,1)
    return u[...,::stride,::stride].permute(0,1,2,4,5,3).reshape(b,(m-3)**2,16*d)

def rawblocks(rgb,cfg):
    b,s=rgb.shape[:2]
    orig=rgb.half().contiguous()
    ds=[]; coords=[]; rawcols=[]; side=[]
    ctx=cfg.get('ctx','')
    for n in cfg['sizes']:
        x=orig if n==s else square_sum(orig,triangle(s,n,rgb.device))
        m=n//cfg['cell']
        z=square_sum(t.cat([gradients(x),x],3),triangle(n,m,rgb.device)).float()
        h=blocks(z[...,:8])
        a=h.sum(-1,True)
        h=(h/(a+32.)).sqrt_()
        ds.append(h)
        col=blocks(z[...,8:]).view(b,-1,2,2,2,2,3).mean((3,5))
        rawcols.append(col.reshape(b,-1,4,3))
        g=(t.arange(m-3,device=rgb.device)+2.)/m-.5
        xx=g.repeat(m-3)
        coords.append(t.stack((xx.abs()*2-.25,g.repeat_interleave(m-3),t.full_like(xx,math.log2(n/144)/4)),1))
        if ctx:
            zz=z
            if ctx in ('surround','match','ring'):
                r=t.arange(m,device=x.device,dtype=t.float32)
                mat=(2.25-(r[:,None]-r[None,:]).abs()).clamp_min_(0)
                zz=square_sum(z.half(),(mat/mat.sum(1,True)).half()).float()
            if ctx in ('surround','remote'):
                v=subgrid(zz[...,:8],3)
                side.append((v/(v.sum(-1,True)+32.)).sqrt_())
            elif ctx in ('match','ring'):
                # 4x4 grid of Hellinger affinities with central patch
                r=subgrid(zz,3).view(b,-1,16,11)
                ref=r.view(b,-1,4,4,11)[:,:,1:3,1:3].mean((2,3))[:,:,None,:]
                def root(u):
                    v=u[...,:8]
                    return (v/(v.sum(3,True)+2.)).sqrt_()
                f=(root(ref)*root(r)).sum(-1)
                c=((r[...,8:]-ref[...,8:]).square().mean(-1)+25).log_()
                side.append(t.cat([f,c],-1))
            elif ctx=='con':
                u=z[...,:8].sum(3,True)
                side.append((blocks(u)+2.).log_())
            elif ctx=='unsigned':
                u=z[...,:4]+z[...,4:8]
                v=blocks(u)
                side.append((v/(v.sum(-1,True)+32.)).sqrt_())
    h=t.cat(ds,1)
    pos=t.cat(coords,0)
    color=t.cat(rawcols,1)
    return h,color,pos,t.cat(side,1) if side else h[:,:,:0]

def rev(h,col,r,ctx):
    g,c=reflect(h,col)
    if ctx in ('surround','remote'):
        r=reflect(r,col)[0]
    elif ctx:
        if ctx=='unsigned':
            r=r.view(*r.shape[:-1],4,4,4).flip([-2,-1]).roll(3,-1).reshape_as(r)
        else:
            r=r.view(*r.shape[:-1],-1,4,4).flip(-1).reshape_as(r)
    return g,c,r

def attachment(c,p,cfg):
    z=more(c,p,cfg)
    # Local opponent color vs neutral value, optional extra saturation channel
    if cfg.get('saturation',False):
        rgb=c.mean(2)
        u=rgb.amax(2,True)-rgb.amin(2,True)
        z=t.cat([z,u/64],2)
    return z
def addside(z,r,d):
    if r.size(-1):
        m=(r.half()@d['spc']).float()+d['spcbias']
        z=t.cat([z,m.clamp_(-4.,4.)],-1)
    return z

def mask(c,p,mode,cfg):
    if mode==0: return None
    pos=t.stack([p[:,0]*.5+.125,p[:,1].abs()],1).amax(1)
    if mode==2:return (1.6-2*pos)[None,:,None]
    if mode==3:
        return (weights(c,p,1).sqrt())
    if mode==4:return ((1.6-2*pos)[None,:,None]**2)
    return weights(c,p,1)

def measure(rgb,cfg,d,mode):
    h,col,pos,r=rawblocks(rgb,cfg)
    g=mask(col,pos,mode,cfg)
    result=0.
    for j in range(1+cfg.get('mirror',1)):
        if j: h,col,r=rev(h,col,r,cfg.get('ctx',''))
        z=project(h,attachment(col,pos,cfg),d)
        z=addside(z,r,d)
        w=posterior(z[:,:,:cfg['route']],d)
        if g is not None:w.mul_(g)
        result=result+moments(z,w,d)
    return result
