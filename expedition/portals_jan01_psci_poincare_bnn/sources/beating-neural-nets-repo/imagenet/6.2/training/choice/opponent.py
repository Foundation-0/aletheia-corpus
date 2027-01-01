"""Opponent-color SIFT and local self-similarity on a common patch grid."""
from pathlib import Path
import numpy as np
import torch
import torch.nn.functional as F
import triton
import triton.language as tl
from triton.language.extra.cuda import libdevice

if __package__:
    from .local_features import _rgb,_cells,_patches,pyramid_sizes,mirror_perms
    from .encoding import Mixture,geometry,region_input,power_normalize
else:
    from local_features import _rgb,_cells,_patches,pyramid_sizes,mirror_perms
    from encoding import Mixture,geometry,region_input,power_normalize


@triton.jit
def _chrom(P,b,y,x,H:tl.constexpr,W:tl.constexpr):
    r,g,bb=_rgb(P,b,y,x,H,W)
    inv=1./(.30+r+g+bb)
    return (r-g)*inv,(bb-.5*(r+g))*inv


@triton.jit
def _chrom_cells(P,O,H:tl.constexpr,W:tl.constexpr,T:tl.constexpr):
    c=tl.program_id(0)*T+tl.arange(0,T)
    b=tl.program_id(1)
    j=tl.arange(0,64)
    y=(c//(W//4)*4)[:,None]+(j//8)[None,:]-2
    x=(c%(W//4)*4)[:,None]+(j%8)[None,:]-2
    wt=(1.-tl.abs(j%8-3.5)*.25)*(1.-tl.abs(j//8-3.5)*.25)/16
    ul,vl=_chrom(P,b,y,x-1,H,W)
    ur,vr=_chrom(P,b,y,x+1,H,W)
    ut,vt=_chrom(P,b,y-1,x,H,W)
    ub,vb=_chrom(P,b,y+1,x,H,W)
    nc=(W//4)*(H//4)
    addr=O+(b*nc+c)*16
    for plane in tl.static_range(2):
        if plane==0: dx,dy=ur-ul,ub-ut
        else: dx,dy=vr-vl,vb-vt
        mag=tl.sqrt(dx*dx+dy*dy)*wt[None,:]
        angle=libdevice.atan2(dy,dx)*(4./3.141592653589793)+8
        angle-=8*tl.floor(angle*.125)
        for k in tl.static_range(8):
            dist=tl.abs(angle-k)
            val=mag*tl.maximum(0.,1.-tl.minimum(dist,8.-dist))
            tl.store(addr+8*plane+k,tl.sum(val,1),c<nc)


@triton.jit
def _op_patch(C,Ch,O,S,CY:tl.constexpr,CX:tl.constexpr,T:tl.constexpr):
    p=tl.program_id(0)*T+tl.arange(0,T)
    b=tl.program_id(1)
    n=(CY-3)*(CX-3)
    sy,sx=p//(CX-3),p%(CX-3)
    base=(b*CY+sy)*CX+sx
    j=tl.arange(0,128)
    y,x,k=j//32,j//8%4,j%8
    w=tl.where((x==0)|(x==3),.7788,1.)*tl.where((y==0)|(y==3),.7788,1.)
    for g in tl.static_range(2):
        v=tl.load(Ch+(base[:,None]+(y*CX+x)[None,:])*16+g*8+k[None,:],p[:,None]<n,0).to(tl.float32)
        v*=w[None,:]
        clip=.20*tl.sqrt(tl.sum(v*v,1)+.00001)
        v=tl.minimum(v,clip[:,None])
        root=tl.sqrt(v/(tl.sum(v,1)+.003)[:,None])
        tl.store(O+((b*n+p)*256)[:,None]+g*128+j[None,:],root,p[:,None]<n)
    # Similarity of four patch cells to neighbors on three concentric rings.
    q=tl.arange(0,128)
    cell,ring,a=q//24,q%24//8,q%8
    yy=sy[:,None]+(1+cell//2)[None,:]
    xx=sx[:,None]+(1+cell%2)[None,:]
    r=tl.where(ring==0,1,tl.where(ring==1,3,5))
    ox=tl.where((a==0)|(a==1)|(a==7),1,tl.where((a==3)|(a==4)|(a==5),-1,0))
    oy=tl.where((a>=1)&(a<=3),1,tl.where((a>=5)&(a<=7),-1,0))
    ny=tl.maximum(0,tl.minimum(CY-1,yy+(oy*r)[None,:]))
    nx=tl.maximum(0,tl.minimum(CX-1,xx+(ox*r)[None,:]))
    f=C+((b*CY+yy)*CX+xx)*24
    h=C+((b*CY+ny)*CX+nx)*24
    valid=(p[:,None]<n)&(q[None,:]<96)
    d0=tl.load(f+8,valid,0).to(tl.float32)-tl.load(h+8,valid,0).to(tl.float32)
    d1=tl.load(f+9,valid,0).to(tl.float32)-tl.load(h+9,valid,0).to(tl.float32)
    d2=tl.load(f+10,valid,0).to(tl.float32)-tl.load(h+10,valid,0).to(tl.float32)
    s0=tl.load(f+11,valid,0).to(tl.float32)
    s1=tl.load(h+11,valid,0).to(tl.float32)
    color=tl.exp(-(d0*d0+.40*(d1*d1+d2*d2))/(.006+1.5*(s0*s0+s1*s1)))
    aa=tl.full((T,128),.0005,tl.float32)
    bb=tl.full((T,128),.0005,tl.float32)
    ab=tl.full((T,128),.0005,tl.float32)
    for k in tl.static_range(8):
        u=tl.load(f+k,valid,0).to(tl.float32)
        v=tl.load(h+k,valid,0).to(tl.float32)
        aa+=u
        bb+=v
        ab+=tl.sqrt(u*v)
    dest=S+((b*n+p)*192)[:,None]+q[None,:]
    tl.store(dest,color,valid)
    tl.store(dest+96,ab*tl.rsqrt(aa*bb),valid)


def local_patches(images,sizes):
    b=len(images)
    raw=images.permute(0,3,1,2).float()
    for i,(h,w) in enumerate(sizes):
        im=images if i==0 else F.interpolate(raw,size=(h,w),mode='bilinear',align_corners=False,
                   antialias=True).permute(0,2,3,1).contiguous()
        cy,cx=h//4,w//4
        cells=torch.empty((b,cy*cx,24),device=im.device,dtype=torch.float16)
        chrom=cells.new_empty((b,cy*cx,16))
        _cells[(triton.cdiv(cy*cx,8),b)](im,cells,h,w,8)
        _chrom_cells[(triton.cdiv(cy*cx,8),b)](im,chrom,h,w,8)
        n=(cy-3)*(cx-3)
        gray=cells.new_empty((b,n,128))
        col=cells.new_empty((b,n,144))
        op=cells.new_empty((b,n,256))
        ss=cells.new_empty((b,n,192))
        _patches[(triton.cdiv(n,4),b)](cells,gray,col,cy,cx,4)
        _op_patch[(triton.cdiv(n,4),b)](cells,chrom,op,ss,cy,cx,4)
        yield gray,col,torch.cat([gray,op,ss,col[:,:,:64]],2)


def mirror_op():
    sift,color=mirror_perms()
    ss=np.arange(96).reshape(2,2,3,8)[:,::-1,:,:][:,:,:,(4-np.arange(8))%8].reshape(-1)
    return np.r_[sift,sift+128,sift+256,ss+384,ss+480,color[:64]+576]


def compact_word(word,f,h):
    b=len(f)
    k,d=word.k,word.d
    a,v,l=f.split([k*d,k*d,k*16],dim=1)
    # Three-by-three spatial counts with the orientation-specific frame reflected back.
    p,q=h.float().reshape(b,3,4,3,4,2*k).sum((2,4)).chunk(2,dim=-1)
    hist=p+q.flip(2)
    spatial=power_normalize(hist*word.prior.rsqrt())
    return torch.cat([a,v.reshape(b,k,d)[:,:,:32].reshape(b,-1),l,spatial],1)


class OpponentEncoder:
    def __init__(self,base,directory,device):
        p=Path(directory)
        self.base=base
        self.word=Mixture(p/'opponent.npz',device)
        self.region=Mixture(p/'opregion.npz',device) if (p/'opregion.npz').exists() else None
        self.device=device

    def maps(self,images,want_global=True):
        sizes=pyramid_sizes(*images.shape[1:3])
        key=tuple(sizes)
        geo=self.base.cache.get(key)
        if geo is None:
            geo=geometry(sizes,self.device)
            self.base.cache[key]=geo
        models=[*self.base.words,self.word]
        parts=[[],[],[]]
        for raw in local_patches(images,sizes):
            for dest,model,v in zip(parts,models,raw):
                dest.append(model.project(v))
        maps,features=[],[]
        for word,x in zip(models,parts):
            f,h=word.encode(torch.cat(x,1),geo,want_global)
            features.append(f)
            maps.append(h)
        return features,maps

    def features(self,images,streams=None):
        low,maps=self.maps(images)
        streams=streams or ['shape','color','region','opponent','opregion']
        out=dict(shape=low[0],color=low[1])
        if 'region' in streams:
            old=self.base.region
            raw=region_input(maps[:2],self.base.masks)
            out['region']=old.encode(old.project(raw),self.base.rgeo)[0]
        if 'opregion' in streams:
            raw=region_input(maps,self.base.masks)
            out['opregion']=self.region.encode(self.region.project(raw),self.base.rgeo)[0]
        if 'opponent' in streams:
            out['opponent']=compact_word(self.word,low[2],maps[2])
        return out
