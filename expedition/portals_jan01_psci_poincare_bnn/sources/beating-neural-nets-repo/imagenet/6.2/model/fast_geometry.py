"""Construct spatial-pooling weights from the compact image-pyramid geometry."""
import numpy as np
import torch
import triton
import triton.language as tl

if __package__:
    from .encoding import LEVEL_MASS,GRID
    from .local_features import pyramid_sizes
else:
    from encoding import LEVEL_MASS,GRID
    from local_features import pyramid_sizes

SIGNS=(-1,1,1,1,1,1,-1,-1,1,-1,1,1,-1,1,1)


@triton.jit
def _make(Meta,Norm,Wt,Basis,Grid,N:tl.constexpr,G:tl.constexpr,BS:tl.constexpr):
    i=tl.program_id(0)*BS+tl.arange(0,BS)
    ok=i<N
    level=tl.full((BS,),0,tl.int32)
    for l in tl.static_range(1,7):
        level+= (i>=tl.load(Meta+l*4)).to(tl.int32)
    base=tl.load(Meta+level*4)
    cy=tl.load(Meta+level*4+1)
    cx=tl.load(Meta+level*4+2)
    mass=tl.load(Meta+level*4+3).to(tl.float32)
    j=i-base
    px=(j%(cx-3)+2).to(tl.float32)/cx
    py=(j//(cx-3)+2).to(tl.float32)/cy
    s=level.to(tl.float32)/3.-1.
    x,y=2*px-1,2*py-1
    tl.store(Wt+i,10.*mass/((cy-3)*(cx-3)),ok)
    for k in tl.static_range(15):
        if k==0: v=x
        elif k==1: v=y
        elif k==2: v=s
        elif k==3: v=x*x
        elif k==4: v=y*y
        elif k==5: v=s*s
        elif k==6: v=x*y
        elif k==7: v=x*s
        elif k==8: v=y*s
        elif k==9: v=x*(x*x-.6)
        elif k==10: v=y*(y*y-.6)
        elif k==11: v=(x*x-1./3.)*y
        elif k==12: v=(y*y-1./3.)*x
        elif k==13: v=(x*x-1./3.)*s
        else: v=(y*y-1./3.)*s
        tl.store(Basis+i*15+k,(v-tl.load(Norm+k))*tl.load(Norm+15+k),ok)
    xx=tl.minimum(tl.maximum(px*G-.5,0.),G-1.)
    yy=tl.minimum(tl.maximum(py*G-.5,0.),G-1.)
    ix,iy=xx.to(tl.int32),yy.to(tl.int32)
    dx,dy=xx-ix,yy-iy
    tl.store(Grid+i*(G*G)+iy*G+ix,(1.-dx)*(1.-dy),ok)
    tl.store(Grid+i*(G*G)+iy*G+ix+1,dx*(1.-dy),ok & (ix+1<G))
    tl.store(Grid+i*(G*G)+(iy+1)*G+ix,(1.-dx)*dy,ok & (iy+1<G))
    tl.store(Grid+i*(G*G)+(iy+1)*G+ix+1,dx*dy,ok & (ix+1<G) & (iy+1<G))


class SpatialGeometry:
    def __init__(self,device,shapes):
        self.items={}
        self.sign=torch.tensor(SIGNS,device=device,dtype=torch.float32)
        for h,w in shapes:
            sizes=pyramid_sizes(h,w)
            form,weights,meta=[],[],[]
            n=0
            for level,(hh,ww) in enumerate(sizes):
                cy,cx=hh//4,ww//4
                y,x=np.mgrid[:cy-3,:cx-3].astype(np.float32)
                x=2*(x.flatten()+2)/cx-1
                y=2*(y.flatten()+2)/cy-1
                s=np.full_like(x,level/3.-1.)
                form.append(np.stack([x,y,s,x*x,y*y,s*s,x*y,x*s,y*s,x*(x*x-.6),y*(y*y-.6),
                                      (x*x-1/3)*y,(y*y-1/3)*x,(x*x-1/3)*s,(y*y-1/3)*s],1))
                weights.append(np.full(len(x),10*LEVEL_MASS[level]/len(x)))
                meta.append([n,cy,cx,LEVEL_MASS[level]])
                n+=len(x)
            f,wt=np.concatenate(form),np.concatenate(weights)
            mu=np.average(f,axis=0,weights=wt)*((np.array(SIGNS)+1)/2)
            inv=1/np.sqrt(np.maximum(np.average((f-mu)**2,axis=0,weights=wt),.015))
            self.items[tuple(sizes)]=(n,torch.tensor(meta,device=device,dtype=torch.int32),
                torch.from_numpy(np.r_[mu,inv].astype('f4')).to(device))

    def get(self,key):
        n,meta,norm=self.items[key]
        wt=torch.empty(n,device=meta.device,dtype=torch.float16)
        basis=wt.new_empty((n,15))
        grid=wt.new_zeros((n,GRID*GRID))
        _make[(triton.cdiv(n,128),)](meta,norm,wt,basis,grid,n,GRID,128)
        return wt,basis,self.sign,grid
