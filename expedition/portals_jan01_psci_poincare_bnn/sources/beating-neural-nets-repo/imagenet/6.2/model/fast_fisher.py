"""Fused per-word Fisher statistics for low-latency single-image evaluation."""
from types import MethodType
import torch
import triton
import triton.language as tl
if __package__:
    from .local_features import pyramid_sizes
    from .opponent import local_patches
else:
    from local_features import pyramid_sizes
    from opponent import local_patches


@triton.jit
def _stats(Mom,Loc,Mass,Mu,Var,Prior,Sign,Frame,Out,Norm,K:tl.constexpr,D:tl.constexpr,T:tl.constexpr):
    k=tl.program_id(0)
    b=tl.program_id(1)
    a=tl.arange(0,T)
    valid=a<D
    pc=tl.minimum(a,D-1)
    origin=(b*2*K+k)*2*D
    m=tl.load(Mass+b*2*K+k)+tl.load(Mass+b*2*K+K+k)
    prior=tl.load(Prior+k).to(tl.float32)
    mu=tl.load(Mu+k*D+pc).to(tl.float32)
    var=tl.load(Var+k*D+pc).to(tl.float32)
    s1=tl.load(Mom+origin+pc).to(tl.float32)
    s1+=tl.load(Mom+origin+2*K*D+pc).to(tl.float32)*tl.load(Sign+pc)
    s2=tl.load(Mom+origin+D+pc).to(tl.float32)+tl.load(Mom+origin+2*K*D+D+pc).to(tl.float32)
    first=(s1-m*mu)*tl.rsqrt(var)*tl.rsqrt(prior)
    second=((s2-2.*mu*s1+mu*mu*m)/var-m)*tl.rsqrt(prior)
    loc=(b*2*K+k)*15
    t=tl.minimum(tl.maximum(a-1,0),14)
    v=tl.load(Loc+loc+t).to(tl.float32)+tl.load(Loc+loc+K*15+t).to(tl.float32)*tl.load(Frame+t)
    space=tl.where(a==0,m-1000.*prior,v)*tl.rsqrt(prior)
    base=b*K*(2*D+16)
    tl.store(Out+base+k*D+a,tl.where(first<0.,-1.,1.)*tl.sqrt(tl.abs(first)),valid)
    tl.store(Out+base+K*D+k*D+a,tl.where(second<0.,-1.,1.)*tl.sqrt(tl.abs(second)),valid)
    tl.store(Out+base+2*K*D+k*16+a,tl.where(space<0.,-1.,1.)*tl.sqrt(tl.abs(space)),a<16)
    tl.store(Norm+(b*3)*K+k,tl.sum(tl.where(valid,tl.abs(first),0.),0))
    tl.store(Norm+(b*3+1)*K+k,tl.sum(tl.where(valid,tl.abs(second),0.),0))
    tl.store(Norm+(b*3+2)*K+k,tl.sum(tl.where(a<16,tl.abs(space),0.),0))


@triton.jit
def _finish(Out,Norm,Dest,K:tl.constexpr,D:tl.constexpr,T:tl.constexpr):
    i=tl.program_id(0)*T+tl.arange(0,T)
    b=tl.program_id(1)
    g=tl.where(i<K*D,0,tl.where(i<2*K*D,1,2))
    inv=tl.rsqrt(tl.load(Norm+b*3+g)/(K*tl.where(g==2,16,D))+.0000000001)
    ptr=b*K*(2*D+16)+i
    tl.store(Dest+ptr,tl.load(Out+ptr,i<K*(2*D+16),0)*inv,i<K*(2*D+16))


def encode(self,x,geom,need_global=True):
    wt,basis,frame,grid=geom
    b,n,d=x.shape
    xx=torch.cat([x,x.square()],2)
    logits=torch.addmm(self.offset,xx.reshape(b*n,2*d),self.A)
    p=logits.view(b,n,2*self.k).softmax(2)*wt.view(1,n,1)
    pt=p.transpose(1,2)
    spatial=grid.T@p if grid is not None else None
    if not need_global: return None,spatial
    mass=p.sum(1,dtype=torch.float32)
    mom=torch.bmm(pt,xx)
    loc=pt@basis
    out=torch.empty((b,self.k*(2*d+16)),device=x.device)
    norms=torch.empty((b,3,self.k),device=x.device)
    _stats[(self.k,b)](mom,loc,mass,self.mu,self.var,self.prior,self.sign,frame,out,norms,self.k,d,triton.next_power_of_2(d))
    value=torch.empty_like(out,dtype=torch.float16)
    _finish[(triton.cdiv(out.shape[1],256),b)](out,norms.sum(2),value,self.k,d,256)
    return value,spatial


def maps(self,images,want_global=True):
    sizes=pyramid_sizes(*images.shape[1:3])
    geo=self.base.cache.get(tuple(sizes))
    models=[*self.base.words,self.word]
    levels=list(local_patches(images,sizes))
    maps_,features=[],[]
    for j,model in enumerate(models):
        raw=torch.cat([v[j] for v in levels],1)
        f,h=model.encode(model.project(raw),geo,want_global)
        features.append(f)
        maps_.append(h)
    return features,maps_


def install(encoder):
    mixtures=[*encoder.base.words,encoder.base.region]
    if encoder.op:
        mixtures.extend([encoder.op.word,encoder.op.region])
        encoder.op.maps=MethodType(maps,encoder.op)
    for mixture in mixtures:
        if mixture is not None: mixture.encode=MethodType(encode,mixture)
