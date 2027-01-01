"""Evaluate several crops of the same photo with one pass over each packed matrix."""
import torch
import triton
import triton.language as tl
if __package__:
    from .weighting import hadamard
    from .density import joint_embedding
else:
    from weighting import hadamard
    from density import joint_embedding


@triton.jit
def _products(X,P,S,T,O,D:tl.constexpr,C:tl.constexpr,STRIDE:tl.constexpr,OFFSET:tl.constexpr,
              NT:tl.constexpr,BITS:tl.constexpr,G:tl.constexpr,V:tl.constexpr,
              BM:tl.constexpr,BN:tl.constexpr):
    i=tl.program_id(0)*BM+tl.arange(0,BM)
    j=tl.program_id(1)*BN+tl.arange(0,BN)
    group=j//G
    adr=i[:,None]*(C*BITS//(G*8))+(group*BITS//8)[None,:]
    code=tl.load(P+adr,i[:,None]<D,0).to(tl.int32)
    if BITS==12:
        code|=tl.load(P+adr+1,i[:,None]<D,0).to(tl.int32)<<8
    elif BITS==3:
        code|=tl.load(P+adr+1,(i[:,None]<D)&((group*BITS%8>5)[None,:]),0).to(tl.int32)<<8
    idx=(code>>((group*BITS)%8)[None,:])&((1<<BITS)-1)
    w=tl.load(T+idx*G+(j%G)[None,:]).to(tl.float32)
    scale=tl.load(S+i,i<D,0).to(tl.float32)
    w=(w*scale[:,None]).to(tl.float16).to(tl.float32)
    for v in tl.static_range(V):
        x=tl.load(X+v*STRIDE+OFFSET+i,i<D,0).to(tl.float32)
        target=((v*NT+OFFSET//BM+tl.program_id(0))*C)+j
        tl.store(O+target,tl.sum(w*x[:,None],0))


def project(w,x,groups=None):
    if len(x)==1:
        if groups: return w.components(x,groups)
        return w(x),None
    if not w.rotated:
        assert not groups
        return torch.cat([w(v) for v in x.split(1)]),None
    bm,bn=128,min(32,w.latent)
    nt=triton.cdiv(w.d,bm)
    out=torch.empty((len(x),nt,w.latent),device=x.device)
    ranges=w.bands or [(w.d,w.bits,w.vector_dim or 1,w.packed,w.scales,w.table)]
    off=0
    for d,b,g,p,s,t in ranges:
        _products[(triton.cdiv(d,bm),w.latent//bn)](x,p,s,t,out,d,w.latent,w.d,off,nt,b,g,len(x),bm,bn)
        off+=d
    s=((hadamard(out.sum(1))*w.sign)[:,:w.c]+w.bias)/1024.
    contrib=None
    if groups:
        parts=torch.stack([t.sum(0) for t in out[0].split([d//bm for d in groups])])
        contrib=((hadamard(parts)*w.sign)[:,:w.c]/1024.)[None,:,:]
        s[0]=contrib.sum(1)[0]+w.bias/1024.
    return s,contrib


class Head:
    def __init__(self,weight): self.weight=weight

    def __call__(self,x):
        return project(self.weight,x)[0]


@triton.jit
def _lookups(Table,Codes,Out,G:tl.constexpr,N:tl.constexpr,NG:tl.constexpr,BP:tl.constexpr):
    p=tl.program_id(0)*BP+tl.arange(0,BP)
    v=tl.program_id(1)
    g=tl.arange(0,NG)
    q=tl.load(Codes+p[:,None]*G+g[None,:],g[None,:]<G,0).to(tl.int32)
    t=tl.load(Table+(v*G+g[None,:])*256+q,g[None,:]<G,0).to(tl.float32)
    tl.store(Out+v*N+p,tl.sum(t,1))


def density(den,s,h):
    if len(s)==1: return den(s,h)
    z=joint_embedding(s,h,den.param,den.mix)
    g,_,d=den.book.shape
    lookup=torch.bmm(z.reshape(len(z),g,d).transpose(0,1),den.book.transpose(1,2)).transpose(0,1).contiguous()
    n=len(den.codes)
    sim=torch.empty((len(z),n),device=s.device)
    _lookups[(n//32,len(z))](lookup,den.codes,sim,g,n,triton.next_power_of_2(g),32)
    return (den.tau*sim*den.norm+den.logw).reshape(len(z),1000,-1).logsumexp(2)
