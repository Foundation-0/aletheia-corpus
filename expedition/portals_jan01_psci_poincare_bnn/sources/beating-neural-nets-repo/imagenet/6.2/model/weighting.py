"""Packed class projections, with a fused single-image matrix-vector product."""
import numpy as np
import torch
import triton
import triton.language as tl


@triton.jit
def _project(X, P, S, T, O, D:tl.constexpr, C:tl.constexpr, BITS:tl.constexpr,
             GROUP:tl.constexpr, BM:tl.constexpr, BN:tl.constexpr):
    i = tl.program_id(0)*BM + tl.arange(0,BM)
    j = tl.program_id(1)*BN + tl.arange(0,BN)
    mask = (i[:,None]<D) & (j[None,:]<C)
    adr = ((i*BITS)//8)[:,None]*C + j[None,:]
    a = tl.load(P+adr,mask,0).to(tl.int32)
    if BITS==3:
        mask2 = mask & (((i*BITS)%8>5)[:,None])
        a = a | (tl.load(P+adr+C,mask2,0).to(tl.int32)<<8)
    q = (a >> ((i*BITS)%8)[:,None]) & ((1<<BITS)-1)
    coeff = tl.load(T+q)
    scale = tl.load(S+(i//GROUP)[:,None]*C+j[None,:],mask,0).to(tl.float32)
    x = tl.load(X+i,i<D,0).to(tl.float32)
    total = tl.sum(x[:,None]*(coeff*scale).to(tl.float16).to(tl.float32),0)
    tl.store(O+tl.program_id(0)*C+j,total,j<C)


class Projection:
    def __init__(self,file,device):
        with np.load(file) as z:
            self.bands=[]
            if 'band_dims' in z:
                self.bias,self.sign=[torch.from_numpy(z[k]).to(device) for k in ['bias','sign']]
                for i,(size,bits,dim) in enumerate(zip(z['band_dims'],z['band_bits'],z['band_vector'])):
                    arrays=[torch.from_numpy(z[k+str(i)]).to(device) for k in ['packed','scales','table']]
                    self.bands.append((int(size),int(bits),int(dim),*arrays))
                self.d,self.c,self.latent=sum(b[0] for b in self.bands),len(self.bias),len(self.sign)
                self.rotated=True
                return
            self.packed,self.scales,self.table,self.bias = [torch.from_numpy(z[k]).to(device)
                for k in ['packed','scales','table','bias']]
            self.bits=int(z['bits'])
            self.vector_dim=int(z['vector_dim']) if 'vector_dim' in z else 0
            self.rotated='sign' in z
            if self.rotated:
                self.sign=torch.from_numpy(z['sign']).to(device)
                self.d,self.c,self.latent=len(self.scales),len(self.bias),len(self.sign)
                return
            self.group=int(z['group'])
        self.d = len(self.scales)*self.group
        self.c = self.scales.shape[1]

    def _tiles(self,x):
        bm,bn=128,32
        out=torch.empty((triton.cdiv(self.d,bm),self.latent),device=x.device)
        if self.bands:
            off=0
            for n,b,g,p,s,t in self.bands:
                tile=out[off//bm:(off+n)//bm]
                _vproject[(len(tile),self.latent//bn)](x.reshape(-1)[off:off+n],p,s,t,tile,n,self.latent,b,g,bm,bn)
                off+=n
        elif self.vector_dim:
            _vproject[(out.shape[0],self.latent//bn)](x,self.packed,self.scales,self.table,out,
                self.d,self.latent,self.bits,self.vector_dim,bm,bn)
        else:
            _rproject[(out.shape[0],self.latent//bn)](x,self.packed,self.scales,self.table,out,
                                                     self.d,self.latent,self.bits,bm,bn)
        return out

    def components(self,x,sizes):
        assert self.rotated and all(d%128==0 for d in sizes)
        tiles=self._tiles(x).split([d//128 for d in sizes],0)
        grouped=torch.stack([t.sum(0) for t in tiles])
        pools=(hadamard(grouped)*self.sign)[:,:self.c]/1024.
        return pools.sum(0,keepdim=True)+self.bias/1024.,pools[None,:,:]

    def __call__(self,x):
        bm,bn = 128,32
        if self.rotated:
            out=self._tiles(x)
            latent=hadamard(out.sum(0,keepdim=True))*self.sign
            return (latent[:,:self.c]+self.bias)/1024
        out = torch.empty((triton.cdiv(self.d,bm),self.c),device=x.device,dtype=torch.float32)
        _project[(out.shape[0],triton.cdiv(self.c,bn))](
            x,self.packed,self.scales,self.table,out,self.d,self.c,self.bits,self.group,bm,bn)
        return ((out.sum(0)+self.bias)/1024).view(1,-1)


@triton.jit
def _hadamard(X,Y,N:tl.constexpr,LOG:tl.constexpr):
    row=tl.program_id(0)
    j=tl.arange(0,N)
    v=tl.load(X+row*N+j).to(tl.float32)
    for lev in tl.static_range(LOG):
        peer=tl.gather(v,j^(1<<lev),0)
        v=tl.where((j&(1<<lev))==0,v+peer,peer-v)
    tl.store(Y+row*N+j,v*(1./(N**.5)))


def hadamard(x):
    x=x.contiguous()
    n=x.shape[-1]
    assert n>0 and n&(n-1)==0
    out=torch.empty_like(x,dtype=torch.float32)
    with torch.cuda.device(x.device):
        _hadamard[(x.numel()//n,)](x,out,n,n.bit_length()-1)
    return out


@triton.jit
def _rproject(X,P,S,T,O,D:tl.constexpr,C:tl.constexpr,BITS:tl.constexpr,BM:tl.constexpr,BN:tl.constexpr):
    i=tl.program_id(0)*BM+tl.arange(0,BM)
    j=tl.program_id(1)*BN+tl.arange(0,BN)
    address=i[:,None]*(C*BITS//8)+(j*BITS//8)[None,:]
    a=tl.load(P+address,i[:,None]<D,0).to(tl.int32)
    if BITS==3:
        a|=tl.load(P+address+1,(i[:,None]<D)&(((j*BITS)%8>5)[None,:]),0).to(tl.int32)<<8
    q=(a>>((j*BITS)%8)[None,:]) & ((1<<BITS)-1)
    w=(tl.load(T+q)*tl.load(S+i,i<D,0)[:,None]).to(tl.float16).to(tl.float32)
    u=tl.load(X+i,i<D,0).to(tl.float32)
    tl.store(O+tl.program_id(0)*C+j,tl.sum(u[:,None]*w,0))


def expand_weights(proj):
    if proj.bands:
        pieces=[]
        for n,b,g,p,s,t in proj.bands:
            w=object.__new__(Projection)
            w.bands=[]
            w.d,w.bits,w.vector_dim,w.packed,w.scales,w.table=n,b,g,p,s,t
            w.rotated,w.latent,w.sign,w.c=True,proj.latent,proj.sign,proj.c
            pieces.append(expand_weights(w))
        return torch.cat(pieces)
    blocks=[]
    for lo in range(0,proj.d,1024):
        hi=min(lo+1024,proj.d)
        if proj.rotated and proj.vector_dim:
            j=torch.arange(proj.latent,device=proj.table.device)
            group=j//proj.vector_dim
            n=group*proj.bits//8
            b=proj.packed[lo:hi,n].int()
            if proj.bits==12:
                b|=proj.packed[lo:hi,n+1].int()<<8
            codes=(b>>((group*proj.bits)%8))&((1<<proj.bits)-1)
            q=(proj.table[codes.long(),j%proj.vector_dim]*proj.scales[lo:hi,None]).half()
            w=(hadamard(q)*proj.sign)[:,:proj.c].half()
        elif proj.rotated:
            j=torch.arange(proj.latent,device=proj.table.device)
            n=j*proj.bits//8
            b=proj.packed[lo:hi,n].int()
            if proj.bits==3: b|=proj.packed[lo:hi,(n+1).clamp_max(proj.packed.shape[1]-1)].int()<<8
            codes=(b>>((j*proj.bits)%8))&((1<<proj.bits)-1)
            q=(proj.table[codes.long()]*proj.scales[lo:hi,None]).half()
            w=(hadamard(q)*proj.sign)[:,:proj.c].half()
        else:
            i=torch.arange(lo,hi,device=proj.table.device)
            n=i*proj.bits//8
            b=proj.packed[n].int()
            if proj.bits==3: b|=proj.packed[(n+1).clamp_max(len(proj.packed)-1)].int()<<8
            codes=(b>>((i*proj.bits)%8)[:,None])&((1<<proj.bits)-1)
            w=(proj.table[codes.long()]*proj.scales[i//proj.group]).half()
        blocks.append(w)
    return torch.cat(blocks)


@triton.jit
def _vproject(X,P,S,T,O,D:tl.constexpr,C:tl.constexpr,BITS:tl.constexpr,G:tl.constexpr,BM:tl.constexpr,BN:tl.constexpr):
    i=tl.program_id(0)*BM+tl.arange(0,BM)
    j=tl.program_id(1)*BN+tl.arange(0,BN)
    group=j//G
    adr=i[:,None]*(C*BITS//(G*8))+(group*BITS//8)[None,:]
    code=tl.load(P+adr,i[:,None]<D,0).to(tl.int32)
    if BITS==12:
        code|=tl.load(P+adr+1,i[:,None]<D,0).to(tl.int32)<<8
    idx=(code>>((group*BITS)%8)[None,:])&((1<<BITS)-1)
    q=tl.load(T+idx*G+(j%G)[None,:]).to(tl.float32)
    scale=tl.load(S+i,i<D,0).to(tl.float32)
    w=(q*scale[:,None]).to(tl.float16).to(tl.float32)
    x=tl.load(X+i,i<D,0).to(tl.float32)
    tl.store(O+tl.program_id(0)*C+j,tl.sum(x[:,None]*w,0))
