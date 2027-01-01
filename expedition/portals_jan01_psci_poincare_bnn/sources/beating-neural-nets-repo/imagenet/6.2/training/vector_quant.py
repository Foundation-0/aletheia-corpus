"""Lloyd vector quantization for row-scaled class projection coefficients."""
import numpy as np
import torch
import triton
import triton.language as tl
from choice.weighting import hadamard


@triton.jit
def _match(X,C,P,Value,Index,N:tl.constexpr,D:tl.constexpr,NC:tl.constexpr,M:tl.constexpr,K:tl.constexpr):
    row=tl.program_id(0)*M+tl.arange(0,M)
    group=tl.program_id(1)
    cand=group*K+tl.arange(0,K)
    v=tl.full((M,K),0,tl.float32)-tl.load(P+cand)[None,:]
    for d in tl.static_range(D):
        a=tl.load(X+row*D+d,row<N,0).to(tl.float32)
        b=tl.load(C+cand*D+d).to(tl.float32)
        v+=a[:,None]*b[None,:]
    addr=row*(NC//K)+group
    tl.store(Value+addr,tl.max(v,1),row<N)
    tl.store(Index+addr,group*K+tl.argmax(v,1),row<N)


def assign(x,C,penalty):
    x=x.contiguous()
    v=torch.empty((len(x),len(C)//256),device=x.device,dtype=torch.float32)
    ids=torch.empty(v.shape,device=x.device,dtype=torch.int32)
    with torch.cuda.device(x.device):
        _match[(triton.cdiv(len(x),16),v.shape[1])](x,C,penalty,v,ids,len(x),C.shape[1],len(C),16,256)
    return ids.gather(1,v.argmax(1,keepdim=True)).flatten().long() if v.shape[1]>1 else ids.flatten().long()


def learn_codebook(R,dim,n):
    g=torch.Generator(device=R.device).manual_seed(0)
    rows=R[torch.randperm(len(R),device=R.device,generator=g)[:4096]]
    rows=rows/(rows.square().mean(1,keepdim=True).sqrt()+1.e-12)
    data=rows.reshape(-1,dim).contiguous()
    data=data[torch.randperm(len(data),device=data.device,generator=g)[:262144]]
    C=data[:n].half().contiguous()
    for _ in range(18):
        subset=data[torch.randperm(len(data),device=data.device,generator=g)[:max(32768,n*32)]]
        idx=assign(subset,C,.5*C.float().square().sum(1))
        sums=torch.zeros(C.shape,dtype=torch.float32,device=R.device)
        sums.index_add_(0,idx,subset)
        count=torch.bincount(idx,minlength=n).float()
        C=torch.where(count[:,None]>0,sums/count[:,None].clamp_min(1.),C).half().contiguous()
    return C


def encode(W,mean,rate,L,block=192):
    # Each four-dimensional code uses one byte (rate 2) or twelve bits (rate
    # 3). The lower-rate option uses twelve bits per eight-dimensional code.
    dim,cbits={1.5:(8,12),2.:(4,8),3.:(4,12)}[rate]
    n=1<<cbits
    d,c=W.shape
    latent=1<<(c-1).bit_length()
    sign=torch.from_numpy((2*np.random.default_rng(0).integers(0,2,latent)-1).astype('f2')).to(W.device)
    pad=W.new_zeros((d,latent))
    pad[:,:c]=1024*W
    R=hadamard(pad*sign)
    del pad
    C=learn_codebook(R,dim,n)
    assert torch.isfinite(R).all() and torch.isfinite(C).all()
    penalty=.5*C.float().square().sum(1)
    acc=torch.zeros_like(R)
    packed=torch.empty((d,latent*cbits//(8*dim)),dtype=torch.uint8,device=W.device)
    scales=torch.empty(d,dtype=torch.float16,device=W.device)
    Q=torch.empty_like(W,dtype=torch.float16)
    for lo in reversed(range(0,d,block)):
        hi=min(lo+block,d)
        v=R[lo:hi]+torch.linalg.solve_triangular(L[lo:hi,lo:hi].T.contiguous(),acc[lo:hi],upper=True)
        scale=v.square().mean(1,keepdim=True).sqrt().clamp_min(1.e-7).half()
        for it in range(2):
            idx=assign((v/scale).reshape(-1,dim),C,penalty).view(hi-lo,-1)
            z=C[idx].reshape_as(v)
            if it==0:
                scale=((z.float()*v).sum(1,keepdim=True)/z.float().square().sum(1,keepdim=True).clamp_min(1.e-9)).clamp_min(1.e-7).half()
        q=(z*scale).half()
        scales[lo:hi]=scale[:,0]
        if lo:
            acc[:lo].addmm_(L[lo:hi,:lo].T,R[lo:hi]-q.float())
        if cbits==8:
            packed[lo:hi]=idx.byte()
        else:
            left,right=idx[:,::2],idx[:,1::2]
            packed[lo:hi]=torch.stack([left&255,(left>>8)|((right&15)<<4),right>>4],2).flatten(1).byte()
        Q[lo:hi]=(hadamard(q)*sign)[:,:c].half()
    bias=-(mean@Q.float())
    params=dict(bits=cbits,vector_dim=dim,table=C,sign=sign,scales=scales,packed=packed,bias=bias)
    return {k:v.cpu().numpy() if torch.is_tensor(v) else v for k,v in params.items()},Q,bias
