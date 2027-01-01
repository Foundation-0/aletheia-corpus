"""Metric-aware block rounding of a class coefficient matrix."""
import numpy as np
import torch
from choice.weighting import hadamard


def quant_rows(v,levels):
    a=v.abs()
    sc=v.square().mean(1,keepdim=True).sqrt().clamp_min(1.e-7)
    thresh=(levels[1:]+levels[:-1])*.5
    for _ in range(3):
        idx=torch.bucketize((a/sc).contiguous(),thresh)
        z=levels[idx]
        sc=((a*z).sum(1,keepdim=True)/z.square().sum(1,keepdim=True)).clamp_min(1.e-7)
    sc=sc.half()
    idx=torch.bucketize((a/sc).contiguous(),thresh)
    code=idx+(v<0)*len(levels)
    table=torch.cat([levels,-levels])
    return code,sc[:,0],(table[code]*sc).half()


def encode(W,mean,bits,L=None,block=96):
    device=W.device
    values={2:[.4528,1.5104],3:[.2451,.7560,1.3440,2.1520],
            4:[.1284,.3881,.6568,.9423,1.2562,1.6180,2.0690,2.7326]}
    levels=torch.tensor(values[bits],device=device)
    d,c=W.shape
    nc=1<<(c-1).bit_length()
    sign=torch.from_numpy((np.random.default_rng(0).integers(0,2,nc)*2-1).astype('f2')).to(device)
    pad=W.new_zeros((d,nc))
    pad[:,:c]=1024*W
    R=hadamard(pad*sign)
    del pad
    acc=torch.zeros_like(R) if L is not None else None
    packed=torch.empty((d,nc*bits//8),dtype=torch.uint8,device=device)
    scales=torch.empty(d,dtype=torch.float16,device=device)
    Q=torch.empty_like(W,dtype=torch.float16)
    for lo in reversed(range(0,d,block)):
        hi=min(lo+block,d)
        v=R[lo:hi]
        if L is not None:
            delta=torch.linalg.solve_triangular(L[lo:hi,lo:hi].T.contiguous(),acc[lo:hi],upper=True)
            v=v+delta
        codes,sc,q=quant_rows(v,levels)
        scales[lo:hi]=sc
        if L is not None and lo:
            error=R[lo:hi]-q.float()
            acc[:lo].addmm_(L[lo:hi,:lo].T,error)
        bits8=codes.view(hi-lo,-1,8)
        word=torch.zeros(bits8.shape[:2],device=device,dtype=torch.int64)
        for j in range(8): word|=bits8[:,:,j]<<(j*bits)
        packed[lo:hi]=torch.stack([((word>>(8*j))&255).byte() for j in range(bits)],2).flatten(1)
        Q[lo:hi]=(hadamard(q)*sign)[:,:c].half()
    bias=-(mean@Q.float())
    params=dict(bits=bits,packed=packed,scales=scales,table=torch.cat([levels,-levels]),sign=sign,bias=bias)
    return {k:v.cpu().numpy() if torch.is_tensor(v) else v for k,v in params.items()},Q,bias
