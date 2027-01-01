"""Allocate different vector codebook rates to the visual vocabularies."""
import numpy as np
import torch
from choice.weighting import hadamard
from vector_quant import assign,learn_codebook


def encode(W,mean,rates,sizes,L,block=192):
    d,c=W.shape
    assert sum(sizes)==d and len(rates)==len(sizes) and all(n%128==0 for n in sizes)
    latent=1<<(c-1).bit_length()
    sign=torch.from_numpy((2*np.random.default_rng(0).integers(0,2,latent)-1).astype('f2')).to(W.device)
    pad=W.new_zeros((d,latent))
    pad[:,:c]=W*1024.
    R=hadamard(pad*sign)
    del pad
    acc=torch.zeros_like(R)
    Q=torch.empty_like(W,dtype=torch.float16)
    offsets=np.r_[0,np.cumsum(sizes)]
    params=dict(sign=sign,band_dims=np.asarray(sizes),bits=0)
    cb,vd=[],[]
    for rate in rates:
        g,n={1.5:(8,12),2.:(4,8),3.:(4,12)}[float(rate)]
        vd.append(g)
        cb.append(n)
    params.update(band_bits=np.asarray(cb),band_vector=np.asarray(vd))
    for band in reversed(range(len(sizes))):
        lo,hi=map(int,offsets[band:band+2])
        dim,bits=vd[band],cb[band]
        book=learn_codebook(R[lo:hi],dim,1<<bits)
        penalty=.5*book.float().square().sum(1)
        pack=torch.empty((hi-lo,latent*bits//(dim*8)),device=W.device,dtype=torch.uint8)
        sc=torch.empty(hi-lo,device=W.device,dtype=torch.float16)
        for start in reversed(range(lo,hi,block)):
            end=min(start+block,hi)
            v=R[start:end]+torch.linalg.solve_triangular(L[start:end,start:end].T.contiguous(),acc[start:end],upper=True)
            scale=v.square().mean(1,keepdim=True).sqrt().clamp_min(1.e-7).half()
            for it in range(2):
                idx=assign((v/scale).reshape(-1,dim),book,penalty).view(end-start,-1)
                z=book[idx].reshape_as(v)
                if it==0:
                    scale=((v*z.float()).sum(1,keepdim=True)/z.float().square().sum(1,keepdim=True).clamp_min(1.e-9)).clamp_min(1.e-7).half()
            q=(z*scale).half()
            sl=slice(start-lo,end-lo)
            sc[sl]=scale[:,0]
            if bits==8:
                pack[sl]=idx.byte()
            else:
                a,b=idx[:,::2],idx[:,1::2]
                pack[sl]=torch.stack([a&255,(a>>8)|((b&15)<<4),b>>4],2).flatten(1).byte()
            if start: acc[:start].addmm_(L[start:end,:start].T,R[start:end]-q.float())
            Q[start:end]=(hadamard(q)*sign)[:,:c].half()
        params[f'packed{band}']=pack
        params[f'scales{band}']=sc
        params[f'table{band}']=book
    bias=-(mean@Q.float())
    params['bias']=bias
    return {k:v.cpu().numpy() if torch.is_tensor(v) else v for k,v in params.items()},Q,bias
