"""Scalar quantization with separate class and descriptor scales."""
import torch
import numpy as np

def tables(W,bits=3):
    # Normalize a nearly symmetric heavy-tailed weight distribution. Lloyd-Max bins.
    col=W.square().mean(0).sqrt().clamp(min=1.e-12)
    row=(W/col).square().mean(1).sqrt().clamp(min=1.e-5)
    x=(W[::13]/row[::13,None]/col).abs().flatten()
    k=1<<(bits-1)
    v=x.new_tensor({2:[.43,1.55],3:[.23,.74,1.42,2.45],4:[.13,.4,.69,1.,1.38,1.82,2.4,3.3]}[bits])
    for j in range(16):
        ids=torch.bucketize(x,(v[1:]+v[:-1])*.5)
        a=torch.zeros_like(v,dtype=torch.float64).scatter_add_(0,ids,x.double()).float()
        b=torch.zeros_like(v).scatter_add_(0,ids,torch.ones_like(x))
        v=a/b.clamp(min=1)
    v=torch.cat([-v.flip(0),v])
    return col,row,v

def quant(W,bits=3,A=None,block=512):
    col,row,v=tables(W,bits)
    cut=(v[1:]+v[:-1])*.5
    Z=(W/col).contiguous()
    ids=torch.empty_like(Z,dtype=torch.uint8)
    d=len(row)
    bs=block if A is not None else 8192
    for i in range(d,0,-bs):
        j=max(i-bs,0)
        t=Z[j:i]
        idx=torch.bucketize(t/row[j:i,None],cut)
        ids[j:i]=idx
        if A is not None and j:
            # Predict the effect of rounding the current block on correlated coordinates.
            h=(v[idx]*row[j:i,None]-t)/A.diagonal()[j:i,None].float()
            Z[:j]+=torch.mm(A[j:i,:j].T,h.half(),out_dtype=torch.float32)
    Wq=v[ids.long()]*row[:,None]*col
    return dict(col=col,row=row,table=v,ids=ids),Wq

def pack(ids,bits=3):
    # Pack groups of eight consecutive coefficients, little endian.
    x=ids.T.contiguous().view(len(ids.T),-1,8)
    a=torch.zeros(x.shape[:2],device=x.device,dtype=torch.int)
    for i in range(8):a|=x[:,:,i].int()<<(bits*i)
    return torch.stack([(a>>(8*i)).byte() for i in range(bits)],2)

def pack6(x):
    # Four signed 6-bit values in three bytes.
    a,b,c,d=(v&63 for v in x.view(len(x),-1,4).unbind(2))
    return torch.stack((a|(b<<6),(b>>2)|(c<<4),(c>>4)|(d<<2)),2).byte().flatten(1)

def unpack6(x):
    a,b,c=x.view(len(x),-1,3).unbind(2)
    q=torch.stack((a,(a>>6)|(b<<2),(b>>4)|(c<<4),c>>2),2)
    return ((q<<2).char()>>2).flatten(1)
