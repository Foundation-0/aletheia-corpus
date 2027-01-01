"""Block-scaled, four-bit feature companding with exact inference reconstruction."""
import torch
import triton
import triton.language as tl

@triton.jit
def _encode(X,Q,S,V,D:tl.constexpr,G:tl.constexpr,STORE:tl.constexpr):
    g=tl.program_id(0)
    b=tl.program_id(1)
    j=tl.arange(0,G)
    v=tl.load(X+b*D+g*G+j).to(tl.float32)
    a=tl.abs(v)
    sc=tl.maximum(.0002,tl.maximum(tl.sqrt(tl.sum(a*a,0)/G),tl.max(a,0)/7.5)).to(tl.float16).to(tl.float32)
    n=2*a/sc
    mag=tl.minimum(7.,tl.floor(.5+2.2*tl.log(n+tl.sqrt(1.+n*n))))
    code=8+tl.where(v<0,-mag,mag).to(tl.int32)
    if STORE:
        lo,hi=tl.split(tl.reshape(code,(G//2,2)))
        tl.store(Q+(b*D+g*G)//2+tl.arange(0,G//2),lo|(hi<<4))
        tl.store(S+b*(D//G)+g,sc)
    else:
        t=tl.exp((code.to(tl.float32)-8)/2.2)
        tl.store(V+b*D+g*G+j,sc*.25*(t-1./t))


@triton.jit
def _decode(Q,S,X,D:tl.constexpr,G:tl.constexpr,STRIDE:tl.constexpr):
    g,b=tl.program_id(0),tl.program_id(1)
    j=tl.arange(0,G)
    byte=tl.load(Q+b*STRIDE+(g*G+j)//2).to(tl.int32)
    code=(byte>>((j%2)*4))&15
    sc=tl.load(S+b*(STRIDE//2)+g).to(tl.float32)
    t=tl.exp((code.to(tl.float32)-8)/2.2)
    tl.store(X+b*D+g*G+j,sc*.25*(t-1./t))


def pack(v):
    b,d=v.shape
    assert d%128==0
    q=torch.empty((b,d//2),device=v.device,dtype=torch.uint8)
    s=torch.empty((b,d//128),device=v.device,dtype=torch.float16)
    _encode[(d//128,b)](v,q,s,v,d,128,True)
    return torch.cat([q,s.view(torch.uint8)],1)


def unpack(data,d):
    b=len(data)
    s=data[:,d//2:].view(torch.float16)
    out=torch.empty((b,d),device=data.device,dtype=torch.float16)
    _decode[(d//128,b)](data,s,out,d,128,data.shape[1])
    return out


def quantize(v):
    b,d=v.shape
    out=torch.empty_like(v)
    _encode[(d//128,b)](v,out,out,out,d,128,False)
    return out
