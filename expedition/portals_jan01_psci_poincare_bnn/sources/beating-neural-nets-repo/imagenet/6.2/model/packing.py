"""Six-bit companded feature cache and its reproducible input quantization."""
import torch
import triton
import triton.language as tl


@triton.jit
def _to_six(x):
    a = tl.abs(x.to(tl.float32))
    mag = tl.minimum(31., tl.floor(0.5 + 11.0 * tl.log(a + tl.sqrt(1.+a*a))))
    return (32.0 + tl.where(x < 0, -mag, mag)).to(tl.int32)


@triton.jit
def _from_six(q):
    t = (q.to(tl.float32)-32.0) / 11.
    a = tl.exp(t)
    return .5 * (a - 1./a)


@triton.jit
def _pack(X,Y,N:tl.constexpr,BS:tl.constexpr):
    i = tl.program_id(0)*BS + tl.arange(0,BS)
    a = _to_six(tl.load(X+i*4,i<N,0))
    b = _to_six(tl.load(X+i*4+1,i<N,0))
    c = _to_six(tl.load(X+i*4+2,i<N,0))
    d = _to_six(tl.load(X+i*4+3,i<N,0))
    tl.store(Y+i*3,a | (b<<6),i<N)
    tl.store(Y+i*3+1,(b>>2) | (c<<4),i<N)
    tl.store(Y+i*3+2,(c>>4) | (d<<2),i<N)


@triton.jit
def _unpack(X,Y,N:tl.constexpr,BS:tl.constexpr):
    i = tl.program_id(0)*BS + tl.arange(0,BS)
    a = tl.load(X+i*3,i<N,0).to(tl.int32)
    b = tl.load(X+i*3+1,i<N,0).to(tl.int32)
    c = tl.load(X+i*3+2,i<N,0).to(tl.int32)
    tl.store(Y+i*4,_from_six(a & 63),i<N)
    tl.store(Y+i*4+1,_from_six((a>>6) | ((b&15)<<2)),i<N)
    tl.store(Y+i*4+2,_from_six((b>>4) | ((c&3)<<4)),i<N)
    tl.store(Y+i*4+3,_from_six(c>>2),i<N)


@triton.jit
def _quant(X,Y,N:tl.constexpr,BS:tl.constexpr):
    i = tl.program_id(0)*BS + tl.arange(0,BS)
    tl.store(Y+i,_from_six(_to_six(tl.load(X+i,i<N,0))),i<N)


def pack(x):
    b,d = x.shape
    assert x.is_contiguous() and d%4==0
    out = torch.empty((b,d//4*3),device=x.device,dtype=torch.uint8)
    n = x.numel()//4
    _pack[(triton.cdiv(n,256),)](x,out,n,256)
    return out


def unpack(x):
    b,d = x.shape
    assert x.is_contiguous() and d%3==0
    out = torch.empty((b,d//3*4),device=x.device,dtype=torch.float16)
    n = x.numel()//3
    _unpack[(triton.cdiv(n,512),)](x,out,n,512)
    return out


def quantize(x):
    out = torch.empty_like(x)
    n = x.numel()
    _quant[(triton.cdiv(n,512),)](x,out,n,512)
    return out
