"""K-major W4, adjacent output nibbles. No input channel rearrangement."""
import torch
import triton
import triton.language as tl


@triton.jit
def _linear(X, W, S, Ids, Length, Part, D:tl.constexpr, N:tl.constexpr,
            B:tl.constexpr, BM:tl.constexpr, BN:tl.constexpr, BK:tl.constexpr,
            SPLIT:tl.constexpr, MODE:tl.constexpr):
    # MODE 0 dense, 1 fixed number of indices, 2 run-time union length.
    split = tl.program_id(1)
    col = tl.program_id(0)*BN + tl.arange(0, BN)
    byte = tl.program_id(0)*(BN//2) + tl.arange(0, BN//2)
    m = tl.arange(0, BM)
    if B == 1:
        sums = tl.full((BK, BN), 0., tl.float32)
    else:
        acc = tl.full((BM, BN), 0., tl.float32)
    if MODE == 2:
        end = tl.load(Length)
    else:
        end = D
    for start in range(split*BK, end, BK*SPLIT):
        pos = start + tl.arange(0,BK)
        if MODE == 2:
            k = tl.load(Ids + pos, pos < end, 0)
        elif MODE == 1:
            k = tl.load(Ids + pos)
        else:
            k = pos
        pair = tl.load(W + k[:,None]*(N//2) + byte[None,:])
        q = tl.reshape(tl.join(pair & 15, pair >> 4), (BK,BN))
        if MODE == 0:
            scale = tl.load(S + (start//128)*N + col)[None,:]
        else:
            scale = tl.load(S + (k[:,None]//128)*N + col[None,:])
        w = (q.to(tl.int32)-7).to(tl.float16) * scale
        if B == 1:
            a = tl.load(X+k)
            sums += a[:,None].to(tl.float32)*w.to(tl.float32)
        else:
            valid = m[:,None] < B
            if MODE == 2:
                valid = valid & (pos[None,:] < end)
            a = tl.load(X + m[:,None]*(8960 if MODE else D) + k[None,:], valid, 0.)
            acc = tl.dot(a, w, acc)
    if B == 1:
        result = tl.sum(sums,0)[None,:]
    else:
        result = acc
    tl.store(Part + (split*B + m[:,None])*N + col[None,:], result, m[:,None] < B)


@triton.jit
def _reduce(Part, Y, SIZE:tl.constexpr, SPLIT:tl.constexpr):
    i = tl.program_id(0)*256 + tl.arange(0,256)
    s = tl.arange(0,SPLIT)
    tl.store(Y+i, tl.sum(tl.load(Part+s[:,None]*SIZE+i[None,:]),0))


def linear(x, op, ids=None, length=None):
    w,s = op
    b,d = x.shape
    n = s.size(1)
    mode = 0 if ids is None else (1 if b == 1 else 2)
    if mode == 1:
        d = ids.numel()
    bn = 64
    bk = 32
    split = 8 if n <= 2048 else 1
    if d % bk or n % bn or not x.is_contiguous():
        raise RuntimeError("unsupported W4 geometry")
    out = x.new_empty((b,n))
    part = out if split == 1 else x.new_empty((split,b,n),dtype=torch.float32)
    _linear[(n//bn,split)](x,w,s,ids,length,part,d,n,b,max(16,b) if b>1 else 1,
                            bn,bk,split,mode,num_warps=4 if b==32 else 2,num_stages=2)
    if split > 1:
        _reduce[(b*n//256,)](part,out,b*n,split,num_warps=2)
    return out


@triton.jit
def _swi(GU, Norm, Random, Out, Scores, MODE:tl.constexpr):
    i = tl.program_id(0)*256 + tl.arange(0,256)
    j = i + (i//8960)*8960
    gate = tl.load(GU+j).to(tl.float32)
    up = tl.load(GU+j+8960)
    h = ((gate*tl.sigmoid(gate)).to(tl.float16)*up).to(tl.float16)
    tl.store(Out+i,h)
    if MODE == 1:
        tl.store(Scores+i,tl.abs(h.to(tl.float32))*tl.load(Norm+i%8960))
    elif MODE == 2:
        tl.store(Scores+i,tl.load(Random+i))


@triton.jit
def _scatter(H, Ids, Masked, K:tl.constexpr):
    r = tl.program_id(1)
    i = tl.program_id(0)*64 + tl.arange(0,64)
    j = tl.load(Ids+r*K+i).to(tl.int32) + r*8960
    tl.store(Masked+j,tl.load(H+j))


@triton.jit
def _union(Masked, Ids, Size, B:tl.constexpr):
    k = tl.program_id(0)*256 + tl.arange(0,256)
    r = tl.arange(0,B)
    a = tl.load(Masked+r[:,None]*8960+k[None,:])
    use = (tl.max(tl.abs(a),0)>0).to(tl.int32)
    base = tl.atomic_add(Size,tl.sum(use,0))
    rank = tl.cumsum(use,0)-1
    tl.store(Ids+base+rank,k,use!=0)


def route(gu,norm,pct,random=None):
    b = len(gu)
    h = gu.new_empty((b,8960))
    scores = None if pct==100 else h.new_empty(h.shape,dtype=torch.float32)
    mode = 0 if pct==100 else 1 if random is None else 2
    _swi[(35*b,)](gu,norm,random,h,scores,mode,num_warps=2)
    if not mode:
        return h,None,None
    k = 8960*pct//100
    ids = torch.topk(scores,k,dim=1,sorted=False).indices
    if b == 1:
        return h,ids,None
    masked = torch.zeros_like(h)
    _scatter[(k//64,b)](h,ids,masked,k,num_warps=2)
    union = h.new_empty(8960,dtype=torch.int32)
    size = h.new_zeros(1,dtype=torch.int32)
    _union[(35,)](masked,union,size,b,num_warps=4)
    return masked,union,size


def down(gu,op,norm,pct,random=None):
    h,ids,size = route(gu,norm,pct,random)
    return linear(h,op,ids,size)


@triton.jit
def _moments(Z, Peak, Stats, Beta, V:tl.constexpr, BLOCK:tl.constexpr):
    # Centering by row maximum keeps the partition function finite for all beta>=0.
    r = tl.program_id(1)
    t = tl.program_id(0)
    j = t*BLOCK + tl.arange(0,BLOCK)
    z = tl.load(Z+r*V+j,j<V,0.).to(tl.float32)-tl.load(Peak+r)
    e = tl.where(j<V,tl.exp(z*tl.load(Beta)),0.)
    out = Stats+(r*tl.cdiv(V,BLOCK)+t)*3
    tl.store(out,tl.sum(e,0))
    tl.store(out+1,tl.sum(e*z,0))
    tl.store(out+2,tl.sum(e*z*z,0))


def moments(z,peak,stats,beta):
    _moments[(stats.size(1),len(z))](z,peak,stats,beta,z.size(1),2048)
