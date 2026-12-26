"""K-major uint32 words. A group of 128 input rows shares output scales."""
import torch
import triton
import triton.language as tl


@triton.jit
def _linear(X, W, S, Ids, Length, Part, D:tl.constexpr, N:tl.constexpr,
            B:tl.constexpr, BM:tl.constexpr, BN:tl.constexpr, BK:tl.constexpr,
            SPLIT:tl.constexpr, SPARSE:tl.constexpr):
    split = tl.program_id(1)
    col = tl.program_id(0)*BN + tl.arange(0, BN)
    word = tl.program_id(0)*(BN//8) + tl.arange(0, BN//8)
    m = tl.arange(0, BM)
    if B == 1:
        sums = tl.full((BK, BN), 0., tl.float32)
    else:
        acc = tl.full((BM, BN), 0., tl.float32)
    if SPARSE:
        end = tl.load(Length)
    else:
        end = D
    for start in range(split*BK, end, BK*SPLIT):
        pos = start + tl.arange(0,BK)
        if SPARSE:
            k = tl.load(Ids + pos, pos < end, 0)
        else:
            k = pos
        packed = tl.load(W + k[:,None]*(N//8) + word[None,:])
        # Convert 0..14 to half by depositing bits in the mantissa of 1024.
        half = tl.join(packed,packed >> 16)
        pair = tl.join(half,half >> 8)
        code = tl.reshape(tl.join(pair,pair >> 4),(BK,BN)) & 15
        q = ((code | 0x6400).to(tl.uint16).to(tl.float16,bitcast=True) - 1031.).to(tl.float16)
        if SPARSE:
            scale = tl.load(S + (k[:,None]//128)*N + col[None,:])
        else:
            scale = tl.load(S + (start//128)*N + col)[None,:]
        w = (q * scale).to(tl.float16)
        if B == 1:
            if SPARSE:
                a = tl.load(X+k,pos<end,0.)
            else:
                a = tl.load(X+k)
            sums += a[:,None].to(tl.float32)*w.to(tl.float32)
        else:
            valid = m[:,None] < B
            if SPARSE:
                valid = valid & (pos[None,:] < end)
            a = tl.load(X + m[:,None]*D + k[None,:], valid, 0.)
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



def striped(op):
    # For batch one each word spans the 8 stripes of a 128-output tile.
    w,s = op
    d,n = len(w),s.shape[1]
    raw = w.view(torch.uint8).view(d,-1,64)
    q = torch.stack((raw & 15,raw >> 4),-1).view(d,-1,8,16)
    t = q.transpose(-1,-2).reshape(d,n//2,2)
    return (t[:,:,0] | (t[:,:,1]<<4)).contiguous().view(torch.uint32),s


@triton.jit
def _gemv(X, W, S, Ids, Length, Part, D:tl.constexpr, N:tl.constexpr,
          SPLIT:tl.constexpr, SPARSE:tl.constexpr):
    split = tl.program_id(1)
    col = tl.program_id(0)*128+tl.arange(0,16)
    word = tl.program_id(0)*16+tl.arange(0,16)
    acc0 = tl.full((16,16),0.,tl.float32)
    acc1 = tl.full((16,16),0.,tl.float32)
    acc2 = tl.full((16,16),0.,tl.float32)
    acc3 = tl.full((16,16),0.,tl.float32)
    acc4 = tl.full((16,16),0.,tl.float32)
    acc5 = tl.full((16,16),0.,tl.float32)
    acc6 = tl.full((16,16),0.,tl.float32)
    acc7 = tl.full((16,16),0.,tl.float32)

    if SPARSE:
        end = tl.load(Length)
    else:
        end = D
    for start in range(split*16,end,16*SPLIT):
        pos = start+tl.arange(0,16)
        if SPARSE:
            k = tl.load(Ids+pos,pos<end,0)
            a = tl.load(X+k,pos<end,0.).to(tl.float32)
            ptr = S+(k[:,None]//128)*N+col[None,:]
        else:
            k = pos
            a = tl.load(X+k).to(tl.float32)
            ptr = S+(start//128)*N+col[None,:]
        w = tl.load(W+k[:,None]*(N//8)+word[None,:])
        bits0 = (((w >> 0) & 15) | 0x6400).to(tl.uint16)
        q0 = (bits0.to(tl.float16,bitcast=True)-1031.).to(tl.float16)
        acc0 += a[:,None]*(q0*tl.load(ptr+0)).to(tl.float32)
        bits1 = (((w >> 4) & 15) | 0x6400).to(tl.uint16)
        q1 = (bits1.to(tl.float16,bitcast=True)-1031.).to(tl.float16)
        acc1 += a[:,None]*(q1*tl.load(ptr+16)).to(tl.float32)
        bits2 = (((w >> 8) & 15) | 0x6400).to(tl.uint16)
        q2 = (bits2.to(tl.float16,bitcast=True)-1031.).to(tl.float16)
        acc2 += a[:,None]*(q2*tl.load(ptr+32)).to(tl.float32)
        bits3 = (((w >> 12) & 15) | 0x6400).to(tl.uint16)
        q3 = (bits3.to(tl.float16,bitcast=True)-1031.).to(tl.float16)
        acc3 += a[:,None]*(q3*tl.load(ptr+48)).to(tl.float32)
        bits4 = (((w >> 16) & 15) | 0x6400).to(tl.uint16)
        q4 = (bits4.to(tl.float16,bitcast=True)-1031.).to(tl.float16)
        acc4 += a[:,None]*(q4*tl.load(ptr+64)).to(tl.float32)
        bits5 = (((w >> 20) & 15) | 0x6400).to(tl.uint16)
        q5 = (bits5.to(tl.float16,bitcast=True)-1031.).to(tl.float16)
        acc5 += a[:,None]*(q5*tl.load(ptr+80)).to(tl.float32)
        bits6 = (((w >> 24) & 15) | 0x6400).to(tl.uint16)
        q6 = (bits6.to(tl.float16,bitcast=True)-1031.).to(tl.float16)
        acc6 += a[:,None]*(q6*tl.load(ptr+96)).to(tl.float32)
        bits7 = (((w >> 28) & 15) | 0x6400).to(tl.uint16)
        q7 = (bits7.to(tl.float16,bitcast=True)-1031.).to(tl.float16)
        acc7 += a[:,None]*(q7*tl.load(ptr+112)).to(tl.float32)
    tl.store(Part+split*N+col+0,tl.sum(acc0,0))
    tl.store(Part+split*N+col+16,tl.sum(acc1,0))
    tl.store(Part+split*N+col+32,tl.sum(acc2,0))
    tl.store(Part+split*N+col+48,tl.sum(acc3,0))
    tl.store(Part+split*N+col+64,tl.sum(acc4,0))
    tl.store(Part+split*N+col+80,tl.sum(acc5,0))
    tl.store(Part+split*N+col+96,tl.sum(acc6,0))
    tl.store(Part+split*N+col+112,tl.sum(acc7,0))


def linear(x, op, ids=None, length=None):
    w,s = op
    b,d = x.shape
    n = s.size(1)
    bn,bk = (128,16) if b==1 else (64,32)
    split = (16 if b==1 else 8) if n<=2048 else (2 if b==1 else 1)
    if w.dtype!=torch.uint32 or w.shape!=(d,n//8) or n%bn or not x.is_contiguous():
        raise RuntimeError("unsupported W4 geometry")
    out = x.new_empty((b,n))
    part = out if split == 1 else x.new_empty((split,b,n),dtype=torch.float32)
    if b==1:
        _gemv[(n//128,split)](x,w,s,ids,length,part,d,n,split,ids is not None,num_warps=2,num_stages=2)
    else:
        _linear[(n//bn,split)](x,w,s,ids,length,part,d,n,b,max(16,b) if b>1 else 1,
                            bn,bk,split,ids is not None,num_warps=4 if b==32 else 2,num_stages=2)
    if split > 1:
        _reduce[(b*n//256,)](part,out,b*n,split,num_warps=2)
    return out


@triton.jit
def _swi_thresh(GU, Out, Ids, Size, Tau, B:tl.constexpr, BLOCK:tl.constexpr,
                MASK:tl.constexpr, COMPACT:tl.constexpr):
    k = tl.program_id(0)*BLOCK + tl.arange(0,BLOCK)
    r = tl.program_id(1)*B + tl.arange(0,B)
    j = r[:,None]*17920+k[None,:]
    g = tl.load(GU+j).to(tl.float32)
    u = tl.load(GU+j+8960)
    h = ((g*tl.sigmoid(g)).to(tl.float16)*u).to(tl.float16)
    if MASK:
        use = tl.abs(h.to(tl.float32)) >= tl.load(Tau)
        h = tl.where(use,h,0.).to(tl.float16)
        if COMPACT:
            hits = tl.max(use.to(tl.int32),0)
            base = tl.atomic_add(Size,tl.sum(hits,0),sem="relaxed")
            rank = tl.cumsum(hits,0)-1
            tl.store(Ids+base+rank,k,hits!=0)
    tl.store(Out+r[:,None]*8960+k[None,:],h)


def route(gu,tau=None,compact=True):
    b = len(gu)
    h = gu.new_empty((b,8960))
    ids = size = None
    if tau is not None and compact:
        ids = h.new_empty(8960,dtype=torch.int32)
        size = h.new_zeros(1,dtype=torch.int32)
    tile = min(b,32)
    block = 256 if tile<=2 else 128
    _swi_thresh[(8960//block,b//tile)](gu,h,ids,size,tau,tile,block,tau is not None,
                                        ids is not None,num_warps=2 if tile<=2 else 4)
    return h,ids,size


@triton.jit
def _feedback(A, R, Scale, Q, Err, D:tl.constexpr):
    # One warp owns an output row. Serial column feedback within a 128-column panel.
    row = tl.program_id(0)
    j = tl.arange(0,128)
    w = tl.load(A+row*D+j)
    scale = tl.load(Scale+row).to(tl.float32)
    codes = tl.full((128,),1,tl.int32)
    errors = tl.full((128,),0.,tl.float32)
    for i in range(128):
        v = tl.sum(tl.where(j==i,w,0.),0)
        q = tl.where(v>0.5*scale,1,tl.where(v< -0.5*scale,-1,0))
        e = (v-q*scale)/tl.load(R+i*D+i)
        codes = tl.where(j==i,q+1,codes)
        errors = tl.where(j==i,e,errors)
        w -= e*tl.load(R+i*D+j)
    tl.store(Q+row*D+j,codes)
    tl.store(Err+row*128+j,errors)


@triton.jit
def _shuffle(GU, Masks, Perm, Out, N:tl.constexpr):
    i = tl.program_id(0)*512+tl.arange(0,512)
    row = i//8960
    j = i+row*8960
    g = tl.load(GU+j).to(tl.float32)
    u = tl.load(GU+j+8960)
    h = ((g*tl.sigmoid(g)).to(tl.float16)*u).to(tl.float16)
    idx = tl.load(Perm+(row//N)*8960+i%8960).to(tl.int32)
    use = tl.load(Masks+(row%N)*8960+idx)
    tl.store(Out+i,tl.where(use,h,0.))
