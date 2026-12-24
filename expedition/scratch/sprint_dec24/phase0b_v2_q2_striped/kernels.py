"""BN=128. Each uint32 lane spans sixteen stripes, eight lanes fill a sector."""
import torch
import triton
import triton.language as tl

import ptq
from logic import require


def stripe(op):
    p,s = op
    c = ptq.unpack(p)
    a = c.view(len(c),-1,16,8).transpose(2,3).reshape_as(c)
    return ptq.pack(a),s


@triton.jit
def _level(c):
    bits = ((c << 1) | 0x6400).to(tl.uint16)
    return (bits.to(tl.float16,bitcast=True)-1027.).to(tl.float16)


@triton.jit
def _probe(P,Y):
    k = tl.program_id(0)*8 + tl.arange(0,8)
    j = tl.arange(0,8)
    word = tl.load(P+k[:,None]*8+j[None,:])
    for i in tl.static_range(16):
        tl.store(Y+k[:,None]*128+j[None,:]+8*i,_level((word >> (2*i)) & 3))


def check_levels(y,c):
    ref = (2*c.float()-3).half()
    require(y.dtype==torch.float16 and torch.equal(y.view(torch.int16),ref.view(torch.int16)),
            "unpack")


def probe(device):
    c = torch.randint(4,(32,128),generator=torch.Generator().manual_seed(2400),dtype=torch.uint8)
    c[:4] = (torch.arange(128)[None,:]+torch.arange(4)[:,None])%4
    c = c.to(device)
    p,_ = stripe((ptq.pack(c),None))
    y = torch.empty_like(c,dtype=torch.float16)
    _probe[(4,)](p,y,num_warps=2)
    check_levels(y,c)
    return dict(lanes=y.numel(),max_error=float((y.float()-(2*c.float()-3)).abs().max()),
                bits=y[0,:4].view(torch.uint16).tolist())


@triton.jit
def _project(X,W,S,Y,Part,Count,D:tl.constexpr,N:tl.constexpr,B:tl.constexpr,
             BM:tl.constexpr,BK:tl.constexpr,SK:tl.constexpr,PAD:tl.constexpr):
    tile = tl.program_id(0)
    split = tl.program_id(1)
    lane = tl.arange(0,8)
    word = tile*8 + lane
    col = tile*128 + tl.arange(0,128)
    if SK==1:
        dest = Y
    else:
        dest = Part+split*B*N
    if B==1:
        acc = ()
        for i in tl.static_range(16):
            acc += (tl.full((BK,8),0.,tl.float32),)
        for start in range(split*BK,D,BK*SK):
            k = start+tl.arange(0,BK)
            x = tl.load(X+k).to(tl.float32)
            bits = tl.load(W+k[:,None]*(N//16)+word[None,:])
            nxt = ()
            for i in tl.static_range(16):
                q = _level((bits >> (2*i)) & 3)
                scale = tl.load(S+(start//128)*N+tile*128+lane+8*i)
                nxt += (acc[i]+x[:,None]*(q*scale[None,:]).to(tl.float32),)
            acc = nxt
        for i in tl.static_range(16):
            tl.store(dest+tile*128+lane+8*i,tl.sum(acc[i],0))
    else:
        # Tensor cores work in word order. Undo the stripe permutation at the store.
        m = tl.arange(0,BM)
        idx = tl.arange(0,128)
        outcol = tile*128+(idx%16)*8+idx//16
        dot = tl.full((BM,128),0.,tl.float32)
        for start in range(split*BK,D,BK*SK):
            k = start+tl.arange(0,BK)
            a = tl.load(X+m[:,None]*D+k[None,:],m[:,None]<B,0.)
            bits = tl.load(W+k[:,None]*(N//16)+word[None,:])
            u = tl.join(bits,bits>>16)
            v = tl.join(u,u>>8)
            r = tl.join(v,v>>4)
            q = _level(tl.reshape(tl.join(r,r>>2),(BK,128)) & 3)
            s = tl.load(S+(start//128)*N+outcol)
            dot = tl.dot(a,(q*s[None,:]).to(tl.float16),dot)
        tl.store(dest+m[:,None]*N+outcol[None,:],dot,m[:,None]<B)
    if SK>1:
        # One counter per tile. The last arrival observes all partials via
        # the GPU-scope release sequence. Graph nodes reuse scratch serially.
        tl.debug_barrier()
        ticket = tl.atomic_add(Count+tile,1,sem="acq_rel",scope="gpu")
        if ticket==SK-1:
            tl.debug_barrier()
            sidx = tl.arange(0,PAD)
            for row in range(B):
                offset = row*N+col
                partial = tl.load(Part+sidx[:,None]*(B*N)+offset[None,:],
                                  sidx[:,None]<SK,0.,cache_modifier=".cg")
                tl.store(Y+offset,tl.sum(partial,0))
            tl.atomic_xchg(Count+tile,0,sem="release",scope="gpu")


def scratch(device):
    return (torch.empty(32*32*17920,device=device,dtype=torch.float32),
            torch.zeros(140,device=device,dtype=torch.int32))


def linear(x,op,work,sk,bk=None,stats=None):
    b,d = x.shape
    w,s = op
    n = s.shape[1]
    bk = bk or (8 if b==1 else 32)
    require(w.dtype==torch.uint32 and w.shape==(d,n//16) and d%128==n%128==0
            and s.shape==(d//128,n) and x.dtype==s.dtype==torch.float16
            and b in (1,4,8,32) and all(t.is_contiguous() for t in (x,w,s))
            and 1<=sk<=min(32,d//bk) and work[0].numel()>=b*n*sk
            and len(work[1])>=n//128 and bk in ((8,16) if b==1 else (16,32)),
            "projection geometry")
    y = x.new_empty((b,n))
    compiled = _project[(n//128,sk)](x,w,s,y,*work,d,n,b,max(b,16),bk,sk,
                                     triton.next_power_of_2(sk),num_warps=2,num_stages=2)
    if stats is not None:
        stats.update(regs=compiled.n_regs,spills=compiled.n_spills)
    return y


@triton.jit
def _h128(x):
    # Each butterfly consumes adjacent pairs and rotates that bit to the top.
    a = x.to(tl.float32)
    for i in tl.static_range(7):
        l,r = tl.split(tl.reshape(a,(64,2)))
        a = tl.reshape(tl.trans(tl.join(l+r,l-r)),(128,))
    return (a*0.08837890625).to(tl.float16)  # fp16(1/sqrt(128))


@triton.jit
def _rms(X,G,Y,H:tl.constexpr):
    b = tl.program_id(0)
    j = tl.arange(0,2048)
    x = tl.load(X+b*1536+j,j<1536,0.).to(tl.float32)
    inv = tl.rsqrt(tl.sum(x*x,0)/1536.+1.e-6)
    if H:
        k = tl.program_id(1)*128+tl.arange(0,128)
        v = tl.load(X+b*1536+k).to(tl.float32)
        y = (v*inv).to(tl.float16)*tl.load(G+k)
        tl.store(Y+b*1536+k,_h128(y))
    else:
        y = (x*inv).to(tl.float16)*tl.load(G+j,j<1536,0.)
        tl.store(Y+b*1536+j,y,j<1536)


def rms(x,g,fused):
    require(x.shape==(len(x),1536) and x.is_contiguous() and g.shape==(1536,), "norm shape")
    y = torch.empty_like(x)
    _rms[(len(x),12 if fused else 1)](x,g,y,fused,num_warps=4)
    return y


@triton.jit
def _swi(GU,Y):
    i = tl.program_id(0)
    k = (i//70)*17920+(i%70)*128+tl.arange(0,128)
    g = tl.load(GU+k).to(tl.float32)
    u = tl.load(GU+k+8960)
    h = ((g*tl.sigmoid(g)).to(tl.float16)*u).to(tl.float16)
    tl.store(Y+i*128+tl.arange(0,128),_h128(h))


def swi(gu):
    require(gu.shape==(len(gu),17920) and gu.is_contiguous(),"gate shape")
    y = gu.new_empty((len(gu),8960))
    _swi[(len(gu)*70,)](gu,y,num_warps=1)
    return y

@triton.jit
def _rotate(X,Y):
    j = tl.program_id(0)*128+tl.arange(0,128)
    tl.store(Y+j,_h128(tl.load(X+j)))


def rotate(x):
    require(x.is_contiguous() and x.numel()%128==0,"rotation shape")
    y = torch.empty_like(x)
    _rotate[(x.numel()//128,)](x,y,num_warps=1)
    return y


@triton.jit
def _attention(Q,K,V,Y,H:tl.constexpr):
    head = tl.program_id(0)
    j = tl.arange(0,128)
    t = tl.arange(0,256)
    kv = (head//6)*32768+t[:,None]*128+j[None,:]
    q = tl.load(Q+head*128+j).to(tl.float32)
    k = tl.load(K+kv)
    logits = tl.sum(k.to(tl.float32)*q[None,:],1)*0.08838834764831845
    p = tl.softmax(logits)
    val = tl.load(V+kv)
    y = tl.sum(val.to(tl.float32)*p[:,None],0).to(tl.float16)
    if H:
        y = _h128(y)
    tl.store(Y+head*128+j,y)


def attend(q,k,v,h):
    require(all(z.is_contiguous() for z in (q,k,v)) and q.numel()==len(q)*1536
            and k.shape==v.shape==(len(q),2,256,128),"attention shape")
    y = q.new_empty((len(q),1536))
    _attention[(len(q)*12,)](q,k,v,y,h,num_warps=8)
    return y
