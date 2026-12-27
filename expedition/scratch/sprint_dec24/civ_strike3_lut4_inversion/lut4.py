"""SphereMap S63 g64, bytes (even | odd << 4), one fp16 scale per group."""
import torch
import triton
import triton.language as tl

POS=(.1224365234375,.37109375,.63037109375,.90673828125,1.2109375,1.5615234375,1.9951171875,2.62109375)
S63=tuple(-x for x in reversed(POS))+POS
_MAG=tl.constexpr(POS)

@triton.jit
def _lookup(i):
    # The two PRMTs select low and high bytes of the binary16 magnitude
    # from eight entries each. Maintain the negative half by antisymmetry.
    v=tl.inline_asm_elementwise("""
    {
        .reg .b32 j,lo,hi,sign;
        sub.s32 j,$1,8;
        shr.s32 sign,j,31;
        xor.b32 j,j,sign;
        prmt.b32 lo,0x410bf0d6,0x3efb3fd8,j;
        prmt.b32 hi,0x3b39352f,0x413f3e3c,j;
        prmt.b32 j,lo,hi,0x0040;
        and.b32 sign,sign,0x8000;
        or.b32 $0,sign,j;
    }
    """,constraints="=r,r",args=[i],dtype=tl.int32,is_pure=True,pack=1)
    return v.to(tl.uint16).to(tl.float16,bitcast=True).to(tl.float32)

@triton.jit
def _butterfly(x, j, bit:tl.constexpr):
    other=tl.inline_asm_elementwise("shfl.sync.bfly.b32 $0,$1,$2,31,0xffffffff;",
        constraints="=f,f,r",args=[x,tl.full(x.shape,bit,tl.int32)],dtype=tl.float32,is_pure=True,pack=1)
    return tl.where((j & bit)!=0,-x,x)+other

@triton.jit
def lut4_fused_gemv(X,D,Q,S,Y,K:tl.constexpr,B:tl.constexpr,R:tl.constexpr):
    # B threads, one pair per thread. Each warp owns one H64.
    rows=tl.program_id(0)*R+tl.arange(0,R)
    m=tl.program_id(1)
    j=tl.arange(0,B)
    acc=tl.zeros((R,B),tl.float32)
    for start in range(0,K//2,B):
        i=start+j
        a=tl.load(X+m*K+2*i).to(tl.float32)*tl.load(D+2*i).to(tl.float32)
        b=tl.load(X+m*K+2*i+1).to(tl.float32)*tl.load(D+2*i+1).to(tl.float32)
        u=a+b
        v=a-b
        for h in tl.static_range(5):
            u=_butterfly(u,j,1<<h)
            v=_butterfly(v,j,1<<h)
        idx=rows[:,None]*(K//2)+i[None,:]
        byte=tl.load(Q+idx).to(tl.int32)
        sc=tl.load(S+idx//32).to(tl.float32)
        lo=(_lookup(byte&15)*sc).to(tl.float16).to(tl.float32)
        hi=(_lookup(byte>>4)*sc).to(tl.float16).to(tl.float32)
        acc+=lo*u[None,:]
        acc+=hi*v[None,:]
    tl.store(Y+m*tl.num_programs(0)*R+rows,tl.sum(acc,axis=1)*0.125)

def fused(x,d,q,s,r=8,b=128):
    n,k2=q.shape
    k=k2*2
    if (x.shape[-1]!=k or d.shape!=(k,) or s.shape!=(n,k//64) or k2%b or n%r or
        x.dtype not in (torch.float32,torch.bfloat16) or d.dtype!=torch.int8 or
        q.dtype!=torch.uint8 or s.dtype!=torch.float16 or not x.is_cuda or
        any(t.device!=x.device or not t.is_contiguous() for t in (d,q,s)) or not x.numel()):
        raise ValueError('invalid LUT4 layout')
    y=x.new_empty((*x.shape[:-1],n))
    lut4_fused_gemv[(n//r,x.numel()//k)](x.contiguous(),d,q,s,y,k,b,r,num_warps=b//32)
    return y

def had(device='cuda'):
    h=torch.ones((1,1))
    for _ in range(6): h=torch.cat([torch.cat([h,h],1),torch.cat([h,-h],1)])
    return (h/8).to(device)

def signs(k,seed):
    return (torch.randint(0,2,(k,),generator=torch.Generator().manual_seed(seed))*2-1).to(device='cuda',dtype=torch.int8)

@triton.jit
def _bin(z):
    # Search 15 midpoints. Equal values go into the lower bin.
    a=tl.abs(z)
    neg=z<0
    i=tl.full(z.shape,0,tl.int32)
    for mid in tl.static_range(7):
        t=tl.constexpr((_MAG[mid]+_MAG[mid+1])/2)
        i+=tl.where(neg,a>=t,a>t).to(tl.int32)
    return tl.where(z>0,8+i,7-i)

@triton.jit
def _encode(W,P,S,STEPS:tl.constexpr,ABS:tl.constexpr,B:tl.constexpr):
    g=tl.program_id(0)*B+tl.arange(0,B)
    idx=g[:,None]*64+tl.arange(0,64)[None,:]
    w=tl.load(W+idx)
    if ABS:
        s=tl.max(tl.abs(w),1)/2.62109375
    else:
        s=tl.sqrt(tl.sum(w*w,1)*(1./64))
    s=s.to(tl.float16).to(tl.float32)
    for _ in tl.static_range(STEPS):
        code=_lookup(_bin(tl.div_rn(w,tl.maximum(s[:,None],1.e-8))))
        s=tl.div_rn(tl.sum(w*code,1),tl.sum(code*code,1)).to(tl.float16).to(tl.float32)
    indices=_bin(tl.div_rn(w,tl.maximum(s[:,None],1.e-8)))
    a,b=tl.split(tl.reshape(indices,(B,32,2)))
    tl.store(P+g[:,None]*32+tl.arange(0,32)[None,:],a|(b<<4))
    tl.store(S+g,s)

def encode(w,steps=3,absmax=False):
    n,k=w.shape
    if w.dtype!=torch.float32 or not w.is_contiguous() or k%64 or n%8: raise ValueError('shape')
    p=torch.empty((n,k//2),device=w.device,dtype=torch.uint8)
    s=torch.empty((n,k//64),device=w.device,dtype=torch.float16)
    _encode[(s.numel()//8,)](w,p,s,steps,absmax,8,enable_fp_fusion=False)
    return p,s

def unpack(p,s,lut):
    ix=torch.stack((p&15,p>>4),-1).reshape(-1,64)
    return (lut[ix.int()]*s.reshape(-1,1).float()).half().float().reshape(len(p),-1)

@triton.jit
def _native(P,S,D,W,K:tl.constexpr,UNIFORM:tl.constexpr):
    group=tl.program_id(0)*8+tl.arange(0,8)
    lane=tl.arange(0,64)
    idx=group[:,None]*64+lane[None,:]
    byte=tl.load(P+idx//2).to(tl.int32)
    s=tl.load(S+group).to(tl.float32)
    ix=(byte>>((lane[None,:]&1)*4))&15
    if UNIFORM:
        value=(2*ix-15)*0.1675
    else:
        value=_lookup(ix)
    y=(value*s[:,None]).to(tl.float16).to(tl.float32)
    for shift in tl.static_range(6):
        bit=1<<shift
        paired=tl.gather(y,tl.broadcast_to((lane^bit)[None,:],(8,64)),1)
        y=tl.where((lane[None,:]&bit)!=0,-y,y)+paired
    tl.store(W+idx,y*(0.125*tl.load(D+idx%K).to(tl.float32)))

def native(p,s,d,dtype,uniform=False):
    w=torch.empty((len(p),len(d)),device=p.device,dtype=dtype)
    _native[(s.numel()//8,)](p,s,d,w,len(d),uniform,num_warps=4)
    return w
