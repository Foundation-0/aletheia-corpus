"""K-major W4 with eight adjacent outputs per word, one scale vector per 128 rows."""
import torch
import triton
import triton.language as tl


@triton.jit
def _project(X,W,S,Y,M,N:tl.constexpr,K:tl.constexpr,BM:tl.constexpr,BN:tl.constexpr,BK:tl.constexpr):
    cols = tl.program_id(0)*BN + tl.arange(0,BN)
    words = tl.program_id(0)*(BN//8)+tl.arange(0,BN//8)
    rows = tl.program_id(1)*BM+tl.arange(0,BM)
    if BM == 1:
        sums=tl.full((BK,BN),0.,tl.float32)
    else:
        acc=tl.full((BM,BN),0.,tl.float32)
    for group in range(K//BK):
        k=group*BK+tl.arange(0,BK)
        scale=tl.load(S+group*N+cols)
        w=tl.load(W+k[:,None]*(N//8)+words[None,:])
        halves=tl.join(w,w>>16)
        pairs=tl.join(halves,halves>>8)
        code=tl.reshape(tl.join(pairs,pairs>>4),(BK,BN)) & 15
        q=((code | 0x6400).to(tl.uint16).to(tl.float16,bitcast=True)-1031.).to(tl.float16)
        weight=(q * scale[None,:]).to(tl.float16)
        if BM==1:
            a=tl.load(X+k)
            sums+=a[:,None].to(tl.float32)*weight.to(tl.float32)
        else:
            a=tl.load(X+rows[:,None]*K+k[None,:],rows[:,None]<M,0.)
            acc=tl.dot(a,weight,acc)
    if BM==1:
        tl.store(Y+cols,tl.sum(sums,axis=0))
    else:
        tl.store(Y+rows[:,None]*N+cols[None,:],acc,rows[:,None]<M)


def project(x,op,fp32=False):
    words,scales=op
    m,k=x.shape
    n=scales.size(1)
    bm,bn=(1,16) if m==1 else (min(64,max(16,triton.next_power_of_2(m))),64)
    y=x.new_empty((m,n),dtype=torch.float32 if fp32 else torch.float16)
    _project[(n//bn,triton.cdiv(m,bm))](x.half().contiguous(),words,scales,y,m,n,k,bm,bn,128,
                                         num_warps=4,num_stages=2)
    return y


@triton.jit
def _core(GU,G,H):
    i=tl.program_id(0)*256+tl.arange(0,256)
    col=i%6144
    row=i//6144
    gate=tl.load(GU+row*12800+col).to(tl.float32)
    up=tl.load(GU+row*12800+6144+col+256)
    h=(gate*tl.sigmoid(gate)).to(tl.float16)*up
    tl.store(H+row*6400+col,h.to(tl.float32)*tl.load(G+col))


@triton.jit
def _branch(GU,G,H,Z,History,State,T:tl.constexpr):
    doc=tl.program_id(0)
    j=tl.program_id(1)*32+tl.arange(0,32)
    state=tl.load(State+doc*256+j)
    gain=tl.load(G+6144+j)
    for t in range(T):
        row=doc*T+t
        a=row*12800+6144+j
        gate=tl.load(GU+a).to(tl.float32)
        up=tl.load(GU+a+6400)
        z=((gate*tl.sigmoid(gate)).to(tl.float16)*up).to(tl.float32)
        tl.store(History+row*256+j,state)
        tl.store(Z+row*256+j,z)
        tl.store(H+row*6400+6144+j,z*gain)
        state=0.875*state+0.125*z
    tl.store(State+doc*256+j,state)


def features(gu,t,gain,state=None):
    n=len(gu)
    h=gu.new_empty((n,6400))
    z=gu.new_empty((n,256),dtype=torch.float32)
    history=torch.empty_like(z)
    if state is None:
        state=z.new_zeros((n//t,256))
    _core[(n*24,)](gu,gain,h,num_warps=2)
    _branch[(n//t,8)](gu,gain,h,z,history,state,t,num_warps=1)
    return h,z,history


def activate(gu,t,params,arm,state=None,frozen=None):
    gain,p,q=params
    h,z,hist=features(gu,t,gain,state)
    source=z if arm=='null_memoryless' else hist if frozen is None else frozen
    h[:,6144:]=z*gain[6144:]*(1+torch.tanh((source@q.T)@p.T))
    return h
