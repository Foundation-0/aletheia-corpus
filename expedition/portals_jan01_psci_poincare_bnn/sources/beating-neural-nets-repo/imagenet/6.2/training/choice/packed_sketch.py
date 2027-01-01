"""A compact representation of the seeded signed permutation used for appearance distances."""
import numpy as np
import torch
import triton
import triton.language as tl


@triton.jit
def _sum(X,Low,Flag,Y,D:tl.constexpr,Q:tl.constexpr,R:tl.constexpr,T:tl.constexpr):
    j=tl.program_id(0)*T+tl.arange(0,T)
    b=tl.program_id(1)
    pos=tl.arange(0,R)[:,None]*Q+j[None,:]
    ok=(pos<D)&(j[None,:]<Q)
    lo=tl.load(Low+pos,ok,0).to(tl.int32)
    byte=tl.load(Flag+pos//2,ok,0).to(tl.int32)
    code=(byte>>((pos%2)*4))&15
    idx=lo+((code>>1)<<16)
    x=tl.load(X+b*D+idx,ok,0).to(tl.float32)
    val=tl.sum(tl.where((code&1)==1,x,-x),0)
    tl.store(Y+b*Q+j,val,j<Q)


class Sketch:
    def __init__(self,d,q,device):
        assert d<=8*65536
        rng=np.random.default_rng(0)
        idx=rng.permutation(d).astype(np.uint32)
        sign=rng.integers(0,2,size=d).astype(np.uint8)
        flags=((idx>>16).astype(np.uint8)<<1)|sign
        if d%2: flags=np.pad(flags,(0,1))
        self.low=torch.from_numpy(idx.astype(np.uint16)).to(device)
        self.flag=torch.from_numpy(flags[::2]|(flags[1::2]<<4)).to(device)
        self.q=q

    def __call__(self,x):
        b,d=x.shape
        out=torch.empty((b,self.q),device=x.device,dtype=torch.float16)
        _sum[(triton.cdiv(self.q,16),b)](x.contiguous(),self.low,self.flag,out,d,self.q,
                                          triton.next_power_of_2(triton.cdiv(d,self.q)),16)
        return out
