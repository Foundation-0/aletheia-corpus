"""Fuse the spatial coefficient and mixture normalization when building caches."""
import torch as t
import triton
import triton.language as tl

@triton.jit
def assignment(L,B,W,P,n:tl.constexpr,k:tl.constexpr,block:tl.constexpr):
    i=tl.program_id(0)
    j=tl.arange(0,block)
    a=tl.load(L+i*k+j,mask=j<k,other=-float('inf')).to(tl.float32)
    b=tl.load(B+j,mask=j<k,other=0.)
    w=tl.load(W+i%n)
    v=a+b
    q=tl.exp(v-tl.max(v,0))
    q=q*(w/tl.sum(q,0))
    tl.store(P+i*k+j,q,mask=j<k)

def weights(q,coef,bias,w):
    a=q@coef
    count,n,k=a.size()
    assert a.numel()<2**31 and w.is_contiguous()
    # Unshared transient per-image posterior. Logits have no use after this.
    assignment[(count*n,)](a,bias,w,a,n,k,triton.next_power_of_2(k),num_warps=4)
    return a
