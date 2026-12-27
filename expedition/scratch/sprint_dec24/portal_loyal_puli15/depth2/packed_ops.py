"""Read Glimmer trits in CUDA kernels without restoring a full matrix for decoding."""
import torch
import triton
import triton.language as tl
@triton.jit
def _weights(Q,Scale,Gain,Ref,row,col,K:tl.constexpr,QUAD:tl.constexpr):
 i=row*K+col
 if QUAD:
  v=tl.load(Q+i//2).to(tl.int32)
  v=(v>>((i%2)*4))&15
  w=(v.to(tl.float32)-7.5)*tl.load(Scale+i//64).to(tl.float32)
 else:
  byte=tl.load(Q+i//5).to(tl.int32)
  p=i%5
  denom=tl.where(p==0,1,tl.where(p==1,3,tl.where(p==2,9,tl.where(p==3,27,81))))
  z=((byte//denom)%3)-1
  code=tl.load(Scale+i//128).to(tl.float32)
  g=(tl.load(Gain+i//64).to(tl.int32)>>((i//16%4)*2))&3
  a=tl.where(g==0,.62,tl.where(g==1,.86,tl.where(g==2,1.12,1.48)))
  s=tl.exp2((code-128.)/24.)*tl.load(Ref+row).to(tl.float32)
  w=z.to(tl.float32)*a*s
 return w
@triton.jit
def _mv(X,Q,Scale,Gain,Ref,Y,K:tl.constexpr,QUAD:tl.constexpr,A:tl.constexpr):
 row=tl.program_id(0)
 j=tl.arange(0,A)
 acc=tl.full((A,),0.,tl.float32)
 for g in tl.range(K//A):
  col=j+g*A
  w=_weights(Q,Scale,Gain,Ref,row,col,K,QUAD)
  acc+=w*tl.load(X+col).to(tl.float32)
 tl.store(Y+row,tl.sum(acc,axis=0))
@triton.jit
def _expand(Q,Scale,Gain,Ref,Y,K:tl.constexpr,QUAD:tl.constexpr,A:tl.constexpr):
 i=tl.program_id(0)*A+tl.arange(0,A)
 w=_weights(Q,Scale,Gain,Ref,i//K,i%K,K,QUAD)
 tl.store(Y+i,w)
def linear(x,q,s,g,r):
 m,k=s.size(0),x.size(-1)
 a=(q,s,g if g is not None else s,r if r is not None else s)
 if x.numel()==k:
  y=x.new_empty((*x.shape[:-1],m))
  _mv[(m,)](x.contiguous(),*a,y,k,g is None,512,num_warps=4)
  return y
 w=x.new_empty((m,k))
 _expand[(m*k//512,)](*a,w,k,g is None,512)
 return torch.nn.functional.linear(x,w)
