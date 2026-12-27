from common import *
from levels import normal_levels
from gemma4_lut4 import GAUSSIAN,expand
import triton
import triton.language as tl

@triton.jit
def _nearest(z,LUT):
    # Four comparisons, exact ties assigned left.
    i=tl.full(z.shape,0,tl.int32)
    for bit in tl.static_range(4):
        pos=i+(8>>bit)
        mid=(tl.load(LUT+pos).to(tl.float32)+tl.load(LUT+pos-1).to(tl.float32))*0.5
        i=tl.where(z>mid,pos,i)
    return i

@triton.jit
def _pack(W,LUT,Q,S,STEPS:tl.constexpr):
    g=tl.program_id(0)*8+tl.arange(0,8)
    w=tl.load(W+g[:,None]*64+tl.arange(0,64)[None,:])
    s=tl.sqrt(tl.sum(w*w,1)*(1./64)).to(tl.float16).to(tl.float32)
    for _ in tl.static_range(STEPS):
        ids=_nearest(tl.div_rn(w,tl.maximum(s[:,None],1.e-8)),LUT)
        c=tl.load(LUT+ids).to(tl.float32)
        s=tl.div_rn(tl.sum(w*c,1),tl.sum(c*c,1)).to(tl.float16).to(tl.float32)
    ids=_nearest(tl.div_rn(w,tl.maximum(s[:,None],1.e-8)),LUT)
    low,high=tl.split(tl.reshape(ids,(8,32,2)))
    tl.store(Q+g[:,None]*32+tl.arange(0,32)[None,:],low|(high<<4))
    tl.store(S+g,s)

def pack(w,lut,steps):
    n,k=w.shape
    check(w.is_contiguous() and w.dtype==torch.float32 and n%8==0 and k%64==0,'packing')
    q=torch.empty(n,k//2,dtype=torch.uint8,device='cuda')
    s=torch.empty(n,k//64,dtype=torch.float16,device='cuda')
    _pack[(s.numel()//8,)](w,lut,q,s,steps,enable_fp_fusion=False)
    return q,s
def protect(w):
    g=w.view(*w.shape[:1],-1,64)
    s=(g.abs().amax(2)/127).half()
    q=(g/s.float().clamp_min(1e-8)[:,:,None]).round().clamp_(-127,127).to(torch.int8)
    return q.view(w.shape),s
def levels(arm):
    check(normal_levels()==GAUSSIAN,'Lloyd-Max')
    return torch.tensor(GAUSSIAN,device='cuda',dtype=torch.float16)
def signvec(width,seed):
    return (torch.randint(0,2,(width,),generator=torch.Generator().manual_seed(seed))*2-1).to(device='cuda',dtype=torch.int8)
def had():
    h=torch.ones(1,1)
    for _ in range(6): h=torch.cat((torch.cat((h,h),1),torch.cat((h,-h),1)))
    return (h/8).cuda()
def rotate(w,h):
    return (w.reshape(-1,64)@h).reshape(w.shape)
def validate_pack(w,q,s,lut,steps):
    # Independent first and last row reconstruction of assignment and scale fit.
    ix=[0,len(w)-1]
    g=w[ix].reshape(-1,64)
    sf=g.square().mean(-1,keepdim=True).sqrt().half().float()
    mids=0.5*(lut.float()[1:]+lut.float()[:-1])
    for t in range(steps+1):
        ids=torch.bucketize(g/sf.clamp_min(1e-8),mids)
        if t==steps: break
        code=lut[ids].float()
        sf=((g*code).sum(1,keepdim=True)/code.square().sum(1,keepdim=True)).half().float()
    b=(ids[:,::2]|(ids[:,1::2]<<4)).byte().reshape_as(q[ix])
    return dict(bytes_different=(b!=q[ix]).sum().item(),scales_different=(sf.flatten()!=s[ix].flatten()).sum().item())
