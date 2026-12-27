import sys,os
sys.path.insert(0,os.getcwd())
from triton_wd_csd_attn import *
from triton_wd_csd_attn import _merge
from meter import measure
from safe_run import run
@triton.jit
def _test(Q,K,V,Part,Max,Mass,T:tl.constexpr,G:tl.constexpr,D:tl.constexpr,S:tl.constexpr,BK:tl.constexpr):
    h=tl.program_id(0)
    s=tl.program_id(1)
    d=tl.arange(0,D)
    g=tl.arange(0,16)
    q=tl.load(Q+(h*G+g[:,None])*D+d[None,:],g[:,None]<G,0.)
    acc=tl.full((16,D),0.,tl.float32)
    top=tl.full((16,),-float("inf"),tl.float32)
    mass=tl.full((16,),0.,tl.float32)
    for j in range(s,T//BK,S):
        t=j*BK+tl.arange(0,BK)
        ix=(h*T+t[:,None])*D+d[None,:]
        k=tl.load(K+ix)
        v=tl.load(V+ix)
        a=tl.dot(q,tl.trans(k))* (1./tl.sqrt(D*1.0))
        new=tl.maximum(top,tl.max(a,1))
        w=tl.exp(a-new[:,None])
        c=tl.exp(top-new)
        acc=tl.dot(w.to(v.dtype),v,acc*c[:,None])
        mass=mass*c+tl.sum(w,1)
        top=new
    z=(h*G+g)*S+s
    tl.store(Part+z[:,None]*D+d[None,:],acc,g[:,None]<G)
    tl.store(Max+z,top,g<G)
    tl.store(Mass+z,mass,g<G)
def main():
 for size in ('1.5B','0.5B'):
    q,k,v=torch.load('../replays/Qwen2.5-'+size+'-16384.pt',map_location='cuda')[0]
    p=Plan(k,v,q.size(1),splits=64)
    print(size,measure(lambda:torch.nn.functional.scaled_dot_product_attention(q,k,v,enable_gqa=True),warm=.15,seconds=.3)['energy_ms_per_step'])
    for nw in [4,2,1]:
      for S in [64,128]:
        part=torch.empty(p.h,S,p.d,device='cuda')
        mx=torch.empty(p.h,S,device='cuda')
        mass=torch.empty_like(mx)
        def launch():
            _test[(p.hk,S)](q,k,v,part,mx,mass,p.cap,p.g,p.d,S,64,num_warps=nw,num_stages=2)
            _merge[(p.h,)](part,mx,mass,p.out,p.d,S,num_warps=4)
        print(nw,S,measure(launch,warm=.15,seconds=.3)['energy_ms_per_step'])
run(main)
