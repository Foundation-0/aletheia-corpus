import sys,os
sys.path.insert(0,os.getcwd())
from triton_wd_csd_attn import *
from safe_run import run
def f():
 for d,bk in [(64,64),(128,64),(128,32)]:
    q,k,v=[torch.randn(1,h,t,d,device='cuda',dtype=torch.bfloat16) for h,t in [(32,1),(8,32768),(8,32768)]]
    p=Plan(k,v,32,bk)
    print(d,bk,p.decode(q)[0,0,0,:4],p.count[:4],p.decode(q,dense=True)[0,0,0,:4])
    print(torch._fused_sdp_choice(q,k,v,enable_gqa=True))
run(f)
