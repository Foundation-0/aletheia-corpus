import sys,os
sys.path.insert(0,os.getcwd())
from safe_run import run
from triton_wd_csd_attn import *
from verify_wd_csd import fixture
from meter import measure
def f():
 for t,kind,d,h,hk in [(32768,'cluster',128,32,8),(8192,'cluster',128,32,8),(16384,'gaussian',128,12,2),(16384,'gaussian',64,14,2)]:
    q,k,v,_=fixture(t,kind,d,1,h,hk)
    p=Plan(k,v,h)
    print(kind,t,d)
    for method in [lambda:torch.nn.functional.scaled_dot_product_attention(q,k,v,enable_gqa=True),lambda:p.decode(q,dense=True),lambda:p.decode(q)]:
        x=measure(method,warm=.2,seconds=.45)
        print(x['energy_ms_per_step'],x['nvml_avg_power_w'])
run(f)
