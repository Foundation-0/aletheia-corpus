import runpy,time
globals().update(runpy.run_path('verify_cdqi_v4.py'))
print(check_crossover(), flush=True)
g=torch.Generator().manual_seed(777)
data=[sample_direct_kv_batch(28,32,g,8) for _ in range(280)]
m=DirectKVModel("v4",torch.Generator().manual_seed(20261226))
print(train_arm(m,data),check_half(m,16),check_half(m,436),infer_and_check_rational_suite(m),flush=True)
with torch.no_grad():
    a=F.normalize(m.w_gate.weight,dim=-1)
    b=F.normalize(m.w_up.weight,dim=-1)
    for u in [a,b,F.normalize(a+b,dim=-1),F.normalize(a+(a*b).sum(-1,True).sign()*b, dim=-1)]:
        x=F.silu(m.w_gate(u*16))*m.w_up(u*16)
        print(x.abs().max(),x.view(-1,64).square().sum(-1).max(),flush=True)
    for n in [32,256,512,1024]:
        k,v,t=sample_direct_kv_batch(4,n,torch.Generator().manual_seed(5000+n))
        logits,_=m(k,v,last_only=True)
        print(n,(logits-m(k,v)[0]).abs().max(),flush=True)
