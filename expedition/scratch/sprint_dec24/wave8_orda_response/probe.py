import runpy, time
globals().update(runpy.run_path('verify_cdqi_v4.py'))
data_gen = torch.Generator().manual_seed(777)
data = [sample_direct_kv_batch(28, 32, data_gen, 8) for _ in range(280)]
for seed in range(20261226,20261235):
    start=time.time()
    m = DirectKVModel("v4", torch.Generator().manual_seed(seed))
    opt = torch.optim.AdamW(m.parameters(), lr=4.2e-3, weight_decay=0.01)
    for kb,vb,tb in data:
        loss = F.cross_entropy(m(kb,vb)[0],tb)
        opt.zero_grad()
        loss.backward()
        opt.step()
    with torch.no_grad():
        for r in [436,16]:
            u=F.normalize(m.w_up.weight,dim=-1)*r
            g=F.silu(m.w_gate(u))
            a=m.w_up(u)
            x=(g.half()*a.half()).view(-1,64)
            s=x.square()
            z=x*torch.rsqrt(1+s.mean(-1,True))
            print(seed,r,'max', (g*a).abs().max().item(), 'fail',((~z.isfinite().all(1))|(z.abs().amax(1)==0)).sum().item(),'nan',z.isnan().any(1).sum().item(),'sq/sum ovf',s.isinf().any(1).sum().item(),s.sum(1).isinf().sum().item(),time.time()-start,flush=True)
