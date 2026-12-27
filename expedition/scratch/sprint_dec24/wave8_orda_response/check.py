import runpy, time
globals().update(runpy.run_path('verify_cdqi_v4.py'))
g=torch.Generator().manual_seed(777)
data=[sample_direct_kv_batch(28,32,g,8) for _ in range(280)]
batches={n:sample_direct_kv_batch(24,n,torch.Generator().manual_seed(5000+n),32) for n in (256,512)}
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
        for n,(kb,vb,tb) in batches.items():
            logits,stats=m(kb,vb,sparse_v6=True,control_gen=torch.Generator().manual_seed(1))
            print(seed,n,(logits.argmax(1)==tb).sum().item(), {k:round(v['skipped_entries']/v['entries'],4) for k,v in stats.items()},time.time()-start,flush=True)
