import runpy
globals().update(runpy.run_path('verify_cdqi_v4.py'))
g=torch.Generator().manual_seed(777)
data=[sample_direct_kv_batch(28,32,g,8) for _ in range(280)]
model=DirectKVModel('v4',torch.Generator().manual_seed(20261226))
train_arm(model,data)
with torch.no_grad():
    peaks=[]
    def record(m,i,o):
        peaks.append(float(o.norm(dim=-1).max()))
    handle=model.norm2.register_forward_hook(record)
    for length in (256,512):
        peaks.clear()
        g=torch.Generator().manual_seed(5000+length)
        for _ in range(6):
            k,v,t=sample_direct_kv_batch(8,length,g)
            model(k,v)
        print(length,max(peaks),flush=True)
    handle.remove()
