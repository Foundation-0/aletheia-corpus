import runpy
globals().update(runpy.run_path('verify_cdqi_v4.py'))
g=torch.Generator().manual_seed(777)
data=[sample_direct_kv_batch(28,32,g,8) for _ in range(280)]
model=DirectKVModel("v4",torch.Generator().manual_seed(20261226))
g=torch.Generator().manual_seed(42)
with torch.no_grad():
    for layer in model.modules():
        if isinstance(layer, nn.Linear):
            layer.weight.add_(torch.empty_like(layer.weight).uniform_(-1e-7,1e-7,generator=g))
train_arm(model,data)
g=torch.Generator().manual_seed(5512)
batches=[sample_direct_kv_batch(24,512,g) for _ in range(3)]
with torch.no_grad():
    print('512 dense 72',sum(int((model(k,v,last_only=True)[0].argmax(1)==t).sum()) for k,v,t in batches))
    print(compare_partitions(model,batches[:2],512))
    k,v,t=batches[0]
    out,_=model(k[:2],v[:2],sparse_v6=True)
    audit,_=model(k[:2],v[:2],sparse_v6=True,control_gen=torch.Generator().manual_seed(2))
    print('audit parity',torch.equal(out,audit))
    for n in [1,2,5,6,7,32,255,511]:
        p=pca_groups(torch.zeros(n,16,dtype=torch.float64))
        if min(torch.bincount(p))<1 or max(torch.bincount(p))>5: raise ValueError(n)
    a=torch.zeros(6,128,dtype=torch.half)
    a[1]=65504
    a[2,0::2]=65504
    a[3,1::2]=65504
    a[4]=2**-24
    a[5,:64]=0.25
    for b in [a,a.roll(1,0),a.roll(1,1)]:
        y=model.ffn_ball(a,up=b)
        ref=model.ffn_ball(a.double(),up=b.double()).half()
        torch.testing.assert_close(y,ref,rtol=1e-3,atol=1e-7)
    print('degenerate groups & extreme operands pass')
