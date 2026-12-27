from quantize import *
from evaluate import windows,batches,scores

def run(s,arm):
    ids,meta=windows('validation',512)
    inputs,y=next(batches(ids))
    model=bf16(True)
    source=Source()
    h,lut=had(),levels('lut')
    rows={}
    handles=[]
    for i,path,seed in projections(source):
        if not path.endswith('down_proj'): continue
        rows[path]=dict(layer=i,seed=seed,activations=[])
        def hook(mod,args,p=path):
            x=args[0].float()
            rms=x.square().mean().sqrt()
            xc=x-x.mean()
            k=xc.pow(4).mean()/xc.square().mean().square()
            rows[p]['activations'].append(dict(pearson=k.item(),peak_over_rms=(x.abs().max()/rms).item()))
        handles.append(model.get_submodule(path).register_forward_pre_hook(hook))
    def forward():
        return model(input_ids=inputs,use_cache=False,num_loops=4).logits[0]
    ref=forward()
    for handle in handles: handle.remove()
    for path,row in rows.items():
        parent,child=path.rsplit('.',1)
        mod=model.get_submodule(parent)
        original=getattr(mod,child)
        w=source[path+'.weight'].cuda().float()
        d=signvec(w.shape[1],row['seed'])
        q,sc=pack(rotate(w*d,h),lut,3)
        approx=expand(q,sc,d,lut,torch.bfloat16)
        del w,q,sc
        layer=nn.Linear(approx.shape[1],approx.shape[0],bias=False,device='meta')
        layer.weight=nn.Parameter(approx,requires_grad=False)
        setattr(mod,child,layer)
        z=forward()
        score=torch.cat([scores(z[j:j+128],ref[j:j+128],y[j:j+128]) for j in range(0,len(y),128)])
        row['kl']=score[:,2].mean().item()
        print(path,len(row['activations']),row['kl'])
        setattr(mod,child,original)
        del layer,approx,z,score
    check(len(rows)==23,'down inventory')
    pins=sorted(rows,key=lambda k:-rows[k]['kl'])[:6]
    save('protection.json',dict(**meta,isolated=rows,pins=pins))
    print(pins)
