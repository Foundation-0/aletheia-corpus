from quantize import *
def verify():
    source=Source()
    original=safe_open(tmp/'lut/model.safetensors',framework='pt')
    h,lut=had(),levels('lut').float()
    mismatches=[]
    total=0
    for _,path,seed in projections(source):
        w=source[path+'.weight']
        d=signvec(w.shape[1],seed)
        groups=rotate(w[[0,-1]].cuda().float()*d,h).reshape(-1,64)
        scales=original.get_tensor(path+'.scales_f16')[[0,-1]].cuda().reshape(-1)
        sf=groups.square().mean(-1,keepdim=True).sqrt().half().float()
        mids=(lut[:-1]+lut[1:])/2
        for _ in range(3):
            c=lut[torch.bucketize(groups/sf.clamp_min(1e-8),mids)]
            sf=((groups*c).sum(1,keepdim=True)/c.square().sum(1,keepdim=True)).half().float()
        delta=(sf.flatten().half().view(torch.int16).int()-scales.view(torch.int16).int()).abs()
        for i in torch.nonzero(delta).flatten().tolist():
            mismatches.append(dict(path=path,group=i,fp16_ulps=delta[i].item(),stored=scales[i].item(),torch=sf[i].item()))
        total+=len(scales)
    print(total,mismatches)
    save('rounding.json',dict(scales=total,differences=mismatches))
