from quantize import *
from build import source

@triton.jit
def intervals(W,Q,S,B,ERROR):
    # Compare unpacked coordinates to the two neighbouring midpoints directly.
    i=tl.program_id(0)*1024+tl.arange(0,1024)
    w=tl.load(W+i)
    s=tl.load(S+i//64).to(tl.float32)
    z=tl.div_rn(w,tl.maximum(s,1.e-8))
    q=(tl.load(Q+i//2).to(tl.int32)>>((i&1)*4))&15
    good=(z>tl.load(B+q))&(z<=tl.load(B+q+1))&(s>=0)
    tl.store(ERROR+tl.program_id(0),tl.sum((~good).to(tl.int32),0))

def run(s,arm):
    lut=levels(arm).float()
    boundaries=F.pad((lut[1:]+lut[:-1])/2,(1,1),value=float('inf'))
    boundaries[0]=-float('inf')
    h=had()
    data=read(f'distortion-{arm}.json')
    ck=safe_open(TMP/arm/'model.safetensors',framework='pt')
    cfg=read(TMP/arm/'config.json')['lut4_config']
    errors=total=checked=0
    diffs=[]
    for p,row in data.items():
        w=source(p)
        if arm=='A':
            z=rotate(w*signvec(w.shape[1],cfg['diagonal_seeds'][p]),h)
        else: z=w
        q=ck.get_tensor(p+'.qindices_u4').cuda()
        sc=ck.get_tensor(p+'.scales_f16').cuda()
        err=torch.empty(w.numel()//1024,dtype=torch.int32,device='cuda')
        intervals[(len(err),)](z,q,sc,boundaries,err)
        errors+=int(err.sum())
        total+=w.numel()
        groups=z[[0,-1]].reshape(-1,64)
        sf=groups.square().mean(1,keepdim=True).sqrt().half().float()
        for _ in range(2):
            c=lut[torch.bucketize(groups/sf.clamp_min(1e-8),boundaries[1:-1])]
            sf=((groups*c).sum(1,keepdim=True)/c.square().sum(1,keepdim=True)).half().float()
        saved=sc[[0,-1]].reshape(-1,1)
        delta=(sf.half().view(torch.int16).int()-saved.view(torch.int16).int()).abs().flatten()
        for i in torch.nonzero(delta).flatten().tolist():
            diffs.append(dict(path=p,group=i,ulps=int(delta[i]),stored=float(saved[i]),pytorch=float(sf[i])))
        checked+=len(delta)
        codes=torch.bucketize(groups/saved.float().clamp_min(1e-8),boundaries[1:-1])
        check(torch.equal((codes[:,0::2]|(codes[:,1::2]<<4)).byte().flatten(),q[[0,-1]].flatten()),p)
    out=dict(all_coordinates=total,nearest_violations=errors,independent_group_refits=checked,
        refit_differences=diffs,sample_repack_byte_differences=sum(x['sample_repack']['bytes_different'] for x in data.values()))
    print(out)
    save('assignments-'+arm+'.json',out)
    check(not errors,'nearest-centroid intervals')
