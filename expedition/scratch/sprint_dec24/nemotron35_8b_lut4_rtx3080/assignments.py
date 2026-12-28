"""Verify the persisted code of every coordinate against its fitted group scale."""
from common import *
import quantize as q
import triton
import triton.language as tl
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

def audit(path,original,data,scales,signs,levels):
    lut=levels.float()
    bounds=F.pad((lut[1:]+lut[:-1])/2,(1,1),value=float('inf'))
    bounds[0]=-float('inf')
    w=original.cuda().float()
    rotated=q.rotate(w*signs,q.had())
    err=torch.empty(w.numel()//1024,dtype=torch.int32,device='cuda')
    intervals[(len(err),)](rotated,data,scales,bounds,err)
    check(int(err.sum())==0,'nearest-centroid interval '+path)
    groups=rotated[[0,-1]].reshape(-1,64)
    saved=scales[[0,-1]].reshape(-1,1)
    ids=torch.bucketize(groups/saved.float().clamp_min(1e-8),bounds[1:-1])
    check(torch.equal((ids[:,0::2]|(ids[:,1::2]<<4)).byte().flatten(),data[[0,-1]].flatten()),'byte assignment '+path)
    sf=groups.square().mean(1,keepdim=True).sqrt().half().float()
    for _ in range(3):
        c=lut[torch.bucketize(groups/sf.clamp_min(1e-8),bounds[1:-1])]
        sf=((groups*c).sum(1,keepdim=True)/c.square().sum(1,keepdim=True)).half().float()
    delta=(sf.half().view(torch.int16).int()-saved.view(torch.int16).int()).abs().flatten()
    return dict(coordinates=w.numel(),interval_violations=int(err.sum()),sample_groups=len(saved),
                scale_differences=[dict(group=j,fp16_ulps=int(delta[j]),stored=float(saved[j]),refit=float(sf[j])) for j in torch.nonzero(delta).flatten().tolist()])
