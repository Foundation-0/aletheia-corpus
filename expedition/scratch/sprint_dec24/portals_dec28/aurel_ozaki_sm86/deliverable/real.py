"""Repeat the projection test on a captured FP16 Qwen activation and weight."""
from pathlib import Path
import sys
import gc
import json
import torch

sys.path.insert(0,str(Path(__file__).resolve().parent))
from transfer import Net, dec, root
from bench import Meter, check, c, P, I, names, ordered


@torch.no_grad()
def main():
    torch.cuda.set_per_process_memory_fraction(.48)
    torch.set_float32_matmul_precision('highest')
    ids = dec.corpus(root)
    net = Net('fp16')
    net.hidden(ids[:512].view(1,-1))
    x,w = net.fixture
    del net
    gc.collect()
    torch.cuda.empty_cache()
    n,k = w.shape
    lib = c.CDLL('./build/projection.so')
    lib.run.argtypes = [I]*5+[P]*8
    meter = Meter()
    y = torch.empty(256,n,device='cuda')
    a,da,b,db = [torch.empty_like(t,dtype=torch.half) for t in (x,x,w,w)]
    params = [torch.cuda.current_blas_handle()]+[t.data_ptr() for t in (x,w,a,da,b,db,y)]
    target = x.double() @ w.double().T
    for m in (1,8,16,64,256):
        def run(mode,reps):
            check(lib.run(mode,m,n,k,reps,*params))
        run(7,1)
        if da[:m].count_nonzero() or db.count_nonzero():
            raise ValueError('expected half inputs')
        for mode in (0,1,2,3,4,5,6):
            r = meter.time(lambda count: run(mode,count))
            z = y.view(torch.half).flatten()[:m*n].view(m,n).float() if mode==3 else y[:m]
            ops = 2*m*n*k
            r.update(n=n,k=k,m=m,method=names[mode],tflops=ops/r['us']/1e6,
                     gflop_j=ops*r['count']/r['energy_j']/1e9,
                     l2=((z.double()-target[:m]).norm()/target[:m].norm()).item(),
                     max_ulp=(ordered(z)-ordered(target[:m])).abs().max().item())
            print(json.dumps(r,allow_nan=False),flush=True)


if __name__=='__main__':
    main()
