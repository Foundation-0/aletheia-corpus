"""Longer settling check for board power on Dory and one GEMM shape."""
import json
from pathlib import Path
import sys
import torch

sys.path.insert(0,str(Path(__file__).resolve().parent))
import dory
from bench import Meter, inputs, names, c, P, I, check


class WarmMeter(Meter):
    def time(self, fn, duration=0.64):
        super().time(fn,1.15)
        return super().time(fn,duration)


def main():
    dory.Meter = WarmMeter
    dory.main(*map(Path,sys.argv[1:]))
    torch.cuda.empty_cache()
    meter = WarmMeter()
    lib = c.CDLL('./build/projection.so')
    lib.run.argtypes = [I]*5+[P]*8
    n,k = 1536,8960
    for kind in ('heavy','null'):
        x,w = inputs(n,k,kind)
        y = torch.empty(256,n,device='cuda')
        a,da,b,db = [torch.empty_like(t,dtype=torch.half) for t in (x,x,w,w)]
        params = [torch.cuda.current_blas_handle()]+[t.data_ptr() for t in (x,w,a,da,b,db,y)]
        for m in (64,256):
            def run(mode,count):
                check(lib.run(mode,m,n,k,count,*params))
            run(7,1)
            for mode in (5,4,0):
                r = meter.time(lambda count: run(mode,count))
                r.update(method=names[mode],kind=kind,n=n,k=k,m=m,
                         gflop_j=r['count']*2*m*n*k/1e9/r['energy_j'])
                print(json.dumps(r,allow_nan=False),flush=True)


if __name__=='__main__':
    main()
