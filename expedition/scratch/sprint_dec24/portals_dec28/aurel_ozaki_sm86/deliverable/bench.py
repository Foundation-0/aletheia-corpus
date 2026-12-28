"""Wall-clock batches with sampled NVML board power. Run on the default stream."""
import ctypes as c
import json
import random
import time
import torch

P = c.c_void_p
I = c.c_int
names = ['SGEMM','TF32','HalfFloat','HGEMM','Oz2','Oz3','Oz3Long']


def check(code):
    if code:
        raise RuntimeError(code)


class Meter:
    def __init__(self):
        self.n = c.CDLL('libnvidia-ml.so.1')
        self.h = P()
        check(self.n.nvmlInit_v2())
        check(self.n.nvmlDeviceGetHandleByIndex_v2(0,c.byref(self.h)))

    def watts(self):
        mw = c.c_uint()
        check(self.n.nvmlDeviceGetPowerUsage(self.h,c.byref(mw)))
        return mw.value/1000

    def time(self, fn, duration=0.32):
        sync = torch.cuda.synchronize
        fn(4)
        sync()
        start = time.perf_counter()
        fn(24)
        sync()
        batch = max(1,min(4096,round(0.005*24/(time.perf_counter()-start))))
        start = time.perf_counter()
        while time.perf_counter()-start<0.085:
            fn(batch)
            sync()
        count = 0
        samples = []
        p = self.watts()
        start = last = time.perf_counter()
        elapsed = 0
        while elapsed<duration:
            fn(batch)
            sync()
            count += batch
            q = self.watts()
            now = time.perf_counter()
            samples.append([now-last,(p+q)/2])
            elapsed = now-start
            p,last = q,now
        joules = sum(dt*w for dt,w in samples)
        return dict(us=1e6*elapsed/count,nvml_avg_power_w=joules/elapsed,
                    energy_j=joules,count=count,samples=samples)


def inputs(n,k,kind):
    gen = torch.Generator(device='cuda').manual_seed(100*n+k)
    def matrix(rows):
        z = torch.randn((rows,k),device='cuda',generator=gen)
        if kind=='heavy':
            z[:,::64] *= 40
            z[1::2] = z[::2]+0.0001*z[1::2]
        return z*(0.1/z.square().mean().sqrt())
    return matrix(256),matrix(n)


def ordered(x):
    i = x.float().contiguous().view(torch.int32).long()
    return torch.where(i<0,-2147483648-i,i)


def main():
    torch.cuda.set_per_process_memory_fraction(0.45)
    torch.set_float32_matmul_precision('highest')
    prop = torch.cuda.get_device_properties(0)
    if (prop.major,prop.minor)!=(8,6):
        raise RuntimeError('expected SM 86')
    lib = c.CDLL('./build/projection.so')
    lib.run.argtypes = [I]*5+[P]*8
    meter = Meter()
    resources = {}
    for mode in (4,5,6):
        vals = (I*4)()
        check(lib.resources(mode,vals))
        resources[names[mode]] = dict(regs=vals[0],shared=vals[1],local=vals[2],
                                     blocks=vals[3],occupancy=128*vals[3]/prop.max_threads_per_multi_processor)
    print(json.dumps(dict(device=prop.name,torch=torch.__version__,resources=resources)),flush=True)
    order = random.Random(719)
    for n,k in [(2560,2560),(2560,9728),(1536,8960),(3072,12288)]:
        for kind in ['heavy','null']:
            x,w = inputs(n,k,kind)
            y = torch.empty((256,n),device='cuda')
            a,da,b,db = [torch.empty_like(t,dtype=torch.half) for t in (x,x,w,w)]
            params = [torch.cuda.current_blas_handle()]+[t.data_ptr() for t in (x,w,a,da,b,db,y)]
            ref = x.double() @ w.double().T
            for m in [1,8,16,64,256]:
                def run(mode,count):
                    check(lib.run(mode,m,n,k,count,*params))
                run(7,1)
                target = ref[:m]
                for mode in order.sample(range(7),7):
                    row = meter.time(lambda count: run(mode,count))
                    z = y.view(torch.half).flatten()[:m*n].view(m,n).float() if mode==3 else y[:m]
                    rel = ((z.double()-target).norm()/target.norm()).item()
                    ulp = (ordered(z)-ordered(target)).abs().max().item()
                    ops = 2*m*n*k
                    row.update(n=n,k=k,m=m,kind=kind,method=names[mode],l2=rel,max_ulp=ulp,
                               tflops=ops/row['us']/1e6,gflop_j=ops*row['count']/row['energy_j']/1e9)
                    print(json.dumps(row,allow_nan=False),flush=True)


if __name__=='__main__':
    main()
