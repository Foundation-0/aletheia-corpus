import sys,statistics
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from runtime import Meter,save,seeds,sync,t,clean
from models import mix,F
from ops import ridge

def measure(meter,kind,seed,n):
    clean()
    t.cuda.reset_peak_memory_stats()
    t.manual_seed(seed)
    q,k,v,dy=[t.randn(2,3,n,64,device='cuda') for _ in range(4)]
    q,k=[F.normalize(x,dim=-1) for x in (q,k)]
    inputs=(q,k,v)
    for x in inputs:x.requires_grad_()
    def step():
        for x in inputs:x.grad=None
        y=mix(kind,*inputs) if kind!='ridge32' else ridge(*inputs,C=32,gamma=.98,lam=.01)
        y.backward(dy)
        return y
    for _ in range(5):step()
    start=sync()
    for _ in range(5):step()
    dt=(sync()-start)/5
    steps=max(4,min(800,int(.24/dt)))
    times=[]
    begin=meter.mark()
    for _ in range(5):
        tick=sync()
        for _ in range(steps):y=step()
        times.append((sync()-tick)*1000/steps)
    report=meter.summary(begin)
    if not all(t.isfinite(x).all() for x in [y,q.grad,k.grad,v.grad]): raise ValueError('nonfinite')
    tokens=steps*5*2*n
    report.update(seed=seed,L=n,kind=kind,steps=steps*5,batch_ms_per_step=times,ms_per_step=statistics.median(times),
        tokens_per_s=tokens/report['seconds'],tok_per_j=tokens/report['energy_j'])
    print(kind,seed,n,report['ms_per_step'],report['peak_vram_mb'],report['tok_per_j'],flush=True)
    return report

def breakdown():
    # Wall-clock ablation isolates per-chunk solve cost with the same tensor shapes.
    rows=[]
    for n in [32,64]:
        a=t.randn(6*4096//n,n,n,device='cuda')
        a=(a@a.mT+t.eye(n,device='cuda')).requires_grad_()
        b=t.randn_like(a,requires_grad=True)
        l=t.linalg.cholesky(a).detach().requires_grad_()
        for name,fn in [('chol',lambda:t.linalg.cholesky(a)),('chol_solve',lambda:t.cholesky_solve(b,l)),
                        ('tri_solve',lambda:t.linalg.solve_triangular(l,b,upper=False)),('matmul',lambda:l@b)]:
            for j in range(24):
                if j==4: start=sync()
                for x in (a,b,l):x.grad=None
                fn().backward(b.detach())
            rows.append(dict(op=name,n=n,batch=a.size(0),ms=(sync()-start)*50))
    return rows

if __name__=='__main__':
    meter=Meter()
    data=dict(protocol='B=2 H=3 D=64. Mixer forward+backward, FP32 inputs, BF16 forced Flash SDPA including casts, FP32 DeltaNet and ridge. Median of 5 synchronized batches, backward receives fixed random gradient. No optimizer.',rows=[])
    for i,seed in enumerate(seeds):
        for n in [512,1024,2048,4096]:
            names=['flash','delta','ridge','ridge32']
            for name in names[i:]+names[:i]:
                data['rows'].append(measure(meter,name,seed,n))
                save('gate4_bench',data)
    data['microbench']=breakdown()
    meter.finish('gate4_bench',data)
