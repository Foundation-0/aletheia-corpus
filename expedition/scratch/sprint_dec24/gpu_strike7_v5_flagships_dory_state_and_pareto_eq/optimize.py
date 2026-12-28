from pathlib import Path
p=Path('deliverable/src/compact.py')
x=p.read_text().replace('BATCH = 512','''import triton
import triton.language as tl


@triton.jit
def _active(A, H, OUT, N: tl.constexpr, LIMIT: tl.constexpr):
    row=tl.program_id(0)
    lane=tl.arange(0,8192)
    i=row*N+lane
    a=tl.load(A+i,lane<N,other=0).to(tl.float32)
    h=tl.load(H+i,lane<N,other=0).to(tl.float32)
    d=h-a
    tl.store(OUT+row,tl.sum(d*d,axis=0)>=LIMIT*N)


def packed_predict(m,x,adaptive):
    args=m.encode(x)
    a=m.step(torch.zeros_like(args[1]),*args)
    h=m.step(a,*args)
    if adaptive:
        # Compute one flag per query. Only the final answer state needs scattering.
        flags=torch.empty(len(x),device=x.device,dtype=torch.bool)
        _active[(len(x),)](a.contiguous(),h.contiguous(),flags,h.size(1)*h.size(2),THRESHOLD**2)
        active=torch.nonzero(flags).flatten()
        final=h[:,-1].contiguous()
        if len(active):
            # Recreate the parent indices as a view instead of gathering expanded int64 data.
            partial=m.encode(x.index_select(0,active))
            z=h.index_select(0,active)
            z=m.step(m.step(z,*partial),*partial)
            final.index_copy_(0,active,z[:,-1])
        depth=flags.to(torch.long)*2+2
    else:
        final=m.step(m.step(h,*args),*args)[:,-1].contiguous()
        depth=torch.full((len(x),),4,device=x.device,dtype=torch.long)
    return m.read(final),depth


BATCH = 512''')
x=x.replace('def bench(s, m, test, seed):','''def bench(s,m,test,seed,optimized):
    fn=packed_predict if optimized else predict
    size=len(test) if optimized else BATCH''').replace('split(BATCH)','split(size)').replace('batch=BATCH','batch=size').replace('            predict(m, x, active)','            fn(m, x, active)').replace('z, d = predict(m, x, adaptive)','z, d = fn(m, x, adaptive)').replace('    dataset, test, _ = examples()','    optimized=mode=="fused"\n    dataset, test, _ = examples()').replace('out = bench(s, m, test, seed)','out = bench(s,m,test,seed,optimized)').replace('save(f"compact-{seed}.json", out)','prefix="fused" if optimized else "compact"\n        save(f"{prefix}-{seed}.json",out)')
p.write_text(x)
p=Path('deliverable/src/replay.py')
x=p.read_text().replace('def batch_results():','def batch_results(fused=False):\n    prefix="fused" if fused else "compact"\n    batch=2048 if fused else 512').replace('load(f"compact-{seed}")','load(f"{prefix}-{seed}")').replace('d["batch"] == 512','d["batch"] == batch').replace('print("### Mixed batches of 512")','print(f"### Mixed batches of {batch}")').replace('board("compact-batch", traces)','board("compact-fused" if fused else "compact-batch", traces)').replace('    rows += batch_results()','    rows += batch_results()\n    rows += batch_results(True)')
p.write_text(x)
