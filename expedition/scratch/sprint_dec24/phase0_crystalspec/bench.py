"""CUDA graph projection replay with rotating treatment order and NVML integration."""
import statistics
import time

import torch
import torch.nn.functional as F
from experiment import BATCHES, clean
import kernels
import kernels_v5 as kv
import qwen_v5 as v


def packed(layer,kind,b):
    ops = []
    for g in v.GROUPS:
        w,s = (torch.cat([layer[i][j] for i in g],1) for j in (0,1))
        op = (w.view(torch.uint32),s)
        ops.append(kv.striped(op) if kind=="w4" and b==1 else op)
    return ops


def project(x,op,kind,H):
    if kind=="fp16":
        return F.linear(x,op)
    if kind=="w4":
        return kv.linear(x,op)
    rotated = (x.reshape(-1,128)@H).view_as(x)
    return kernels.linear(rotated,op)


def capture(fn):
    for _ in range(3):
        fn()
    torch.cuda.synchronize()
    graph = torch.cuda.CUDAGraph()
    graph.capture_begin()
    output = fn()
    graph.capture_end()
    graph.replay()
    torch.cuda.synchronize()
    if output is not None and not torch.isfinite(output).all().item():
        raise RuntimeError("nonfinite graph")
    return graph


def replay(mon,g,seconds):
    count = 0
    mon.wait()
    torch.cuda.synchronize()
    start = time.monotonic_ns()
    stop = start
    while stop-start < seconds*1e9:
        for _ in range(4):
            g.replay()
        torch.cuda.synchronize()
        count += 4
        stop = time.monotonic_ns()
        if mon.pause_until > time.monotonic():
            break
        if mon.error:
            raise RuntimeError("timing interlock")
    return start,stop,count


def integrate(samples,start,end):
    area = 0.
    span = 0
    for (a,_,p,*_), (b,_,q,*_) in zip(samples,samples[1:]):
        lo,hi = max(a,start),min(b,end)
        if lo < hi:
            mean = p+(q-p)*((lo-a)+(hi-a))/(2*(b-a))
            span += hi-lo
            area += (hi-lo)*mean
    if span != end-start or span <= 0:
        raise RuntimeError("NVML coverage")
    return area/1e9


def measure(mon,graphs,b,rounds,seconds):
    names = list(graphs)
    rows = {key:[] for key in names}
    for i in range(rounds):
        for key in names[i%len(names):]+names[:i%len(names)]:
            g = graphs[key]
            for _ in range(8):
                mon.wait()
                before = mon.pause_until
                replay(mon,g,.55)
                if mon.pause_until != before:
                    continue
                a,z,n = replay(mon,g,seconds)
                time.sleep(.03)
                if before == mon.pause_until:
                    break
            else:
                raise RuntimeError("no clean timing window")
            while mon.samples[-1][0]<z:
                mon.wait()
                time.sleep(.002)
            joules = integrate(mon.samples.copy(),a,z)
            rows[key].append(dict(start=a,stop=z,replays=n,ms=(z-a)*1e-6/n,
                                  watts=joules*1e9/(z-a),joules=joules,j_tok=joules/(b*n)))
    return {k:dict(rounds=r,**{field:statistics.median(x[field] for x in r)
                               for field in ("ms","watts","j_tok")}) for k,r in rows.items()}


def parity(b,l,layer,taps,d):
    for i,x in enumerate(taps):
        a = x[:b].contiguous()
        p,s = layer[i]
        w = (2*kernels.unpack(p).float()-3)*s.repeat_interleave(128,0)
        ref = a.float()@w.half().float()
        y = kernels.linear(a,layer[i])
        rel = float((y.float()-ref).norm()/ref.norm().clamp_min(1e-12))
        if not 0 <= rel < .002:
            raise RuntimeError(f"Q2 projection {b} {l} {i} {rel}")
        d["relative_l2"].append([b,l,i,rel])


def benchmark(f,mon,d,cache,taps):
    d.update(bench={},relative_l2=[])
    H = v.hadamard("cuda").half()
    taps = v.move(taps,"cuda")
    fp = [[torch.cat([v.weight(f,f"layers.{l}."+v.NAMES[i],"cuda") for i in g])
           for g in v.GROUPS] for l in range(28)]
    for row,layer in zip(taps,fp):
        row.append(kv.route(F.linear(row[2],layer[2]),None,False)[0])
    for b in BATCHES:
        layers = dict(fp16=fp)
        for kind in ("w4","q2"):
            layers[kind] = [packed(v.move(layer,"cuda"),kind,b) for layer in cache[kind]]
        for l,layer in enumerate(layers["q2"]):
            mon.wait()
            parity(b,l,layer,taps[l],d)
        def stack(key):
            for ws,(x,o,a,_) in zip(layers[key],taps):
                project(x[:b],ws[0],key,H)
                project(o[:b],ws[1],key,H)
                gu = project(a[:b],ws[2],key,H)
                h = kv.route(gu,None,False)[0]
                out = project(h,ws[3],key,H)
            return out
        graphs = {key:capture(lambda:stack(key)) for key in layers}
        result = d["bench"][b] = measure(mon,graphs,b,3,.9)
        print("projection ms",b,{k:r["ms"] for k,r in result.items()},flush=True)
        for g in graphs.values():
            g.reset()
        del graphs,layers,layer
        clean()
