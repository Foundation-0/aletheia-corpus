"""Four batch regimes, one controlled SEIG cycle and paired projection replays."""
import gc
import math
import time
from time import perf_counter_ns as now
import torch
from torch.nn import functional as F
from safetensors import safe_open
from qwen_v5 import (quality, shuffled, GROUPS, BATCH, NAMES, MODEL, weight, move,
                     rotary, get_tau, unpack)
from kernels_v5 import striped, linear, route
from bench_v4 import xor, capture, warm, rel, forward, clear, fuse


def policy(b):
    return 35 if b<=2 else 100


def pack(layer,b):
    ops = [(w.view(torch.uint32),s) for w,s in layer]
    return [striped(op) for op in ops] if b==1 else ops


def down(gu,w,tau):
    a,idx,size = route(gu,tau)
    return linear(a,w,idx,size)


def local(mon,d,ops,examples):
    d.update(local=[])
    for b in BATCH:
        for l,(layer,taps) in enumerate(zip(ops,examples)):
            mon.wait_safe()
            singles = pack(layer,b)
            merged = pack(fuse(layer),b)
            errors,parity = [],[]
            for g,inp in enumerate(taps):
                pieces = [linear(inp[:b],singles[i]) for i in GROUPS[g]]
                fused = linear(inp[:b],merged[g])
                parity.append(rel(fused,torch.cat(pieces,1)))
                for i,y in zip(GROUPS[g],fused.split([v.shape[1] for v in pieces],1)):
                    errors.append(rel(y,F.linear(inp[:b].float(),unpack(layer[i]).float())))
            sparse = []
            for p in (100,35,25):
                tau = get_tau(d,p,l)
                a,ids,size = route(fused,tau)
                y = linear(a,merged[3],ids,size)
                err = rel(y,F.linear(a.float(),unpack(layer[6]).float()))
                count = 8960 if size is None else int(size)
                if size is not None:
                    need = (a!=0).any(0).nonzero().flatten().int()
                    if not torch.equal(need,ids[:count].sort().values):
                        raise RuntimeError("union index mismatch")
                sparse.append(dict(p=p,union=count,error=err))
            d["local"].append(dict(l=l,b=b,errors=errors,parity=parity,down=sparse))
        print("local",b,flush=True)


def fidelity(mon,d,f,ops,aux,initial):
    # Continuous FP32 shadows. Record both free rerouting and the V4 frozen-mask control.
    rope = rotary("cuda")
    ln = weight(f,"norm","cuda")
    emb = weight(f,"embed_tokens","cuda")
    d["logits"] = []
    for b in BATCH:
        for p in (100,35,25):
            actual = initial[:b]
            ref = frozen = actual.float()
            for l,layer in enumerate(ops):
                mon.wait_safe()
                cat = fuse(layer)
                ws = pack(cat,b)
                exact = [unpack(op).float() for op in cat]
                tau = get_tau(d,p,l)
                mask = None
                def kernel(i,a):
                    nonlocal mask
                    if i==3:
                        h,idx,size = route(a,tau)
                        mask = h!=0 if p!=100 else 1.
                        return linear(h,ws[i],idx,size)
                    return linear(a,ws[i])
                def free(i,a):
                    if i==3:
                        g,u = a.chunk(2,1)
                        a = F.silu(g)*u
                        if p!=100:
                            a = a*(a.abs()>=tau)
                    return F.linear(a,exact[i])
                actual = forward(actual,aux[l],rope,kernel)
                ref = forward(ref,aux[l],rope,free)
                frozen = forward(frozen,aux[l],rope,lambda i,a:F.linear(a,exact[i]),mask)
                del exact,cat,ws
            def logits(x):
                a = x.float()
                a = a*torch.rsqrt(a.square().mean(1,keepdim=True)+1e-6)
                z = F.linear(a.half()*ln,emb) if x.dtype==torch.float16 else F.linear(a*ln.float(),emb.float())
                return z.double().log_softmax(1)
            lp = logits(actual)
            def kl(x):
                r = logits(x)
                return ((r-lp)*r.exp()).sum(1).tolist()
            d["logits"].append(dict(b=b,p=p,free=kl(ref),frozen=kl(frozen)))
        print("logits",b,flush=True)


def cycle(mon,d):
    # A controlled tensor-core load at startup so timing windows cannot preheat the test.
    x = torch.randn((3072,3072),device="cuda",dtype=torch.float16)
    y = torch.empty_like(x)
    torch.mm(x,x,out=y)
    torch.cuda.synchronize()
    time.sleep(1.5)
    start = len(mon.ring)
    time.sleep(.6)
    ramp = len(mon.ring)
    t = now()
    steps = [0,0]
    while now()-t<3_000_000_000:
        mon.wait_safe()
        cool = mon.latest&1
        for _ in range(3 if cool else 4):
            torch.mm(x,x,out=y)
        torch.cuda.synchronize()
        steps[cool] += 1
    d.update(load=[t,now()],stress_steps=steps)
    recover = len(mon.ring)
    time.sleep(4.)
    d["cycle"] = [start,ramp,recover,len(mon.ring)]
    print("cycle",d["cycle"],steps,flush=True)


def window(mon,d,b,graphs,names,duration,paired=False):
    # Each paired read compares a fresh published word to a fixed dispatch of the same graph.
    events = [torch.cuda.Event(enable_timing=True) for _ in range(2)]
    for e in events:
        e.record()
    events[-1].synchronize()
    rows,crossed = [],[]
    alloc = torch.cuda.memory_stats()["allocated_bytes.all.allocated"]
    start = now()
    while now()-start<duration*1e9 or len(rows)<12:
        mon.wait_safe()
        snap = mon.latest
        if len(names)>1 and now()-mon.ring[snap>>8]["ns"]>25_000_000:
            time.sleep(.0005)
            continue
        group = []
        for name in (names[::-1] if len(rows)%2 else names):
            key = names[0] if paired else name
            g = graphs[key]
            a = now()
            if paired and name!="fixed":
                word = mon.latest
                g = graphs[key]
                cost = now()-a
            else:
                word,cost = snap,0
            events[0].record()
            g.replay()
            events[1].record()
            events[1].synchronize()
            z = now()
            group.append([name,word,a,z,cost,events[0].elapsed_time(events[1])])
        if len(names)>1 and (snap!=mon.latest or z-mon.ring[snap>>8]["ns"]>=50_000_000):
            crossed.append(group)
        else:
            rows.append(group)
    if torch.cuda.memory_stats()["allocated_bytes.all.allocated"]!=alloc:
        raise RuntimeError("graph allocations")
    d["windows"].append(dict(b=b,names=names,start=start,end=now(),rows=rows,crossed=crossed))
    print("window",b,names,len(rows),len(crossed),flush=True)


def dense(mon,d,f,examples):
    layers = []
    for l in range(28):
        mon.wait_safe()
        ws = [weight(f,f"layers.{l}."+n,"cpu") for n in NAMES]
        layers.append([torch.cat([ws[i] for i in ids]).cuda() for ids in GROUPS])
    for b in BATCH:
        inputs = [F.linear(taps[2][:b],ws[2]) for taps,ws in zip(examples,layers)]
        h = [route(gu,None)[0] for gu in inputs]
        def run(scope):
            for i,(ws,(x,o,a)) in enumerate(zip(layers,examples)):
                if scope=="stack":
                    F.linear(x[:b],ws[0])
                    F.linear(o[:b],ws[1])
                gu = F.linear(a[:b],ws[2]) if scope in ("stack","mlp") else inputs[i]
                u = h[i] if scope=="core" else route(gu,None)[0]
                F.linear(u,ws[3])
        for scope in (("stack","mlp","routed","core") if b==1 else ("stack",)):
            g = capture(mon,lambda:run(scope))
            if scope=="stack":
                d["warm"].append(warm(mon,g,2.02))
            name = "fp16_"+scope
            window(mon,d,b,{name:g},[name],.65 if scope=="stack" else .32)
            g.reset()


def packed(mon,d,ops,examples,b):
    layers = [pack(fuse(layer),b) for layer in ops]
    inputs = [linear(taps[2][:b],ws[2]) for taps,ws in zip(examples,layers)]
    taus = {p:[get_tau(d,p,l) for l in range(28)] for p in (100,35,25)}
    prepared = {p:[route(gu,t) for gu,t in zip(inputs,taus[p])] for p in taus} if b==1 else {}
    def run(scope,p):
        for i,(ws,(x,o,a)) in enumerate(zip(layers,examples)):
            if scope=="stack":
                linear(x[:b],ws[0])
                linear(o[:b],ws[1])
            if scope=="core":
                h,idx,size = prepared[p][i]
                linear(h,ws[3],idx,size)
            else:
                gu = linear(a[:b],ws[2]) if scope!="routed" else inputs[i]
                down(gu,ws[3],taus[p][i])
    graphs = {}
    for scope in (("stack","mlp","routed","core") if b==1 else ("stack",)):
        for p in (100,35,25):
            graphs[f"{scope}_{p}"] = capture(mon,lambda:run(scope,p))
    key = f"stack_{policy(b)}"
    d["warm"].append(warm(mon,graphs[key],2.02))
    window(mon,d,b,graphs,[key,"fixed"],1.4,True)
    for p in (100,35,25):
        if p!=policy(b):
            window(mon,d,b,graphs,[f"stack_{p}"],.45)
    if b==1:
        for scope in ("mlp","routed","core"):
            window(mon,d,b,graphs,[scope+"_100"],.36)
            window(mon,d,b,graphs,[scope+"_35",scope+"_25"],.68)
    for g in graphs.values():
        g.reset()


def run(mon,d,save):
    d.update(windows=[],warm=[],dispatch={str(b):policy(b) for b in BATCH})
    cycle(mon,d)
    xor(d)
    with safe_open(MODEL/"model.safetensors",framework="pt",device="cpu") as f:
        ops,examples,aux,initial,masks,dp = quality(mon,d,f)
        clear()
        save()
        examples = move(examples,"cuda")
        dense(mon,d,f,examples)
        clear()
        save()
        gpu = move(ops,"cuda")
        aux = move(aux,"cuda")
        local(mon,d,gpu,examples)
        clear()
        fidelity(mon,d,f,gpu,aux,initial.cuda())
        clear()
        save()
        for b in BATCH:
            packed(mon,d,gpu,examples,b)
            clear()
        del gpu,examples
        clear()
        save()
        shuffled(mon,d,f,ops,aux,masks,dp,save)
