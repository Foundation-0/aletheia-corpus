"""Real projection graphs, whole-block shadow chains and isolated SEIG-5 cycle."""
import gc
import math
import time
from time import perf_counter_ns as now
import torch
from torch.nn import functional as F
from qwen_v4 import (LAYERS,NAMES,move,weight,rotary,norm,unpack,quality,MODEL,safe_open)
from kernels_v4 import route,linear,down
from kernels_v3 import gate_checks,contexts,_route
from telemetry_v3 import PERIOD

BATCH = (1,8,32)
FUSIONS = ((0,1,2),(3,),(4,5),(6,))


def xor(d):
    d["xor"] = gate_checks()
    lut = torch.arange(8*14,device="cuda",dtype=torch.int32).view(8,14)
    ids = lut.new_empty(32,16)
    cmd = lut.new_zeros(1)
    s = torch.empty(32,device="cuda")
    for row in d["xor"]:
        n = row["n"]
        z,a = contexts(n,4095)
        _,b = contexts(n,1000000)
        angles = torch.stack((a,b)).float()
        scores,masks = [],[]
        for j in range(2 if n==8 else 1):
            cmd.fill_(2*j+int(row["pos"]==1000000))
            _route[(1,)](cmd,torch.view_as_real(z).float().contiguous(),angles,lut,ids,s,
                          n,n.bit_length()-1,num_warps=4)
            scores.extend(s.tolist())
            masks.extend(ids[:,:14].tolist())
        row.update(fp32=scores[:n*n],masks=masks[:n*n])


def fuse(layer):
    return [tuple(torch.cat([layer[i][j] for i in group],1) for j in (0,1)) for group in FUSIONS]


def rel(a,b):
    return float((a.float()-b.float()).norm()/b.float().norm().clamp_min(1e-20))


def explicit(h,ids,size):
    if size is None and ids is not None:
        return torch.zeros_like(h).scatter_(1,ids,h.gather(1,ids))
    return h


def local(mon,d,ops,examples,norms):
    d["local"] = []
    for b in BATCH:
        for l,(layer,taps,col) in enumerate(zip(ops,examples,norms)):
            mon.wait_safe()
            merged = fuse(layer)
            x,o,a = [v[:b] for v in taps]
            fp = [unpack(op).float() for op in layer]
            errors,parity = [],[]
            for g,inp in zip((0,1,2),(x,o,a)):
                pieces = [linear(inp,layer[i]) for i in FUSIONS[g]]
                fused = linear(inp,merged[g])
                parity.append(int((fused!=torch.cat(pieces,1)).sum()))
                for i,y in zip(FUSIONS[g],pieces):
                    errors.append(rel(y,F.linear(inp.float(),fp[i])))
            gu = fused
            sparse = []
            for p in (100,35,25):
                for null in ([False,True] if p<100 else [False]):
                    rand = torch.rand((b,8960),device=x.device) if null else None
                    h,ids,size = route(gu,col,p,rand)
                    y = linear(h,layer[6],ids,size)
                    act = explicit(h,ids,size)
                    err = rel(y,F.linear(act.float(),fp[6]))
                    union = int((act!=0).any(0).sum())
                    executed = int(size) if size is not None else 8960*p//100
                    sparse.append(dict(p=p,null=null,union=union,executed=executed,error=err))
            d["local"].append(dict(b=b,l=l,parity=parity,errors=errors,down=sparse))
        print("local",b,flush=True)


def forward(x,aux,rope,projection,mask=None):
    b = len(x)
    c,s = (v[:b].to(x.dtype) for v in rope)
    def ln(t,w):
        if t.dtype==torch.float16:
            return norm(t,w)
        return t*torch.rsqrt(t.square().mean(-1,keepdim=True)+1e-6)*w.float()
    qkv = projection(0,ln(x,aux[0])).split([1536,256,256],1)
    def head(i):
        v = (qkv[i]+aux[2][i]).reshape(1,b,-1,128).transpose(1,2)
        if i!=2:
            v = v*c+torch.cat((-v[...,64:],v[...,:64]),-1)*s
        return v if i==0 else v.repeat_interleave(6,dim=1)
    att = F.scaled_dot_product_attention(head(0),head(1),head(2),is_causal=True)
    x = x+projection(1,att.transpose(1,2).contiguous().view(b,-1))
    gu = projection(2,ln(x,aux[1]))
    if mask is None:
        return x+projection(3,gu)
    g,u = gu.chunk(2,1)
    return x+projection(3,F.silu(g)*u*mask)


def chain(mon,d,f,ops,norms,auxs,initial):
    # Same sampled masks for continuous FP32 shadows, no discrete rerouting error.
    d["chains"] = []
    rope = rotary("cuda")
    for b in BATCH:
        for p in (0,100,35,25):
            actual = initial[:b]
            ref = actual.float()
            loc,errors = [],[]
            for l in range(LAYERS):
                mon.wait_safe()
                mask = 1.
                if p:
                    merged = fuse(ops[l])
                    ws = [unpack(op).float() for op in merged]
                else:
                    weights = [weight(f,f"layers.{l}."+n,"cuda") for n in NAMES]
                    dense = [torch.cat([weights[i] for i in ids]) for ids in FUSIONS]
                    ws = [w.float() for w in dense]
                def project(i,a):
                    nonlocal mask
                    if not p:
                        if i==3:
                            g,u = a.chunk(2,1)
                            a = F.silu(g)*u
                        return F.linear(a,dense[i])
                    if i==3:
                        h,ids,size = route(a,norms[l],p)
                        if p<100:
                            mask = explicit(h,ids,size)!=0
                        return linear(h,merged[i],ids,size)
                    return linear(a,merged[i])
                def exact(i,a):
                    return F.linear(a,ws[i])
                y = forward(actual,auxs[l],rope,project)
                one = forward(actual.float(),auxs[l],rope,exact,mask)
                ref = forward(ref,auxs[l],rope,exact,mask)
                loc.append(rel(y,one))
                errors.append(rel(y,ref))
                actual = y
                del ws
            d["chains"].append(dict(b=b,p=p,local=loc,errors=errors))
            print("chain",b,p,max(loc),errors[-1],flush=True)


def capture(mon,fn):
    mon.wait_safe()
    fn()
    torch.cuda.synchronize()
    g = torch.cuda.CUDAGraph()
    g.capture_begin()
    fn()
    g.capture_end()
    g.replay()
    torch.cuda.synchronize()
    return g


def warm(mon,g,t):
    a = now()
    while now()-a<t*1e9:
        mon.wait_safe()
        g.replay()
        torch.cuda.synchronize()
    return [a,now()]


def window(mon,d,b,graphs,policy,duration=.55):
    # Alternate order after every admitted pair. Retain boundary rejects separately.
    pairs = {"Normal":"Null35","Cool":"Null25","Adaptive":"NullAdaptive","Down35":"Down25","Core35":"Core25"}
    arms = [policy,pairs[policy]] if policy in pairs else [policy]
    rows,crossed = [],[]
    events = [torch.cuda.Event(enable_timing=True) for _ in range(2)]
    for e in events:
        e.record()
    events[-1].synchronize()
    alloc = torch.cuda.memory_stats()["allocated_bytes.all.allocated"]
    start = now()
    while now()-start < duration*1e9:
        mon.wait_safe()
        word = mon.latest
        sample = mon.ring[word>>8]
        if now()-sample["ns"] > 28_000_000 and len(arms)>1:
            time.sleep(.0004)
            continue
        group = []
        for name in (arms[::-1] if len(rows)%2 else arms):
            a = now()
            w = mon.latest
            if name.endswith("Adaptive"):
                key = ("Null25" if w&1 else "Null35") if name.startswith("Null") else ("Cool" if w&1 else "Normal")
            else:
                key = name
            graph = graphs[key]
            cost = now()-a
            events[0].record()
            graph.replay()
            events[1].record()
            events[1].synchronize()
            z = now()
            group.append([name,key,w,a,z,cost,events[0].elapsed_time(events[1])])
        if len(arms)>1 and (word!=mon.latest or z-sample["ns"]>=PERIOD or any(r[2]!=word for r in group)):
            crossed.append(group)
        else:
            rows.append(group)
    if torch.cuda.memory_stats()["allocated_bytes.all.allocated"]!=alloc:
        raise RuntimeError("replay allocation")
    d["windows"].append(dict(b=b,policy=policy,start=start,end=now(),rows=rows,crossed=crossed))
    print("window",b,policy,len(rows),len(crossed),flush=True)


def dense_graphs(mon,d,f,examples):
    # Separate residency so the 4096 MiB device-wide interlock covers cuBLAS too.
    dense = []
    for l in range(LAYERS):
        mon.wait_safe()
        layer = [weight(f,f"layers.{l}."+n,"cpu") for n in NAMES]
        dense.append([torch.cat([layer[i] for i in group]).cuda() for group in FUSIONS])
    for b in BATCH:
        def run():
            for ws,(x,o,a) in zip(dense,examples):
                F.linear(x[:b],ws[0])
                F.linear(o[:b],ws[1])
                gu = F.linear(a[:b],ws[2])
                g,u = gu.chunk(2,1)
                F.linear(F.silu(g)*u,ws[3])
        graph = capture(mon,run)
        d["warm"].append(warm(mon,graph,2.05))
        window(mon,d,b,{"Dense":graph},"Dense",1.)
        graph.reset()


def cycle(mon,d,graphs):
    # Fixed intervals, single sustained ramp from idle and one idle recovery.
    time.sleep(2.)
    start = len(mon.ring)
    time.sleep(.55)
    ramp = len(mon.ring)
    start_ns = now()
    steps = []
    while now()-start_ns<2_500_000_000:
        mon.wait_safe()
        a = now()
        word = mon.latest
        key = "Cool" if word&1 else "Normal"
        graphs[key].replay()
        torch.cuda.synchronize()
        steps.append([word,key,a,now()])
    times = [start_ns,now()]
    d["stress_steps"] = steps
    recover = len(mon.ring)
    time.sleep(3.)
    d["cycle"] = [start,ramp,recover,len(mon.ring)]
    d["load"] = times


def sparse_graphs(mon,d,ops,examples,norms):
    merged = [fuse(layer) for layer in ops]
    for b in BATCH:
        randoms = [torch.rand((b,8960),device="cuda") for _ in ops]
        inputs = [linear(taps[2][:b],ws[2]) for taps,ws in zip(examples,merged)]
        def run(p,null,only):
            for i,(ws,(x,o,a)) in enumerate(zip(merged,examples)):
                if only:
                    gu = inputs[i]
                else:
                    linear(x[:b],ws[0])
                    linear(o[:b],ws[1])
                    gu = linear(a[:b],ws[2])
                down(gu,ws[3],norms[i],p,randoms[i] if null else None)
        graphs = {}
        for name,p in (("Full",100),("Normal",35),("Cool",25),("Null35",35),("Null25",25),
                       ("DownFull",100),("Down35",35),("Down25",25)):
            graphs[name] = capture(mon,lambda:run(p,name.startswith("Null"),name.startswith("Down")))
        core = {}
        for p in (100,35,25):
            core[p] = [route(gu,col,p) for gu,col in zip(inputs,norms)]
            def core_run():
                for (h,ids,size),ws in zip(core[p],merged):
                    linear(h,ws[3],ids,size)
            graphs["CoreFull" if p==100 else f"Core{p}"] = capture(mon,core_run)
        d["warm"].append(warm(mon,graphs["Full"],2.05))
        if b==32:
            cycle(mon,d,graphs)
        for policy in ("Full","Normal","Cool","Adaptive","DownFull","Down35","CoreFull","Core35"):
            warm(mon,graphs["Normal" if policy=="Adaptive" else policy],.25)
            window(mon,d,b,graphs,policy,1.2 if policy=="Adaptive" else .75)
        for graph in graphs.values():
            graph.reset()


def clear():
    gc.collect()
    torch.cuda.empty_cache()


def run(mon,d,save):
    d.update(windows=[],warm=[])
    xor(d)
    with safe_open(MODEL/"model.safetensors",framework="pt",device="cpu") as f:
        ops,examples,norms,auxs,initial = quality(mon,d,f)
        clear()
        save()
        examples = move(examples,"cuda")
        dense_graphs(mon,d,f,examples)
        clear()
        save()
        ops,norms = move((ops,norms),"cuda")
        local(mon,d,ops,examples,norms)
        chain(mon,d,f,ops,norms,move(auxs,"cuda"),initial.cuda())
        clear()
        save()
        sparse_graphs(mon,d,ops,examples,norms)
