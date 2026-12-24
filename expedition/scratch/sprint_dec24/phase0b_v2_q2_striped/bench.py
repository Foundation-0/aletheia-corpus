"""Matched projection and single-step cached decode CUDA graphs."""
import json
import time

import torch
import torch.nn.functional as F
from safetensors import safe_open
from tokenizers import Tokenizer
import pyarrow.parquet as pq

from logic import BATCHES, ISLANDS, ROOT, require, sha
import kernels as k
import kernels_v5 as kv
import model as v
import ptq
from quality import dense,clean

ARMS = ("w4","q2","g3")


def g6(b):
    # Smallest multiple of the wave period reaching the target CTA count.
    from math import gcd,ceil
    periods = [48//gcd(n,48) for n in (16,12,140,12)]
    target = (192,192,140,384) if b==1 else (96,96,140,192)
    return [p*ceil(t/(p*n)) for p,t,n in zip(periods,target,(16,12,140,12))]


def had(x,H):
    return (x.reshape(-1,128)@H).view_as(x)


def packed(layer,kind,b):
    ops = []
    for group in v.GROUPS:
        w,s = (torch.cat([layer[i][j] for i in group],1) for j in (0,1))
        op = w.view(torch.uint32),s
        if kind=="q2":
            op = k.stripe(op)
        elif b==1:
            op = kv.striped(op)
        ops.append(op)
    return ops


def capture(fn):
    for _ in range(3):
        fn()
    torch.cuda.synchronize()
    graph = torch.cuda.CUDAGraph()
    graph.capture_begin()
    out = fn()
    graph.capture_end()
    graph.replay()
    torch.cuda.synchronize()
    require(bool(torch.isfinite(out).all()),"nonfinite graph")
    return graph


def replay(mon,g,seconds):
    n = 0
    torch.cuda.synchronize()
    mj = mon.energy()
    start = time.monotonic_ns()
    stop = start
    while stop-start < seconds*1e9:
        for _ in range(4):
            g.replay()
        torch.cuda.synchronize()
        n += 4
        stop = time.monotonic_ns()
        if mon.pause_until>time.monotonic() or mon.error:
            break
    end = mon.energy()
    return dict(start=start,stop=stop,replays=n,mj0=mj,mj1=end)


def measure(mon,graphs,d,scope,b):
    names = tuple(graphs)
    for r in range(3 if len(names)==3 else 4):
        j = r%len(names)
        for arm in names[j:]+names[:j]:
            for _ in range(12):
                mon.wait()
                before = mon.pause_until
                warm = replay(mon,graphs[arm],.40)
                row = dict(scope=scope,b=b,arm=arm,round=r,warm=warm)
                if mon.pause_until==before:
                    row.update(replay(mon,graphs[arm],1.0))
                end = row.get("stop",warm["stop"])
                while mon.samples[-1][0]<end:
                    if mon.error:
                        mon.wait()
                    time.sleep(.01)
                if before==mon.pause_until and "stop" in row:
                    require(row["mj1"]>row["mj0"],"energy counter")
                    d["windows"].append(row)
                    break
                d["rejected"].append(row)
            else:
                raise RuntimeError("no clean window")
    print(scope,b,[(x["arm"],round((x["stop"]-x["start"])/x["replays"]/1e6,3))
                   for x in d["windows"][-(9 if len(names)==3 else 8):]],flush=True)


def rope(x,c,s):
    return x*c+torch.cat((-x[...,64:],x[...,:64]),-1)*s


def prefill(mon,ids,bank,kind,aux,emb,islands=()):
    """One real, distinct validation prefix per batch lane. Keep 255 KV slots."""
    x = emb[ids.flatten()]
    angles = v.rotary("cuda")
    h = v.hadamard("cuda")
    saved = []
    for l,row in enumerate(bank):
        mon.wait()
        ops = dense(v.move(row,"cuda"),"w4" if l in islands else kind,h)
        g0,g1,bias = aux[l]
        qkv = F.linear(v.norm(x,g0),ops[0]).split((1536,256,256),1)
        q,key,val = [(t+b).reshape(-1,256,n,128).transpose(1,2)
                     for t,b,n in zip(qkv,bias,(12,2,2))]
        q,key = rope(q,*angles),rope(key,*angles)
        a = F.scaled_dot_product_attention(q,key.repeat_interleave(6,1),
                 val.repeat_interleave(6,1),is_causal=True).transpose(1,2).reshape(-1,1536)
        z = x+F.linear(a,ops[1])
        # Fixed pre-norm and O inputs for the projection-only control.
        taps = tuple(t.view(-1,256,1536)[:,-1].contiguous() for t in (x,a,z))
        history = tuple(t[:,:,:255].contiguous() for t in (key,val))
        saved.append((taps,history))
        gu = F.linear(v.norm(z,g1),ops[2])
        x = z+F.linear(kv.route(gu,None,False)[0],ops[3])
    return saved


def error(y,ref):
    return float((y.float()-ref.float()).norm()/ref.float().norm().clamp_min(1e-12))


def check(b,l,name,y,ref,d):
    rel = error(y,ref)
    require(0<=rel<1e-3,f"{b} {l} {name} {rel}")
    d["parity"].append([b,l,name,rel])


def parity(b,l,ops,raw,taps,aux,H,work,d):
    x,o,z = (a[:b] for a in taps)
    for i,a in enumerate((x,z)):
        check(b,l,"rms"+str(i),k.rms(a,aux[i],True),had(v.norm(a,aux[i]),H),d)
    check(b,l,"rotate",k.rotate(o),had(o,H),d)
    inputs = [v.norm(x,aux[0]),o,v.norm(z,aux[1])]
    for i,group in enumerate(v.GROUPS):
        p,s = (torch.cat([raw[j][t] for j in group],1) for t in (0,1))
        w = ((ptq.unpack(p).float()*2-3)*s.repeat_interleave(128,0)).half()
        a = had(inputs[i],H)
        ref = a.float()@w.float()
        stats = {}
        y = k.linear(a,ops[i],work,g6(b)[i],stats=stats)
        if l==0:
            d["compiler"].append([b,i,stats])
        check(b,l,"proj"+str(i),y,ref,d)
        require(not bool(work[1].any()),"split reset")
        if i==2:
            t = kv.route(y,None,False)[0]
            check(b,l,"swi",k.swi(y),had(t,H),d)
            inputs.append(t)


def stack(arm,ops,b,work,H,aux,taps,decode=None,verify=None,islands=()):
    split = g6(b)
    if decode:
        ids,emb,ln,angles,history = decode
        x = F.embedding(ids,emb)
    for l,layer in enumerate(ops):
        fused = arm=="g3" and l not in islands
        g0,g1,bias = aux[l]
        def project(i,y):
            if arm=="w4" or l in islands:
                return kv.linear(y,layer[i])
            if not fused:
                y = had(y,H)
            return k.linear(y,layer[i],work,split[i])
        if not decode:
            x,o,z = (t[:b] for t in taps[l][0])
        qkv = project(0,k.rms(x,g0,fused))
        if decode:
            q,key,val = [(a+c).view(b,n,1,128) for a,c,n in zip(
                         qkv.split((1536,256,256),1),bias,(12,2,2))]
            q,key = rope(q,*angles),rope(key,*angles)
            key,val = [torch.cat((past[:b],y),2) for past,y in zip(history[l][1],(key,val))]
            o = k.attend(q,key,val,fused)
            if verify is not None:
                base = k.attend(q,key,val,False)
                ref = F.scaled_dot_product_attention(q,key.repeat_interleave(6,1),
                                                    val.repeat_interleave(6,1)).view(b,1536)
                check(b,l,"attention",base,ref,verify)
                check(b,l,"attnH",o,had(base,H),verify)
        elif fused:
            o = k.rotate(o)
        out = project(1,o)
        if decode:
            z = x+out
        gu = project(2,k.rms(z,g1,fused))
        t = k.swi(gu) if fused else kv.route(gu,None,False)[0]
        down = project(3,t)
        if decode:
            x = z+down
    return F.linear(k.rms(x,ln,False),emb) if decode else down


def run(mon,d):
    require(d["sms"]==48,"P")
    d.update(probe=k.probe("cuda"),parity=[],compiler=[],windows=[],rejected=[],splits={})
    d["bank"] = sha(ROOT/"banks.pt")
    d["model"] = sha(v.MODEL/"model.safetensors")
    record = json.loads((ROOT/"quality.json").read_bytes())
    require(record["bank"]==d["bank"] and record["model"]==d["model"],"bank drift")
    banks = torch.load(ROOT/"banks.pt",map_location="cpu",weights_only=True)
    turing = banks.pop("t1")
    with safe_open(v.MODEL/"model.safetensors",framework="pt",device="cpu") as f:
        emb = v.weight(f,"embed_tokens","cuda")
        ln = v.weight(f,"norm","cuda")
        aux = [v.auxiliary(f,l) for l in range(28)]
    path = next(v.WIKI.glob("validation-*.parquet"))
    text = "\n\n".join(pq.read_table(path,columns=["text"])["text"][:1024].to_pylist())
    tok = Tokenizer.from_file(str(v.MODEL/"tokenizer.json"))
    ids = torch.tensor(tok.encode(text,add_special_tokens=False).ids[:8192],device="cuda").view(32,256)
    d["ids"] = v.digest(ids)
    H = v.hadamard("cuda").half()
    angles = tuple(t[-1:] for t in v.rotary("cuda"))
    work = k.scratch("cuda")
    data = {a:prefill(mon,ids,bank,a,aux,emb) for a,bank in banks.items()}
    print("prefilled",flush=True)
    for b in BATCHES:
        d["splits"][b] = g6(b)
        packed_banks = {a:[packed(v.move(row,"cuda"),a,b) for row in bank] for a,bank in banks.items()}
        for l,ops in enumerate(packed_banks["q2"]):
            mon.wait()
            parity(b,l,ops,v.move(banks["q2"][l],"cuda"),data["q2"][l][0],aux[l],H,work,d)
        for scope in ("projection","e2e"):
            graphs,keep = {},[]
            for arm in ARMS:
                mon.wait()
                kind = "w4" if arm=="w4" else "q2"
                decode = (ids[:b,-1].contiguous(),emb,ln,angles,data[kind]) if scope=="e2e" else None
                args = arm,packed_banks[kind],b,work,H,aux,data["q2"],decode
                if decode and arm=="g3":
                    stack(*args,verify=d)
                graphs[arm] = capture(lambda:stack(*args))
                # Keep graph inputs, particularly the index tensor, alive through replay.
                keep.append(args)
            print(b,scope,"max rel",max(r[-1] for r in d["parity"]),d["compiler"][-4:],flush=True)
            if d["gate"]=="speed":
                measure(mon,graphs,d,scope,b)
            for graph in graphs.values():
                graph.reset()
            del keep
            del graphs,args
        del packed_banks
        clean()
    if d["gate"]=="speed":
        del data,decode
        clean()
        for count,islands in ISLANDS.items():
            graphs,keep = {},[]
            for arm,bulk in (("q2",banks["q2"]),("t1",turing)):
                mixed = [banks["w4"][l] if l in islands else row for l,row in enumerate(bulk)]
                history = prefill(mon,ids[:1],mixed,"q2",aux,emb,islands)
                ops = [packed(v.move(row,"cuda"),"w4" if l in islands else "q2",1)
                       for l,row in enumerate(mixed)]
                args = "g3",ops,1,work,H,aux,None,(ids[:1,-1].contiguous(),emb,ln,angles,history)
                keep.append(args)
                graphs[arm] = capture(lambda:stack(*args,islands=islands))
            measure(mon,graphs,d,"tax"+str(count),1)
            for graph in graphs.values():
                graph.reset()
            del keep,graphs,history,ops,args
            clean()
