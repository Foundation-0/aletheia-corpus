"""V5 inputs, V5 PTQ references and matched Q2 checkpoints."""
import gc
import gzip
import json
import math
import time

import torch
import torch.nn.functional as F
from safetensors import safe_open
from tokenizers import Tokenizer
import kernels
import kernels_v5 as kv
import qwen_v5 as v
from qwen_v3 import HUB, WIKI
import logic
from logic import ROOT, V5, HAND, sha

C4 = HUB/"datasets--allenai--c4/snapshots/1588ec454efa1a09f29cd18ddd04fe05fc8653a2/en/c4-validation.00000-of-00008.json.gz"
CKPT = ROOT/"packed.pt"
BATCHES = (1,4,8,32)


def inputs(d):
    d["corpus"] = v.split_data()
    tok = Tokenizer.from_file(str(v.MODEL/"tokenizer.json"))
    windows, indices = [], []
    with gzip.open(C4, "rt") as f:
        for i, line in enumerate(f):
            ids = tok.encode(json.loads(line)["text"], add_special_tokens=False).ids
            if len(ids) >= 257:
                windows.append(ids[:257])
                indices.append(i)
            if len(windows) == 600:
                break
    if len(windows) != 600:
        raise RuntimeError("short C4")
    c4 = torch.tensor(windows)
    d["c4"] = dict(path=str(C4), sha=sha(C4), indices=indices, tokens=v.digest(c4))
    t = torch.tensor(d["corpus"]["test"]["tokens"])
    return dict(wiki=t.unfold(0,257,256).contiguous(), c4=c4)


def scales(x):
    # Lloyd least squares for fixed levels, threshold 2s, six refinements like V5.
    a = x.abs()
    s = .625*a.mean(-1)
    for _ in range(6):
        level = 1. + 2.*(a >= 2*s[...,None])
        s = (a*level).sum(-1)/level.square().sum(-1)
    return s.clamp_min(2**-24).half()


def encode(w, H=None, R=None):
    n, k = w.shape
    if R is None:
        a = w.float().view(n,-1,128)
        s = scales(a)
        t = 2*s.float()[...,None]
        codes = ((a >= -t).byte()+(a >= 0).byte()+(a >= t).byte()).view(n,k)
    else:
        a = (w.float().view(-1,128)@H).view(n,k)
        codes = torch.empty_like(a, dtype=torch.uint8)
        errors = a.new_empty((n,128))
        panels = []
        for i in range(0,k,128):
            scale = scales(a[:,i:i+128])
            panels.append(scale)
            kernels._feedback[(n,)](a[:,i:],R[i:,i:],scale,codes[:,i:],errors,k,
                                    num_warps=1,num_stages=2)
            if i+128 < k:
                a[:,i+128:].addmm_(errors,R[i:i+128,i+128:],alpha=-1.)
        s = torch.stack(panels,1)
    p = kernels.pack(codes.T)
    if not torch.equal(kernels.unpack(p), codes.T):
        raise RuntimeError("Q2 pack")
    return p,s.T.contiguous()


def fit(f, mon, d, emb, aux):
    train = torch.tensor(d["corpus"]["train"]["tokens"],device="cuda")
    x = emb[train[:-1]]
    H = v.hadamard("cuda")
    cache = {key:[] for key in ("w4","ternary","q2","rtn")}
    taps = []
    d["matrices"] = []
    previous = json.loads((V5/"replay_v5.json").read_bytes())["matrices"]
    for l in range(28):
        for items in cache.values():
            items.append([])
        taps.append([])
        R = damp = None
        def project(i,a):
            nonlocal R,damp
            mon.wait()
            if i in (0,3,4):
                taps[-1].append(a[:32].clone().cpu())
            w = v.weight(f,f"layers.{l}."+v.NAMES[i],"cuda")
            op4,m4 = v.w4(w,a)
            if i in (0,3,4,6):
                R = None
                R,damp = v.inverse_factor(a,H)
            tri,mt = v.gptq(w,H,R,damp)
            q2 = encode(w,H,R)
            rtn = encode(w)
            old = previous[len(d["matrices"])]
            matches = all(old[key][field] == meta[field] for key,meta in (("w4",m4),("w2",mt))
                          for field in ("packed","scale"))
            for key,op in zip(cache,(op4,tri,q2,rtn)):
                cache[key][-1].append(v.move(op,"cpu"))
            d["matrices"].append(dict(layer=l,name=v.NAMES[i],shape=list(w.shape),
                                      w4=m4,ternary=mt,v5_hash_match=matches,
                                      q2=list(map(v.digest,q2)),rtn=list(map(v.digest,rtn))))
            return F.linear(a,w)
        x = v.block(x,aux[l],v.rotary("cuda"),project)
        R = None
        time.sleep(.15)
        if l%4 == 3:
            print("fit",l+1, round(time.time()-d["start"],2),flush=True)
    return cache,taps


def dense(layer,kind,H):
    if kind == "w4":
        return v.dense_weights(layer)
    def decode(op):
        if kind == "ternary":
            return v.decode2(op,H)
        p,s = op
        a = (2*kernels.unpack(p).T.contiguous().float()-3).view(s.shape[1],-1,128)
        a *= s.T[...,None]
        if kind == "q2":
            a = a.view(-1,128)@H
        return a.half().view(s.shape[1],-1)
    return [torch.cat([decode(layer[i]) for i in group]) for group in v.GROUPS]


def hidden(ids,ws,aux,emb,ln,rope,overrides=None):
    x = emb[ids.flatten()]
    for l,layer in enumerate(ws):
        if overrides and l in overrides:
            layer = overrides[l]
        x = v.attend(x,aux[l],rope,lambda i,a:F.linear(a,layer[i]),lambda gu:kv.route(gu,None,False)[0])
    return v.norm(x,ln)


def evaluate(mon, splits, ws, aux, emb, ln):
    result = {}
    rope = v.rotary("cuda")
    for name, data in splits.items():
        values = []
        for batch in data.split(16):
            mon.wait()
            tokens = batch.cuda()
            x = hidden(tokens[:,:-1],ws,aux,emb,ln,rope)
            nll = []
            for a,y in zip(x.split(512),tokens[:,1:].flatten().split(512)):
                lp = F.linear(a,emb).float().log_softmax(1)
                nll.append(-lp.gather(1,y[:,None]).flatten().double())
                del lp
            values.extend(torch.cat(nll).view(-1,256).mean(1).tolist())
            time.sleep(.055)
        result[name] = dict(nll=values,ppl=math.exp(math.fsum(values)/len(values)))
    print({k:v["ppl"] for k,v in result.items()},flush=True)
    return result


def clean():
    gc.collect()
    torch.cuda.empty_cache()


def gate_b(mon,d):
    d["probe"] = kernels.probe("cuda")
    print("unpack",d["probe"],flush=True)
    splits = inputs(d)
    with safe_open(v.MODEL/"model.safetensors",framework="pt",device="cpu") as f:
        emb = v.weight(f,"embed_tokens","cuda")
        ln = v.weight(f,"norm","cuda")
        aux = [v.auxiliary(f,l) for l in range(28)]
        cache,taps = fit(f,mon,d,emb,aux)
        torch.save({k:cache[k] for k in ("w4","q2")},CKPT)
        d["checkpoint"] = sha(CKPT)
        d["quality"] = {}
        H = v.hadamard("cuda")
        for name in ("w4","ternary","q2","all","rtn"):
            ws = []
            for l in range(28):
                kind = "q2" if name=="all" else "w4" if l in HAND else name
                ws.append(dense(v.move(cache[kind][l],"cuda"),kind,H))
            print(name,flush=True)
            d["quality"][name] = evaluate(mon,splits,ws,aux,emb,ln)
            del ws
            clean()
        del aux,emb,ln
        clean()
        from bench import benchmark
        benchmark(f,mon,d,cache,taps)
    pairs = [("q2",x) for x in ("w4","ternary","all","rtn")]
    d["tests"] = {s:logic.compare({k:y[s] for k,y in d["quality"].items()},pairs) for s in splits}
    w,q = (d["bench"][1][k] for k in ("w4","q2"))
    d["speed"] = w["ms"]/q["ms"]
    d["energy_ratio"] = q["j_tok"]/w["j_tok"]
    d["checks"] = {s:logic.gate_b(d["probe"]["max_error"],rows,d["speed"],d["energy_ratio"])
                   for s,rows in d["tests"].items()}
    d["verdict"] = "PASS" if all(all(c.values()) for c in d["checks"].values()) else "KILL"
    print(d["verdict"], d["checks"],flush=True)
