"""Matched calibration and held-out causal evaluation."""
import gc
import gzip
import json
import math
import time

import pyarrow.parquet as pq
import torch
import torch.nn.functional as F
from safetensors import safe_open
from tokenizers import Tokenizer

import ptq
import model as v
import kernels_v5 as kv
from model import HUB, WIKI
from logic import ROOT, ISLANDS, sha, require

C4 = HUB/"datasets--allenai--c4/snapshots/1588ec454efa1a09f29cd18ddd04fe05fc8653a2/en/c4-validation.00000-of-00008.json.gz"
def dense(layer,kind,H):
    if kind == "w4":
        return v.dense_weights(layer)
    def decode(op):
        p,s = op
        a = (2*ptq.unpack(p).T.contiguous().float()-3).view(s.shape[1],-1,128)
        a *= s.T[...,None]
        if kind in ("q2","t1"):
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


def inputs(d,ref):
    tok = Tokenizer.from_file(str(v.MODEL/"tokenizer.json"))
    d["data"] = {}
    def wiki(split):
        path = next(WIKI.glob(split+"-*.parquet"))
        d["data"][split] = sha(path)
        a = pq.read_table(path,columns=["text"])["text"]
        text = "\n\n".join((a[:512] if split=="train" else a).to_pylist())
        return tok.encode(text,add_special_tokens=False).ids
    train = wiki("train")[:2049]
    test = wiki("test")
    require(train==ref["train"] and test[:1025]==ref["test"],"WT2 reference")
    wt = torch.tensor(test[:600*256+1]).unfold(0,257,256).contiguous()
    windows,indices = [],[]
    with gzip.open(C4,"rt") as f:
        for i,line in enumerate(f):
            ids = tok.encode(json.loads(line)["text"],add_special_tokens=False).ids
            if len(ids)>=257:
                windows.append(ids[:257])
                indices.append(i)
            if len(windows)==600:
                break
    c4 = torch.tensor(windows)
    require(wt.shape==c4.shape==(600,257) and v.digest(c4)==ref["c4"],"held-out splits")
    d["data"].update(c4=sha(C4),indices=indices,wt_tokens=v.digest(wt),c4_tokens=v.digest(c4),
                     tokenizer=sha(v.MODEL/"tokenizer.json"))
    return torch.tensor(train),dict(wiki=wt,c4=c4)


def fit(f,mon,d,emb,aux,train,ref):
    x = emb[train[:-1].cuda()]
    H = v.hadamard("cuda")
    cache = {name:[] for name in ("w4","q2","t1")}
    d["matrices"] = []
    for l in range(28):
        for rows in cache.values():
            rows.append([])
        fixed = pivot = None
        def project(i,a):
            nonlocal fixed,pivot
            mon.wait()
            w = v.weight(f,f"layers.{l}."+v.NAMES[i],"cuda")
            if i in (0,3,4,6):
                fixed = pivot = None
                fixed = v.inverse_factor(a,H)[0]
                pivot = ptq.turing(a,H)
            ops = (v.w4(w,a)[0],ptq.encode(w,H,fixed),ptq.encode(w,H,*pivot))
            hashes = []
            for rows,op in zip(cache.values(),ops):
                cpu = v.move(op,"cpu")
                rows[-1].append(cpu)
                hashes.append(list(map(v.digest,cpu)))
            require(hashes[:2]==ref["matrices"][7*l+i],f"Phase 0 drift {l} {i}")
            d["matrices"].append(hashes)
            return F.linear(a,w)
        x = v.block(x,aux[l],v.rotary("cuda"),project)
        fixed = pivot = None
        if l%4==3:
            print("fit",l+1,time.time()-d["start"],flush=True)
    return cache


def run(mon,d):
    d["reference"] = sha(ROOT/"reference.json")
    ref = json.loads((ROOT/"reference.json").read_bytes())
    d["model"] = sha(v.MODEL/"model.safetensors")
    train,splits = inputs(d,ref)
    with safe_open(v.MODEL/"model.safetensors",framework="pt",device="cpu") as f:
        emb = v.weight(f,"embed_tokens","cuda")
        ln = v.weight(f,"norm","cuda")
        aux = [v.auxiliary(f,l) for l in range(28)]
        cache = fit(f,mon,d,emb,aux,train,ref)
    torch.save(cache,ROOT/"banks.pt")
    d["bank"] = sha(ROOT/"banks.pt")
    H = v.hadamard("cuda")
    d["quality"] = {}
    for k,islands in ISLANDS.items():
        for bulk in ("q2","t1"):
            key = bulk+str(k)
            ws = []
            for l in range(28):
                mon.wait()
                kind = "w4" if l in islands else bulk
                ws.append(dense(v.move(cache[kind][l],"cuda"),kind,H))
            print(key,time.time()-d["start"],flush=True)
            d["quality"][key] = evaluate(mon,splits,ws,aux,emb,ln)
            del ws
            clean()
