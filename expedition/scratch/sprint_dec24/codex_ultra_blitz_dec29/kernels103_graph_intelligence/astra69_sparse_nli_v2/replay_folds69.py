"""Replay OOF training on CPU. No transformers, CUDA contexts, or serialized probes.

Regenerate every fit/held partition, random permutation, minibatch and initial
weight. Check each gradient and loss using captured dropout support. Apply
the recorded clipped FP32 gradients with AdamW to avoid accumulating differences
between CUDA and host reductions, then score all held examples independently.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from cpu69 import offline
offline()
from design69 import *
import numpy as np

def partition(s,fold):
    rows=pairs(s,0)
    keep=[]
    hold=[]
    sets=[set(),set()]
    for i,t in enumerate(rows):
        x,r,y=t["gold"]
        name=t["text"].replace(x,"{x}").replace(y,"{y}").replace(REL[r],"{r}")
        template=normalize(name)
        keys=sorted(normalize(q) for q in forms(0)[t["cls"]])
        excluded=keys.index(template)%4==fold
        sets[int(excluded)].add(template)
        (hold if excluded else keep).append(i)
    need(not sets[0]&sets[1] and list(map(len,sets))==[42,14],"OOF leakage")
    need(len(keep)==2352 and len(hold)==784,"fold cardinality")
    seal=read("PREREGISTRATION.json")
    need(seal["fold_plan"][str(s)][fold]==dict(fold=fold,fit_indices=pin(keep),
             held_indices=pin(hold),fit=len(keep),held=len(hold),overlap=0),"fold membership")
    return keep,hold

def replay(s,params=None):
    import torch
    from torch import nn
    torch.set_num_threads(1)
    need(not torch.cuda.is_initialized(),"CPU only")
    items=pairs(s,0)
    texts=list(dict.fromkeys(r["text"] for r in items))
    width=max(len(re.findall("[A-Za-z]+",t)) for t in texts)
    dims=(len(texts),3,width+1,1536)
    source=ROOT/f"features_{s}.bf16.gz"
    data=torch.frombuffer(bytearray(gzip.decompress(source.read_bytes())),dtype=torch.bfloat16).reshape(dims)
    mask=torch.arange(width)[None,:]<torch.tensor([len(re.findall("[A-Za-z]+",t)) for t in texts])[:,None]
    oof=restore(f"oof_{s}.json.gz")
    if params:
        need(params["shape"]==list(dims) and sha(source)==params["features"] and
             sha(ROOT/f"oof_{s}.json.gz")==params["oof_tape"],"OOF evidence")
    need(set(oof)==set(texts) and len(texts)==1568,"OOF scoring population")
    reports=[]
    covered=set()
    for f in range(4):
        keep,held=partition(s,f)
        fit,hold=([i//2 for i in ix[::2]] for ix in [keep,held])
        need(not (set(hold)&covered),"repeat OOF")
        covered.update(hold)
        target=torch.tensor([GOLD[items[i]["cls"]] for i in keep])
        g=torch.Generator().manual_seed(s+760)
        order=torch.cat([torch.randperm(len(keep),generator=g) for j in range(11)])[:24576].view(384,64)
        ev=ROOT/f"trace_{s}_{f}.gz"
        buf=gzip.decompress(ev.read_bytes())
        nmask=384*64*3072//8
        drop=torch.from_numpy(np.unpackbits(np.frombuffer(buf,dtype=np.uint8,count=nmask)).reshape(384,64,3072))
        losses=np.frombuffer(buf,dtype="<f4",count=384,offset=nmask)
        gradients=torch.from_numpy(np.frombuffer(buf,dtype="<f4",offset=nmask+4*384).reshape(384,13831).copy())
        del buf
        logits=[oof[texts[i]] for i in hold]
        if params:
            rec=params["folds"][f]
            need(rec["parameters"]==13831 and rec["fold"]==f and rec["order"]==pin(order.tolist())
                and rec["trace"]==sha(ev) and rec["last_loss"]==float(losses[-1])
                and rec["initial"]!=rec["final"] and rec["logits"]==pin(logits)
                and rec["fit"]==pin([texts[i] for i in fit]) and rec["held"]==pin([texts[i] for i in hold]),"OOF fit trace")
        def normalize_features():
            # Separate terminal moments and per-word moments. Ignore padded words.
            x=data[fit]
            vectors=[]
            for i in range(3):
                values=x[:,i].float()
                def moments(rows):
                    mu=rows.mean(0)
                    return mu,((rows-mu).square().mean(0)).sqrt().clamp_min(1e-5)
                a,b=moments(values[:,0])
                c,d=moments(values[:,1:][mask[fit]])
                all_rows=data[:,i].float()
                all_rows[:,0].sub_(a).div_(b)
                all_rows[:,1:].sub_(c).div_(d)
                vectors.append(all_rows)
            return vectors
        features=normalize_features()
        torch.random.default_generator.manual_seed(s+6400)
        mix=nn.Parameter(torch.zeros(3))
        att=nn.Linear(1536,1,bias=False)
        nn.init.zeros_(att.weight)
        nn.Linear(3072,3) # replaced in the inherited constructor
        cls=nn.Linear(3072,4)
        variables=[mix,att.weight,cls.weight,cls.bias]
        opt=torch.optim.AdamW(variables,lr=.002,weight_decay=.01)
        def predict(idx,keep_mask=None):
            w=mix.softmax(0)
            h=sum(features[j][idx]*w[j] for j in range(3)).clamp(-6,6)
            weights=(att(h[:,1:]).squeeze(-1)*.25).masked_fill(~mask[idx],-1.e4).softmax(1)
            vec=torch.cat([h[:,0],(h[:,1:]*weights[:,:,None]).sum(1)],1)
            if keep_mask is not None:
                vec=vec*keep_mask*(1./.65)
            return cls(vec)
        max_g=max_loss=0.
        for j,batch in enumerate(order):
            idx=torch.tensor(fit)[batch//2]
            opt.zero_grad(set_to_none=True)
            y=predict(idx,drop[j])
            loss=nn.functional.cross_entropy(y,target[batch])
            loss.backward()
            nn.utils.clip_grad_norm_(variables,1.)
            actual=torch.cat([v.grad.flatten() for v in variables])
            expected=gradients[j]
            max_g=max(max_g,(actual-expected).abs().max().item())
            max_loss=max(max_loss,abs(float(loss.detach())-float(losses[j])))
            need(torch.isfinite(actual).all().item() and expected.norm().item()<=1.00001,"gradient bounds")
            for param,grad in zip(variables,expected.split([v.numel() for v in variables]),strict=True):
                param.grad=grad.reshape_as(param)
            opt.step()
        with torch.no_grad():
            y=predict(torch.tensor(hold))
            z=torch.tensor(logits)
            max_delta=float((y-z).abs().max())
            agree=int((y.argmax(1)==z.argmax(1)).sum())
            correct=int((z.argmax(1)==torch.tensor([GOLD[items[i]["cls"]] for i in held[::2]])).sum())
        report=dict(seed=s,fold=f,train_frames=42,held_frames=14,overlap=0,steps=384,
             held_clauses=len(hold),correct=correct,agree=agree,
             max_grad_abs=max_g,max_loss_abs=max_loss,max_logit_abs=max_delta)
        if __name__=="__main__":
            print(report,flush=True)
        need(max_g<.001 and max_loss<.001 and max_delta<.005 and agree==392,"OOF numerical replay")
        reports.append(report)
        del features,gradients,drop
    need(len(covered)==1568 and not torch.cuda.is_initialized(),"CPU OOF coverage")
    return reports

if __name__=="__main__":
    for s in list(map(int,sys.argv[1:])) or SEEDS:
        replay(s)
