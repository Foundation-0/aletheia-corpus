"""One encoder, fixed source-clause batches and independently padded causal question rows."""
from calibrate69 import *
from models66 import E,torch,cuda,fingerprint,rebuild,features,probe,unpack
import torch.nn.functional as nnf
import time

def probe_fits(enc,ptr,seed,rows):
    texts=list(dict.fromkeys(r["text"] for r in rows))
    loc={t:i for i,t in enumerate(texts)}
    es=enc.encode(texts)
    k=max(2,max(len(E.spans(t)) for t in texts))
    width=max(len(e.ids) for e in es)
    bufs=[]
    for i in range(0,len(texts),96):
        _,batch=features(enc,ptr,E.prep(texts[i:i+96],es[i:i+96],width=width,count=k))
        bufs.append(tuple(x.contiguous() for x in batch[:2]))
    data=tuple(torch.cat(x) for x in zip(*bufs,strict=True))
    del bufs,batch
    # No model serialization. Record source activations and stochastic optimizer inputs for CPU replay.
    inp=ROOT/f"features_{seed}.bf16.gz"
    inp.write_bytes(gzip.compress(data[0].cpu().view(torch.uint8).numpy().tobytes(),compresslevel=1,mtime=0))
    def train(sub,inputs,fold=None):
        keys=list(dict.fromkeys(t["text"] for t in sub))
        where={t:i for i,t in enumerate(keys)}
        idx=cuda([where[t["text"]] for t in sub])
        labels=cuda([GOLD[t["cls"]] for t in sub])
        order=torch.Generator().manual_seed(seed+760)
        steps=cuda(torch.cat([torch.randperm(len(sub),generator=order)
                    for _ in range(math.ceil(384*64/len(sub)))])[:384*64].reshape(384,64))
        torch.manual_seed(seed+6400)
        net=probe(enc.d).cuda()
        net.adapt(*inputs)
        initial=fingerprint(net)
        opt=torch.optim.AdamW(net.parameters(),lr=0.002,weight_decay=0.01)
        masks,gradients,losses=[],[],[]
        if fold is not None:
            hook=net.cls.register_forward_pre_hook(lambda mod,args:masks.append(args[0].detach()!=0))
        for b in steps:
            ii=idx[b]
            loss=nnf.cross_entropy(net(inputs[0][ii],inputs[1][ii]),labels[b])
            opt.zero_grad(set_to_none=True)
            loss.backward()
            torch.nn.utils.clip_grad_norm_(net.parameters(),1.0)
            if fold is not None:
                gradients.append(torch.cat([p.grad.flatten() for p in net.parameters()]))
                losses.append(loss.detach())
            opt.step()
        net.zero_grad(set_to_none=True)
        net.eval().requires_grad_(False)
        model=dict(initial=initial,final=fingerprint(net),last_loss=loss.item(),
                   parameters=sum(v.numel() for v in net.parameters()))
        if fold is not None:
            hook.remove()
            evidence=ROOT/f"trace_{seed}_{fold}.gz"
            payload=(np.packbits(torch.stack(masks).cpu().numpy()).tobytes()+
                     torch.stack(losses).cpu().numpy().tobytes()+
                     torch.stack(gradients).cpu().numpy().tobytes())
            evidence.write_bytes(gzip.compress(payload,compresslevel=1,mtime=0))
            model.update(trace=sha(evidence),order=pin(steps.tolist()))
        return net,model,pin(steps.tolist())
    full,rec,order=train(rows,data)
    stats=dict(training=pin(rows),unique=len(texts),steps=384,batch=64,order=order,
               models=dict(probe=rec),features=sha(inp),shape=list(data[0].shape),folds=[])
    index=folds()
    held_scores={}
    for f in range(4):
        sub=[t for t in rows if index[row_frame(t)]!=f]
        fit_texts=list(dict.fromkeys(t["text"] for t in sub))
        held=list(dict.fromkeys(t["text"] for t in rows if index[row_frame(t)]==f))
        need(not set(fit_texts)&set(held),"OOF separation")
        idx=cuda([loc[t] for t in fit_texts])
        temp,record,_=train(sub,(data[0][idx],data[1][idx]),f)
        idx=cuda([loc[t] for t in held])
        logits=temp(data[0][idx],data[1][idx]).tolist()
        held_scores.update(zip(held,logits,strict=True))
        stats["folds"].append(dict(fold=f,fit=pin(fit_texts),held=pin(held),logits=pin(logits),**record))
        del temp
    need(set(held_scores)==set(texts),"OOF coverage")
    archive(f"oof_{seed}.json.gz",held_scores)
    stats["oof_tape"]=sha(ROOT/f"oof_{seed}.json.gz")
    return full,stats,held_scores

def initialize_nli(enc):
    need(enc.net.config.tie_word_embeddings and len(enc.net.layers)==28,"tied head")
    enc.answer_ids=cuda(answer_ids()).flatten()
    enc.invocations=[]

@torch.no_grad()
def nli(enc,ss,vals):
    selected=[j for j,(_,op,_) in enumerate(vals) if op[2]]
    if not selected:
        return
    start=time.perf_counter_ns()
    prompts=[q for j in selected for q in render(ss[j],vals[j][1])]
    es=enc.encode(prompts)
    groups=defaultdict(list)
    for i,e in enumerate(es):
        groups[next(pair for pair in BINS if len(e.ids)<=pair[0])].append(i)
    weight=enc.net.embed_tokens.weight.index_select(0,enc.answer_ids).float()
    batches=padded=0
    responses=np.empty((len(es),12),dtype=np.float32)
    for (width,size),group in groups.items():
        for first in range(0,len(group),size):
            sub=group[first:first+size]
            buf=np.zeros((size,width),dtype=np.int64)
            last=np.zeros(size,dtype=np.int64)
            for i,j in enumerate(sub):
                seq=es[j].ids
                buf[i,:len(seq)]=seq
                last[i]=len(seq)-1
            for _,h in enc.layers(cuda(buf)):
                pass
            final=enc.net.norm(h[torch.arange(size,device="cuda"),cuda(last)])
            responses[sub]=nnf.linear(final.float(),weight)[:len(sub)].cpu().numpy()
            batches+=1
            padded+=size*width
    for i,(j,q,raw) in enumerate(zip(selected,odds(responses).tolist(),responses.reshape(-1,5,12).tolist(),strict=True)):
        vals[j][2].update(q=q,answer=raw,prompt_lengths=[len(e.ids) for e in es[5*i:5*i+5]],zero=[zero_shot(q)]*3)
    enc.invocations.append(dict(clauses=len(ss),proposed=len(selected),prompts=len(es),batches=batches,
        tokens=sum(len(e.ids) for e in es),padded=padded,ns=time.perf_counter_ns()-start,
        positions=pin(selected),inputs=pin(prompts)))
@torch.no_grad()
def infer(enc, ptr, nets, ss, arm=None):
    tape = []
    for start in range(0, len(ss), E.WINDOW):
        sub = ss[start : start + E.WINDOW]
        es = enc.encode(sub)
        out = [None] * len(sub)
        for js, (ids, idx, meta, _) in E.batches(sub, es):
            x = enc.embed(cuda(ids), cuda(idx))
            m = cuda(meta)
            raw = E.candidates(ptr, x, m)[: len(js)].tolist()
            scores = (
                nets["probe"](x, m[:, :, 2] > 0)[: len(js)].tolist()
                if arm in (None, "0a", "Z2v2_OOF", "Z2v2_InSample")
                else None
            )
            for j, v, i in zip(js, raw, range(len(js)), strict=True):
                op = unpack(v)
                sc = dict(ptr=v)
                if scores is not None:
                    sc["probe"] = [scores[i]] * 3
                out[j] = [len(es[j].ids), op, sc]
            del x, m
        need(None not in out, "coverage")
        if arm not in ("0a", "4"):
            nli(enc, sub, out)
            for _, op, sc in out:
                need(bool(op[2])==("answer" in sc),"sparse routing")
                if not op[2]:
                    sc["zero"]=[EMPTY]*3
            for name in HEADS[2:]:
                if name in nets and (arm is None or MODEL[ARMS.index(arm)]==name):
                    score(out,nets[name],name)
        tape.extend(out)
    return tape

def train(enc,ptr,s,rows):
    net,stats,oof=probe_fits(enc,ptr,s,rows)
    nets=dict(probe=net)
    ss=list(dict.fromkeys(t["text"] for t in rows))
    tape=dict(zip(ss,infer(enc,ptr,nets,ss),strict=True))
    archive(tape_name(s,0),tape)
    stats["training_tape"]=sha(ROOT/tape_name(s,0))
    stats["models"]["zero"]=dict(parameters=0,final=sha(ROOT/"prompts69.py"))
    candidates={name:[fit(rows,tape,name,l2,oof) for l2 in grid] for name,grid in GRID.items()}
    print("completed 4 folds and training grid",s,flush=True)
    return nets,stats,candidates
