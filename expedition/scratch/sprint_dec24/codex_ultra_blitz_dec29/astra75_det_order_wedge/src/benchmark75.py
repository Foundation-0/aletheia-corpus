"""One observation per candidate for the primary. FIXED shares its identity row with MGC3."""

import collections
from fractions import Fraction
import numpy as np

from archive75 import DOC, M, ROLES, need, pin
import det_graph as d
import wedge_probe as probe
import metrics75 as metrics

PROMPT = """<|im_start|>user
Does this entry establish a fact? Consider its context. Distinguish actual changes from denials, rumors, hypothetical or unofficial statements.
Subject: {x}
Role: {r}
Context: {prev}
Entry: {text}<|im_end|>
<|im_start|>assistant
"""
WIDTH = {"EDGE":104,"ID":120,"ROT":120}
BATCH = {"EDGE":10,"ID":10,"ROT":10}


def letter_ids(tok):
    ids = [tok.encode(letter,add_special_tokens=False).ids for letter in M.LETTERS]
    need(all(len(t)==1 for t in ids) and len(set(v[0] for v in ids))==3,"atomic labels")
    return [v[0] for v in ids]


def phrase(x,r,prev,text):
    return PROMPT.format(x=x,r=r,prev=prev or "-",text=text)


def prompts(graph, edges):
    return [phrase(e.x,ROLES[e.r],**M.evidence(graph,e)) for e in edges]


def chunks(tok,kind,strings):
    if not strings:
        return
    enc = tok.encode_batch(strings,add_special_tokens=False)
    width,size = WIDTH[kind],BATCH[kind]
    for j in range(0,len(enc),size):
        seqs = [a.ids for a in enc[j:j+size]]
        last = [len(seq)-1 for seq in seqs]
        need(min(last)>=0 and max(last)<width, f"{kind} width {max(last)+1} > {width}")
        yield seqs,[seq+[0]*(width-len(seq)) for seq in seqs],last


def torch_forward(enc,torch,E):
    ids = E.cuda(letter_ids(enc.tok))
    need(enc.net.config.tie_word_embeddings and enc.d==1536 and len(enc.net.layers)==28,"encoder architecture")

    def forward(kind,batch,last):
        need(not torch.is_grad_enabled(),"backbone gradients")
        index = torch.arange(len(batch),device="cuda")
        end = E.cuda(last)
        for j,h in enc.layers(E.cuda(batch)):
            if j==21 and kind=="EDGE":
                middle = h[index,end].float()
            if j==27:
                final = h[index,end]
                break
        if kind=="EDGE":
            # Each block uses the residual stream before the output RMSNorm.
            unit = torch.nn.functional.normalize
            return torch.cat((unit(middle,dim=1),unit(final.float(),dim=1)),dim=1).cpu().numpy()
        z = enc.net.norm(final)
        return (z.float() @ enc.net.embed_tokens.weight[ids].float().T).cpu().numpy()
    return forward


def synthetic_features(samples,tok,forward):
    items = samples["train"]+samples["val"]
    texts = [phrase(r["x"],r["r"],r["prev"],r["text"]) for r in items]
    features, hashes, lengths = [],[],[]
    for seqs,batch,last in chunks(tok,"EDGE",texts):
        features.append(forward("EDGE",batch,last))
        hashes.extend(map(pin,seqs))
        lengths.extend(map(len,seqs))
    return np.concatenate(features),dict(digest=pin(hashes),n=len(hashes),max_tokens=max(lengths),
                                       tokens=sum(lengths),batches=len(features))


def fit_only(samples,features):
    labels = [[row["label"] for row in samples[k]] for k in ("train","val")]
    n = len(labels[0])
    return probe.fit(features[:n],labels[0],features[n:],labels[1])


class Scorer:
    def __init__(self,tok,forward,weights):
        self.tok,self.forward,self.weights = tok,forward,probe.validate(weights)
        self.stats = collections.defaultdict(collections.Counter)
        self.cache = []

    def begin(self,label):
        self.trace = []
        self.log = self.stats[label]
        self.log["queries"] += 1

    def __call__(self,kind,texts):
        out = []
        for seqs,batch,last in chunks(self.tok,kind,texts):
            raw = self.forward(kind,batch,last)
            if kind=="EDGE":
                self.cache.append(raw)
                scores = probe.predict(raw,self.weights)
            else:
                scores = raw
            need(scores.shape==(len(seqs),3) and np.isfinite(scores).all(),"neural scores")
            self.log[kind+"_batches"] += 1
            self.log[kind+"_prompts"] += len(seqs)
            self.log[kind+"_tokens"] += sum(map(len,seqs))
            self.log["max_"+kind] = max(self.log["max_"+kind],max(last)+1)
            for seq,score in zip(seqs,scores.tolist(),strict=True):
                self.trace.append(dict(kind=kind,input_sha=pin(seq),tokens=len(seq),logits=score))
                out.append(tuple(map(Fraction,score)))
        return out


def resolve(arm,query,edges,actions):
    active = d.replay(edges,actions)
    multi = [key for key,v in M.buckets(edges).items() if len(v)>1]
    return dict(arm=arm,answer=d.walk(active,query),offsets=[e.t for e in edges],
                actions=[actions[e] for e in edges],
                isolated=active.get(multi[0],d.NONE) if len(multi)==1 else None)


def primary(graph,query,reverse,score):
    edges = d.reachable(graph,query,reverse)
    rows = score("EDGE",prompts(graph,edges))
    actions = {e:d.decide(r) for e,r in zip(edges,rows,strict=True)}
    return resolve(metrics.PRIMARY,query,edges,actions)


def controls(graph,query,reverse,score):
    edges = d.reachable(graph,query,reverse)
    first = score("ID",[next(M.iso_prompts(graph,e,True)) for e in edges])
    identity = dict(zip(edges,first,strict=True))
    weak = [e for e in edges if d.weak(identity[e])]
    rotations = score("ROT",[p for e in weak for p in list(M.iso_prompts(graph,e))[1:]])
    need(len(rotations)==2*len(weak),"gate schedule")
    extra = {e:rotations[2*i:2*i+2] for i,e in enumerate(weak)}
    fixed = {e:d.decide(identity[e]) for e in edges}
    ref = {e:d.mgc3(identity[e],lambda:extra[e]) for e in edges}
    return [resolve(metrics.FIXED,query,edges,fixed),
            resolve(metrics.REF,query,edges,ref)|dict(fallback=[e.t for e in weak])]


def grid(cases,scorer,measure,progress=False):
    traces,rows,keys = [],[],[]
    for i,c in enumerate(cases):
        if progress and i%60==0:
            print("Query",i,"of",len(cases),c.row["suite"],flush=True)
        doc = c.row["suite"]==DOC
        before = pin(c.graph.edges)
        for orientation in (("original","reversed","scrambled") if doc else ("original","scrambled")):
            rev = orientation=="reversed"
            g = M.scramble(c.graph) if orientation=="scrambled" else c.graph
            key = c.key+"/"+orientation
            n = int(c.row["length"])
            scorer.begin(c.row["suite"]+"/"+str(n)+"/"+orientation)
            b,stats = measure(key,n,lambda:primary(g,c.query,rev,scorer))
            rest,other = measure(key+"/controls",n,lambda:controls(g,c.query,rev,scorer))
            results = [b,*rest]
            edges = M.candidates(g,c.query)
            offsets = [e.t for e in edges]
            if rev:
                offsets.reverse()
            need(all(r["offsets"]==offsets for r in results) and len(set(offsets))==len(edges),"edge join")
            counts = collections.Counter(x["kind"] for x in scorer.trace)
            need(counts["EDGE"]==counts["ID"]==len(edges) and counts["ROT"]==2*len(rest[1]["fallback"]),"coverage")
            base = [(x["kind"],x["input_sha"]) for x in scorer.trace if x["kind"]!="ROT"]
            if rev:
                need(base[:len(edges)]==original[:len(edges)][::-1] and
                     base[len(edges):]==original[len(edges):][::-1],"order intervention")
            if orientation=="original":
                original = base
            keys.append(pin([key,offsets,base]))
            for result in results:
                rows.append(metrics.row_for(c,result,orientation,stats if result is b else {}))
            traces.append(dict(key=key,graph=pin(g.edges),query=c.query,results=results,observations=scorer.trace))
        need(before==pin(c.graph.edges),"tape mutation")
    totals = collections.Counter()
    for record in scorer.stats.values():
        totals.update({k:v for k,v in record.items() if not k.startswith("max_")})
    need(totals["queries"]==2232 and len(rows)==6696 and totals["EDGE_prompts"]==5048,"grid")
    fixed = dict(queries=2232,outputs=len(rows),edges=totals["EDGE_prompts"],pairs=0,digest=pin(keys))
    return dict(coverage=fixed,groups=dict(scorer.stats),totals=totals),rows,traces,np.concatenate(scorer.cache)


def replay_grid(tok,cases,traces,measure,features,w):
    source = iter(obs for record in traces for obs in record["observations"])
    cursor = 0

    def forward(kind,batch,last):
        nonlocal cursor
        records = [next(source) for _ in batch]
        for seq,j,obs in zip(batch,last,records,strict=True):
            need(obs["kind"]==kind and pin(seq[:j+1])==obs["input_sha"],"observation join")
        if kind=="EDGE":
            cursor += len(batch)
            return features[cursor-len(batch):cursor]
        return np.array([r["logits"] for r in records],dtype=np.float32)

    schedule,rows,again,_ = grid(cases,Scorer(tok,forward,w),measure)
    need(cursor==len(features) and next(source,None) is None and pin(traces)==pin(again),"observation replay")
    return schedule,rows
