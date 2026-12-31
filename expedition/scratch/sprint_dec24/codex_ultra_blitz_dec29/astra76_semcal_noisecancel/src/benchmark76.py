"""One set of FP32 answer logits for the four arms. No hidden-state features."""
from collections import Counter,defaultdict
from fractions import Fraction
import numpy as np
from archive76 import DOC,M,ROLES,need,pin
import det_graph as d
import semcal as W
import metrics76 as metrics

QUESTIONS = (
    "Does the passage confirm this as a current fact?",
    "Is this claim negated, hypothetical, hearsay, in doubt, a draft or rejected?",
    "Does the passage revoke, cancel or remove a previous assignment of this role?",
)
PROMPT = """<|im_start|>user
Context: {p}
Entry: {c}
Claim: {y} is {x}'s {r}.
{q} Answer Yes or No.<|im_end|>
<|im_start|>assistant
"""
WIDTH = 120
BATCH = 3
TOKENS = ("A","B","C","Yes","No")


def letter_ids(tok):
    ids = [tok.encode(s,add_special_tokens=False).ids for s in TOKENS]
    need(all(len(t)==1 for t in ids) and len(set(v[0] for v in ids))==5,"atomic labels")
    return [v[0] for v in ids]


def prompts(x,r,y,p,c):
    texts = []
    for mapping in M.C3:
        options = "\n".join(f"{letter}. {M.PROMPTS['options'][mapping.index(i)]}"
                            for i,letter in enumerate(M.LETTERS))
        texts.append(M.PROMPTS["iso"].format(options=options,prev=p or "-",text=c))
    for ctx in ((p,"") if p else ("",)):
        texts.extend(PROMPT.format(x=x,r=r,y=y,p=ctx or "-",c=c,q=q) for q in QUESTIONS)
    return texts


def torch_forward(enc,torch,E):
    need(enc.net.config.tie_word_embeddings and enc.d==1536 and len(enc.net.layers)==28,"encoder")
    ids = E.cuda(letter_ids(enc.tok))
    proj = enc.net.embed_tokens.weight[ids].float().T
    def forward(batch,last):
        need(not torch.is_grad_enabled(),"backbone gradients")
        index = torch.arange(len(batch),device="cuda")
        end = E.cuda(last)
        for j,h in enc.layers(E.cuda(batch)):
            if j==27:
                break
        # Tied LM head after final RMSNorm, restricted to the five answer tokens.
        return (enc.net.norm(h[index,end]).float() @ proj).cpu().numpy()
    return forward


def extract(items,tok,forward):
    """Order within each edge is the C3 orbit, in-context Yes/No, then isolated Yes/No."""
    trace,features = [],[]
    for lo in range(0,len(items),BATCH):
        group = [prompts(*i) for i in items[lo:lo+BATCH]]
        enc = tok.encode_batch([s for texts in group for s in texts],add_special_tokens=False)
        seqs = [e.ids for e in enc]
        last = [len(seq)-1 for seq in seqs]
        need(min(last)>=0 and max(last)<WIDTH,"width "+str(max(last)+1))
        batch = [seq+[0]*(WIDTH-len(seq)) for seq in seqs]
        logits = forward(batch,last)
        need(logits.shape==(len(batch),5) and logits.dtype==np.float32 and np.isfinite(logits).all(),"logits")
        pos = 0
        for texts in group:
            n = len(texts)
            raw = logits[pos:pos+3,:3].tolist()+logits[pos+3:pos+n,3:].tolist()
            obs = dict(logits=raw,hashes=[pin(seq) for seq in seqs[pos:pos+n]],lengths=[len(seq) for seq in seqs[pos:pos+n]])
            trace.append(obs)
            features.append(W.features(raw,n==9))
            pos += n
        need(pos==len(seqs),"batch alignment")
    return np.asarray(features,dtype=np.float32).reshape(-1,W.D),trace


def stats(trace):
    lengths = [n for t in trace for n in t["lengths"]]
    return dict(n=len(trace),framed=sum(len(t["lengths"])==9 for t in trace),
                tokens=sum(lengths),prompts=len(lengths),max_tokens=max(lengths,default=0),
                batches=(len(trace)+BATCH-1)//BATCH)


def synthetic_features(samples,tok,forward):
    items = [(r["x"],r["r"],r["y"],r["prev"],r["text"]) for r in samples["train"]+samples["val"]]
    x,trace = extract(items,tok,forward)
    return x,stats(trace)|dict(digest=pin([t["hashes"] for t in trace])),trace


def fit_only(samples,features):
    labels = [[row["label"] for row in samples[k]] for k in ("train","val")]
    n = len(labels[0])
    pairs = [W.fit(features[:n],labels[0],features[n:],labels[1],dim) for dim in (W.D,W.BASE)]
    return tuple(w for w,_ in pairs),dict(zip(metrics.ARMS[:2],[record for _,record in pairs],strict=True))


def resolve(arm,query,edges,labels):
    actions = dict(zip(edges,labels,strict=True))
    active = d.replay(edges,actions)
    multi = [key for key,v in M.buckets(edges).items() if len(v)>1]
    return dict(arm=arm,answer=d.walk(active,query),offsets=[e.t for e in edges],
                actions=labels,isolated=active.get(multi[0],d.NONE) if len(multi)==1 else None)


def calibrated(arm,query,edges,x,w):
    return resolve(arm,query,edges,[d.ACTIONS[i] for i in W.predict(x,w).argmax(1)])


def primary(graph,query,reverse,tok,forward,w):
    edges = d.reachable(graph,query,reverse)
    items = [(e.x,ROLES[e.r],e.y,"" if e.t in graph.prior_proposals else e.prev,e.text) for e in edges]
    x,trace = extract(items,tok,forward)
    return calibrated(metrics.PRIMARY,query,edges,x,w),edges,x,trace


def controls(query,edges,x,trace,w):
    ablated = calibrated(metrics.ABLATION,query,edges,x,w)
    fixed,ref,weak = [],[],[]
    for e,obs in zip(edges,trace,strict=True):
        first,*extra = [tuple(map(Fraction,row)) for row in obs["logits"][:3]]
        fixed.append(d.decide(first))
        if d.weak(first):
            weak.append(e.t)
        ref.append(d.mgc3(first,lambda:extra))
    return [ablated,resolve(metrics.FIXED,query,edges,fixed),
            resolve(metrics.REF,query,edges,ref)|dict(fallback=weak)]


def grid(cases,tok,forward,weights,measure,progress=False):
    traces,rows,keys,cache = [],[],[],[]
    groups = defaultdict(Counter)
    for i,c in enumerate(cases):
        if progress and i%30==0:
            print("Query",i,"of",len(cases),c.row["suite"],flush=True)
        doc = c.row["suite"]==DOC
        before = pin(c.graph.edges)
        for orientation in (("original","reversed","scrambled") if doc else ("original","scrambled")):
            rev = orientation=="reversed"
            g = M.scramble(c.graph) if orientation=="scrambled" else c.graph
            key = c.key+"/"+orientation
            n = int(c.row["length"])
            (b,edges,x,trace),span = measure(key,n,lambda:primary(g,c.query,rev,tok,forward,weights[0]))
            results = [b,*controls(c.query,edges,x,trace,weights[1])]
            need(edges==M.candidates(g,c.query)[::(-1 if rev else 1)],"BFS join")
            offsets = [e.t for e in edges]
            need(all(r["offsets"]==offsets for r in results) and len(set(offsets))==len(edges),"edge join")
            for e,obs in zip(edges,trace,strict=True):
                legacy = [pin(tok.encode(p,add_special_tokens=False).ids) for p in M.iso_prompts(g,e)]
                need(legacy==obs["hashes"][:3],"archived C3 prompt")
            hashes = [o["hashes"] for o in trace]
            if rev:
                need(hashes==original[::-1],"order intervention")
            if orientation=="original":
                original = hashes
            keys.append(pin([key,offsets,hashes]))
            log = groups[c.row["suite"]+"/"+str(n)+"/"+orientation]
            record = stats(trace)
            log["max_tokens"] = max(log["max_tokens"],record.pop("max_tokens"))
            log.update(record,queries=1)
            for result in results:
                rows.append(metrics.row_for(c,result,orientation,span if result is b else {}))
            traces.append(dict(key=key,graph=pin(g.edges),query=c.query,results=results,observations=trace))
            cache.append(x)
        need(before==pin(c.graph.edges),"tape mutation")
    totals = Counter()
    for record in groups.values():
        totals.update({k:v for k,v in record.items() if k!="max_tokens"})
    need(totals["queries"]==2232 and len(rows)==8928 and totals["n"]==5048,"grid")
    fixed = dict(queries=2232,outputs=len(rows),edges=totals["n"],pairs=0,digest=pin(keys))
    return dict(coverage=fixed,groups=dict(groups),totals=totals),rows,traces,np.concatenate(cache)


def recorded_forward(records):
    def forward(batch,last):
        rows = []
        while len(rows)<len(batch):
            obs = next(records)
            for i,(scores,h,n) in enumerate(zip(obs["logits"],obs["hashes"],obs["lengths"],strict=True)):
                j = len(rows)
                need(n==last[j]+1 and h==pin(batch[j][:n]) and not any(batch[j][n:]),"prompt join")
                rows.append(scores+[0,0] if i<3 else [0,0,0]+scores)
        return np.array(rows,dtype=np.float32)
    return forward


def replay_grid(tok,cases,traces,measure,features,w):
    source = iter(obs for record in traces for obs in record["observations"])
    schedule,rows,again,x = grid(cases,tok,recorded_forward(source),w,measure)
    need(np.array_equal(x,features) and next(source,None) is None and pin(traces)==pin(again),"observation replay")
    return schedule,rows
