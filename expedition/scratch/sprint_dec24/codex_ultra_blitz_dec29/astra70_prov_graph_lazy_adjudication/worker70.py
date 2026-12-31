"""Guarded, offline, single-resident-model measurement worker."""
import gc, sys, traceback, time, string, os
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from fixtures70 import *
from register70 import plan
import graph70 as G

def check_plan():
    reg=load(ROOT/'PREREGISTRATION.json')
    start=reg.pop('sealed_ns')
    lock=load(ROOT/'LOCK.json')
    need(reg==plan() and start<lock['locked_ns']<time.time_ns() and
         lock['preregistration']==sha(ROOT/'PREREGISTRATION.json') and not lock['calibration'],'plan')
    need(sys.flags.isolated and sys.dont_write_bytecode and
         os.environ.get('ALETHEIA_RESOURCE_GUARD_ACTIVE')=='1' and
         os.environ.get('ALETHEIA_RESOURCE_GUARD_LOCK','').endswith('heavy_model_loader.lock') and
         os.environ.get('CUDA_VISIBLE_DEVICES')=='0' and os.environ.get('HF_HUB_OFFLINE')=='1' and
         os.environ.get('PYTORCH_CUDA_ALLOC_CONF')=='expandable_segments:True','guard')
    return lock['preregistration']

def scorer(enc):
    weight=enc.net.embed_tokens.weight
    need(enc.net.config.tie_word_embeddings and len(enc.net.layers)==28,'Qwen architecture')
    labels=[ids(w) for w in string.ascii_uppercase]
    need(all(len(v)==1 for v in labels) and len(set(labels))==26,'one token choices')
    index=E.cuda([z[0] for z in labels])
    def forward(tokens,n):
        for _,h in enc.layers(E.cuda([tokens])):
            pass
        z=enc.net.norm(h[:,-1]).float()
        del h
        logits=torch.cat([torch.nn.functional.linear(z,w.float()) for w in weight.split(8192)],dim=-1)[0]
        norm=torch.logsumexp(logits.double(),dim=0)
        a=logits.index_select(0,index[:n]).double()
        out=torch.cat((a,norm[None],a-norm)).tolist()
        return out[:n],out[n],out[n+1:]
    return forward

def extract(enc,ptr,seq):
    for i in range(0,len(seq),1024):
        ss=seq[i:i+1024]
        es=enc.encode(ss)
        pred=E.stage1(enc,{'ptr':ptr},E.batches(ss,es),len(ss))
        for s,e,(p,_,_) in zip(ss,es,pred,strict=True):
            yield s,len(e.ids),p

def live_ingest(enc,ptr,seq):
    state=G.Stream(True)
    for j,(t,l,p) in enumerate(extract(enc,ptr,seq)):
        op=unpack(p)
        if j+1<len(seq):
            state.push(t,l,op)
    return state,op

def measure(meter,key,count,func):
    torch.cuda.synchronize()
    torch.cuda.reset_peak_memory_stats(0)
    obj=meter.measure(key,count,func)
    meter.spans[key].update(allocated=torch.cuda.max_memory_allocated(0),reserved=torch.cuda.max_memory_reserved(0))
    return obj

def ref_graph(seq,lens,ops,prev):
    pos=0
    edges=[]
    for j,s in enumerate(seq):
        pos+=lens[s]
        x,rs,y,_=ops[s]
        if y:
            edges.append((x,rs[0],y,pos,s,seq[j-1] if j and prev else ''))
    return edges

def check_prefix(seq,lens,ops,g):
    cut=len(seq)//2
    edited=seq[:cut]+seq[cut:][::-1]
    stop=sum(lens[t] for t in seq[:cut])
    alt=G.ingest(edited,lens,ops)
    a=[e for e in g.edges() if e.t<=stop]
    b=[e for e in alt.edges() if e.t<=stop]
    need(seq!=edited and a==b and g.edges()==ref_graph(seq,lens,ops,True),'causal prefix')
    for k in ('xr','x','y'):
        for key,vs in getattr(g,k).items():
            need([e for e in vs if e.t<=stop]==[e for e in getattr(alt,k).get(key,[]) if e.t<=stop],'index prefix')
    return [stop,len(a),pin(a),pin(b)]

def read_op(op):
    return [op[0],op[1]] if op[0] and not op[2] else ['',[]]

def live(enc,ptr,score,meter,n):
    c,lens,ops=ood_case(SEEDS[0],n,3)
    seq=c['seq']
    # Discard the small warmup, then measure every closed clause exactly once.
    list(extract(enc,ptr,seq[:80]))
    gc.collect()
    torch.cuda.empty_cache()
    (st,query)=measure(meter,f'live/{n}/ingest',n,lambda:live_ingest(enc,ptr,seq))
    g=st.graph
    need(st.t+lens[seq[-1]]==n and g.edges()==ref_graph(seq[:-1],lens,ops,True) and query[:3]==ops[seq[-1]][:3],'live graph parity')
    q=read_op(query)
    row=dict(n=n,graph_bytes=g.size(),graph=pin(g.edges()),query=q,clauses=len(seq),bpe=stream_pin(seq))
    for arm in ('P1','P2'):
        row[arm]=measure(meter,f'live/{n}/'+arm,n,lambda:G.adjudicate(score,arm,q,g))
    print('uncached',n,len(g.edges()),row['graph_bytes'],flush=True)
    return row

def evaluate(c,lens,ops,score,meter):
    seq=c['seq']
    q=read_op(ops[seq[-1]])
    n=sum(lens[s] for s in seq)
    doc=c['test']==DOC
    key=f"{c['test']}/{n}/{c['seed']}/{c['i']}"
    ctx=seq[:-1]
    g=G.ingest(ctx,lens,ops)
    plain=G.ingest(ctx,lens,ops,False) if doc else g
    null=G.scramble(g,doc)
    t=time.monotonic_ns()
    flat=G.flat_input(seq,lens,ops)
    index_ns=time.monotonic_ns()-t
    item=dict(key=key,query=q,bpe=stream_pin(seq),graph=pin(g.edges()),edges=len(g.edges()),
              graph_bytes=g.size(),plain_bytes=plain.size(),bm25_index_ns=index_ns,
              prefix=check_prefix(ctx,lens,ops,g),arms={})
    for arm in (DOC_ARMS if doc else ARMS):
        if arm in ('0a','4'):
            continue
        source=flat if arm in (FLAT,SLIDE) else null if arm==NULL else plain if arm==CLAUSE else g
        prev=arm==PREV or (arm==NULL and doc)
        item['arms'][arm]=measure(meter,key+'/'+arm,n,lambda:G.adjudicate(score,arm,q,source,prev))
    if doc:
        item['diagnostic']=measure(meter,key+'/diagnostic',n,lambda:G.adjudicate(score,PREV,c['last'],g,True))
    return item

def grid(enc,ptrs,score,meter):
    cases=[]
    for s in SEEDS:
        ts=doc_text(s)
        raw=[p for t,l,p in extract(enc,ptrs[s],ts)]
        save(f'DOC_{s}.json.gz',raw,True)
        lens={t:len(ids(t)) for t in ts}
        ops=dict(zip(ts,map(unpack,raw),strict=True))
        for c in doc_cases(s):
            cases.append(evaluate(c,lens,ops,score,meter))
        print('DOC',s,len(cases),flush=True)
    for n in LENGTHS:
        for s in SEEDS:
            for i in range(24):
                cases.append(evaluate(*ood_case(s,n,i),score,meter))
            print('OOD',n,s,len(cases),flush=True)
        save('PROGRESS.json.gz',cases)
    for p in D.TEST:
        for s in SEEDS:
            cs,lens,ops=short_cases(s,p)
            for c in cs:
                cases.append(evaluate(c,lens,ops,score,meter))
            print('T',p-1,s,len(cases),flush=True)
            save('PROGRESS.json.gz',cases)
    save('OUTPUTS.json.gz',cases,True)
    (ROOT/'PROGRESS.json.gz').unlink()

def run(meter,info):
    enc=E.Frozen('instruct','70')
    info['encoder_open']=enc.before
    need(enc.before==MODEL['fingerprint'],'encoder pin')
    ptrs={}
    for seed in SEEDS:
        ptr,ref=rebuild(enc,seed)
        need(ref==D.read('LOCK.json')['parameters'][str(seed)]['pointer'],'pointer bit identity')
        ptrs[seed]=ptr
        info['pointers'][str(seed)]=ref
    info['setup_peak']=torch.cuda.max_memory_allocated()
    gc.collect()
    torch.cuda.empty_cache()
    save('TEST_OPEN.json',dict(ns=time.time_ns(),registered=info['registered'],lock=sha(ROOT/'LOCK.json')),True)
    with torch.inference_mode():
        score=scorer(enc)
        checks=[]
        for s in SEEDS:
            # Change the tail of a batch, including the token-length mix.
            a=doc_cases(s)[0]['seq']
            left=a[:512]
            u=list(extract(enc,ptrs[s],left+a[512:1024]))[:512]
            v=list(extract(enc,ptrs[s],left+a[-136:]))[:512]
            need(u==v,'GPU prefix')
            checks.append([s,len(left),pin(u),pin(v)])
        save('PREFIX_GPU.json',checks,True)
        times=[]
        for n in LENGTHS:
            times.append(live(enc,ptrs[SEEDS[0]],score,meter,n))
            save('LIVE.json',times)
        grid(enc,ptrs,score,meter)
        info['encoder_close']=E.fingerprint(enc.net)
        need(info['encoder_close']==enc.before and all(fingerprint(ptrs[s])==info['pointers'][str(s)]['sha256'] for s in SEEDS),'drift')

def main():
    global torch,E,rebuild,fingerprint
    reg=check_plan()
    os.chdir(SRC)
    from worker58 import Meter,torch
    from models64 import E,rebuild,fingerprint
    torch.set_num_threads(2)
    torch.cuda.set_device(0)
    torch.cuda.init()
    torch.backends.cuda.matmul.allow_tf32=False
    torch.backends.cudnn.allow_tf32=False
    torch.cuda.reset_peak_memory_stats(0)
    info=dict(registered=reg,guard=True,offline=True,torch=str(torch.__version__),
              device=torch.cuda.get_device_name(0),start_ns=time.time_ns(),
              initial_bytes=torch.cuda.memory_allocated(),pointers={},success=False)
    need(info['device']=='NVIDIA GeForce RTX 3080 Laptop GPU','device')
    meter=Meter()
    try:
        run(meter,info)
        info['success']=True
    except BaseException as exc:
        traceback.print_exc()
        traceback.clear_frames(exc.__traceback__)
    finally:
        gc.collect()
        torch.cuda.synchronize()
        torch.cuda.empty_cache()
        torch.cuda.synchronize()
        info.update(allocated_bytes=torch.cuda.memory_allocated(),reserved_bytes=torch.cuda.memory_reserved(),
                    end_ns=time.time_ns(),ooms=torch.cuda.memory_stats()['num_ooms'],WEIGHTS=no_weights())
        data=meter.finish()
        data['poll_ms']=5
        data['board_only']=True
        save('NVML.json.gz',data)
        save('WORKER.json',info)
        print(info,flush=True)
    need(info['success'] and not (info['allocated_bytes'] or info['reserved_bytes'] or info['WEIGHTS']),'failed worker')

if __name__=='__main__':
    main()
