"""Token-exact paired prefill benchmark. Inputs prepared once, no model evaluation cached."""
from core54 import *
from fixtures48 import *
def prepare(enc,ss,lens):
    groups=[]
    h=hashlib.sha256()
    for i in range(0,len(ss),WINDOW):
        part=ss[i:i+WINDOW];es=enc.encode(part)
        check([lens[s] for s in part]==[len(e.ids) for e in es],'token counts')
        h.update(np.array([x for e in es for x in e.ids],dtype='<i8').tobytes())
        groups.append((part,list(batches(part,es))))
    return groups,h.hexdigest()
def evaluate(enc,chunks,p):
    state=empty(1) if p else None
    proposals=0;prompt_ns=0;prompt_batches=0
    for ss,groups in chunks:
        if p:
            first=stage1(enc,p,groups,len(ss),True)
            t0=time.monotonic_ns()
            ev,info=resolve(enc,p,ss,first)
            prompt_ns+=time.monotonic_ns()-t0
            proposals+=len(info)
            prompt_batches+=sum((len(a)+size-1)//size for a,size in [(info,16)])*(1+int(p["arm"]==ORTHO))
            scan_chunks(state,ev)
        else:
            for js,(a,b,c,d) in groups:
                for j,h in enc.layers(cuda(a)):pass
                enc.net.norm(h)
                del h
    return state,proposals,prompt_ns,prompt_batches
@torch.inference_mode()
def run(stage,board,label):
    enc=Frozen('instruct',label)
    seed=SEEDS[0];lens=obj(root('instruct',seed)+'.lengths.json');by=partitions(lens)
    rows=[]
    for j in (range(4) if stage=='ladder' else [{'first':4,'second':5,'dense':6}[stage]]):
        n=LENGTHS[min(j,4)]
        seq=sum([next(episodes(trial(seed,131072,i),lens,by))[1] for i in range(4)],[]) if j==6 else next(episodes(trial(seed,n,3),lens,by))[1]
        size,pin=encoded_identity(seq,lens)
        check(n==size,'length')
        chunks,tokens=prepare(enc,seq,lens)
        padded=sum(data[0].size for ss,groups in chunks for js,data in groups)
        pair=['LOCAL','WINNER-512K']
        for mode in (pair if j%2==0 else pair[::-1]):
            name=mode+'_'+str(n)
            gc.collect();torch.cuda.empty_cache()
            p=chosen('instruct',seed) if mode!='LOCAL' else None
            warm=prepare(enc,seq[:256],lens)[0]
            evaluate(enc,warm,p)
            torch.cuda.synchronize();torch.cuda.reset_peak_memory_stats()
            state,proposed,prompt_ns,calls=board.measure(name,n,lambda:evaluate(enc,chunks,p))
            row=dict(n=n,key=name,mode=mode,clauses=len(seq),padded=padded,proposed=proposed,prompt_ns=prompt_ns,batch_estimate=calls,
                allocated=torch.cuda.max_memory_allocated(),reserved=torch.cuda.max_memory_reserved(),pin=pin,token_sha=tokens,
                result=sha(state.cpu().numpy().tobytes()) if p else '')
            rows.append(row);dump('raw/'+label+'.serving.json',rows)
            print(mode,n,row['allocated']/1048576,'MiB',len(seq),'clauses',proposed,'proposals',flush=True)
            del p,state,warm
        del chunks
    enc.finish()
    del enc.net,enc
