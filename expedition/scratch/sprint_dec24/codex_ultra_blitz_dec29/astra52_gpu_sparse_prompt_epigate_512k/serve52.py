"""Token-exact paired prefill benchmark. Inputs prepared once, no model evaluation cached."""
from core52 import *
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
            prompt_batches+=((len(info)+31)//32)*(1+int(p['threshold'] is not None))
            scan_chunks(state,ev)
        else:
            for js,(a,b,c,d) in groups:
                for j,h in enc.layers(cuda(a)):pass
                enc.net.norm(h)
                del h
    return state,proposals,prompt_ns,prompt_batches
@torch.inference_mode()
def run(stage,board,label):
    enc=Encoder('instruct',label)
    seed=SEEDS[0];lens=obj(root('instruct',seed)+'.lengths.json');by=partitions(lens)
    rows=[]
    for j,n in enumerate(LENGTHS):
        _,seq,_=next(episodes(trial(seed,n,3),lens,by))
        size,pin=encoded_identity(seq,lens)
        check(n==size,'length')
        chunks,tokens=prepare(enc,seq,lens)
        padded=sum(data[0].size for ss,groups in chunks for js,data in groups)
        for mode in (['LOCAL','CASCADE-512K'] if j%2==0 else ['CASCADE-512K','LOCAL']):
            name=mode+'_'+str(n)
            gc.collect();torch.cuda.empty_cache()
            p=chosen('instruct',seed) if mode!='LOCAL' else None
            # Warm the same paths, without carrying state into the measured run.
            warm=prepare(enc,seq[:192],lens)[0]
            evaluate(enc,warm,p)
            torch.cuda.synchronize();torch.cuda.reset_peak_memory_stats()
            state,proposed,prompt_ns,calls=board.measure(name,n,lambda:evaluate(enc,chunks,p))
            row=dict(n=n,key=name,mode=mode,clauses=len(seq),padded=padded,proposed=proposed,prompt_ns=prompt_ns,prompt_batches=calls,
                allocated=torch.cuda.max_memory_allocated(),reserved=torch.cuda.max_memory_reserved(),pin=pin,token_sha=tokens,
                result=sha(state.cpu().numpy().tobytes()) if p else '')
            rows.append(row);dump('raw/bounded.json',rows)
            print(mode,n,row['allocated']/1048576,'MiB',len(seq),'clauses',proposed,'proposals',calls,'prompt batches')
            del p,state,warm
        del chunks
    enc.finish()
    del enc.net,enc
