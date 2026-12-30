"""Supplemental paired power test using four consecutive 128K trials. Reuse locked serving code."""
from serve52 import *
@torch.inference_mode()
def run(stage,board,label):
    enc=Encoder('instruct',label)
    plan=obj('DENSITY_PLAN.json')
    check(plan['lock']==digest('LOCK.json') and plan['source']==digest('density52.py'),'supplement pin')
    seed=SEEDS[0];lens=obj(root('instruct',seed)+'.lengths.json');by=partitions(lens)
    seq=sum((next(episodes(trial(seed,131072,i),lens,by))[1] for i in plan['trials']),[])
    n,pin=encoded_identity(seq,lens)
    check(n==524288,'length')
    chunks,tokens=prepare(enc,seq,lens)
    padded=sum(data[0].size for ss,groups in chunks for js,data in groups)
    rows=[]
    for mode in plan['order']:
        gc.collect();torch.cuda.empty_cache()
        p=chosen('instruct',seed) if mode!='LOCAL' else None
        warm=prepare(enc,seq[:192],lens)[0]
        evaluate(enc,warm,p)
        torch.cuda.synchronize();torch.cuda.reset_peak_memory_stats()
        state,proposed,prompt_ns,calls=board.measure(mode,n,lambda:evaluate(enc,chunks,p))
        row=dict(n=n,mode=mode,clauses=len(seq),padded=padded,proposed=proposed,prompt_ns=prompt_ns,prompt_batches=calls,
            allocated=torch.cuda.max_memory_allocated(),reserved=torch.cuda.max_memory_reserved(),pin=pin,token_sha=tokens,
            result=sha(state.cpu().numpy().tobytes()) if p else '')
        rows.append(row);dump('raw/density.json',rows)
        print('supplement',mode,n,row['allocated']/1048576,'MiB',len(seq),'clauses',proposed,'proposals',calls,'prompt batches')
        del p,state,warm
    enc.finish()
    del enc.net,enc
