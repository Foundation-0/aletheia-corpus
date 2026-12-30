from engine48 import *
from design48 import obj,dump,sha
from workload48 import stream
from torch.nn.attention import sdpa_kernel,SDPBackend
@torch.inference_mode()
def run(stage,board,label):
    enc=Encoder(obj('LOCK.json')['winner'],label)
    ss,es=stream(enc)
    base=[i for e in es for i in e.ids]
    def ids(n):return cuda([ (base*(1+n//len(base)))[:n] ])
    def work(x):
        with sdpa_kernel([SDPBackend.FLASH_ATTENTION]):
            out=enc.net(input_ids=x,use_cache=True)
            cache=getattr(out,'cache',None)
            if cache is None:cache=out.past_key_values
            check(cache.get_seq_length()==x.shape[1],'full cache')
            logits=F.linear(out.last_hidden_state[:,-1],enc.net.embed_tokens.weight)
            return logits.argmax(-1).item()
    work(ids(2048))
    rows=[]
    def trial(n,phase):
        gc.collect();torch.cuda.empty_cache()
        x=ids(n).cpu();torch.cuda.synchronize()
        torch.cuda.reset_peak_memory_stats()
        name=f'{phase}_{n}'
        row=dict(n=n,phase=phase,attempt=len(rows),key=name,pin=sha(x.cpu().numpy().tobytes()))
        start=time.monotonic_ns()
        try:
            token=board.measure(name,n,lambda:work(x.cuda()),(lambda:None) if phase=='grid' else None)
            row.update(status='ok',token=token)
        except torch.cuda.OutOfMemoryError as e:
            row.update(status='OOM',error=str(e))
        row.update(elapsed_ns=time.monotonic_ns()-start,allocated=torch.cuda.max_memory_allocated(),reserved=torch.cuda.max_memory_reserved())
        rows.append(row);dump('raw/full.json',rows)
        print(phase,n,row['status'],row['allocated']//1048576,round(row['elapsed_ns']/1e9,2),flush=True)
        return row['status']=='ok'
    lo=0;hi=2048
    while trial(hi,'grid'):
        lo=hi;hi*=2
        check(hi<=524288,'unbounded full')
    while hi-lo>1:
        mid=(lo+hi)//2
        if trial(mid,'bisect'):lo=mid
        else:hi=mid
    trial(lo,'recheck');trial(hi,'recheck')
    enc.finish()
    del enc.net,enc
