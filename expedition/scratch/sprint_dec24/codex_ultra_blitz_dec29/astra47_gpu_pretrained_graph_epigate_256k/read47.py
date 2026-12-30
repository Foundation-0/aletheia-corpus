from engine47 import *
from streams47 import *
from torch.nn.attention import sdpa_kernel,SDPBackend
def select(inputs,enc):
    """One-step top1 and greedy continuation. A correct answer must start with the target name."""
    z=F.linear(inputs[:,-1],enc.net.embed_tokens.weight)
    return z.argmax(1).tolist()
def probe(enc,rows,full):
    seq=[r[0] for r in rows]
    ids=cuda(seq)
    out=[[] for r in rows]
    cache=None
    for j in range(8):
        if full:
            resp=enc.net(input_ids=ids,cache=cache,use_cache=True)
            cache=getattr(resp,'cache',None)
            if cache is None:cache=resp.past_key_values
            h=resp.last_hidden_state
        else:
            h=enc.net(input_ids=ids,use_cache=False).last_hidden_state
        nxt=select(h,enc)
        for group,k in zip(out,nxt):group.append(k)
        del h
        if full:
            del resp
            ids=cuda(nxt)[:,None]
        else:
            ids=torch.cat([ids[:,1:],cuda(nxt)[:,None]],dim=1)
            # Early stopping only if no unresolved nonempty target prefix remains.
            if all((v:=enc.tok.decode(a,skip_special_tokens=False).lstrip()) and (not r[1]['target'].startswith(v) or v==r[1]['target']) for r,a in zip(rows,out)):break
    for (x,item),tokens in zip(rows,out):
        answer=enc.tok.decode(tokens,skip_special_tokens=False)
        yield dict(**item,method='FULL' if full else 'WINDOW',greedy=answer,steps=len(tokens),hit=int(answer.lstrip().startswith(item['target'])))
@torch.inference_mode()
def run(stage,board,label):
    enc=Encoder('smol',label)
    data=[];fullrows=[];window=[]
    for seed in SEEDS:
        ss=corpus(seed)
        token={s:e.ids for s,e in zip(ss,enc.encode(ss))}
        lengths={s:len(ids) for s,ids in token.items()}
        by=partitions(lengths)
        for tr in cases(seed):
            for kind,seq,k in episodes(tr,lengths,by):
                if kind=='retract':continue
                t,pin=encoded_identity(seq,lengths)
                i=tr['i']
                r=dict(seed=seed,length=t,condition=kind,trial=i,pin=pin,hops=tr['hops'],target=tr['new'] if kind=='update' else tr['target'])
                last=[]
                for s in reversed(seq):
                    last=token[s]+last
                    if len(last)>=256:break
                window.append((last[-256:],r))
                if seed==SEEDS[0] and i in (1,3) and t<=65536 and kind in ('clean','poison'):
                    fullrows.append(([id for s in seq for id in token[s]],r))
    with sdpa_kernel([SDPBackend.FLASH_ATTENTION]):
        for i in range(0,len(window),32):
            data.extend(probe(enc,window[i:i+32],False))
    print('window',len(data),sum(r['hit'] for r in data))
    for row in fullrows:
        gc.collect();torch.cuda.empty_cache()
        data.extend(probe(enc,[row],True))
        print('full',len(row[0]),data[-1]['hit'])
    dump('raw/readout.json',data)
    enc.finish()
