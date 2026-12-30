from core48 import *
from fixtures48 import *
def classify_bank(enc,params,ss):
    batches=[infer(enc,params,ss[i:i+96],save=True) for i in range(0,len(ss),96)]
    return [torch.cat(u).cpu().tolist() if u[0] is not None else [] for u in zip(*batches)]
def trials(trs,ev,idx,lengths):
    by=partitions(lengths)
    for tr in trs:
        parts=list(episodes(tr,lengths,by))
        common=parts[0][1];j=0;tokens=0
        while tokens<tr['t']-224:
            tokens+=lengths[common[j]];j+=1
        check(tokens==tr['t']-224,'fork')
        def replay(state,seq):
            ids=[idx[s] for s in seq]
            ops=[[],[]]
            for i in range(0,len(seq),256):
                group=cuda(ev[ids[i:i+256]])[None]
                for mode in (1,2):ops[mode-1].append(scan(state[mode-1:mode],group,mode)[0].cpu().numpy())
            return [np.concatenate(z) if z else np.empty((0,2),dtype=np.int64) for z in ops]
        base=empty(2)
        prefix=replay(base,common[:j])
        for b,seq,n in parts:
            check(seq[:j]==common[:j],'prefix')
            state=base.clone()
            before=replay(state,seq[j:-1-n])
            pre=state.cpu().numpy().tobytes().hex()
            tail=replay(state,seq[-1-n:])
            post=state.cpu().numpy().tobytes().hex()
            ops=[np.concatenate(parts) for parts in zip(prefix,before,tail)]
            size,pin=encoded_identity(seq,lengths)
            check(size==tr['t'],'length')
            yield [size,tr['i'],b,pin,len(seq),pre,post,[sha(z.tobytes()) for z in ops],[z.tolist() for z in tail]]
@torch.no_grad()
def run(stage,board,label):
    m=stage.split('0')[0]
    enc=Encoder(m,label)
    winner=obj('LOCK.json')['winner']
    params={seed:chosen(m,seed) for seed in SEEDS}
    prose_text=prose_list()
    shared={s:[] for s in SEEDS}
    for i in range(0,len(prose_text),96):
        texts=prose_text[i:i+96]
        ids,ix,meta,extent=[cuda(a) for a in prep(texts,enc.encode(texts))]
        x=enc.embed(ids,ix)
        for seed,(pick,ptr,gate,_) in params.items():
            z=gate(x,meta[:,:,2]>0)
            ev=torch.cat((decode_heads(ptr,x,meta,extent),gate_decision(z,pick['mix'])[:,None]),1)
            shared[seed].extend(ev.tolist())
    print('prose',len(prose_text))
    for seed in SEEDS:
        base=root(m,seed)
        for part in ('id','ood'):
            texts=[r[-1] for r in samples(seed,part)]
            ev,mix,single=classify_bank(enc,params[seed],texts)
            dump(base+'.'+part+'.json',dict(events=ev,mix=mix,single=single,lens=[len(e.ids) for e in enc.encode(texts)]))
        ss=textbank(m,seed)
        check(ss[:len(prose_text)]==prose_text,'order')
        ev=shared[seed]+classify_bank(enc,params[seed],ss[len(prose_text):])[0]
        lengths={s:len(e.ids) for s,e in zip(ss,enc.encode(ss),strict=True)}
        events=np.array(ev,dtype='<i8')
        events.tofile(base+'.events')
        dump(base+'.lengths.json',lengths)
        print(seed,'classified',len(ss))
        if m in ('smol',winner):
            store(base+'.trials.gz',trials(tasks(m,seed),events,{s:i for i,s in enumerate(ss)},lengths))
            print(seed,'grid done')
    enc.finish()
    del params,enc.net,enc,x,z,ev,meta,extent,ix,ids
