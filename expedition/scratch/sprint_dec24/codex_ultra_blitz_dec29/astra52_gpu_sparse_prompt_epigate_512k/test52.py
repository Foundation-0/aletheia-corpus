from core52 import *
from fixtures48 import *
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
    for seed in SEEDS:
        p=chosen(m,seed,True)
        base=root(m,seed)
        for part in ('id','ood'):
            ss=[r[-1] for r in samples(seed,part)]
            result=infer(enc,p,ss,m=='instruct',True)
            dump(base+'.'+part+'.json',result)
            print(m,seed,part,len(ss))
        if m!='instruct':continue
        ss=textbank(m,seed)
        ev=[];lengths={};details=[]
        for start in range(0,len(ss),WINDOW):
            group=ss[start:start+WINDOW]
            z=infer(enc,p,group,True)
            ev.extend(z['events'])
            lengths.update(zip(group,z['lens'],strict=True))
            details.extend([start+i,z['ptr'][i],z['mix'][i],pr,d] for i,pr,d in z['scores'])
        dump(base+'.sparse.json',details)
        events=np.array(ev,dtype='<i8')
        events.tofile(base+'.events')
        dump(base+'.lengths.json',lengths)
        print(seed,'classified',len(ss),'proposed',len(details))
        store(base+'.trials.gz',trials(tasks(m,seed),events,{s:i for i,s in enumerate(ss)},lengths))
        print(seed,'grid done')
    enc.finish()
    del p,enc.net,enc
