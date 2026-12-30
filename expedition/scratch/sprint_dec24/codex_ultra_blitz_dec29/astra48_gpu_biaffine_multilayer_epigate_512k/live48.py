from core48 import *
from causes48 import *
from pressure48 import pressure
def byte_run(enc,params,state,ss):
    def received():
        for s in ss:yield from b' '+s.encode('ascii')
    clauses=(s for j,s in boundaries(received()))
    out=[]
    while True:
        group=list(itertools.islice(clauses,96))
        if not group:break
        events=infer(enc,params,group)
        actions=scan(state,events[None])
        out.extend([ev,op] for ev,op in zip(events.tolist(),actions[0].tolist(),strict=True))
    check(len(out)==len(ss),'trigger')
    return out
def direct(enc,params):
    seed=SEEDS[0];lens=obj(root(enc.kind,seed)+'.lengths.json');by=partitions(lens)
    for t in LENGTHS[-2:]:
        tr=trial(seed,t,3)
        parts=list(episodes(tr,lens,by))
        idx=0;count=0
        while count<t-224:
            count+=lens[parts[0][1][idx]];idx+=1
        check(count==t-224,'fork')
        state=empty(1)
        prefix=byte_run(enc,params,state,parts[0][1][:idx])
        for b,seq,n in parts:
            check(seq[:idx]==parts[0][1][:idx],'branch')
            end=state.clone()
            tail=byte_run(enc,params,end,seq[idx:])
            yield [t,b,encoded_identity(seq,lens)[1],prefix+tail,end.cpu().numpy().tobytes().hex()]
        print('live',t,idx)
def cuts(enc,seed):
    params=chosen(enc.kind,seed)
    sequences=[]
    for left,a,b in counterfactuals(seed):
        for side in [a,b]:
            parts=list(boundaries(left+side))
            sequences.append(([s for j,s in parts],sum(j<len(left) for j,s in parts)))
    texts=[s for ss,n in sequences for s in ss]
    result=[]
    for i in range(0,len(texts),96):
        group=texts[i:i+96]
        ev,z,_=infer(enc,params,group+[group[-1]]*(96-len(group)),fixed=True,save=True)
        result.extend(zip(ev[:len(group)].tolist(),z[:len(group)].tolist()))
    offset=0
    for ss,n in sequences:
        ev,z=zip(*result[offset:offset+len(ss)]);offset+=len(ss)
        t=empty(1);events=cuda(ev)[None]
        ops=scan(t,events[:,:n])[0].tolist()
        prior=t.cpu().numpy().tobytes().hex()
        ops+=scan(t,events[:,n:])[0].tolist()
        yield [seed,sha(' '.join(ss).encode()),n,ev,z,ops,prior,t.cpu().numpy().tobytes().hex()]
@torch.no_grad()
def run(stage,board,label):
    enc=Encoder(obj('LOCK.json')['winner'],label)
    store('raw/cuts.gz',chain.from_iterable(cuts(enc,s) for s in SEEDS))
    stress=[]
    events=cuda([pressure(i) for i in range(32)])
    for mode in range(3):
        state=empty(32);ops=scan(state,events,mode)
        stress.append([ops.cpu().tolist(),state.cpu().numpy().tobytes().hex()])
    store('raw/pressure.gz',stress)
    store('raw/live.gz',direct(enc,chosen(enc.kind,SEEDS[0])))
    enc.finish()
    del enc.net,enc,state,ops,events
