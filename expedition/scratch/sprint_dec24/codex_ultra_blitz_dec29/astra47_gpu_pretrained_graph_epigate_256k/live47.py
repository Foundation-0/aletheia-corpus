from core47 import *
from streams47 import *
from pressure47 import pressure
from legacy47 import store
def stream_branch(enc,params,state,ss):
    def received():
        for s in ss:yield from b' '+s.encode('ascii')
    clauses=(s for j,s in boundaries(received()))
    out=[]
    while True:
        group=list(itertools.islice(clauses,96))
        if not group:break
        events=next(chunks(enc,params,group,width=96))
        actions=scan(state,events[None])
        out.extend([ev,op] for ev,op in zip(events.cpu().tolist(),actions[0].cpu().tolist(),strict=True))
    check(len(out)==len(ss),'trigger')
    return out
def direct(enc,params):
    seed=SEEDS[0];lens=obj(f'raw/streams{seed}.json');by=partitions(lens)
    for t in LENGTHS:
        tr=trial(seed,t,3)
        parts=list(episodes(tr,lens,by))
        idx=0;count=0
        while count<t-224:
            count+=lens[parts[0][1][idx]];idx+=1
        check(count==t-224,'fork')
        state=empty(1)
        prefix=stream_branch(enc,params,state,parts[0][1][:idx])
        for b,seq,n in parts:
            check(seq[:idx]==parts[0][1][:idx],'branch')
            end=state.clone()
            tail=stream_branch(enc,params,end,seq[idx:])
            yield [t,b,encoded_identity(seq,lens)[1],prefix+tail,end.cpu().numpy().tobytes().hex()]
        print('live',t,idx)
@torch.no_grad()
def run(stage,board,label):
    enc=Encoder('smol',label);params=chosen('smol',SEEDS[0])
    store('raw/live.gz',direct(enc,params))
    stress=[]
    events=cuda([pressure(i) for i in range(32)])
    for mode in range(3):
        state=empty(32);ops=scan(state,events,mode)
        stress.append([ops.cpu().tolist(),state.cpu().numpy().tobytes().hex()])
    store('raw/pressure.gz',stress)
    enc.finish()
