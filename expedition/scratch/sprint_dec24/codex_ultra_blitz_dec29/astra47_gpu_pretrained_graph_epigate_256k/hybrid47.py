from core47 import *
from streams47 import *
from legacy47 import store
def trials(seed,ev,idx,lengths):
    by=partitions(lengths)
    for tr in cases(seed):
        batches=list(episodes(tr,lengths,by))
        for b,seq,n in batches:
            # Bounded upload of the learned events. Never construct a GPU sequence-length tape.
            state=empty(3);pre=None
            ids=[idx[s] for s in seq]
            stop=len(seq)-n-1
            for i in range(0,stop,256):
                group=cuda(ev[ids[i:min(stop,i+256)]])[None]
                for mode in range(3):scan(state[mode:mode+1],group,mode)
            pre=state.cpu().numpy()
            tail=cuda(ev[ids[stop:]])[None]
            actions=[scan(state[mode:mode+1],tail,mode).cpu().tolist()[0] for mode in range(3)]
            size,pin=encoded_identity(seq,lengths)
            check(size==tr['t'],'length')
            yield [size,tr['i'],b,pin,len(seq),pre.tobytes().hex(),state.cpu().numpy().tobytes().hex(),actions]
@torch.no_grad()
def run(stage,board,label):
    enc=Encoder('smol',label)
    for seed in SEEDS:
        params=chosen('smol',seed)
        ss=corpus(seed);idx={s:i for i,s in enumerate(ss)}
        lengths=obj(f'raw/streams{seed}.json')
        check(lengths=={s:len(e.ids) for s,e in zip(ss,enc.encode(ss))},'length pin')
        ev=np.concatenate([e.cpu().numpy() for e in chunks(enc,params,ss)])
        ev.tofile(f'raw/streams{seed}.events')
        print(seed,len(ev),np.count_nonzero(ev[:,0]),'emissions')
        store(f'raw/trials{seed}.gz',trials(seed,ev,idx,lengths))
        print(seed,'complete')
    enc.finish()
