"""CUDA-graphed greedy generation. All state mutations and routing run on device."""
import random
import numpy as np
import torch
from models import sdpa_kernel,SDPBackend,require
import memory
import prose
import stimuli
from inference import load,tensor,parse,corpus,release
from online import Online


def prompts(seed,plan):
    pool=prose.pool(corpus(plan)['test'])
    streams=[prose.generate(seed,8192,8000,s,pool,16) for s in prose.SUITES]
    return np.vstack([np.frombuffer(x,'u1') for rows in zip(*streams) for x,_ in rows])


def check_online(net,router,seed):
    # Test held-out writes, overwrites and queries at arbitrary alignments.
    rng=random.Random(seed)
    rows=[]
    for i in range(16):
        a,b,c=rng.sample(prose.TEST,3)
        r=i%3
        old=prose.fact(rng,1,a,r,b,i%2==0)
        new=prose.fact(rng,1,a,r,c,i%2==1)
        q=prose.query(rng,1,a,[r])
        text=(' '+old+' '+new+' '+q+' '+c+'.').rjust(224)
        rows.append(list(text.encode()))
    ids=tensor(rows)
    h=net(ids)
    ev=parse(net,{'combined':router},ids,h)['combined']
    expected=np.zeros((2,len(rows),224),'i8')
    for i,events in enumerate(ev):
        for j,x,rr,y in events:
            expected[1,i,j]=1 if y else 2
        for j,v in memory.patches(memory.replay(events)[1],224).items():
            expected[0,i,j]=v
    start=64
    online=Online(net,router)
    online.prime(net,ids[:,:start],h[:,:start])
    online.finish()
    outputs=[]
    for i in range(start,224):
        _,byte,event=online.step(ids[:,i:i+1],h[:,i:i+1],h[:,i:i+1])
        outputs.append(torch.cat((byte,event),1))
    actual=torch.stack(outputs,2).transpose(0,1).cpu().numpy()
    return dict(mismatches=int((actual!=expected[:,:,start:]).sum()),steps=actual.shape[-1],
                writes=int((actual[1]==1).sum()),queries=int((actual[1]==2).sum()),
                copies=int((actual[0]>0).sum()),pin=stimuli.pin(actual))


def measure(arm,b,net,heads,test,board):
    ids=tensor(test[:b])
    cache=net.allocate(b,8223)
    g=Online(net,heads['combined']) if heads else None
    for i in range(0,b,4):
        part=[tuple(z[:,i:i+4] if z.ndim==5 else z[i:i+4] for z in layer) for layer in cache]
        prefix=ids[i:i+4,:-1]
        h=net(prefix,part)
        if g:
            g.prime(net,prefix,h)
        del h
    if g:
        g.finish()
    buffers=[z for layer in cache for z in layer]
    aux=g.state if g else []
    resettable=[z for z in buffers if z.ndim==3]+aux
    snap=[z.clone() for z in resettable]
    def reset():
        for z,initial in zip(resettable,snap):
            z.copy_(initial)
    def block():
        x=ids[:,-1:]
        stream=[]
        copies=[]
        for pos in range(8191,8223):
            h=net(x,cache,pos)
            scores=net.head(h)
            if g:
                scores,byte,_=g.step(x,h,scores)
                copies.append(byte)
            x=scores.argmax(-1)
            stream.append(x)
        return torch.cat(stream+copies,1)
    eager=block().byte().cpu().numpy()
    reset()
    graph=torch.cuda.CUDAGraph()
    torch.cuda.synchronize()
    torch.cuda.reset_peak_memory_stats()
    with torch.cuda.graph(graph,stream=torch.cuda.current_stream()):
        tokens=block()
    reset()
    graph.replay()
    torch.cuda.synchronize()
    warm=tokens.byte().cpu().numpy()
    board.measure(f'{arm}/{b}',b*32,graph.replay,reset)
    peak=torch.cuda.max_memory_allocated()
    last=tokens.byte().cpu().numpy()
    require(np.array_equal(warm,eager) and np.array_equal(last,eager),'graph divergence')
    return dict(batch=b,arm=arm,peak=peak,reserved=torch.cuda.max_memory_reserved(),
                cache=sum(z.nbytes for z in buffers),aux=sum(z.nbytes for z in aux),
                stream=last.tobytes().hex(),eager=stimuli.pin(eager),warm=stimuli.pin(warm),
                prefix=stimuli.pin(test[:b]))


@torch.no_grad()
def run(name,plan,board):
    seed=int(name[1:])
    test=prompts(seed,plan)
    cells=[]
    sources={}
    s=torch.cuda.Stream()
    s.wait_stream(torch.cuda.current_stream())
    with torch.cuda.stream(s),sdpa_kernel(SDPBackend.FLASH_ATTENTION):
        net,heads,_=load(seed,'C',plan,['combined'])
        with torch.autocast('cuda',dtype=torch.bfloat16):
            checks=board.measure('online',16*160,lambda:check_online(net,heads['combined'],seed))
        print('online',checks,flush=True)
        del net,heads
        release()
        for i,b in enumerate(plan['batches']):
            order=['A','C','C+G-NL2']
            j=(i+plan['seeds'].index(seed))%3
            for arm in order[j:]+order[:j]:
                net,heads,sources[arm]=load(seed,arm[0],plan,['combined'] if arm=='C+G-NL2' else [])
                try:
                    with torch.autocast('cuda',dtype=torch.bfloat16):
                        info=measure(arm,b,net,heads,test,board)
                except torch.cuda.OutOfMemoryError as exc:
                    info=dict(arm=arm,batch=b,oom=str(exc).split('.')[0])
                cells.append(info)
                print(arm,b,info.get('peak',info.get('oom')),flush=True)
                del net,heads
                release()
    return dict(seed=seed,sources=sources,checks=checks,cells=cells)
