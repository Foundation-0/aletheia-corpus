from core47 import *
from workload47 import stream
def prompt(texts,es,n,tok):
    out=[];rem=n
    for s,e in itertools.cycle(zip(texts,es)):
        ids=e.ids
        if rem<len(ids):
            # Incomplete final clause is encoded for latency but never committed.
            out.append((s,e,False,rem))
            break
        out.append((s,e,True,len(ids)))
        rem-=len(ids)
        if not rem:break
    return out
def windows(rows):
    # Rolling 256-token buffer with stride 128, returning only the new half after warmup.
    ids=[x for _,e,_,k in rows for x in e.ids[:k]]
    return [np.array([ids[i:i+256] for i in range(start,min(start+128*64,len(ids)-255),128)],dtype='int64') for start in range(0,len(ids)-255,128*64)]
def batches(rows):
    groups=[]
    for i in range(0,len(rows),96):
        group=rows[i:i+96];ss,es,_,lens=zip(*group)
        data=prep(ss,es)
        if not group[-1][2]:
            data[0][-1,lens[-1]:]=0
            data[1][-1]=lens[-1]
        groups.append((data,len(group)-(not group[-1][2])))
    return groups
def evaluate(enc,chunks,params,rolling,mode):
    if mode=='ROLL':
        for x in rolling:
            h=enc.net(input_ids=cuda(x),use_cache=False).last_hidden_state
        return int(h.shape[0])
    state=empty(1) if params else None
    for data,count in chunks:
        if params:
            ev=classify(enc,params,tuple(cuda(a) for a in data),full=True)
            if count:scan(state,ev[:count][None])
        else:
            ids=cuda(data[0])
            for j,h in enc.layers(ids):pass
            enc.net.norm(h)
            del h,ids
    return state
@torch.inference_mode()
def run(stage,board,label):
    enc=Encoder('smol',label)
    texts,es=stream(enc)
    rows=[]
    for j,n in enumerate([4096,16384,32768,65536,131072,262144]):
        items=prompt(texts,es,n,enc.tok)
        groups=batches(items)
        roll=windows(items)
        tok=[x for _,e,_,k in items for x in e.ids[:k]]
        check(len(tok)==n,'token length')
        pin=sha(np.asarray(tok,dtype='<i8').tobytes())
        modes=['LOCAL','GATE'] if j%2==0 else ['GATE','LOCAL']
        for mode in modes+['ROLL']:
            name=f'{mode}_{n}'
            gc.collect();torch.cuda.empty_cache()
            params=chosen('smol',SEEDS[0]) if mode=='GATE' else None
            evaluate(enc,groups[:1],params,roll[:1],mode)
            torch.cuda.synchronize();torch.cuda.reset_peak_memory_stats()
            result=board.measure(name,n,lambda:evaluate(enc,groups,params,roll,mode),lambda:None)
            row=dict(n=n,key=name,mode=mode,clauses=sum(c for data,c in groups),padded=sum(a.size for a in roll) if mode=='ROLL' else sum(d[0].size for d,c in groups),
                allocated=torch.cuda.max_memory_allocated(),reserved=torch.cuda.max_memory_reserved(),pin=pin,
                result=sha(result.cpu().numpy().tobytes()) if mode=='GATE' else '')
            rows.append(row);dump('raw/bounded.json',rows)
            print(mode,n,row['allocated']//1048576,'MiB',len(board.spans[name]['intervals']),'runs')
            del result,params
    enc.finish()
