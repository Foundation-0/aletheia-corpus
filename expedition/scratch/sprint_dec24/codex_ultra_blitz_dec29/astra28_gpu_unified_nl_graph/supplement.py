"""Re-evaluate only corrected rows, retaining the original batch shapes and peers."""
import numpy as np
import torch
from inference import corpus,load,tensor,parse
from models import sdpa_kernel,SDPBackend
from router import MODES
from retrieval import rollout,CONDITIONS
import prose
import memory
import repair


@torch.no_grad()
def run(name,plan,board):
    seed=int(name[1:])
    pool=prose.pool(corpus(plan)['test'])
    sources={}
    nets={}
    for arm in 'AC':
        nets[arm],heads,sources[arm]=load(seed,arm,plan,MODES if arm=='C' else [])
    patch={}
    with sdpa_kernel(SDPBackend.FLASH_ATTENTION),torch.autocast('cuda',dtype=torch.bfloat16):
        for (k,t,s),i in repair.AFFECTED.items():
            if k!=seed:
                continue
            d=dict(plan['distances'])[t]
            data=repair.corrected(seed,t,d,s,pool)
            base=i//16*16
            m=i%16
            batch=data[base:base+16]
            ids=tensor(np.frombuffer(b''.join(x for x,_ in batch),'u1').reshape(16,t).copy())
            row=batch[m][1]
            a,c=nets['A'],nets['C']
            kv=a.allocate(16,t+7)
            row['out']={'A':rollout(a,kv,a(ids,kv),t,['']*16)[m]}
            del kv
            ring=c.allocate(16,t+7)
            h=c(ids,ring)
            events=parse(c,heads,ids,h)
            row['events']={mode:events[mode][m] for mode in MODES}
            row['rng']=seed*10**6+t*100+prose.SUITES.index(s)*1000+i
            row['copy']={}
            spans=[]
            for mode in CONDITIONS:
                for j in range(16):
                    ev=events.get(mode,events['both'])[j] if mode!='C' else []
                    _,reads=memory.replay(ev,first=mode=='first',
                        shuffle=row['rng']-m+j if mode=='shuffle' else None)
                    spans.append(reads.get(t-1,''))
                    if j==m:
                        row['copy'][mode]=spans[-1]
            pred=rollout(c,ring,h,t,spans)
            for j,mode in enumerate(CONDITIONS):
                row['out'][mode]=pred[j*16+m]
            patch[f'{t}/{s}/{i}']=row
    return dict(seed=seed,patch=patch,sources=sources)
