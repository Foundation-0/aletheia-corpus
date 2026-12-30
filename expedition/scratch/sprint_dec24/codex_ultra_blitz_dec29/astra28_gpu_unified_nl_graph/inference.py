"""Bulk causal inference and model transport shared by the evaluation workers."""
import gc
import hashlib
import json
from pathlib import Path

import numpy as np
import torch
from models import Model,digest,require,dataset
import memory
from router import Router,centered,detrend
import stimuli


def release():
    gc.collect()
    torch.cuda.synchronize()
    torch.cuda.empty_cache()


def load(seed,arm,plan,modes=()):
    info=json.loads(Path(f'raw/J{seed}.json').read_text())['arms'][arm]
    path=Path(f'weights/{arm}{seed}.npz')
    require(hashlib.sha256(path.read_bytes()).hexdigest()==info['file'],'transport')
    net=Model(arm,plan['banks'])
    routers={m:Router(m) for m in modes}
    with np.load(path) as weights,torch.no_grad():
        for k,v in net.named_parameters():
            v.copy_(torch.from_numpy(weights[k]))
        for mode,r in routers.items():
            for k,v in r.named_parameters():
                v.copy_(torch.from_numpy(weights[mode+'/'+k]))
            require(digest(r)==info['routers'][mode]['final'],'router digest')
            r.cuda().eval()
    require(digest(net)==info['final'],'core digest')
    return net.cuda().eval(),routers,dict(core=info['final'],heads={k:digest(r) for k,r in routers.items()})


def corpus(plan):
    data=dataset(plan)
    require({k:stimuli.pin(v) for k,v in data.items()}==plan['expected_corpus']['corpus'],'pin')
    return data


def tensor(a):
    return torch.as_tensor(a,dtype=torch.long,device='cuda')


def word_locations(raw):
    letter=((raw>=65)&(raw<=90))|((raw>=97)&(raw<=122))
    delim=~letter
    t=np.arange(raw.shape[1])
    starts=np.maximum.accumulate(np.where(delim,t+1,0),axis=1)
    lengths=np.zeros_like(starts)
    lengths[:,1:]=np.where(delim[:,1:],t[1:]-starts[:,:-1],0)
    lengths[lengths>7]=0
    i,j=np.nonzero(lengths)
    return lengths,i,j


def actions(router,raw,tags,lens):
    # A word's tag lives at its first following delimiter. The clause includes
    # the current delimiter and excludes all bytes at the preceding boundary.
    boundaries=np.isin(raw,list(memory.ENDS))
    features=[]
    candidates=[]
    tail=[]
    for i,row in enumerate(raw):
        text=row.tobytes()
        last=0
        nz=np.flatnonzero(tags[i])
        loc=0
        for j in np.flatnonzero(boundaries[i]).tolist():
            left=max(last,j+1-memory.WINDOW)
            ents=[]
            rel=[]
            while loc<len(nz) and nz[loc]<=j:
                k=int(nz[loc])
                loc+=1
                a=k-int(lens[i,k])
                if a<left:
                    continue
                tag=int(tags[i,k])
                if tag==1:
                    ents.append(text[a:k].decode('ascii'))
                else:
                    rel.append(tag-2)
            candidates.append((i,j,ents,rel))
            features.append([len(ents),len(rel),int(text[j]==63)])
            last=j+1
        tail.append(last)
    events=[[] for _ in raw]
    if features:
        with torch.autocast('cuda',enabled=False):
            pred=router.event(torch.tensor(features,dtype=torch.float32,device='cuda')).argmax(1).tolist()
        for (i,j,ents,rel),y in zip(candidates,pred):
            if y==1 and len(ents)==2 and len(rel)==1:
                events[i].append([j,ents[0],rel,ents[1]])
            if y==2 and len(ents)==1 and 1<=len(rel)<=3:
                events[i].append([j,ents[0],rel[::-1],''])
    return events,tail


def parse(net,heads,ids,h,keep=False):
    raw=ids.byte().cpu().numpy()
    lens,i,j=word_locations(raw)
    start=tensor(i*raw.shape[1]+j-lens[i,j])
    width=tensor(lens[i,j])
    off=torch.arange(7,device='cuda')
    loc=(start[:,None]+off).clamp_max(ids.numel()-1)
    mask=(off<width[:,None]).unsqueeze(-1)
    results={}
    with torch.autocast('cuda',enabled=False):
        u=centered(net)[ids]
        v=detrend(h)
        for mode,r in heads.items():
            z=r.project(u,v)
            tags=np.zeros(raw.shape,'u1')
            if len(start):
                pred=r.tag(z.reshape(-1,16)[loc]*mask).argmax(-1)
                tags[i,j]=pred.byte().cpu().numpy()
            events,tail=actions(r,raw,tags,lens)
            results[mode]=events
            if keep:
                return events,(tags,lens,tail,z[:,-7:].contiguous(),h[:,-7:].contiguous())
    return results


def inject(logits,reads):
    scores=logits.float().clone()
    for i,d in enumerate(reads):
        for j,v in memory.patches(d,scores.shape[1]).items():
            scores[i,j].zero_()
            scores[i,j,v]=32.
    return scores
