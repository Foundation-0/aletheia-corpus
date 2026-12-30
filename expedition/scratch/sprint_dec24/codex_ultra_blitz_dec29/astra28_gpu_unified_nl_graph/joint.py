"""One final core per arm. No evaluation callbacks during training."""
import gc
import hashlib
import random
import re
from pathlib import Path

import numpy as np
import torch
from torch.nn import functional as F

from models import dataset, digest, require, sdpa_kernel, SDPBackend
import prose
import stimuli
import router
from training import fit,update


def inputs(seed,plan):
    raw=dataset(plan)['train']
    require(stimuli.pin(raw)==plan['expected_corpus']['corpus']['train'],'corpus')
    require(not re.search(rb'(?i)(?<![a-z])(?:'+b'|'.join(x.encode() for x in prose.TEST)+rb')(?![a-z])',raw),'name overlap')
    steps=plan['joint_steps']
    rng=np.random.default_rng(seed+10000)
    a=rng.integers(32,size=(steps*32,1))
    stride=1+2*rng.integers(8,size=a.shape)
    phase=((a+stride*np.arange(129))%32).astype('u1')
    rng=random.Random(seed+3000)
    starts=[rng.randrange(len(raw)-256) for _ in range(steps*16)]
    wiki=np.frombuffer(bytearray().join(raw[i:i+257] for i in starts),'u1').reshape(-1,257)
    rng=random.Random(seed+7000)
    episodes=[prose.short(rng) for _ in range(steps*8)]
    nl=np.frombuffer(bytearray().join(s.encode().ljust(257) for s in episodes),'u1').reshape(-1,257)
    n=np.array([len(s)-1 for s in episodes])
    data=dict(wiki=wiki,phase=phase,nl=nl,length=n)
    return data,episodes


def save(seed,arm,net,heads):
    arr={k:v.detach().cpu().numpy() for k,v in net.named_parameters()}
    for mode,r in heads.items():
        arr.update({mode+'/'+k:v.detach().cpu().numpy() for k,v in r.named_parameters()})
    path=Path(f'weights/{arm}{seed}.npz')
    np.savez(path,**arr)
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(name,plan,board):
    seed=int(name[1:])
    data,episodes=inputs(seed,plan)
    steps=plan['joint_steps']
    rows={k:torch.from_numpy(v).long().cuda().chunk(steps) for k,v in data.items()}
    mask=torch.arange(256,device='cuda')
    def updates(net,opt,n):
        losses=[]
        for i in range(n):
            opt.zero_grad(set_to_none=True)
            w,p,e,length=[rows[k][i] for k in ('wiki','phase','nl','length')]
            with torch.autocast('cuda',dtype=torch.bfloat16):
                x=torch.cat([w,e])
                ce=F.cross_entropy(net.head(net(x[:,:-1])).float().flatten(0,1),
                                   x[:,1:].flatten(),reduction='none').view(-1,256)
                phase=F.cross_entropy(net.head(net(p[:,:-1])).float().flatten(0,1),p[:,1:].flatten())
                keep=mask<length[:,None]
                loss=ce[:16].mean()+phase+.25*(ce[16:]*keep).sum()/keep.sum()
            losses.append(update(net,opt,loss))
        return torch.stack(losses)
    out={}
    with sdpa_kernel(SDPBackend.FLASH_ATTENTION):
        for arm in ['ACR','CRA','RAC'][plan['seeds'].index(seed)]:
            print('joint',seed,arm)
            net,info=fit(seed,arm,plan,board,16*256+32*128+8*256,steps,updates)
            heads={}
            if arm=='C':
                ids=torch.from_numpy(data['nl'][:,:-1]).long().cuda()
                heads,info['routers']=router.learn(net,seed,episodes,ids,board)
                require(digest(net)==info['final'],'frozen weights')
                del ids
            info['file']=save(seed,arm,net,heads)
            out[arm]=info
            del net,heads
            gc.collect()
            torch.cuda.empty_cache()
    return dict(seed=seed,arms=out,data={k:stimuli.pin(v) for k,v in data.items()},
                valid_tokens=int(data['length'].sum())+steps*8192,
                max_episode=max(map(len,episodes)))
