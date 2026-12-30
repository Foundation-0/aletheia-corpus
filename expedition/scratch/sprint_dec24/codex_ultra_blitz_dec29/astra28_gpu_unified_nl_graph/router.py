"""Supervised, local word pointers. No vocabulary or template lookups at inference."""
import re
import numpy as np
import torch
from torch import nn
from torch.nn import functional as F

import prose
from models import digest, require

MODES=('both','bare','equilibrium')


def centered(net):
    e=net.emb.weight.detach()
    return e-e.mean(0)


def detrend(h):
    # The average at position t only uses positions t-7..t.
    slow=F.avg_pool1d(F.pad(h.float().transpose(1,2),(7,0)),8,1)
    return h.float()-slow.transpose(1,2)


class Router(nn.Module):
    def __init__(self,mode):
        super().__init__()
        self.mode=mode
        self.W_mem=nn.Linear(512 if mode=='both' else 256,16,bias=False)
        self.pointer=nn.Sequential(nn.Linear(112,64),nn.SiLU(),nn.Linear(64,5))
        self.event=nn.Sequential(nn.Linear(3,32),nn.SiLU(),nn.Linear(32,3))

    def project(self,u,v):
        x=torch.cat((u,v),-1) if self.mode=='both' else u if self.mode=='bare' else v
        return self.W_mem(x)

    def tag(self,z):
        # Leading letter has its own position even for variable-length spans.
        return self.pointer(torch.cat((4*z[...,0,:],z[...,1:,:].flatten(-2)),-1))


def supervision(episodes):
    words=[]
    clauses=[]
    for i,s in enumerate(episodes):
        for clause in re.finditer(r'[^.?!]+[.?!]',s):
            ne=nr=0
            for m in re.finditer('[a-zA-Z]+',clause.group()):
                w=m.group()
                tag=1 if w in prose.TRAIN else 2+prose.REL.index(w) if w in prose.REL else 0
                if len(w)<=7:
                    words.append([i*256+clause.start()+m.start(),len(w),tag])
                ne+=int(tag==1)
                nr+=int(tag>=2)
            q=int(clause.group().endswith('?'))
            y=2 if q and ne==1 and nr else 1 if ne==2 and nr==1 else 0
            clauses.append([ne,nr,q,y])
    return torch.tensor(words,device='cuda'),torch.tensor(clauses,device='cuda')


@torch.no_grad()
def cache_features(net,ids):
    v=torch.empty(*ids.shape,256,device='cuda')
    with torch.autocast('cuda',dtype=torch.bfloat16):
        for i in range(0,len(ids),32):
            v[i:i+32]=detrend(net(ids[i:i+32]))
    return v.flatten(0,1)


def learn(net,seed,episodes,ids,board):
    words,clauses=supervision(episodes)
    v=cache_features(net,ids)
    u=centered(net)
    off=torch.arange(7,device='cuda')
    out={}
    heads={}
    for mode in MODES:
        torch.manual_seed(seed+9000)
        router=Router(mode).cuda()
        params=sum(p.numel() for p in router.parameters())
        require(params<.03*2240256,'head size')
        wd=.01*256/router.W_mem.in_features
        opt=torch.optim.AdamW([dict(params=router.W_mem.parameters(),weight_decay=wd),
                               dict(params=router.pointer.parameters()),dict(params=router.event.parameters())],
                               lr=.003,fused=True)
        gen=torch.Generator(device='cuda').manual_seed(seed+301)
        draws=torch.randint(len(words),(512,1024),generator=gen,device='cuda')
        events=torch.randint(len(clauses),(512,256),generator=gen,device='cuda')
        # Number of supervised word bytes, including repeats, excluding padding.
        nt=int(words[:,1][draws].sum())
        def updates():
            losses=[]
            for a,b in zip(draws,events):
                opt.zero_grad(set_to_none=True)
                start,n,y=words[a].unbind(-1)
                loc=(start[:,None]+off).clamp_max(len(v)-1)
                z=router.project(u[ids.flatten()[loc]],v[loc])
                pred=router.tag(z*(off<n[:,None]).unsqueeze(-1))
                c=clauses[b]
                act=router.event(c[:,:3].float())
                loss=F.cross_entropy(pred,y)+F.cross_entropy(act,c[:,3])
                loss.backward()
                opt.step()
                losses.append(loss.detach())
            return torch.stack(losses)
        torch.cuda.synchronize()
        torch.cuda.reset_peak_memory_stats()
        losses=board.measure(mode,nt,updates)
        out[mode]=dict(losses=losses.tolist(),peak=torch.cuda.max_memory_allocated(),
                       final=digest(router),params=params,wd_q=wd,words=len(words),clauses=len(clauses),
                       tokens=nt)
        heads[mode]=router.eval()
        print(mode,params,out[mode]['losses'][-1])
    return heads,out
