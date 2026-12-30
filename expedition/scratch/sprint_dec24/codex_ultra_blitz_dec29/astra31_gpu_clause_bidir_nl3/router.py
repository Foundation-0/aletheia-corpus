"""Role and action heads over completed words. All lexical inputs are frozen activations."""
import torch
from torch import nn
from torch.nn import functional as F

MODES=('bidir','window','isolated','combined','bare')


def centered(net):
    e=net.emb.weight.detach()
    return e-e.mean(0)


def detrend(h):
    slow=F.avg_pool1d(F.pad(h.float().transpose(1,2),(7,0)),8,1)
    return h.float()-slow.transpose(1,2)


class Router(nn.Module):
    def __init__(self,mode):
        super().__init__()
        if mode not in MODES:
            raise ValueError(mode)
        self.mode=mode
        self.local=mode in ('window','isolated')
        width=24 if self.local else 32
        self.W_mem=nn.Linear(512 if mode=='combined' else 256,width,bias=False)
        self.norm=nn.LayerNorm(width)
        if self.local:
            self.pointer=nn.Sequential(nn.Linear(72,128),nn.SiLU(),nn.Linear(128,6))
        else:
            # A zero padded suffix is neutral for the reverse recurrence, including at train time.
            self.gru=nn.GRU(32,32,batch_first=True,bidirectional=True,bias=False)
            self.pointer=nn.Linear(64,6)
        self.event=nn.Sequential(nn.Linear(9,32),nn.SiLU(),nn.Linear(32,3))

    def project(self,u,v):
        if self.mode=='bare':
            return self.W_mem(u)
        if self.mode=='combined':
            return self.W_mem(torch.cat((u,v),-1))
        return self.W_mem(v)

    def tag(self,z):
        if not self.local:
            return self.pointer(self.gru(z)[0])
        left=F.pad(z[...,:-1,:],(0,0,1,0))
        right=F.pad(z[...,1:,:],(0,0,0,1))
        if self.mode=='isolated':
            left,right=torch.zeros_like(z),torch.zeros_like(z)
        return self.pointer(torch.cat((left,z,right),-1))

    def decide(self,logits,lengths,end):
        tags=logits.argmax(-1)*(lengths>0)
        entity=(tags==1)|(tags==2)
        margins=logits[...,1]-logits[...,2]
        hi=torch.where(entity,margins,-torch.inf).amax(-1,keepdim=True)
        lo=torch.where(entity,margins,torch.inf).amin(-1,keepdim=True)
        pair=(entity.sum(-1,keepdim=True)==2)&entity
        roles=(margins==hi).long()+2*(margins==lo).long()
        tags=torch.where(pair,roles*(hi>lo),tags)
        features=torch.stack([(tags==i).sum(-1) for i in range(1,6)]+
                             [end==c for c in (46,33,63,10)],-1)
        action=self.event(features.float()).argmax(-1)
        return tags,action

    def detect(self,z,lengths,end):
        return self.decide(self.tag(z),lengths,end)
