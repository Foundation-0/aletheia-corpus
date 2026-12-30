"""External six-way contextual role network. Input contains only frozen activations."""
import torch
from torch import nn
from torch.nn import functional as F

MODES=('combined','isolated','bare','equilibrium')


def centered(net):
    e=net.emb.weight.detach()
    return e-e.mean(0)


def detrend(h):
    slow=F.avg_pool1d(F.pad(h.float().transpose(1,2),(7,0)),8,1)
    return h.float()-slow.transpose(1,2)


class Router(nn.Module):
    def __init__(self,mode):
        super().__init__()
        self.mode=mode
        self.W_mem=nn.Linear(256 if mode in ('bare','equilibrium') else 512,24,bias=False)
        self.norm=nn.LayerNorm(24)
        self.pointer=nn.Sequential(nn.Linear(72,128),nn.SiLU(),nn.Linear(128,6))
        self.event=nn.Sequential(nn.Linear(9,32),nn.SiLU(),nn.Linear(32,3))

    def project(self,u,v):
        x=u if self.mode=='bare' else v if self.mode=='equilibrium' else torch.cat((u,v),-1)
        return self.W_mem(x)

    def tag(self,z):
        # The penultimate axis is one complete clause. Keep the same capacity for isolation.
        left=F.pad(z[...,:-1,:],(0,0,1,0))
        right=F.pad(z[...,1:,:],(0,0,0,1))
        if self.mode=='isolated':
            left,right=torch.zeros_like(z),torch.zeros_like(z)
        return self.pointer(torch.cat((left,z,right),-1))

    def detect(self,z,lengths,end):
        logits=self.tag(z)
        tags=logits.argmax(-1)*(lengths>0)
        entity=(tags==1)|(tags==2)
        # Constrained decoding on the two predicted entity positions. Only neural
        # subject-vs-object log odds determine orientation, never the token order.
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
