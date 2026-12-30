"""Role and action heads over completed words. All lexical inputs are frozen activations."""
import torch
from torch import nn
from torch.nn import functional as F

MODES=('nl4','window','matched','isolated','combined','bare')


def centered(net):
    e=net.emb.weight.detach()
    return e-e.mean(0)


def detrend(h):
    slow=F.avg_pool1d(F.pad(h.float().transpose(1,2),(7,0)),8,1)
    return h.float()-slow.transpose(1,2)


class UnitNorm(nn.Module):
    def forward(self,x):
        return F.normalize(x,p=2,dim=-1,eps=1e-12)


class Router(nn.Module):
    def __init__(self,mode):
        super().__init__()
        if mode not in MODES:
            raise ValueError(mode)
        self.mode=mode
        self.radius={'window':1,'matched':1,'isolated':0}.get(mode,2)
        # A block diagonal projection keeps the joint control at the same size.
        self.W_mem=nn.Linear(256,24,bias=False)
        if mode=='window':
            self.norm=nn.LayerNorm(24)
        else:
            self.norm=UnitNorm()
        self.pointer=nn.Sequential(nn.Linear(72 if mode=='window' else 120,128),
                                   nn.SiLU(),nn.Linear(128,6))
        self.event=nn.Sequential(nn.Linear(9,32),nn.SiLU(),nn.Linear(32,3))

    def project(self,u,v):
        if self.mode=='bare':
            return self.W_mem(u)
        if self.mode=='combined':
            a,b=self.W_mem.weight.chunk(2,0)
            return torch.cat((F.linear(u,a),F.linear(v,b)),-1)
        return self.W_mem(v)

    def context(self,z):
        n=z.size(-2)
        padded=F.pad(z,(0,0,2,2))
        blocks=[]
        for j in range(-2,3):
            if self.mode=='window' and abs(j)>1:
                continue
            if abs(j)>self.radius:
                blocks.append(torch.zeros_like(z))
                continue
            word=padded[...,2+j:2+j+n,:]
            if self.training and j and self.mode!='window':
                word=word*F.dropout(torch.ones_like(word[...,:1]),p=0.10)
            blocks.append(word)
        return torch.cat(blocks,-1)

    def tag(self,z):
        return self.pointer(self.context(z))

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
