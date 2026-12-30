"""Bounded GPU state for causal graph serving. No host decisions during decode."""
import numpy as np
import torch

import memory
from inference import tensor,parse
from router import centered


def alphabet(x):
    return ((x|32)>=97)&((x|32)<=122)


class Online:
    def __init__(self,net,head):
        self.r=head
        self.u=centered(net)
        self.i7=torch.arange(7,device='cuda')
        self.i8=torch.arange(8,device='cuda')
        self.pos=torch.arange(96,device='cuda')
        self.slot=torch.arange(memory.CAP,device='cuda')
        self.vocab=torch.arange(256,device='cuda')
        self.parts=[]

    def prime(self,net,ids,h):
        events,(tags,lens,tail,z,hist)=parse(net,{'both':self.r},ids,h,True)
        raw=ids.byte().cpu().numpy()
        b,t=raw.shape
        width=memory.WINDOW-1
        stored=np.zeros((b,width),'i8')
        state=[]
        pending=[]
        for i in range(b):
            tab,reads=memory.replay(events[i])
            state.append(tab.arrays())
            rest=b''
            for j,v in reads.items():
                rest=v.encode()[t-j:]
            pending.append([int.from_bytes(rest,'little')])
            left=max(tail[i],t-width)
            tags[i,:left]=0
            for j in np.flatnonzero(tags[i]):
                start=j-lens[i,j]
                if start<left:
                    tags[i,j]=0
                else:
                    stored[i,j-t]=int.from_bytes(raw[i,start:j].tobytes(),'little')
        keys,values,ptr=zip(*state)
        if t<width:
            tags=np.pad(tags,((0,0),(width-t,0)))
            lens=np.pad(lens,((0,0),(width-t,0)))
        self.parts.append([ids[:,-8:].clone(),z.clone(),hist.clone(),
                           tensor(tags[:,-width:]),tensor(lens[:,-width:]),tensor(stored),
                           tensor(keys),tensor(values),tensor(ptr).view(-1,1),tensor(pending)])

    def finish(self):
        self.state=[torch.cat(a) for a in zip(*self.parts)]
        self.parts.clear()

    def step(self,x,h,logits):
        with torch.autocast('cuda',enabled=False):
            return self._step(x,h.float(),logits.float())

    def _step(self,x,h,logits):
        prev,features,hidden,tags,lens,words,keys,values,ptr,pending=self.state
        full=torch.cat((hidden,h),1)
        v=h-full.mean(1,keepdim=True)
        z=self.r.project(self.u[x],v)
        # A candidate is complete only on arrival of a nonletter.
        n=7-torch.where(alphabet(prev),-1,self.i8).amax(1,keepdim=True)
        valid=(n>0)&(n<=7)&~alphabet(x)
        idx=(7-n+self.i7).clamp(0,6)
        mask=self.i7<n
        w=features.gather(1,idx.unsqueeze(-1).expand(-1,-1,16))
        tag=self.r.tag(w*mask.unsqueeze(-1)).argmax(1,keepdim=True)*valid
        val=((prev[:,1:].gather(1,idx)*mask)<<(8*self.i7)).sum(1,keepdim=True)
        all_tags=torch.cat((tags,tag),1)
        all_lens=torch.cat((lens,n),1)
        all_words=torch.cat((words,val),1)
        active=all_lens<=self.pos
        entity=(all_tags==1)&active
        relation=(all_tags>=2)&active
        ne=entity.sum(1,keepdim=True)
        nr=relation.sum(1,keepdim=True)
        boundary=(x==46)|(x==63)|(x==33)|(x==10)
        action=self.r.event(torch.cat((ne,nr,x==63),1).float()).argmax(1,keepdim=True)
        write=boundary&(action==1)&(ne==2)&(nr==1)
        query=boundary&(action==2)&(ne==1)&(nr>=1)&(nr<=3)
        src=all_words.gather(1,torch.where(entity,self.pos,96).amin(1,keepdim=True).clamp_max(95))
        dest=all_words.gather(1,torch.where(entity,self.pos,0).amax(1,keepdim=True))
        rank=relation.long().cumsum(1)
        node=src
        for j in range(3):
            rel=torch.where(relation&(rank==nr-j),all_tags-2,0).sum(1,keepdim=True)
            code=node*4+rel
            if j==0:
                firstkey=code
            match=(keys==code)&(node>0)
            target=torch.where(match,values,0).amax(1,keepdim=True)
            node=torch.where(nr>j,target,node)
        same=keys==firstkey
        exists=same.any(1,keepdim=True)
        select=write&torch.where(exists,same,self.slot==ptr)
        keys.copy_(torch.where(select,firstkey,keys))
        values.copy_(torch.where(select,dest,values))
        ptr.copy_((ptr+(write&~exists))%memory.CAP)
        payload=torch.where(query&(node>0),node,pending)
        byte=payload&255
        pending.copy_(payload>>8)
        prev.copy_(torch.cat((prev[:,1:],x),1))
        features.copy_(torch.cat((features[:,1:],z),1))
        hidden.copy_(full[:,1:])
        tags.copy_(all_tags[:,1:]*(~boundary))
        lens.copy_(all_lens[:,1:])
        words.copy_(all_words[:,1:])
        scores=torch.where((byte>0).unsqueeze(-1),32.*(self.vocab==byte.unsqueeze(-1)),logits)
        return scores,byte,write.long()+query.long()*2
