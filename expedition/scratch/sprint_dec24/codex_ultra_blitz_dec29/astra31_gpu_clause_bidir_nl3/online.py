"""Fixed-shape CUDA-graph implementation. Run both recurrent directions only for completed clauses."""
import torch
from torch.nn import functional as F

import memory
from inference import tensor,parse
import triton
import triton.language as tl
from triton.language.extra.cuda import libdevice


@triton.jit
def _pool(BUF, LOC, SIZE, OUT):
    # All word counts are zero away from a terminator. Skip inactive slots.
    slot=tl.program_id(0)
    n=tl.load(SIZE+slot).to(tl.int32)
    if n>0:
        pos=tl.load(LOC+slot).to(tl.int32)
        c=tl.arange(0,256)
        src=BUF+((slot//24)*96+pos)*256+c
        acc=3.0*tl.load(src)
        for j in range(1,7):
            acc+=tl.load(src+j*256,mask=j<n,other=0.)
        tl.store(OUT+slot*256+c,acc)


@triton.jit
def _clause_gru(X, N, WF, WR, Y):
    # One program per sequence and direction. Inputs use reset, update, new order.
    b=tl.program_id(0)
    d=tl.program_id(1)
    n=tl.load(N+b).to(tl.int32)
    if n>0:
        c=tl.arange(0,32)
        w=tl.where(d==0, WF, WR)
        at=c[:,None]*32+c[None,:]
        wr=tl.load(w+at)
        wz=tl.load(w+1024+at)
        wn=tl.load(w+2048+at)
        h=tl.full((32,),0.,tl.float32)
        for i in range(n):
            word=b*24+tl.where(d==0,i,n-1-i)
            a=X+word*192+d*96+c
            r=tl.sigmoid(tl.load(a)+tl.sum(wr*h[None,:],1))
            z=tl.sigmoid(tl.load(a+32)+tl.sum(wz*h[None,:],1))
            candidate=libdevice.tanh(tl.load(a+64)+r*tl.sum(wn*h[None,:],1))
            h=candidate+z*(h-candidate)
            tl.store(Y+word*64+d*32+c,h)


def bind(head,buf,loc,length,end):
    b=len(buf)
    pooled=buf.new_zeros(b,24,256)
    _pool[(b*24,)](buf,loc,length,pooled,num_warps=1)
    z=head.norm(head.W_mem(pooled))
    g=head.gru
    x=torch.cat((F.linear(z,g.weight_ih_l0),F.linear(z,g.weight_ih_l0_reverse)),2)
    out=z.new_zeros(b,24,64)
    n=(length>0).sum(1)
    _clause_gru[(b,2)](x,n,g.weight_hh_l0,g.weight_hh_l0_reverse,out,num_warps=2)
    return head.decide(head.pointer(out),length,end)


def alphabet(x):
    return ((x|32)>=97)&((x|32)<=122)


def boundary(x):
    return (x==46)|(x==33)|(x==63)|(x==10)


class Online:
    def __init__(self,net,head):
        self.r=head
        self.i8=torch.arange(8,device='cuda')
        self.pos=torch.arange(96,device='cuda')
        self.slot=torch.arange(memory.CAP,device='cuda')
        self.vocab=torch.arange(256,device='cuda')
        self.parts=[]

    def prime(self,net,ids,h):
        events,(z,hist)=parse(net,{'bidir':self.r},ids,h,True)
        b,t=ids.shape
        state=[]
        pending=[]
        for i in range(b):
            tab,reads=memory.replay(events[i])
            state.append(tab.arrays())
            rest=b''
            for j,v in reads.items():
                rest=v.encode()[t-j:]
            pending.append([int.from_bytes(rest,'little')])
        keys,values,ptr=zip(*state)
        # Previous 95 bytes plus one guard byte solely to detect a clipped word.
        prev=F.pad(ids[:,-96:],(max(0,96-t),0))
        self.parts.append([prev,z.new_zeros(b,95,256),hist.clone(),
                           tensor(keys),tensor(values),tensor(ptr).view(-1,1),tensor(pending)])
        self.parts[-1][1][:,-z.shape[1]:]=z

    def finish(self):
        self.state=[torch.cat(a) for a in zip(*self.parts)]
        self.parts.clear()

    def step(self,x,h,logits):
        with torch.autocast('cuda',enabled=False):
            return self._step(x,h.float(),logits.float())

    def _step(self,x,h,logits):
        prev,features,hidden,keys,values,ptr,pending=self.state
        full=torch.cat((hidden,h),1)
        z=h-full.mean(1,keepdim=True)
        raw=torch.cat((prev[:,1:],x),1)
        buf=torch.cat((features,z),1)
        b=len(x)
        # Only words after the most recent earlier boundary belong to this clause.
        last=torch.where(boundary(prev),self.pos,-1).amax(1,keepdim=True)
        starts=alphabet(raw)&~alphabet(prev)&(self.pos>=last)
        # Prefer recent starts, then restore their original reading order.
        recent=torch.where(starts&boundary(x),self.pos,-1).sort(1,descending=True).values[:,:24]
        loc=torch.where(recent>=0,recent,96).sort(1).values.contiguous()
        idx=(loc.unsqueeze(-1)+self.i8).clamp_max(95)
        letters=raw.gather(1,idx.flatten(1)).reshape(b,24,8)
        length=torch.where(alphabet(letters),8,self.i8).amin(2)*(loc<96)
        off=self.i8[:7]
        active=off<length.unsqueeze(-1)
        tags,action=bind(self.r,buf,loc,length,x[:,0])
        action=action[:,None]
        words=((letters[:,:,:7]*active)<<(8*off)).sum(2)
        subject=tags==1
        obj=tags==2
        relation=tags>=3
        ns=subject.sum(1,keepdim=True)
        no=obj.sum(1,keepdim=True)
        nr=relation.sum(1,keepdim=True)
        legal=boundary(x)&(ns==1)&~((subject|obj)&(length>7)).any(1,keepdim=True)
        write=legal&(action==1)&(no==1)&(nr==1)
        query=legal&(action==2)&(no==0)&(nr>=1)&(nr<=3)
        node=torch.where(subject,words,0).amax(1,keepdim=True)
        dest=torch.where(obj,words,0).amax(1,keepdim=True)
        rank=relation.long().cumsum(1)
        for j in range(3):
            rel=torch.where(relation&(rank==nr-j),tags-3,0).sum(1,keepdim=True)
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
        prev.copy_(raw)
        features.copy_(buf[:,1:])
        hidden.copy_(full[:,1:])
        scores=torch.where((byte>0).unsqueeze(-1),32.*(self.vocab==byte.unsqueeze(-1)),logits)
        return scores,byte,write.long()+query.long()*2
