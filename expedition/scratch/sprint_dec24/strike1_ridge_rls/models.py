import math
import torch as t
from torch import nn
from torch.nn import functional as F
from torch.nn.attention import sdpa_kernel,SDPBackend
from ops import ridge,delta,linear

def flash(q,k,v,scale=None):
    with sdpa_kernel(SDPBackend.FLASH_ATTENTION):
        return F.scaled_dot_product_attention(q.bfloat16(),k.bfloat16(),v.bfloat16(),is_causal=True,scale=scale).float()

def local(q,k,v,mask):
    # One query tile per 128 rows with 512 preceding rows, including left padding.
    b,h,n,d=q.shape
    def blocks(x):
        return F.pad(x.bfloat16(),(0,0,512,0)).unfold(2,640,128).transpose(-1,-2).reshape(b*h*n//128,1,640,d)
    qb=q.bfloat16().reshape(b*h*n//128,1,128,d)
    out=F.scaled_dot_product_attention(qb,blocks(k),blocks(v),attn_mask=mask)
    return out.reshape(b,h,n,d).float()

def mix(kind,q,k,v):
    if kind=='flash': return flash(q*8,k*8,v)
    if kind=='delta': return delta(q,k,v)
    if kind=='ridge': return ridge(q,k,v,gamma=.98,lam=.01)
    raise KeyError(kind)

class MLP(nn.Module):
    def __init__(self,width=192,inner=896):
        super().__init__()
        self.ff=nn.Sequential(nn.LayerNorm(width),nn.Linear(width,inner),nn.GELU(),nn.Linear(inner,width))
    def forward(self,x):
        return x+self.ff(x)

def rotate(x,rot):
    a,b=x.chunk(2,dim=-1)
    c,s=rot
    return t.cat([c*a-s*b,s*a+c*b],dim=-1)

class Block(nn.Module):
    def __init__(self,kind):
        super().__init__()
        self.kind=kind
        self.qkv=nn.Sequential(nn.LayerNorm(192),nn.Linear(192,576,bias=False))
        self.proj=nn.Sequential(nn.LayerNorm(192),nn.Linear(192,192,bias=False))
        self.ff=MLP()
    def forward(self,x,rot,mask):
        b,n,d=x.shape
        q,k,v=[z.reshape(b,n,3,64).transpose(1,2).float() for z in self.qkv(x).chunk(3,-1)]
        with t.autocast('cuda',enabled=False):
            q,k=[rotate(F.normalize(z,dim=-1),rot) for z in (q,k)]
            out=local(q*8,k*8,v,mask) if self.kind=='window' else mix(self.kind,q,k,v)
        return self.ff(x+self.proj(out.transpose(1,2).reshape(b,n,d)))

class LM(nn.Module):
    def __init__(self,kind,n,batch):
        super().__init__()
        self.emb=nn.Embedding(256,192)
        kinds=['window','ridge','window'] if kind=='hybrid' else [kind]*3
        self.blocks=nn.ModuleList([Block(k) for k in kinds])
        self.head=nn.Sequential(nn.LayerNorm(192),nn.Linear(192,256,bias=False))
        phase=t.outer(t.arange(n),10000.**(-t.arange(32)/32))
        self.register_buffer('rot',t.stack([phase.cos(),phase.sin()]))
        mask=None
        if 'window' in kinds:
            query=t.arange(n).view(-1,128,1)
            key=t.arange(640)[None,None,:]+128*t.arange(n//128)[:,None,None]-512
            valid=(key>=0)&(key<=query)&(query-key<512)
            mask=t.zeros_like(valid,dtype=t.bfloat16).masked_fill_(~valid,-t.inf).repeat(batch*3,1,1).unsqueeze(1)
        self.register_buffer('mask',mask)
    def forward(self,x):
        z=self.emb(x)
        for block in self.blocks: z=block(z,self.rot,self.mask)
        return self.head(z).float()

class Recall(nn.Module):
    """48 writes, 48 query-only slots, shared encoder, no cross-token path except memory."""
    def __init__(self,kind):
        super().__init__()
        self.kind=kind
        self.address=nn.Sequential(nn.Linear(64,192,bias=False),MLP(),nn.LayerNorm(192),nn.Linear(192,192,bias=False))
        self.value=nn.Sequential(nn.Embedding(256,192),MLP(),nn.LayerNorm(192))
        self.read=nn.Sequential(nn.LayerNorm(192),MLP(),MLP(),MLP(),nn.LayerNorm(192),nn.Linear(192,256))
    def keys(self,x):
        return F.normalize(self.address(x).unflatten(-1,(3,64)).transpose(1,2).float(),dim=-1)
    def forward(self,x,ids,queries):
        b=x.size(0)
        k,q=self.keys(t.cat([x,queries],1)).chunk(2,2)
        v=self.value(ids).unflatten(-1,(3,64)).transpose(1,2).float()
        with t.autocast('cuda',enabled=False):
            # Slots 0..47 write, 48..95 read. Query rows have zero key and value.
            q=F.pad(q,(0,0,48,0))
            k,v=[F.pad(z,(0,0,0,48)) for z in (k,v)]
            if self.kind=='flash': y=flash(q,k,v,scale=48.)
            elif self.kind=='delta': y=delta(q,k,v,C=32)
            elif self.kind=='linear': y=linear(q,k,v,C=32)
            elif self.kind=='ridge': y=ridge(q,k,v,C=32,lam=1e-4)
            else: raise ValueError(self.kind)
        return self.read(y[:,:,48:].transpose(1,2).reshape(b,48,192)).float()
