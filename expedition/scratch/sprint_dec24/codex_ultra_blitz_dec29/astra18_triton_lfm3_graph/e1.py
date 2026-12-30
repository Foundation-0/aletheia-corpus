"""Matched causal models. No KV cache, no dynamic iteration count."""
import random, gc, torch
from torch import nn
from torch.nn import functional as F
from protocol import C,SEEDS,T,ONE,need,digest
from training import configure,inputs,tensor_sha,fit,scores
from triton_dilated_solve import launch

def shift(x,d,adj=False):
    return F.pad(x[...,d:],(0,d)) if adj else F.pad(x[...,:-d],(d,0))

def equilibrium(r,a,b,d,adj,fused):
    r,a,b=[v.transpose(1,2).contiguous() for v in (r,a,b)]
    x=torch.zeros_like(r)
    if fused:
        for _ in range(24):
            x=launch(r,a,b,C,d,adj,x,cn=True)
    else:
        inv=(1+C*a).reciprocal()
        w=C*inv*(shift(b,d,True) if adj else b)
        product=[]
        while d<r.size(-1):
            product.append((d,w))
            if 2*d<r.size(-1): w=w*shift(w,d,adj)
            d*=2
        force=(2*C)*r
        for _ in range(24):
            u=(2*x+force)*inv
            for distance,w in product:
                u=torch.addcmul(u,w,shift(u,distance,adj))
            x=u-x
    return x.transpose(1,2)

class Equilibrium(torch.autograd.Function):
    @staticmethod
    def forward(ctx,r,a,b,d,fused):
        x=equilibrium(r,a,b,d,False,fused)
        ctx.save_for_backward(x,a,b)
        ctx.args=d,fused
        return x
    @staticmethod
    def backward(ctx,g):
        x,a,b=ctx.saved_tensors
        d,fused=ctx.args
        z=equilibrium(g,a,b,d,True,fused)
        prev=F.pad(x[:,:-d],(0,0,d,0))
        return z,-z*x,z*prev,None,None

class Layer(nn.Module):
    def __init__(self,ds):
        super().__init__()
        self.ds=ds
        self.ln=nn.LayerNorm(128)
        self.qkv=nn.Linear(128,384)
        self.mix=nn.Linear(128,128)
        self.coef=nn.Linear(128,128)
        self.ln2=nn.LayerNorm(128)
        self.out=nn.Linear(128,128)
    def forward(self,x,arm,cos,sin):
        h=self.ln(x)
        n,t,_=x.shape
        q,k,v=self.qkv(h).view(n,t,3,4,32).permute(2,0,3,1,4).unbind()
        def rotate(u):
            u1,u2=u.chunk(2,-1)
            return u*cos+torch.cat((-u2,u1),-1)*sin
        context=F.scaled_dot_product_attention(rotate(q),rotate(k),v,is_causal=True).transpose(1,2).reshape_as(x)
        if arm==ONE[3]:
            x=x+self.mix(context)
            z=self.coef(self.ln2(x))
        else:
            r=self.mix(h+context)
            a,b=self.coef(h).tanh().chunk(2,-1)
            a=(1+.05*a[:,:1]).expand_as(b).repeat_interleave(2,-1)
            b=(.19+.07*b).repeat_interleave(2,-1)
            parts=[v.chunk(len(self.ds),-1) for v in (r,a,b)]
            z=torch.cat([Equilibrium.apply(u,p,q,d,arm!=ONE[0]) for u,p,q,d in zip(*parts,self.ds)],-1)
            z=self.ln2(z)
        return x+self.out(F.silu(z))

class Model(nn.Module):
    def __init__(self,arm):
        super().__init__()
        self.arm=arm
        self.emb=nn.Embedding(256,128)
        ds=[[1],[2],[4,8],[16,32]] if arm==ONE[2] else [[1],[2],[4],[8]]
        self.layers=nn.ModuleList(Layer(d) for d in ds)
        self.norm=nn.LayerNorm(128)
        self.head=nn.Linear(128,256)
        f=torch.outer(torch.arange(512),10000.**(-torch.arange(16)/16)).repeat(1,2)
        self.register_buffer('cos',f.cos())
        self.register_buffer('sin',f.sin())
    def forward(self,ids):
        x=self.emb(ids)
        for block in self.layers:
            x=block(x,self.arm,self.cos[:ids.size(1)],self.sin[:ids.size(1)])
        return self.head(self.norm(x))

def data(corpora,seed,t):
    rng=random.Random(1000*seed+t)
    arrays=[]
    for corpus,n in zip(corpora,[128*2048//t,32,64]):
        offsets=[rng.randrange(len(corpus)-t) for _ in range(n)]
        arrays.append(torch.tensor([list(corpus[i:i+t+1]) for i in offsets],dtype=torch.long))
    return [v.cuda() for v in arrays],tensor_sha(arrays)

@torch.no_grad()
def decode(net,test):
    x=test[:1,:-1]
    for _ in range(16):
        y=net(x)[:,-1].argmax(-1,keepdim=True)
        x=torch.cat((x[:,1:],y),1)
    return x[0,-16:].tolist()

@torch.no_grad()
def evaluate(net,rows,t):
    values=[]
    for x in rows.split(2048//t):
        values+=scores(net(x[:,:-1]),x[:,1:])
    return values

def study(board,p):
    import pyarrow.parquet as pq
    configure()
    paths=inputs(p)
    corpora=[]
    for split in ['train','validation','test']:
        words=pq.read_table(paths['wiki_'+split],columns=['text'])['text'].to_pylist()
        corpora.append('\n'.join(w for w in words if w.strip()).encode())
    out=[]
    for t in T:
        for idx,seed in enumerate(SEEDS):
            (train,valid,test),pin=data(corpora,seed,t)
            batches=train.split(2048//t)
            def objective(net,i):
                x=batches[i]
                return [F.cross_entropy(net(x[:,:-1]).flatten(0,1),x[:,1:].reshape(-1))]
            for arm in ONE[idx:]+ONE[:idx]:
                key=f'{t}/{seed}/{arm}'
                net,row=fit(board,key,seed,Model,arm,objective,128)
                val=evaluate(net,valid,t)
                ev=evaluate(net,test,t)
                decode(net,test)
                gen=board.measure(key+'/decode',16,lambda:decode(net,test),True)
                row.update(data=pin,t=t,valid=val,test=ev,decoded=gen)
                out.append(row)
                m=board.meters[key]
                print(key,row['params'],sum(ev)/64,m['s']*1000/128,m['units']/m['j'],board.meters[key+'/decode']['reps'])
                del net
                gc.collect()
                torch.cuda.empty_cache()
    return out
