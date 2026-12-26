"""Only entered after quality passes. KV and EMA have one row per document."""
import mmap
from statistics import median
from time import perf_counter_ns as now
import torch
from torch.nn import functional as F
from cloud_math import NORMAL, norm, unpack, move
from cloud_sparse import route, striped, linear as sparse_linear
from packed import activate, features, project
from partition_and_nulls import PROTECTED, paired_arm_order, require

BATCH=(1,2,8,32)


def rope():
    angle=torch.arange(144,device='cuda')[:,None]*(1e6**(-torch.arange(0,128,2,device='cuda')/128))
    a=angle.repeat(1,2)
    return a.cos(),a.sin()


def rms(x,w):
    return x*torch.rsqrt(x.square().mean(-1,keepdim=True)+1e-6)*w


def attention(x,aux,cs,proj,b,t,reference=False,cache=None,pos=None,mask=None):
    normalize=rms if reference else norm
    qkv=proj(0,normalize(x,aux[0])).split((1536,256,256),1)
    c,s=cs
    def head(i):
        v=(qkv[i]+aux[2][i]).view(b,t,12 if i==0 else 2,128).transpose(1,2)
        if i!=2:
            v=v*c+torch.cat((-v[...,64:],v[...,:64]),-1)*s
        if i and cache is not None:
            buf=cache[i-1]
            if pos is None:
                buf[:,:,:t].copy_(v)
            else:
                buf.index_copy_(2,pos,v)
                v=buf
        return v if i==0 else v.repeat_interleave(6,dim=1)
    a=F.scaled_dot_product_attention(head(0),head(1),head(2),attn_mask=mask,is_causal=pos is None)
    x=x+proj(1,a.transpose(1,2).reshape(b*t,1536))
    return x,proj(2,normalize(x,aux[1]))


def swiglu(gu):
    g,u=gu.chunk(2,1)
    return F.silu(g)*u


def shadow(x,aux,cs,weights,gate,frozen=None):
    def fn(i,a):
        return F.linear(a,weights[i])
    x,gu=attention(x,aux,cs,fn,32,16,True)
    h=swiglu(gu)
    if gate is not None:
        gain,p,q=gate
        z=h[:,6144:]
        if frozen is None:
            state=z.new_zeros((32,256))
            hist=[]
            for a in z.view(32,16,256).unbind(1):
                hist.append(state)
                state=.875*state+.125*a
            frozen=torch.stack(hist,1).reshape(-1,256)
        h=h*gain
        h[:,6144:]*=1+torch.tanh((frozen@q.T)@p.T)
    return x+fn(3,h)


def actual(x,aux,cs,ops,gate,b,fp32):
    # Same group of b documents at each position. Attention is causal over the 16-token prefix.
    def fn(i,a):
        by_time=a.view(b,16,-1).transpose(0,1)
        y=torch.stack([project(v,ops[i],fp32) for v in by_time])
        return y.transpose(0,1).reshape(b*16,-1)
    x=x.float() if fp32 else x.half()
    x,gu=attention(x,aux,[v.to(x.dtype) for v in cs],fn,b,16)
    prev=None
    if gate is None:
        h=swiglu(gu)
    else:
        gain,p,q=gate
        h,z,prev=features(gu,16,gain)
        h[:,6144:]=z*gain[6144:]*(1+torch.tanh((prev@q.T)@p.T))
    return x+fn(3,h),prev


def fidelity(layers,emb,ln,docs,b,sync):
    cs=[v[:16] for v in rope()]
    x=emb[docs[:32,:16].flatten()]
    ref={'free':x.float(),'frozen':x.float()}
    result={key:{} for key in ref}
    for l,(aux,_,ops,params) in enumerate(layers):
        sync()
        aux,ops=move((aux,ops),'cuda')
        weights=[unpack((w.view(torch.uint8),s)).float() for w,s in ops]
        gate=move(params['B'],'cuda') if params else None
        ys,history,ablated=[],[],[]
        for chunk in x.split(b*16):
            sync()
            y,hist=actual(chunk,aux,cs,ops,gate,b,l in PROTECTED)
            ys.append(y)
            if gate is not None:
                history.append(hist)
            if l==26:
                ablated.append(actual(chunk,aux,cs,ops,None,b,False)[0])
        x=torch.cat(ys)
        for key,r in ref.items():
            h=torch.cat(history) if history and key=='frozen' else None
            r=ref[key]=shadow(r,aux,cs,weights,gate,h)
            if l==26:
                for label,v in (('l26',x),('ablated',torch.cat(ablated))):
                    result[key][label]=((r-v).norm(dim=1)/r.norm(dim=1)).tolist()
        del weights
    for key,r in ref.items():
        values=[]
        for a,v in zip(x.split(64),r.split(64)):
            sync()
            lp=F.linear(norm(a,ln),emb).double().log_softmax(1)
            ref_lp=F.linear(rms(v,ln),emb.float()).double().log_softmax(1)
            values.extend(((ref_lp-lp)*ref_lp.exp()).sum(1).tolist())
        result[key]['kl']=values
    return result


class Decoder:
    def __init__(self,layers,emb,ln,b,candidate,thresholds):
        self.emb,self.ln,self.b=emb,ln,b
        self.cs=rope()
        self.pos=torch.tensor([128],device='cuda')
        self.idx=torch.arange(144,device='cuda')
        self.layers=[]
        for l,(aux,full,compact,params) in enumerate(layers):
            aux,ops=move((aux,compact if candidate else full),'cuda')
            gate=move(params['B'],'cuda') if params and candidate else None
            wide=l in PROTECTED
            kv=emb.new_zeros((2,b,2,144,128),dtype=torch.float32 if wide else torch.half)
            state=emb.new_zeros((b,256),dtype=torch.float32)
            tau=None
            sparse=None
            if not candidate and b<=2:
                tau=torch.tensor([thresholds[l]],device='cuda')
                sparse=striped(ops[3]) if b==1 else ops[3]
            self.layers.append((aux,ops,gate,wide,kv,state,tau,sparse))

    def forward(self,ids,prefill):
        b,t=ids.shape
        pos=None if prefill else self.pos
        mask=None if prefill else self.idx<=pos
        cs=[v[:t] if prefill else v.index_select(0,pos) for v in self.cs]
        x=self.emb[ids.flatten()]
        for aux,ops,gate,wide,kv,state,tau,sparse in self.layers:
            if prefill:
                state.zero_()
                kv.zero_()
            x=x.float() if wide else x.half()
            def proj(i,a):
                return project(a,ops[i],wide)
            x,gu=attention(x,aux,[v.to(x.dtype) for v in cs],proj,b,t,cache=kv,pos=pos,mask=mask)
            if tau is not None:
                if prefill:
                    hidden=route(gu,tau,False)[0]
                    x=x+proj(3,hidden)
                else:
                    hidden,idx,n=route(gu,tau)
                    x=x+sparse_linear(hidden.half(),sparse,idx,n,fp32=wide)
            else:
                h=swiglu(gu) if gate is None else activate(gu,t,gate,'B',state)
                x=x+proj(3,h)
        if prefill:
            self.pos.fill_(128)
        else:
            self.pos.add_(1)
            return F.linear(norm(x,self.ln),self.emb)

    def capture(self,docs):
        self.token=docs[:self.b,128:129].clone().contiguous()
        self.forward(docs[:self.b,:128],True)
        for _ in range(3):
            self.forward(self.token,False)
        self.graph=torch.cuda.CUDAGraph()
        with torch.cuda.graph(self.graph,stream=torch.cuda.current_stream()):
            self.logits=self.forward(self.token,False)


def timing(layers,emb,ln,docs,b,sync,live):
    thresholds=NORMAL
    decoders={name:Decoder(layers,emb,ln,b,name=='B',thresholds) for name in ('B','baseline')}
    for model in decoders.values():
        model.capture(docs)
    def read():
        return int.from_bytes(live[:],'little')
    def block(name,ids):
        model=decoders['baseline' if name=='baseline' else 'B']
        model.forward(ids[:,:128],True)
        sync()
        cost=0
        start=now()
        for token in ids[:,128:144].split(1,1):
            if name=='read':
                a=now()
                read()
                cost+=now()-a
            model.token.copy_(token)
            model.graph.replay()
        torch.cuda.synchronize()
        return [now()-start,cost]
    for name in ('baseline','fixed','read'):
        warm=0
        while warm<2e9:
            warm+=block(name,docs[:b])[0]
    result=[]
    for names in (('baseline','B'),('fixed','read')):
        rows=[]
        attempts=0
        discarded=[]
        while len(rows)<64:
            sync()
            ids=docs[(torch.arange(b,device='cuda')+len(rows)*b)%600]
            start=read()
            pair={name:block(name,ids) for name in paired_arm_order(len(rows),names)}
            end=read()
            attempts+=1
            # 16-token blocks exceed a 50 ms sample. Reject policy transitions or pauses.
            if start>>32==end>>32:
                rows.append(dict(start=start,end=end,pair=pair))
            else:
                discarded.append([start,end])
        result.append(dict(attempts=attempts,rows=rows,discarded=discarded))
    speed=median(r['pair']['baseline'][0]/r['pair']['B'][0] for r in result[0]['rows'])
    overhead=median(r['pair']['read'][0]/r['pair']['fixed'][0]-1 for r in result[1]['rows'])
    tax=median(r['pair']['read'][1]/r['pair']['read'][0] for r in result[1]['rows'])
    return dict(pairs=result,speed=speed,overhead=overhead,tax=tax,
                passed=speed>=(.95 if b<=2 else 1.10) and overhead<=.015 and tax<=.001)


def evaluate(layers,emb,ln,docs,d,sync):
    d['fidelity']={str(b):fidelity(layers,emb,ln,docs,b,sync) for b in BATCH}
    d['kl']={b:{key:sum(v['kl'])/512 for key,v in row.items()} for b,row in d['fidelity'].items()}
    print('KL',d['kl'])
    if not all(sum(v['kl'])/512<=.001 and max(v['l26'])<=.02 and max(v['ablated'])>=2*max(v['l26'])
               for row in d['fidelity'].values() for v in row.values()):
        d['stage']='KILL_FIDELITY'
        return
    with open('live.bin','rb') as f,mmap.mmap(f.fileno(),8,access=mmap.ACCESS_READ) as live:
        d['timing']={str(b):timing(layers,emb,ln,docs,b,sync,live) for b in BATCH}
    d['stage']='GPU_PASS' if all(r['passed'] for r in d['timing'].values()) else 'KILL_TIMING'
