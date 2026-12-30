"""Offline BF16 encoder and text-only heads. No grammar, dictionaries or gold inputs."""
from pathlib import Path
import hashlib, json, re, time, gc
import torch, numpy as np
from torch import nn
import torch.nn.functional as F
from transformers import AutoModel
from tokenizers import Tokenizer
from ledger48 import pack,decode
from prompt52 import wrap,OPTIONS,DIRECTION
from design48 import REL
def check(ok,why):
    if not ok:raise ValueError(why)
def cuda(x,dtype=None):return torch.as_tensor(x,device='cuda',dtype=dtype)
def fingerprint(model):
    h=hashlib.sha256()
    for n,x in sorted(model.named_parameters()):
        check(not x.requires_grad and x.grad is None and x.dtype==torch.bfloat16 and x.is_cuda,'unfrozen')
        h.update(n.encode()+b'\0')
        # Bound transient copies, including the tied embedding.
        for block in x.detach().reshape(-1).split(16777216):
            h.update(block.cpu().contiguous().view(torch.uint8).numpy())
    return h.hexdigest()
class Encoder:
    def __init__(self,model,label):
        self.kind=model
        info=json.loads(Path('PREREGISTRATION.json').read_text())['models'][model]
        self.layers_used=info['layers']
        p=Path.home()/'.cache/huggingface/hub'/('models--'+info['repository'])/'snapshots'/info['revision']
        self.label=label
        for f,h in info['files'].items():
            with open(p/f,'rb') as fp:check(hashlib.file_digest(fp,'sha256').hexdigest()==h,'checkpoint')
        self.tok=Tokenizer.from_file(str(p/'tokenizer.json'))
        self.net=AutoModel.from_pretrained(str(p),local_files_only=True,dtype=torch.bfloat16,attn_implementation='sdpa').requires_grad_(False).eval().cuda()
        self.d=self.net.config.hidden_size
        self.before=fingerprint(self.net);self.start=time.time_ns()
        self.fits=[]
        print('loaded',model,self.layers_used,self.d,self.before)
    def finish(self):
        after=fingerprint(self.net)
        check(self.before==after,'drift')
        info=dict(worker=self.label,model=self.kind,parameters=sum(x.numel() for x in self.net.parameters()),trainable=0,before=self.before,after=after,start=self.start,end=time.time_ns(),fits=self.fits)
        Path('raw/'+self.label+'.freeze.json').write_text(json.dumps(info,indent=2)+'\n')
    def encode(self,ss):return self.tok.encode_batch(ss,add_special_tokens=False)
    def layers(self,ids,stop=999):
        net=self.net
        h=net.embed_tokens(ids)
        pos=torch.arange(ids.size(1),device='cuda')[None]
        rotary=net.rotary_emb(h,position_ids=pos)
        for j,layer in enumerate(net.layers):
            h=layer(h,attention_mask=None,position_embeddings=rotary,position_ids=pos,use_cache=False)
            if isinstance(h,tuple):h=h[0]
            yield j,h
            if j==stop:break
    @torch.no_grad()
    def embed(self,ids,index,full=False):
        # Index has first/last positions for every word and the clause terminator.
        first,last=index.unbind(-1)
        ix=torch.arange(len(ids),device=ids.device)[:,None]
        col=torch.arange(ids.size(1),device=ids.device)
        include=(col>=first[:,:,None]) & (col<=last[:,:,None])
        pool=(include.float()/include.sum(2,keepdim=True)).bfloat16()
        states=[];left=avg=None
        for j,h in self.layers(ids,999 if full else self.layers_used[-1]):
            if j in self.layers_used:states.append(h[ix,last])
            if j in self.layers_used[1:]:
                u=h[ix,first];v=pool@h
                left=u if left is None else .5*(left+u)
                avg=v if avg is None else .5*(avg+v)
        if full:self.net.norm(h)
        return torch.stack(states+[left,avg],1)
    @torch.no_grad()
    def score(self,texts,letters='ANR'):
        if not texts:return []
        check(self.net.config.tie_word_embeddings,'tied head')
        ids=[self.tok.encode(l,add_special_tokens=False).ids for l in letters]
        check(all(len(x)==1 for x in ids),'letter token')
        weight=self.net.embed_tokens.weight[cuda([x[0] for x in ids])]
        out=[]
        # Shape-stable right-padding. For all heads gather the last *real* position.
        encoded=self.encode([wrap(s) for s in texts])
        for j in range(0,len(encoded),32):
            group=encoded[j:j+32]
            n=len(group)
            w=112 if max(len(e.ids) for e in group)<=112 else 256
            batch=np.zeros((32,w),dtype=np.int64)
            ends=[]
            for i,e in enumerate(group):
                ends.append(len(e.ids)-1);batch[i,:len(e.ids)]=e.ids
            for _,h in self.layers(cuda(batch)):pass
            h=self.net.norm(h[torch.arange(32,device='cuda'),cuda(ends+[0]*(32-n))])
            # Log probabilities conditional on the answer alphabet; full-vocabulary normalizer cancels.
            logits=F.linear(h.float(),weight.float())
            out.extend(F.log_softmax(logits.double(),1)[:n].tolist())
        return out
    def direction(self,ss,ev):
        ix=[i for i,p in enumerate(ev) if p[2]]
        texts=[DIRECTION.format(clause=ss[i],src=decode(ev[i][0]),rel=REL[ev[i][1]-1],dst=decode(ev[i][2])) for i in ix]
        result=[None]*len(ss)
        for i,(a,b) in zip(ix,self.score(texts,'AB'),strict=True):result[i]=b-a
        return result
def spans(s):
    return [(m.start(),m.end()) for m in re.finditer('[A-Za-z]+',s)]
def prep(ss,es,width=None,count=None):
    lens=[len(e.ids) for e in es]
    w=width or max(lens)
    ranges=[spans(s) for s in ss]
    k=count or max(2,max(map(len,ranges)))
    check(max(lens)<=w<=256 and min(lens)>0 and max(map(len,ranges))<=k<=48,'clause cap')
    ids=np.zeros((len(ss),w),dtype='int64')
    meta=np.zeros((len(ss),k,4),dtype='int64')
    idx=np.zeros((len(ss),k+1,2),dtype='int64')
    for i,(s,e,sp) in enumerate(zip(ss,es,ranges,strict=True)):
        ids[i,:lens[i]]=e.ids
        idx[i,0]=lens[i]-1
        ends={b:j for j,(a,b) in enumerate(e.offsets)}
        for j,(a,b) in enumerate(sp):
            token=ends[b] if b in ends else next(t for t,(l,r) in enumerate(e.offsets) if l<b<=r)
            meta[i,j]=[pack(s[a:b]) if b-a<=7 else 0,a,b,int(s[a].isupper())]
            idx[i,j+1]=next(t for t,(l,r) in enumerate(e.offsets) if l<=a<r),token
    return ids,idx,meta,np.array(list(map(len,ss)),dtype='int64')
def moments(x,mask):
    avg=(x*mask).sum(0)/mask.sum(0)
    return avg,(((x-avg).square()*mask).sum(0)/mask.sum(0)).sqrt().clamp_min(1e-5)
class Gate(nn.Module):
    def __init__(self,d,single=False):
        super().__init__()
        self.single=single
        self.mix=nn.Parameter(torch.zeros(1 if single else 3))
        self.att=nn.Linear(d,1,bias=False)
        nn.init.zeros_(self.att.weight)
        self.cls=nn.Linear(2*d,3)
        self.register_buffer('mean',torch.zeros(len(self.mix),2,d))
        self.register_buffer('scale',torch.ones_like(self.mean))
    @torch.no_grad()
    def adapt(self,x,m):
        for j in range(len(self.mix)):
            a=x[:,1 if self.single else j].float()
            self.mean[j,0],self.scale[j,0]=moments(a[:,0],torch.ones_like(a[:,:1,0]))
            self.mean[j,1],self.scale[j,1]=moments(a[:,1:].flatten(0,1),m.flatten()[:,None])
    def forward(self,x,m):
        x=x[:,1:2] if self.single else x[:,:3]
        mix=self.mix.softmax(0)[:,None,None]
        term=(((x[:,:,0].float()-self.mean[:,0])/self.scale[:,0])*mix[:,0]).sum(1)
        h=(((x[:,:,1:].float()-self.mean[:,1:])/self.scale[:,1:])*mix).sum(1).clamp(-6,6)
        alpha=(self.att(h).squeeze(-1)*.25).masked_fill(~m,-1.e4).softmax(1)
        pool=(h*alpha[:,:,None]).sum(1)
        return self.cls(F.dropout(torch.cat((term.clamp(-6,6),pool),1),.35,self.training))
class MLP(Gate):
    def __init__(self,d):
        super().__init__(d)
        self.cls=nn.Sequential(nn.Linear(2*d,128),nn.GELU(),nn.Dropout(.2),nn.Linear(128,3))

class Biaffine(nn.Module):
    """Joint scores [src,dst,relation] compete against a clause NULL. Tags supervise entity
    and relation localization. A distinct readout class triggers a variable-length query."""
    def __init__(self,d):
        super().__init__()
        self.register_buffer('mean',torch.zeros(3*d))
        self.register_buffer('scale',torch.ones(3*d))
        self.project=nn.Linear(3*d,96)
        self.tag=nn.Linear(97,5)
        self.role=nn.Linear(96,2)
        self.focus=nn.Linear(97,1)
        self.context=nn.Sequential(nn.Linear(97*6,96),nn.GELU(),nn.Dropout(.15))
        self.src=nn.Linear(96,24)
        self.dst=nn.Linear(96,24)
        self.bilinear=nn.Parameter(torch.randn(3,25,25)*.045)
        self.intent=nn.Linear(d,3)
        self.register_buffer('center',torch.zeros(d))
        self.register_buffer('std',torch.ones(d))
    def word(self,x):
        end=.5*(x[:,1,1:].float()+x[:,2,1:].float())
        return torch.cat((x[:,3,1:].float(),x[:,4,1:].float(),end),-1)
    @torch.no_grad()
    def adapt(self,x,m):
        sums=torch.zeros_like(self.mean)
        squares=torch.zeros_like(sums)
        for a,b in zip(x.split(96),m.split(96),strict=True):
            z=self.word(a)*b[:,:,None]
            sums+=z.sum((0,1));squares+=z.square().sum((0,1))
        self.mean[:]=sums/m.sum()
        self.scale[:]=(squares/m.sum()-self.mean.square()).clamp_min(1e-10).sqrt()
        self.center[:],self.std[:]=moments(x[:,1,0].float(),torch.ones_like(x[:,0,:1,0]).float())
    def forward(self,x,meta):
        m=meta[:,:,2]>0
        u=((self.word(x)-self.mean)/self.scale).clamp(-6,6)
        h=F.gelu(self.project(F.dropout(u,.15,self.training)))
        h=torch.cat((h,meta[:,:,3:].float()*4),-1)*m[:,:,None]
        tags=self.tag(h)
        logits=tags[:,:,2:].amax(2)-tags[:,:,:2].amax(2)+self.focus(h).squeeze(2)
        attention=logits.masked_fill(~m,-1e4).softmax(1)
        relation=(h*attention[:,:,None]).sum(1,keepdim=True).expand_as(h)
        tmp=F.pad(h,(0,0,2,2))
        ctx=self.context(torch.cat([tmp[:,:-4],tmp[:,1:-3],h,tmp[:,3:-1],tmp[:,4:],relation],-1))
        roles=self.role(ctx)
        a=F.pad(self.src(ctx).tanh(),(0,1),value=1)
        b=F.pad(self.dst(ctx).tanh(),(0,1),value=1)
        pair=(a[:,None]@self.bilinear)@b[:,None].transpose(-1,-2)
        entity=(tags[:,:,1]-torch.maximum(tags[:,:,0],tags[:,:,2:].amax(2))).masked_fill(~m,-1e4)
        rel=(tags[:,:,2:]-tags[:,:,:2].amax(2,keepdim=True)).masked_fill(~m[:,:,None],-1e4).amax(1)
        score=pair+roles[:,None,:,0,None]+roles[:,None,None,:,1]+entity[:,None,:,None]+entity[:,None,None,:]+rel[:,:,None,None]
        valid=(meta[:,:,0]!=0)
        pairs=valid[:,:,None]&valid[:,None,:]&~torch.eye(m.size(1),device=x.device,dtype=torch.bool)
        score=score.masked_fill(~pairs[:,None],-1e4)
        intent=self.intent(((x[:,1,0].float()-self.center)/self.std).clamp(-6,6))
        joint=torch.cat((intent[:,0:1].maximum(intent[:,2:3]),score.flatten(1)+intent[:,1:2]),1)
        return joint,tags,intent,roles
def decode_heads(pointer,x,meta,extent):
    joint,tags,intent,_=pointer(x,meta)
    # Device-only decode. The pair index also encodes the relation.
    k=meta.size(1)
    values,ix=joint.topk(2,1)
    best=(ix[:,0]-1).clamp_min(0)
    src,dst,r=best//k%k,best%k,best//(k*k)
    batch=torch.arange(len(x),device=x.device)
    m=meta[:,:,2]>0
    tag=tags.argmax(2)*m
    pos=tag>=2
    count=pos.sum(1)
    nonzero=(tag==1)&(meta[:,:,0]!=0)
    read=(intent.argmax(1)==2)&(count>=1)&(count<=4)&(nonzero.sum(1)==1)
    src=torch.where(read,nonzero.long().argmax(1),src)
    qcode=(((tag-1).clamp_min(0)<<(2*(count[:,None]-pos.cumsum(1)).clamp(0,3)))*pos).sum(1)
    write=(ix[:,0]!=0)&(intent.argmax(1)==1)&(count==1)&(nonzero.sum(1)>=2)
    arg=meta[batch,src,0]*(read|write)
    code=(r+1)*write+qcode*read
    value=meta[batch,dst,0]*write
    # SPANCONF extent, gap and short span penalties over two endpoints and relation evidence.
    loc=torch.stack((src,dst,pos.long().argmax(1)),1).sort(1).values
    spans3=meta[batch[:,None],loc]
    left,right=spans3[:,:,1],spans3[:,:,2]
    penalty=(extent-meta[:,0,1]-48).relu()+(left[:,1:]-right[:,:-1]-24).relu().sum(1)+6*(4-right+left).relu().sum(1)
    priority=((values[:,0]-values[:,1])-.5*penalty).contiguous().view(torch.int32).long()&0xffffffff
    return torch.stack((arg,code,value,priority*write),1)
