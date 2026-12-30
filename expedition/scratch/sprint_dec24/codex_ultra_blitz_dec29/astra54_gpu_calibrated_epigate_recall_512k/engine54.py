"""All task predictions are functions of frozen features. Generic spans only provide copy addresses."""
from engine52 import *
from bank54 import PROMPTS
class Frozen(Encoder):
    @torch.no_grad()
    def embed(self,ids,index,full=False):
        first,last=index.unbind(-1)
        ix=torch.arange(len(ids),device=ids.device)[:,None]
        col=torch.arange(ids.size(1),device=ids.device)
        include=(col>=first[:,:,None]) & (col<=last[:,:,None])
        pool=(include.float()/include.sum(2,keepdim=True)).bfloat16()
        states={}
        for j,h in self.layers(ids,999 if full else 22):
            if j in (8,10,17,22):states[j]=h[ix,last]
            if j==17:left=h[ix,first];avg=pool@h
            if j==22:left=.5*(left+h[ix,first]);avg=.5*(avg+pool@h)
        if full:self.net.norm(h)
        return torch.stack([states[j] for j in (10,17,22,8)]+[left,avg],1)
    @torch.no_grad()
    def score(self,texts,letters='ANR'):
        if not texts:return []
        check(self.net.config.tie_word_embeddings,'LM tie')
        ids=[self.tok.encode(w,add_special_tokens=False).ids for w in letters]
        check(all(len(x)==1 for x in ids),'token')
        weight=self.net.embed_tokens.weight[cuda([x[0] for x in ids])]
        enc=self.encode([wrap(s) for s in texts])
        out=[None]*len(enc)
        for lo,width,size in [(0,96,16),(96,144,16),(144,384,8)]:
            ix=[i for i,e in enumerate(enc) if lo<len(e.ids)<=width]
            for j in range(0,len(ix),size):
                group=ix[j:j+size]
                batch=np.zeros((size,width),dtype=np.int64)
                last=[0]*size
                for l,i in enumerate(group):
                    batch[l,:len(enc[i].ids)]=enc[i].ids;last[l]=len(enc[i].ids)-1
                for _,h in self.layers(cuda(batch)):pass
                z=self.net.norm(h[torch.arange(size,device='cuda'),cuda(last)])
                scores=F.log_softmax(F.linear(z.float(),weight.float()).double(),1).tolist()
                for i,s in zip(group,scores):out[i]=s
        check(None not in out,'prompt bucket')
        return out
    def prompts(self,ss,axes=True,three=True):
        values=[self.score([p.format(clause=s) for s in ss],letters) if enabled else [None]*len(ss)
                for p,letters,enabled in zip(PROMPTS,['ANR','AN','AR'],[three,axes,axes],strict=True)]
        return list(zip(*values,strict=True))

class Pointer(Biaffine):
    def __init__(self,d):
        nn.Module.__init__(self)
        self.register_buffer('mean',torch.zeros(4*d))
        self.register_buffer('scale',torch.ones(4*d))
        self.project=nn.Linear(4*d,160)
        self.tag=nn.Linear(160,5)
        self.role=nn.Linear(160,2)
        self.focus=nn.Linear(160,1)
        self.context=nn.Sequential(nn.Linear(160*6,160),nn.GELU(),nn.Dropout(.15))
        self.src=nn.Linear(160,32)
        self.dst=nn.Linear(160,32)
        self.bilinear=nn.Parameter(torch.randn(3,33,33)*.045)
        self.intent=nn.Linear(d,3)
        self.register_buffer('center',torch.zeros(d))
        self.register_buffer('std',torch.ones(d))
    def word(self,x):
        return torch.cat((x[:,4,1:],x[:,5,1:],.5*(x[:,1,1:]+x[:,2,1:]),.5*(x[:,0,1:]+x[:,3,1:])),dim=-1).float()
    def forward(self,x,meta):
        m=meta[:,:,2]>0
        u=((self.word(x)-self.mean)/self.scale).clamp(-6,6)
        h=F.gelu(self.project(F.dropout(u,.15,self.training)))
        h=h*m[:,:,None]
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

def candidates(pointer,x,meta):
    joint,tags,intent,_=pointer(x,meta)
    k=meta.size(1)
    values,ix=joint[:,1:].topk(2,1)
    best=ix[:,0]
    src,dst,r=best//k%k,best%k,best//(k*k)
    batch=torch.arange(len(x),device=x.device)
    tag=tags.argmax(2)*(meta[:,:,2]>0)
    pos=tag>=2
    count=pos.sum(1)
    valid=meta[:,:,0]!=0
    nonzero=(tag==1)&valid
    read=(intent.argmax(1)==2)&(count>=1)&(count<=4)&(nonzero.sum(1)==1)
    src=torch.where(read,nonzero.long().argmax(1),src)
    qcode=(((tag-1).clamp_min(0)<<(2*(count[:,None]-pos.cumsum(1)).clamp(0,3)))*pos).sum(1)
    write=(~read)&(valid.sum(1)>=2)
    arg=meta[batch,src,0]*(read|write)
    code=(r+1)*write+qcode*read
    value=meta[batch,dst,0]*write
    priority=(values[:,0]-values[:,1]).contiguous().view(torch.int32).long()&0xffffffff
    margin=values[:,0]-joint[:,0]
    return torch.stack([arg,code,value,priority*write,margin.contiguous().view(torch.int32).long()&0xffffffff],1)

WINDOW=8192
def batches(ss,es):
    check(len(ss)==len(es)<=WINDOW,'window bound')
    for lo,hi,size,k in [(0,16,160,16),(16,24,120,24),(24,32,96,32),(32,48,64,40),(48,80,40,40),(80,256,12,48)]:
        ix=[j for j,e in enumerate(es) if lo<len(e.ids)<=hi]
        for i in range(0,len(ix),size):
            js=ix[i:i+size]
            take=js+[js[-1]]*(size-len(js))
            yield js,prep([ss[j] for j in take],[es[j] for j in take],width=hi,count=k)
def stage1(enc,p,groups,n,full=False):
    out=[None]*n
    for js,(a,b,c,d) in groups:
        x=enc.embed(cuda(a),cuda(b),full)
        meta=cuda(c);m=meta[:,:,2]>0
        values=[]
        for key in ('ptr','mix','mlp'):
            net=p.get(key)
            v=candidates(net,x,meta) if net and key=='ptr' else net(x,m) if net else None
            values.append(v[:len(js)].tolist() if v is not None else [None]*len(js))
        for j,item in zip(js,zip(*values,strict=True),strict=True):out[j]=item
        del x,meta,m,v
    check(None not in out,'batch coverage')
    return out
