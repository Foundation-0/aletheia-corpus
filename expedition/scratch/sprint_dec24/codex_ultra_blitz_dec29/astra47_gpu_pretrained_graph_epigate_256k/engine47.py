from design47 import *
import torch, numpy as np, gc
from tokenizers import Tokenizer
from transformers import AutoModel
from torch import nn
import torch.nn.functional as F
def cuda(x,dtype=None):return torch.as_tensor(x,device='cuda',dtype=dtype)
def fingerprint(model):
    h=hashlib.sha256()
    for n,x in sorted(model.named_parameters()):
        check(not x.requires_grad and x.dtype==torch.bfloat16 and x.is_cuda,'unfrozen')
        h.update(n.encode()+b'\0')
        h.update(x.detach().cpu().contiguous().view(torch.uint8).numpy().tobytes())
    return h.hexdigest()
class Encoder:
    def __init__(self,model,label):
        self.kind=model
        p=snapshot(model);self.label=label
        for f,h in obj('PREREGISTRATION.json')['models'][model]['files'].items():check(digest(p/f)==h,'checkpoint')
        self.tok=Tokenizer.from_file(str(p/'tokenizer.json'))
        self.net=AutoModel.from_pretrained(str(p),local_files_only=True,dtype=torch.bfloat16,attn_implementation='sdpa').requires_grad_(False).eval().cuda()
        self.depth=len(self.net.layers);self.d=self.net.config.hidden_size
        self.before=fingerprint(self.net);self.start=time.time_ns()
        print('loaded',model,self.depth,self.d,self.before)
    def finish(self):
        after=fingerprint(self.net)
        check(self.before==after,'drift')
        dump(f'raw/{self.label}.freeze.json',dict(worker=self.label,model=self.kind,parameters=sum(x.numel() for x in self.net.parameters()),trainable=0,before=self.before,after=after,start=self.start,end=time.time_ns()))
    def encode(self,ss):
        return self.tok.encode_batch(ss,add_special_tokens=False)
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
    def features(self,ss,ptr=False,onlyptr=False):
        enc=self.encode(ss)
        arrays=[];xs=[];spans=[]
        for start in range(0,len(ss),128):
            group=enc[start:start+128]
            n=len(group);lens=[len(e.ids) for e in group]
            width=max(lens)
            check(0<min(lens) and width<=256,'feature length')
            ids=cuda([e.ids+[0]*(width-len(e.ids)) for e in group])
            ix=torch.arange(n,device='cuda');last=cuda(lens)-1
            mask=(torch.arange(width,device='cuda')[None,:]<=last[:,None])[:,:,None]
            outs=[]
            for j,h in self.layers(ids,8 if onlyptr else 999):
                if ptr and j==8:
                    for s,e in zip(ss[start:start+n],group):
                        spans.append(wordspans(s,e))
                    lookup=[[w[2]+1 for w in row]+[0]*(24-len(row)) for row in spans[-n:]]
                    xs.append(F.pad(h,(0,0,1,0))[ix[:,None],cuda(lookup)])
                if not onlyptr:
                    outs.append(torch.stack([h[ix,last].float(),(h*mask).sum(1,dtype=torch.float32)/(last[:,None]+1)]))
            if not onlyptr:arrays.append(torch.stack(outs,1))
        return (torch.cat(arrays,2) if arrays else None,torch.cat(xs) if xs else None,spans,[len(e.ids) for e in enc])
def wordspans(s,e):
    matches=list(re.finditer('[A-Za-z]+',s))[-24:]
    ends={end:i for i,(a,end) in enumerate(e.offsets)}
    return [(m.start(),m.end(),ends[m.end()]) for m in matches if m.end() in ends]
class Pointer(nn.Module):
    def __init__(self):
        super().__init__()
        self.proj=nn.Linear(960,64,bias=False)
        self.head=nn.Sequential(nn.Linear(5*64,64),nn.ReLU(),nn.Linear(64,6))
    def forward(self,x):
        h=self.proj(F.normalize(x.float(),dim=-1)*31)
        return self.head(F.pad(h,(0,0,2,2)).unfold(1,5,1).flatten(2))
def pred(z,x):
    a=(x-z[0])/z[1]
    h=a@z[2]+z[3]
    return h if len(z)==4 else h.relu()@z[4]+z[5]
def predict_all(z,x):
    a=(x-z[0])/z[1]
    h=torch.bmm(a,z[2])+z[3]
    return h if len(z)==4 else torch.bmm(h.relu(),z[4])+z[5]
def variants(p):
    return [(pool,head) for pool in ['terminal','mean'] for head in ['linear','mlp']]
def load_heads(m,seed):
    return torch.load(f'raw/{m}{seed}.pt',map_location='cuda',weights_only=True)
def chosen(m,seed):
    pick=obj('LOCK.json')['choices'][f'{m}{seed}']
    z=load_heads(m,seed)
    head=[u[pick['layer']].clone() for u in z[pick['variant']]]
    ptr=Pointer().cuda().eval()
    ptr.load_state_dict(z['ptr'])
    return pick,head,ptr
