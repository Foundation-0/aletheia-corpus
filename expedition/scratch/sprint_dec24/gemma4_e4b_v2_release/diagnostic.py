"""Replay each first mismatched decision with independent dense unpack."""
from common import *
import evaluate as ev
import types
from parity import oracle
from torch.nn import functional as F

def reference_forward(self,x):
    rows=[]
    for i in range(0,self.out_features,2048):
        w=oracle(self,i,i+2048,torch.float32)
        if self.kind==8: w=w.bfloat16().float()
        rows.append(F.linear(x.float(),w))
    return torch.cat(rows,dim=-1).to(x.dtype)

def run(s,mode):
    p=read('protocol.json')
    tok=ev.transformers.AutoTokenizer.from_pretrained(DEST,local_files_only=True)
    b,q=[read(n+'-base.json')['examples'] for n in ('bf16','ih4')]
    out={}
    for i,key in enumerate(b):
        a,c=b[key]['token_ids'],q[key]['token_ids']
        if a==c: continue
        j=next(j for j,(u,v) in enumerate(zip(a,c)) if u!=v)
        out[key]=dict(position=j,bf16=a[j],packed=c[j],prompt=p['prompt_ids'][i],prefix=a[:j])
    def replay(model,kind):
        for k,d in out.items():
            logits,cache=ev.step(model,d['prompt'])
            for token in d['prefix']:
                logits,cache=ev.step(model,[token],cache)
            top=int(logits.argmax())
            d[kind]=dict(id=top,text=tok.decode([top]),margin_bf16_minus_ih4=float(logits[d['bf16']].float()-logits[d['packed']].float()))
            print(k,kind,d[kind])
    if out:
        model=ev.rt.load_packed(DEST,'cuda')
        replay(model,'fused')
        fused_score,fused_logits=ev.corpus(model,p)
        check(fused_score==read('ih4-base.json')['corpus'],'packed reproduction')
        for layer in model.modules():
            if type(layer) is ev.rt.PackedLinear:
                layer.forward=types.MethodType(reference_forward,layer)
        replay(model,'dense_fp32')
        dense_score,dense_logits=ev.corpus(model,p)
        diff=ev.compare(fused_logits,dense_logits)
        save('dense-chat.json',dict(dense=dense_score,top1=diff['top1'],kl_fused_to_dense_nats=diff['kl_bf16_to_ih4_nats']))
        print('Independent chat',dense_score,diff)
        del dense_logits,fused_logits
        for k,d in out.items():
            check(d['packed']==d['fused']['id'],k+' reproduction')
            d['unpack_confirms']=d['dense_fp32']['id']==d['packed']
        src=ev.rt.architecture(BASE,"cuda")
        weight=torch.nn.Parameter(load("model.language_model.embed_tokens.weight").cuda(),requires_grad=False)
        src.model.embed_tokens.weight=weight
        src.lm_head.weight=weight
        src.model.embed_tokens_per_layer.weight=torch.nn.Parameter(load("model.language_model.embed_tokens_per_layer.weight"),requires_grad=False)
        model.model.embed_tokens=src.model.embed_tokens
        model.model.embed_tokens_per_layer=ev.HostPLE(src.model.embed_tokens_per_layer)
        model.lm_head=src.lm_head
        del src
        replay(model,'dense_ih4_bf16_embeddings')
    save('diagnostic-'+mode+'.json',out)
