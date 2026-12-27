"""Post-hoc replay on the fixed algebra item. Does independent unpack change the decision?"""
from common import *
import evaluate as ev
import gc,types
from parity import oracle
from torch.nn import functional as F
def reference_forward(self,x):
    rows=[]
    for i in range(0,self.out_features,2048):
        w=oracle(self,i,i+2048,torch.float32)
        rows.append(F.linear(x.float(),w))
    return torch.cat(rows,dim=-1).to(x.dtype)
def decision(model,ids,tok):
    out=ev.hidden(model,ids,use=False).last_hidden_state[:,-1,:]
    logits=ev.checked(model.lm_head(out).float())[0]
    vals,keys=logits.topk(8)
    score={a:logits[tok.encode(a,add_special_tokens=False)[0]].item() for a in ('7','9')}
    return dict(first_token=tok.decode([int(logits.argmax())]),logits=score,margin_7_minus_9=score['7']-score['9'],
                top8=[[tok.decode([k]),v] for k,v in zip(keys.tolist(),vals.tolist())])
def run(s,mode):
    p=read('protocol.json')
    ids=p['prompt_ids'][1]
    tok=ev.transformers.AutoTokenizer.from_pretrained(DEST,local_files_only=True)
    bf=ev.reference()
    score,logits=ev.corpus(bf,p)
    check(score==read('bf16-base.json')['corpus'],'BF16 replay')
    out={'bf16':decision(bf,ids,tok)}
    del bf,logits
    gc.collect()
    torch.cuda.empty_cache()
    q=ev.rt.load_packed(DEST,'cuda')
    out['fused']=decision(q,ids,tok)
    past=None
    for i in ids:
        pred,past=ev.step(q,[i],past)
    out['one_at_a_time']=tok.decode([pred])
    del past
    for layer in q.modules():
        if isinstance(layer,ev.rt.PackedLinear) and layer.kind==2:
            layer.forward=types.MethodType(reference_forward,layer)
    out['sequential_trellis_fp32_linear']=decision(q,ids,tok)
    out['scope']='P2 first token. Independent sequential IH-4 unpack into FP32 row tiles with dense FP32 linear and BF16 output. W8 head and embedding unchanged.'
    print(out)
    save('diagnostic-'+mode+'.json',out)
