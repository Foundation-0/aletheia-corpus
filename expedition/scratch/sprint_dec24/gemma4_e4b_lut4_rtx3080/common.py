import json,hashlib,math,sys
from pathlib import Path
from safetensors import safe_open
import torch
HOME=Path.home()
HERE=Path(__file__).resolve().parent
BASE=HOME/'.cache/huggingface/hub/models--google--gemma-4-E4B-it/snapshots/4ecc2ba63bcac23ba4a767fc87025b1450f84c9c'
DEST=HOME/'hf-releases/gemma-4-e4b-it-spheremap-v2/tier2_cuda_metal_ih4'
def check(ok,msg):
    if not ok: raise RuntimeError(msg)
check(DEST.resolve()==DEST,'unsafe output')
def read(p): return json.loads(Path(p).read_text())
def save(p,obj):
    p=Path(p)
    t=p.with_suffix('.tmp')
    t.write_text(json.dumps(obj,indent=2,allow_nan=False)+'\n')
    t.replace(p)
def sha(p):
    with Path(p).open('rb') as f: return hashlib.file_digest(f,'sha256').hexdigest()
with safe_open(BASE/'model.safetensors',framework='pt') as f: INDEX=dict.fromkeys(f.keys(),'model.safetensors')
def load(k):
    with safe_open(BASE/INDEX[k],framework='pt') as f: return f.get_tensor(k)
def down(i): return f'model.language_model.layers.{i}.mlp.down_proj.weight'
def fmt(k,shape):
    if not k.startswith(('model.language_model.','lm_head.')): return 'omit'
    if len(shape)!=2 or shape[0]<=32: return 'original'
    check(shape[1]%64==0,k)
    return 'w8' if k.endswith(('embed_tokens.weight','embed_tokens_per_layer.weight')) else 'ih4'
def inventory():
    out={}
    for s in sorted(set(INDEX.values())):
        with safe_open(BASE/s,framework='pt') as f:
            for k in f.keys():
                x=f.get_slice(k)
                shape=x.get_shape()
                out[k]=dict(shape=shape,dtype=x.get_dtype(),codec=fmt(k,shape),shard=s)
    check(set(out)==set(INDEX),'upstream inventory')
    check(sum(v['codec']=='ih4' for v in out.values())==379,'count')
    return out

import time,os,gc
import torch.nn.functional as F
import numpy as np
sys.path.insert(1,str(DEST))
import gemma4_spheremap as rt
ROOT=HOME/'hf-releases/gemma-4-e4b-it-spheremap-v3-lut4'
TMP=ROOT/'.work'
check(ROOT.resolve()==ROOT and TMP.resolve()==TMP,'path')
PRIOR=read(DEST/'eval_r1_fused_receipt.json')
P=PRIOR['protocol']
rev='b08601e04326c79dfdd32d625aee71d232d685c3'
def tokenizer():
    from transformers import AutoTokenizer
    return AutoTokenizer.from_pretrained(DEST,local_files_only=True)
def corpus(split,tok):
    import pyarrow.parquet as pq
    file=next((HOME/'.cache/huggingface/hub/datasets--Salesforce--wikitext/snapshots'/rev/'wikitext-2-raw-v1').glob(split+'*.parquet'))
    data='\n\n'.join(pq.ParquetFile(file).read(columns=['text'])['text'].to_pylist())
    ids=tok.encode(data,add_special_tokens=False)
    digest=lambda a:hashlib.sha256(json.dumps(a).encode()).hexdigest()
    if split=='test': check(digest(ids[:512])=='472cdbc06e25bc9bf8a59f8cce562eecd96a5c0abb407c62deaad6c958dffd47','prior WikiText window')
    return ids,dict(dataset='Salesforce/wikitext',subset='wikitext-2-raw-v1',revision=rev,split=split,
        parquet_sha256=sha(file),tokens=len(ids),ids_json_sha256=digest(ids),first_512_sha256=digest(ids[:512]),
        windows=(len(ids)+511)//512,join='Two newlines between every row, no special tokens. Python json.dumps of the list of integers for hashes.',
        window='Non-overlapping 512 targets, BOS 2 per window, include final partial window.')
def batch(ids):
    y=torch.tensor(ids,dtype=torch.long,device='cuda')
    b=(len(ids)+511)//512
    x=F.pad(y,(0,b*512-len(ids))).reshape(b,512)
    return F.pad(x[:,:-1],(1,0),value=2),y
def numbers(a):
    n,nll,kl,hits=a
    return dict(tokens=int(n),nll_sum=float(nll),ppl=math.exp(nll/n),kl=float(kl/n),top1_matches=int(hits),top1_pct=100*hits/n)
def save_tensor(t,file):
    t.contiguous().cpu().view(torch.int16).numpy().tofile(file)
def get_tensor(file):
    return torch.from_numpy(np.fromfile(file,dtype=np.int16)).view(torch.bfloat16).cuda()
def capped(head,x):
    return torch.tanh(head(x)/30.)*30.
def scored(z,y,ref=None):
    q=F.log_softmax(z.float(),dim=-1)
    nll=-q.gather(1,y[:,None]).flatten()
    if ref is not None:
        p=F.log_softmax(ref.float(),dim=-1)
        kl=(p.exp()*(p-q)).sum(1,dtype=torch.float64)
        hit=z.argmax(1)==ref.argmax(1)
    else:
        kl=torch.zeros_like(nll,dtype=torch.float64)
        hit=torch.ones_like(nll)
    return torch.stack([torch.ones_like(nll),nll,kl,hit],dim=1)
def load_model(arm):
    if arm=='bf16':
        from teacher import reference
        return reference()
    if arm=='ih4': m=rt.load_packed(DEST,'cuda')
    else:
        import gemma4_lut4 as v3
        m=v3.load_packed(TMP/arm,'cuda')
    check(m.lm_head.data is m.model.embed_tokens.data and m.model.embed_tokens_per_layer.data.is_pinned(),'residency')
    return m
