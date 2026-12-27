import json,hashlib,math,sys
from pathlib import Path
from safetensors import safe_open
import torch
HOME=Path.home()
HERE=Path(__file__).resolve().parent
BASE=HOME/'.cache/huggingface/hub/models--Qwen--Qwen3.5-9B/snapshots/c202236235762e1c871ad0ccb60c8ee5ba337b9a'
DEST=HOME/'hf-releases/qwen3.5-9b-spheremap-v2/tier2_cuda_metal_ih4'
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
INDEX=read(BASE/'model.safetensors.index.json')['weight_map']
def load(k):
    with safe_open(BASE/INDEX[k],framework='pt') as f: return f.get_tensor(k)
def down(i): return f'model.language_model.layers.{i}.mlp.down_proj.weight'
def fmt(k,shape):
    if not k.startswith(('model.language_model.','lm_head.')): return 'omit'
    if len(shape)!=2 or shape[0]<=32: return 'original'
    check(shape[1]%64==0,k)
    return 'w8' if k.endswith(('embed_tokens.weight','lm_head.weight')) else 'ih4'
def inventory():
    out={}
    for s in sorted(set(INDEX.values())):
        with safe_open(BASE/s,framework='pt') as f:
            for k in f.keys():
                x=f.get_slice(k)
                shape=x.get_shape()
                out[k]=dict(shape=shape,dtype=x.get_dtype(),codec=fmt(k,shape),shard=s)
    check(set(out)==set(INDEX),'upstream inventory')
    check(sum(v['codec']=='ih4' for v in out.values())==200,'count')
    return out
