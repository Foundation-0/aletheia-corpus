from pathlib import Path
import sys,os
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
os.environ['TOKENIZERS_PARALLELISM']='false'
import stage1_runtime_v1_1 as rt
import torch
with torch.inference_mode():
    rt.set_runtime('cpu')
    m=rt.teacher(rt.p.model_pins(full=True),'cpu')
    x=torch.tensor([[m.config.bos_token_id,1,2,3]])
    t=rt.logits(m,x,torch.ones_like(x,dtype=torch.bool))
    kv=m(x,use_cache=True,logits_to_keep=1).past_key_values
    y=m(x[:,:1],past_key_values=kv,use_cache=True,logits_to_keep=1).logits
    rt.p.require(torch.isfinite(t).all() and torch.isfinite(y).all(),'nonfinite synthetic')
    print('Synthetic CPU forward and cached step PASS',t.shape,y.shape)
