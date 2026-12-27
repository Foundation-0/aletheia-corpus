"""Compare attention edges to a direct interval predicate on CPU."""
from itertools import product
from pathlib import Path
import os, sys
if os.environ.get("CUDA_VISIBLE_DEVICES") != "" or os.environ.get("WEIGHTS") != "0":
    raise SystemExit("CPU required")
sys.path.insert(0, str(Path("audit/Superintelligence-4/src").resolve()))
import torch
from model import Config, Model
torch.set_num_threads(1)
torch.set_default_device('cpu')
torch.random.default_generator.manual_seed(1)
m = Model(Config(vocab_size=16, d_model=8, n_layers=2, n_heads=2, n_kv_heads=1,
                 d_ff=16, max_seq_len=8, sliding_window=3, global_attention_every=2,
                 use_mtp=False, grad_checkpointing=False)).eval()
T = 5
rows = list(product((0,1,2,3),repeat=T))
tokens = torch.tensor([[1 if n&1 else 2 for n in row] for row in rows])
valid = torch.tensor([[n>=2 for n in row] for row in rows])
masks = {}
def tap(layer,args,kw):
    masks[layer.local] = kw['attn_mask'][:,0].tolist()
for layer in m.layers:
    layer.register_forward_pre_hook(tap,with_kwargs=True)
count = 0
for eos in [1,None]:
    with torch.inference_mode():
        m(tokens,eos_token_id=eos,key_padding_mask=valid)
    for i,row in enumerate(rows):
        for local,q,k in product([True,False],range(T),range(T)):
            if row[q]<2 and k!=q: continue
            expected = q==k or (k<q and row[k]>=2 and (not local or q-k<3)
                                and (eos is None or 3 not in row[k:q]))
            if expected!=masks[local][i][q][k]: raise ValueError((row,local,q,k))
            count+=1
print('mask oracle:',len(rows),'rows with and without EOS,',count,'checks passed')
