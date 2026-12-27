import os, sys
from pathlib import Path
if os.environ.get('CUDA_VISIBLE_DEVICES') != '' or os.environ.get('WEIGHTS') != '0':
    raise SystemExit('CPU only')
sys.path.insert(0, str(Path(sys.argv[1]).resolve()))
import torch
from model import Config, Model
torch.set_num_threads(1)
torch.set_default_device('cpu')
torch.random.default_generator.manual_seed(829)
m = Model(Config(vocab_size=16, d_model=8, n_layers=2, n_heads=2, n_kv_heads=1,
                 d_ff=16, max_seq_len=8, sliding_window=4, global_attention_every=2,
                 use_mtp=False, grad_checkpointing=False)).eval()
tokens = torch.tensor([[2,1,4,0],[3,1,4,0]])
edges = []
def capture(layer, args, kw):
    edges.append(bool(kw['attn_mask'][0,0,2,0]))
for layer in m.layers:
    layer.register_forward_pre_hook(capture, with_kwargs=True)
print(torch.__version__, tokens.device)
with torch.inference_mode():
    for padded in (True,False):
        edges.clear()
        valid = torch.ones_like(tokens, dtype=torch.bool)
        valid[:,-1] = not padded
        logits = m(tokens,eos_token_id=1,key_padding_mask=valid)
        delta = (logits[0,2]-logits[1,2]).abs().max().item()
        print(padded,edges,delta)
        exposed = padded and sys.argv[2] == 'base'
        if edges != [exposed]*2 or (delta>0) != exposed: raise ValueError()
