"""Exploratory only. First training batch, treatment Q and K held fixed within each comparison."""
import json
import math
import os
from pathlib import Path
import sys

if os.environ.get('CUDA_VISIBLE_DEVICES') != '' or os.environ.get('HF_HUB_OFFLINE') != '1':
    raise RuntimeError('CPU offline only')
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import pilot_stage1_v1_1 as p
from safetensors.torch import load_file
import torch

torch.set_num_threads(1)
torch.use_deterministic_algorithms(True)
@torch.inference_mode()
def probe(model, batch):
    x = batch[:,:-1]
    e = model.tokens(x)
    layer = model.blocks[0]
    q,k,_ = layer.qkv(layer.norm(e+model.positions.weight)).view(16,128,3,5,32).permute(2,0,3,1,4)
    scores = (q[:,0]@k[:,0].transpose(-1,-2))/math.sqrt(32)
    t = torch.arange(24,128)
    idx = t[:,None]+1-torch.tensor(p.M['lags'])[None,:]
    hits = x[:,idx] == batch[:,t+1,None]
    result = {}
    for name,mix in p.CFG['arms'].items():
        bias = p.attention_bias(e[:,:,:16],mix)
        a = (scores+bias).masked_fill(model.mask, -math.inf).softmax(-1)
        mass = a[:,t[:,None],idx].double()
        result[name] = dict(all=mass.sum(-1).mean().item(), matching=(mass*hits).sum(-1).mean().item())
    extra = result['lag']['all'] - result['plain']['all']
    correct = result['lag']['matching'] - result['plain']['matching']
    return dict(matches=int(hits.sum()),mass=result,nonmatching_fraction=1-correct/extra)

rows = p.dataset(p.read_plan('train'))
batch = p.tensor(rows)[p.ordering(len(rows))[0]]
model = p.initialized('lag').eval()
initial = probe(model,batch)
path = p.ROOT/'lag.safetensors'
p.require(p.digest(path.read_bytes())==json.loads((p.ROOT/'freeze.json').read_bytes())['models']['lag'],'drift')
model.load_state_dict(load_file(str(path),device='cpu'),strict=True)
print(json.dumps(dict(initial=initial,trained=probe(model,batch)),indent=2))
