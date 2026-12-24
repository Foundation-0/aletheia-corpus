import os,sys,json,torch,tempfile
from pathlib import Path
sys.path.insert(0,'scripts')
from unittest.mock import patch
from types import SimpleNamespace
import cathedral as c, evaluate_cathedral as j, stage_cathedral as st, load_cathedral as l
torch.set_num_threads(1)
torch.manual_seed(20261220)
class Tiny(torch.nn.Module):
 def __init__(self):
  super().__init__()
  self.model=torch.nn.Module()
  self.model.language_model=torch.nn.Module()
  self.model.language_model.layers=torch.nn.ModuleList()
  for i in range(52):
   m=torch.nn.Module()
   m.self_attn=torch.nn.Module()
   m.mlp=torch.nn.Module()
   for key in ['q','o','gate']:
    setattr(m.self_attn,key+'_proj',torch.nn.Linear(64,64,bias=False))
   for key in ['gate','up','down']:
    setattr(m.mlp,key+'_proj',torch.nn.Linear(64,64,bias=False))
   self.model.language_model.layers.append(m)
 def forward(self,input_ids,use_cache):
  for layer in self.model.language_model.layers:
   for op in (layer.self_attn.q_proj,layer.self_attn.o_proj,layer.mlp.up_proj,layer.mlp.down_proj):
    out=op(input_ids)
  return SimpleNamespace(logits=out)
with torch.inference_mode(), tempfile.TemporaryDirectory() as tmp:
 root=Path(tmp)
 m=Tiny()
 spread=torch.ones(64)
 spread[::11]=8
 for n,w in m.named_parameters():
  w.div_(spread)
  if '.0.self_attn.o_proj' in n:w.fill_(15)
 m.bfloat16()
 a,b=(torch.randn(2,2,128,64)*spread).bfloat16()
 shapes={n:tuple(p.shape) for n,p in m.named_parameters()}
 idx=root/'models/bf16'
 idx.mkdir(parents=True)
 (idx/l.INDEX).write_text(json.dumps(dict(weight_map=shapes)))
 layout=dict(parameters=len(shapes)*4096,bytes=sum(c.payload(v,*c.policy(n)) for n,v in shapes.items()))
 export=root/'export'
 export.mkdir()
 os.environ['SOURCE_COMMIT']='synthetic'
 with patch.object(torch.Tensor,'cuda',lambda self:self), patch.object(j,'N',256), patch.object(c,'ROOT',root), patch.object(c,'budget',return_value=layout),patch.object(st,'matrix_shapes',return_value=(shapes,0)):
  j.capture(m,a,b,root)
  receipt=j.apply(m,root,export)
  m2=l.restore(Tiny(),export,'cpu')
  c.require(j.fingerprint(m)==j.fingerprint(m2),'bad reload')
  print('PASS reload',len(shapes),sum(g['is_identity_gauge'] for g in receipt['gauges'].values()))
