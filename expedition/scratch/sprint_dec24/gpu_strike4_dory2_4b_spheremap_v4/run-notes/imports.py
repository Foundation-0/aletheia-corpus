import ast,pathlib
src=pathlib.Path('src')
shared={'torch':'import torch','nn':'from torch import nn','F':'import torch.nn.functional as F','safe_open':'from safetensors import safe_open','Tokenizer':'from tokenizers import Tokenizer','Path':'from pathlib import Path','np':'import numpy as np','runtime':'import dory_lut4_v4 as runtime','stats':'import statistics as stats'}
for name in ['hashlib','time','sys','math','json','os','gc']: shared[name]='import '+name
modules={'common':'home hub rev src base root tmp v3 check read save digest tokenizer corpus Source CPUEmbedding Stream bf16 load'.split(),'quantize':'had signvec rotate'.split(),'decode':'warmed forward encode timing'.split(),'launch':['release']}
for p in src.glob('*.py'):
 t=p.read_text()
 if ' import *' not in t: continue
 names={n.id for n in ast.walk(ast.parse(t)) if isinstance(n,ast.Name)}
 lines=[stmt for k,stmt in shared.items() if k in names]
 for mod,keys in modules.items():
  include=sorted(set(keys)&names)
  if include and mod!=p.stem: lines.append('from '+mod+' import '+', '.join(include))
 before=next(line for line in t.splitlines() if ' import *' in line)
 p.write_text(t.replace(before,'\n'.join(lines)))
