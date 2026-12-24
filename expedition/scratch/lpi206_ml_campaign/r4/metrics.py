import sys, json, hashlib
from pathlib import Path
sys.path.insert(0,str(Path('scripts').resolve()))
import cathedral as c, dflash_sweep as f, vision_smoke as v, torch
torch.set_num_threads(1)
g=torch.Generator().manual_seed(206)
x,w=[torch.randn(i,64,generator=g).bfloat16() for i in (257,64)]
a,b=c.gauge(w,x,(torch.arange(64)%9-4).to(torch.int8))
d=2.**torch.arange(-2,3).repeat(13)[:64]
z=(torch.eye(64)*d).bfloat16()
p,e=c.quantize((torch.full((8,1),7)/d).bfloat16(),z,-z.flip(0))
print(json.dumps([c.budget(),float((a.double()@b.double().T-w.double()@x.double().T).abs().max()),e,[f.observe(json.loads(Path(f'receipts/{s}-coding.response.json').read_text()),cap) for s,cap in [('plain',0),('draft',15)]],v.evaluate(v.CASES.__getitem__),hashlib.sha256(b''.join(map(v.image,range(12)))).hexdigest()],sort_keys=True))
