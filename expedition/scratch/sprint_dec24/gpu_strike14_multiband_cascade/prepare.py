import os,json
from pathlib import Path
p=Path(os.environ['PREV'])
s=Path(os.environ['OLD'])/'src'
def part(path,a='',b=''):
 t=path.read_text()
 return t[t.index(a):t.index(b) if b else None]
def write(name,*args):
 Path(name+'.py').write_text(''.join(args))
m=s/'models.py'
write('models',part(m,'','    def convert').replace('from safetensors.torch import save_file','').replace('Linear, compress, had, GAUSS','Linear, GAUSS').replace('        self.cache = Path(os.environ["BLOCK_CACHE"]) / mode\n        self.cache.mkdir(parents=True, exist_ok=True)\n',''),part(m,'    def packed','        with safe_open('),'        raise ValueError(arm)\n\n',part(m,'    def load','                if arm == "bnb"'),part(m,'                q, sc, d, book = self.packed'))
m=s/'packing.py'
write('packing',part(m,'','@triton.jit').replace('import triton\nimport triton.language as tl\n',''),part(m,'POS =','@triton.jit\ndef _normal'),part(m,'@lru_cache'))
m=s/'lens.py'
write('lens',part(m,'','def spectrum'),part(m,'def apply','def fit_kl'))
m=p/'calibrate_cascade.py'
write('reference',part(m,'','def permute'),part(m,'def trace_teacher','def spectrum'),part(m,'def branch','def describe'))
m=p/'eval_arms.py'
write('experiment',part(m,'','PRIOR ='),'sys.path.insert(0,str(HERE))\n',part(m,'import torch','from launch'),part(m,'from lens','from calibrate'), 'from reference import trace_teacher, branch, projection, estimate, install\nimport gc\n',part(s/'launch.py','def release','from meter'),part(m,'SPLITS =','def explicit_hook').replace('PRIOR / "results/lens.json"','HERE / "reference.json"'))
write('timing','import torch, hashlib, time, turbo\nfrom data import check\nfrom meter import integrate\n',part(m,'def trial','@torch.no_grad()').replace('        for layer, g in zip(model.model.layers, gains, strict=True):\n            install(layer, projection(layer).parts[1].clone(), g.cuda())','        gains(model)'))
m=s/'check_inputs.py'
write('fingerprint',part(m,'','    small=').replace('parents[1] / "results" / "inputs.json"','parent / "reference.json"').replace('    root =','    )["inputs"]\n    root =').replace('    )\n    )["inputs"]','    )["inputs"]'),'''
    fingerprints={label+"/"+str(f.relative_to(base)):sha(f)
        for base,label in [(root,"packed"),(source,"teacher")]
        for f in sorted(base.rglob("*")) if f.is_file()}
    print(json.dumps(fingerprints,indent=2))

if __name__=="__main__":
    main()
''')
j=json.loads((p/'results/summary.json').read_text())
for k in list(j['quality']):
 j['quality'][k]={a:j['quality'][k][a] for a in ['raw','cascade','diag_affine']}
q=json.loads((s.parent/'results/lens.json').read_text())
if q['sources']!=j['sources']:raise ValueError('sources')
for k in j['quality']:
 for a,b in [('raw','raw_v4_turbo'),('diag_affine','diag_affine')]:
  for key in ['ppl','kl','top1_pct']:
   if j['quality'][k][a][key]!=q['quality'][k][b][key.replace('_pct','')]:raise ValueError(key)
Path('reference.json').write_text(json.dumps({k:j[k] for k in ('revision','inputs','sources','quality')},indent=2))
