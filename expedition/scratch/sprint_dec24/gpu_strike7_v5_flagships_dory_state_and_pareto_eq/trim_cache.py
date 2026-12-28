from pathlib import Path
import json,sys
for mode in sys.argv[1:]:
 root=Path('temporary')/mode
 if mode not in ('hybrid','dense','robust') or root.is_symlink():raise ValueError(mode)
 q=json.loads(Path('deliverable/results/quality-'+mode+'.json').read_text())
 if 'v5' not in q['arms']:raise ValueError('not scored')
 keep={x['selected'] for x in q['sweep'].values()}|{'nf','allnf','alleq0'}
 if Path('deliverable/results/decode-'+('hybrid' if mode=='robust' else mode)+'.mib').is_file():keep=set()
 freed=0
 for p in root.glob('*.safetensors'):
  arm,item=p.name.split('-',1)
  if arm in keep:continue
  if arm not in ('nf','allnf',*[prefix+str(k) for prefix in ('eq','alleq') for k in range(4)]) or not item.startswith(('lm_head.','model.')) or p.is_symlink():raise ValueError(p)
  freed+=p.stat().st_size
  p.unlink()
 print(mode,freed,keep)
