import json
from pathlib import Path
base=Path('[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/pr_k_alphatensor_witt/certs/')
a=json.loads((base/'alphatensor_20_f2_schemes.json').read_text())
def save(code,t):
 Path(code+'.in').write_text(str(len(t))+' '+' '.join(code[:3])+'\n'+''.join('%d %d %d\n'%tuple(x) for x in t))
for s in a['schemes']:
 code=''.join(map(str,s['shape']))
 if code in ('445','455','345','355'):
  save(code,s['terms_bitmasks'])
b=json.loads((base/'flip_445_r63_integer_escape.json').read_text())
save('445z',[[sum((v%2)<<i for i,v in enumerate(f)) for f in t] for t in b['integer_terms_row_major']])
def save_int(code,shape,terms):
 Path(code+'.z').write_text(str(len(terms))+' '+' '.join(map(str,shape))+'\n'+''.join(' '.join(map(str,sum(t,[])))+'\n' for t in terms))
save_int('445z',[4,4,5],b['integer_terms_row_major'])
if Path('455.in.json').is_file():
 save_int('455',[4,5,5],json.loads(Path('455.in.json').read_text())['lift_terms_row_major'])
for code in ('345','355','455'):
 path=Path(code+'.in.sign.json')
 if path.exists():
  data=json.loads(path.read_text())
  save_int(code+'.sign',data['shape'],data['lift_terms_row_major'])
Path('445z.seed.json').write_text(json.dumps({'shape':b['shape'],'rank':b['rank'],'terms_bitmasks':[[sum((v%2)<<i for i,v in enumerate(f)) for f in t] for t in b['integer_terms_row_major']],'lift_terms_row_major':b['integer_terms_row_major']},separators=(',',':'))+'\n')
