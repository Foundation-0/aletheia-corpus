"""Metadata grouping only. The C++ verifiers check all mathematical results."""
from collections import Counter, defaultdict
from pathlib import Path
import json,re
p=Path('runs')
agg=defaultdict(Counter)
for f in sorted(p.glob('*.log')):
 if f.name.startswith('probe'):continue
 rows=f.read_text().splitlines()
 stage,shape,*_=f.stem.split('_')
 key=('F2 R62' if stage=='r3' else ('Z ' if stage=='z' else 'F2 ')+shape)
 lines=' '.join(rows)
 data={k:int(x) for k,x in re.findall(r'\b(steps|flips|plus|drops|red|reductions) (\d+)',lines)}
 if 'red' in data:data['reductions']=data.pop('red')
 if stage=='z':data['drops']=int('DROP' in lines)
 assert 'flips' in data and 'drops' in data
 agg[key].update(data)
for k in sorted(agg):print(k,dict(agg[k]))
def info(f):
 a=json.loads(f.read_text());return {k:a[k] for k in ('rank','full_jacobian_rank','witness_weight','carry_sum','num_cells','f2_errors','verified_modulus')}
files=sorted(p.glob('r[12]*.in.json'))
assert len(files)==len(set(tuple(sorted(map(tuple,json.loads(x.read_text())['terms_bitmasks'])))for x in files))==30
out={'counts_excluding_fixed_rank_probes':agg,'drops':{str(x):info(x) for x in files}}
Path('search_summary.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')
