from pathlib import Path
import runpy,collections,json
b=runpy.run_path('deliverable/miner/build_init_lean_sft.py')
t=b['load'](b['WORK']/'syntax.json')
src=b['sources']()
counts=collections.Counter()
for m,rows in t.items():
 d=src[m].encode()
 for r in rows:
  counts['all']+=1
  if not b['multi'](r):continue
  counts.update(dict(full=1,cont=int(bool(b['continuation'](d,r))),hints=int(bool(r['refs'])),have=len(list(b['bridges'](d,r))),repair=int(bool(list(b['mutations'](d,r))))))
print(len(t),counts,counts.total()-counts['all'])
from collections import Counter
print('Unmutated')
for m,rows in t.items():
 d=src[m].encode()
 for r in rows:
  if b['multi'](r) and not list(b['mutations'](d,r)):print(r['name'],d[r['start']:r['stop']][:180])
print('duplicates',Counter(r['name'] for m,rows in t.items() for r in rows).most_common(1))
