import json,hashlib
from pathlib import Path
p=Path('parents.json')
a=json.loads(p.read_bytes())
for label,q in [('972-108-23',54),('828-96-20',46),('954-106-21',53),('912-234-22',114)]:
 src=Path('sources/'+label+'.json').read_bytes()
 base={s:[[list(divmod(x,q)) for x in row]for row in r[::q]] for s,r in json.loads(src)['checks'].items()}
 a[label]=dict(period=q,base=base,sha256=hashlib.sha256(src).hexdigest())
p.write_text(json.dumps(a))
import hunt
for t in (972,828,954,912,630,468):
 try:
  _,c,f,m,_=hunt.data(t,0)
  print(t,m, [sum(any(j==i for j,_ in row) for row in f['X']) for i in range(c)])
 except Exception as e: print(e)
