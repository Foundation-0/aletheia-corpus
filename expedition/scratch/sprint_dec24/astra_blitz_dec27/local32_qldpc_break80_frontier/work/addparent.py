import json,hashlib
from pathlib import Path
p=Path('parents.json')
a=json.loads(p.read_bytes())
for label,q in [('940-94-11',47),('984-82-13',41),('672-86-18',42),('546-78-15',39),('630-72-18',35)]:
 src=Path(label+'.json').read_bytes()
 base={s:[[list(divmod(x,q)) for x in row]for row in r[::q]] for s,r in json.loads(src)['checks'].items()}
 a[label]=dict(period=q,base=base,sha256=hashlib.sha256(src).hexdigest())
p.write_text(json.dumps(a))
import hunt
for t in (940,984,672,546,630):
 try:print(t,hunt.data(t,0)[3])
 except Exception as e:print(e)
