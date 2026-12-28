import os,sys,json
from pathlib import Path
W=Path(os.environ['W'])
for slug in sys.argv[1:]:
 h=json.loads((W/'h'/f'{slug}.json').read_text())
 n,k,d=map(int,slug.split('-')[:3])
 x,z=h['X'],h['Z']
 print(slug,n,len(x),len(z),max(map(len,x+z)))
 for r in x+z:print(len(r),*r)
 print(d)
