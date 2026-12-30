import json,sys,itertools,os
from pathlib import Path
sys.path.insert(0,os.path.abspath('puncture'))
os.chdir('puncture')
from search import *
for file in sys.argv[1:]:
 f=Path(file).name
 print(f)
 a=json.load(open(f)); n,k,d=map(int,f.split('-')[:3])
 for u,v in ('XZ','ZX'):
  rows=a[u]
  low=exact_log(list(map(mask,rows)),list(map(mask,a[v])),n,d)
  print(u,len(low))
  allowed=[]
  for row in rows:
   if len(row)!=6:continue
   good=set()
   for x in combinations(row,3):
    if not any(mask(x)&r==mask(x) for r in low):good.add(tuple(x))
   allowed.append(len(good)//2)
  from collections import Counter
  print(Counter(allowed))
