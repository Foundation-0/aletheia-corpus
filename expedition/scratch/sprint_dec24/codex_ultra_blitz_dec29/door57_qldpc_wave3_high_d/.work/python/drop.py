from itertools import combinations
from pathlib import Path
import json,sys,functools
def span(cols):
 pivots={}
 for c in cols:
  while c:
   row=c.bit_length()-1
   if row in pivots:c^=pivots[row]
   else:pivots[row]=c;break
 return pivots
def residuals(v,pivots):
 out=0
 while v:
  row=v.bit_length()-1
  if row not in pivots:out^=1<<row
  v^=pivots.get(row,1<<row)
 return out
def search(n,rows,stop):
 cols=[sum(1<<i for i,v in enumerate(rows)if q in v)for q in range(n)]
 p=span(cols)
 red=len(rows)-len(p)
 classes=[residuals(1<<i,p) for i in range(len(rows))]
 table={0}
 for a,u in enumerate(cols):
  table.add(u)
  for b in range(a):
   t=u^cols[b];table.add(t)
   table.update(t^v for v in cols[:b])
 md=max(c.bit_count() for c in cols)
 neigh=[[cols[q]for q in row]for row in rows]
 def low(s,left):
  if s.bit_count()>md*left:return False
  if left<=3:return s in table
  if not s:return True
  for c in neigh[s.bit_length()-1]:
   if low(s^c,left-1):return True
  return False
 res=[];tot=0
 for count in range(1,min(4,red+1)+1):
  for ids in combinations(range(len(rows)),count):
   y=0
   for i in ids:y^=classes[i]
   if y:continue
   if count>1 and any(classes[i]==0 for i in ids):continue
   if count>2 and len({classes[i] for i in ids})<count:continue
   tot+=1
   tgt=sum(1<<i for i in ids)
   if not low(tgt,7):
    res.append(ids)
    if len(res)>=stop:return res,tot,red
 return res,tot,red
for slug in sys.argv[1:]:
 doc=json.load(open('.work/main/codes/'+slug+'.json'))
 for side in 'XZ':
  rows=doc['checks'][side]
  if max(map(len,rows))<8:continue
  res,tot,red=search(doc['n'],rows,12)
  print(slug,side,red,tot,len(res),res[:5],flush=True)
