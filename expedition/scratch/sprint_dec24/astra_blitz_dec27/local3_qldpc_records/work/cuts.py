import json,itertools,collections
exec(open('cut.py').read().split('for f in glob')[0])
def options(H,mask,n,need):
 rows=[r for r in H if set(mask).isdisjoint(r)]
 rank0=rank(rows)
 return [i for i in range(n) if i not in mask and rank([r for r in rows if i not in r])==rank0-1]
for f in ['96-26-8-b','100-16-10','160-16-12','160-44-10']:
 n=int(f.split('-')[0])
 for h in json.load(open(f+'.json')).values():
  for j in range(0,n,n//4):
   t=options(h,[j],n,0)
   print(f,j,len(t),t[:10])
