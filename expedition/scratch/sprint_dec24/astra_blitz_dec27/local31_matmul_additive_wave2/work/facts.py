exec(open('tri.py').read().split('print(len(P)')[0])
from pathlib import Path
for name in ['published','integer','binary']:
 def getmask(word):return sum(1<<i for i,v in enumerate(word) if v!='0')
 s=[tuple(map(getmask,line.split()))for line in Path('deliverable/data',name+'.txt').read_text().splitlines()[:15]]
 u=[red(prod(x,y))for x,y,z in s]
 h=echelon(u)
 def inside(v):
  for r in h:v=min(v,v^r)
  return v==0
 dictionary=set(P[a] for a in P if inside(a))
 print(name,len(h),len(dictionary))
 if name=='published':d=dictionary
 print('only',sorted(dictionary-d))
 print('not in support',sorted(dictionary-set((x,y)for x,y,z in s)))
 tt=triples(set(u))
 print('triples',len(tt))
 for a,b,c in it.combinations(tt,3):
  r=a+b+c
  if len(echelon(r))==6 and len({P[x][0]for x in r})==len({P[x][1]for x in r})==9:
   print([tuple(u.index(x)+1 for x in t)for t in [a,b,c]]);break
 print('nnz W',sum(z.bit_count() for x,y,z in s))
 print('W',[(i+1,c)for i,(a,b,c) in enumerate(s)])
