from itertools import combinations
from pathlib import Path
import json,sys

def gf(rows):
 b={}
 for row in rows:
  v=sum(1<<i for i in row)
  while v and v.bit_length() in b:v^=b[v.bit_length()]
  if v:b[v.bit_length()]=v
 return list(b.values())

def canon(X,Z,n):
 A=gf(X)
 B=gf(Z)
 bases=[]
 for s in [A,B]:
  t=0
  counts=[0]*(n+1)
  tr=0
  vec=[0]*n
  for i in range(1,1<<len(s)):
   t^=s[(i&-i).bit_length()-1]
   wt=t.bit_count()
   counts[wt]+=1
   if wt<=6:
    for j in range(n):vec[j]+=int(t>>j&1)
  bases.append((counts,sorted(vec)))
 return sorted(bases)
for f in sys.argv[1:]:
 p=Path(f)
 n=int(p.stem.split('-')[0])
 a=json.loads(p.read_text())
 S=a.get('checks',a)
 c=canon(S['X'],S['Z'],n)
 print(f, *((' '.join('%d=%d'%(i,v) for i,v in enumerate(counts) if v and i<=10),dict((i,vec.count(i)) for i in set(vec))) for counts,vec in c),flush=True)
