from pathlib import Path
import networkx as nx
import sys,json

def prisms(d):
 x,z=d['X'],d['Z']
 n=len(d['coordinates'])//2
 a=sorted(q for q in x[0] if q<n)
 b=sorted(q-n for q in x[0] if q>=n)
 left=max(1,len(a)-2)
 right=3-left
 if len(a)>4 or len(b)>4: raise ValueError
 parts=[[],[]]
 for i,row in enumerate(x+z):
  j=i if i<len(x) else i-len(x)+(n==17)
  for q in row:
   key=(q-j)%n if i<len(x) else (j-q)%n
   cont=(i<len(x))==(q<n)
   p=0 if key in (a[:left] if cont else b[:right]) else 1
   parts[p].append([i,q])
 for edges in parts:
  ok,em=nx.check_planarity(nx.Graph((i,-q-1) for i,q in edges))
  if not ok:raise ValueError
  em.check_structure()
 return parts
for f in sys.argv[1:]:
 p=Path(f)
 d=json.loads(p.read_bytes())
 d['edges']=prisms(d)
 print(p,list(map(len,d['edges'])))
 Path(p.name).write_text(json.dumps(d,indent=1)+'\n')
