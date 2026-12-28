from pathlib import Path
from itertools import product
import re
doc=Path("deliverable/CIRCUITS.md").read_text()
sections=re.findall(r"```text\n(.*?)\n```",doc,re.S)
if len(sections)!=2:raise RuntimeError
for binary,section in enumerate(sections):
 expressions=[re.fullmatch(r"([abpC]\d+) = ([abp]\d+)(?: ([+*-]) ([abp]\d+))?",line).groups() for line in section.splitlines() if line]
 adds=sum(op in ('+','-') for _,_,op,_ in expressions)
 if adds!=[47,44][binary] or sum(op=='*' for _,_,op,_ in expressions)!=15:raise ValueError
 def matrix(t):return [t[0],t[1],t[2],t[1],t[3],t[4],t[2],t[4],t[5]]
 vectors=list(product(range(2),repeat=6)) if binary else [[int(i==j)for i in range(6)] for j in range(6)]
 for a,b in product(vectors,repeat=2):
  vals={c+str(k+1):v for c,t in zip('ab',[a,b])for k,v in enumerate(t)}
  for dest,x,op,y in expressions:
   if dest in vals:raise ValueError
   v=vals[x]
   if op=='+':v+=vals[y]
   if op=='-':v-=vals[y]
   if op=='*':v*=vals[y]
   vals[dest]=v%2 if binary else v
  u,v=matrix(a),matrix(b)
  for i,j in product(range(3),repeat=2):
   q=sum(u[i*3+t]*v[t*3+j]for t in range(3))
   if vals['C'+str(i+1)+str(j+1)]!=(q%2 if binary else q):raise ValueError
 print(['Integer','Binary'][binary],adds,'sums, printed equations checked for',len(vectors)**2,'pairs')
