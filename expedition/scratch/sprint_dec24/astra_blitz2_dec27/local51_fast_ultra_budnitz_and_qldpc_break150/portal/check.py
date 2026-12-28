import json,itertools
from pathlib import Path
from collections import Counter
D=Path('../deliverable/data/portal')
def rank(rows):
 p={}
 for x in rows:
  while x:
   b=x.bit_length()
   if b not in p:p[b]=x;break
   x^=p[b]
 return len(p)
def test():
 row=json.loads((D/'cayley.json').read_text())[11]
 a,b,r,S=(row[k] for k in ('a','b','r','S'))
 N=a*b
 def mul(u,v):return (u//b + pow(r,u%b,a)*(v//b))%a*b + (u+v)%b
 def inv(u):return (-u//b*pow(r,(-u)%b,a))%a*b+(-u)%b
 def mat(X,Y):
  return [sum(1<<mul(x,u) for x in X) | sum(1<<(N+mul(u,y)) for y in Y) for u in range(N)]
 for i in range(len(S)-5):
  for j in range(i+3,len(S)-2):
   X=S[i:i+3];Y=S[j:j+3]
   k=N-rank(mat(X,Y))
   if k:print(i,j,X,Y,k);return
test()
