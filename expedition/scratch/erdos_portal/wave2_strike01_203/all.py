import json,sys
from math import gcd
from select_d import indices
L=indices(int(sys.argv[1]))
seen=1; output=[];outside=[]
for d in L+[1441440]:
 g=gcd(2**d-1,3**d-1)
 while (k:=gcd(seen,g))>1:g//=k
 if g>1:
  seen*=g
  p=5
  while p*p<=g:
   if g%p==0:
    output.append((d,p))
    while g%p==0:g//=p
   p+=2
  if g>1:output.append((d,g))
print(len(output),max(p for d,p in output))
json.dump(output,open('selected.json','w'))
