from pathlib import Path
import json,itertools,sys
save={}
for p in sorted(Path('hits').glob('*.json')):
 n,k,d,w=map(int,p.name.split('-')[:4])
 if d<8 or n>int(sys.argv[1]):continue
 doc=json.loads(p.read_text())
 X,Z=doc['X'],doc['Z']
 M=[0]*n
 for r in X+Z:
  mask=sum(1<<i for i in r)
  for i in r:M[i]|=mask
 deg=sum(x.bit_count()-1 for x in M)/n
 if deg>18:continue
 sig=tuple(sorted((M[0]&q).bit_count() for q in M))+tuple(sorted((M[n//2]&q).bit_count() for q in M))
 key=(n,k,d,w,deg,sig)
 if key in save:continue
 def reduced(rows):
  b={}
  for r in rows:
   x=sum(1<<i for i in r)
   while x and x.bit_length() in b:x^=b[x.bit_length()]
   if x:
    b[x.bit_length()]=x
    yield r
 hx,hz=list(reduced(X)),list(reduced(Z))
 save[key]=(p.name,n,len(hx),len(hz),*(j for r in hx+hz for j in [len(r),*r]))
for key,rec in sorted(save.items(),key=lambda q:q[0][0]*q[0][4]):
 print(*rec)
