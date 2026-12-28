import glob,json
from collections import Counter
def rank(rows):
 b={}
 for r in rows:
  u=sum(1<<i for i in r)
  while u and u.bit_length() in b:u^=b[u.bit_length()]
  if u:b[u.bit_length()]=u
 return len(b)
def punctures(h,n):
 r=rank(h)
 return [i for i in range(n) if rank([row for row in h if i not in row])==r-1]
for f in glob.glob('[0-9]*.json'):
 n,k=map(int,f.split('-')[:2])
 h=json.load(open(f))
 a,b=h.values()
 pa=punctures(a,n);pb=punctures(b,n)
 c=[(x,z) for x in pa for z in pb if x!=z]
 print(f,rank(a),rank(b),len(pa),len(pb),c[:2])
 if c:
  x,z=c[0]
  u=[r for r in a if x not in r];v=[r for r in b if z not in r]
  print('k',n-2-rank([set(r)-{z} for r in u])-rank([set(r)-{x} for r in v]))
