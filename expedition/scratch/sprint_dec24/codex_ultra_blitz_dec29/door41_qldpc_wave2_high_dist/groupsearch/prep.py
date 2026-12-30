from pathlib import Path
import collections,sys,json,itertools
seen=set()
for p in sorted(Path('hits').glob('*.json')):
 n,k,d,w=map(int,p.name.split('-')[:4])
 if d<5 or n>42 or (d==5 and n>30): continue
 doc=json.loads(p.read_text()); sets=doc['X']+doc['Z']
 M=[[0]*n for _ in range(n)]
 for row in sets:
  for i,j in itertools.permutations(row,2): M[i][j]+=1
 sig=tuple(sorted(tuple(sorted(r)) for r in M))
 sig2=tuple(sorted(sum(x*y for x,y in zip(M[i],M[j])) for i in range(n) for j in range(i)))
 key=(n,k,d,w,sig,sig2)
 if key in seen: continue
 seen.add(key)
 def independent(rows):
  s={}
  for row in rows:
   x=sum(1<<j for j in row)
   while x and x.bit_length() in s:x^=s[x.bit_length()]
   if x:
    s[x.bit_length()]=x;yield row
 H=[list(independent(doc[t])) for t in ('X','Z')]
 print(p.name,n,len(H[0]),len(H[1]),*(q for h in H for r in h for q in [len(r),*r]))
