import sys
from collections import Counter
from math import gcd
def spec(L):
 n=len(L)
 U=[[L[i][k]==L[j][l] for j in range(n) for k in range(n)] for i in range(n) for l in range(n)]
 rows=[[i for i,b in enumerate(row) if b] for row in U]
 V=U
 c=[1]; tr=[0]
 for a in range(1,n*n+1):
  tr.append(sum(row[i] for i,row in enumerate(V)))
  c.append(-sum(x*y for x,y in zip(c,tr[::-1]))//a)
  if a==n*n:break
  V=[[sum(row[i] for i in p) for p in rows] for row in V]
 while c[-1]==0:c.pop()
 return c
def factors(c,n):
 out={}
 for j in [*range(1,n+1),*range(-1,-n-1,-1)]:
  while True:
   t=[c[0]]
   for x in c[1:]:t.append(x+j*t[-1])
   if t[-1]:break
   c=t[:-1]
   out[j]=out.get(j,0)+1
 return out,c
seen=set()
for ln in open(sys.argv[1]):
 x=ln.split(); v=x[:-1]
 k=tuple(sorted(tuple(v[j:j+5]) for j in range(0,15,5)))
 if k in seen: continue
 seen.add(k)
 n=int(len(x[-1])**0.5);a=list(map(int,x[-1]));L=[a[i:i+n] for i in range(0,len(a),n)]
 A=[[row.index(j) for j in range(n)] for row in L]
 B=[[next(k for k in range(n) if L[k][i]==j) for j in range(n)] for i in range(n)]
 print(x[-1])
 for i,t in enumerate([B,A,L]):
  c=spec(t)
  print(v[5*i:5*i+5],len(c)-1,factors(c,n))
