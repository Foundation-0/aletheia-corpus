import sys,itertools
from collections import Counter
def rows(path):
 with open(path) as f:
  k,n,r=f.readline().split()
  n=int(n);d=n*(n+1)//2
  M=[list(map(int,l.split())) for l in f]
 return [[tuple(row[a:b]) for row in M] for a,b in [(0,d),(d,d*2),(d*2,None)]]
def add(u,v,k=1):return tuple((x+y*k+1)%3-1 for x,y in zip(u,v))
def norm(u):return max(u,tuple(-x for x in u))
def report(x):
 ins={tuple(int(i==j) for j in range(len(x[0]))) for i in range(len(x[0]))}
 nodes=set(map(norm,x))|ins
 def pairs(nodes):return Counter(norm(add(a,b,k)) for a,b in itertools.combinations(nodes,2) for k in [1,-1])
 pc=pairs(nodes)
 rel=sum(pc[a] for a in nodes)//3
 used=ins
 while True:
  reach=used|(pairs(used).keys()&nodes)
  if reach==used:break
  used=reach
 print(len(nodes)-len(ins),'triples',rel,'unreachable',len(nodes)-len(used),'isolated',sum(pc[a]==0 for a in nodes-ins),'pair count',Counter(v for a,v in pc.items() if a not in nodes))
for p in sys.argv[1:]:
 print(p)
 for X in rows(p):report(X)
