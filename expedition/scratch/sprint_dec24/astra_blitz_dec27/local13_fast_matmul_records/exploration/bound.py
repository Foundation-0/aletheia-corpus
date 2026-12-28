from metrics import *
def rels(X):
 atoms=[tuple(int(i==j) for i in range(len(X[0]))) for j in range(len(X[0]))]
 nodes=list(dict.fromkeys(map(canon,atoms+X)))
 def rank(rows):
  base={}
  for x in rows:
   while x:
    p=x.bit_length()
    if p not in base:
     base[p]=x;break
    x^=base[p]
  return len(base)
 from collections import defaultdict,Counter
 import itertools
 pc=defaultdict(list)
 for i,j in itertools.combinations_with_replacement(range(len(nodes)),2):
  for s in [-1,1]:
   y=canon(tuple(a+s*b for a,b in zip(nodes[i],nodes[j])))
   if any(y):pc[y].append((1<<i)^(1<<j))
 triples=[e^(1<<i) for i,v in enumerate(nodes) for e in pc[v]]
 fours=[e^ls[0] for y,ls in pc.items() for e in ls[1:]]
 t=len(nodes)-len(atoms)
 print(t, 'rel', rank(triples),rank(triples+fours),'gap',t-rank(triples+fours),'pairs',Counter(len(ls) for y,ls in pc.items() if y not in nodes and len(ls)>1))
for path in sys.argv[1:]:
 print(path)
 for X in read(path):rels(X)
