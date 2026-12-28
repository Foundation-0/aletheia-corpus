import pynauty as pn
import numpy as np,json
from collections import Counter
T=np.array(json.load(open('ref.json'))['T_core'])
X=np.arange(256)[:,None]>>np.arange(8)&1
N=np.einsum('abc,ia,jb->ijc',T,X,X)%2
Z=(N.sum(2)==0)
A={i:list(map(int,np.where(Z[i])[0]+256)) for i in range(256)}
C=[set(range(256)),set(range(256,512))]
for i in (0,256):
 C.append(set())
 for a in range(1,256):
  for b in range(a+1,256):
   if b<a^b and all(Z[t].sum()==16 if i==0 else Z[:,t].sum()==16 for t in [a,b,a^b]):
    k=len(A)+256;A[k]=[i+a,i+b,i+(a^b)];C[-1].add(k)
g=pn.Graph(len(A)+256,adjacency_dict=A,vertex_coloring=C)
G=pn.autgrp(g)
print(len(G[0]),G[1:3],Counter(G[3][:512]))
json.dump([a[:512] for a in G[0]],open('small.json','w'))
