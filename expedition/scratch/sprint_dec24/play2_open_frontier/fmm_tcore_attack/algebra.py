import json, numpy as np, sympy as s
from fractions import Fraction as F
from itertools import product
T=np.array(json.load(open('ref.json'))['T_core'])
mul=lambda x,y: np.einsum('ijk,i,j->k',T,x,y)
I=np.eye(8,dtype=int)
acts=[s.Matrix.hstack(*[s.Matrix(np.moveaxis(np.tensordot(x,T,(1,k)),0,k).flatten()) for x in np.eye(64,dtype=int).reshape(64,8,8)]) for k in range(3)]
A,B,C=acts
print('centroid',s.Matrix.vstack((A-B),(B-C)).nullspace().__len__())
print('der',len((A+B-s.Matrix.hstack(*(C[:,j%8*8+j//8] for j in range(64)))).nullspace()))
print('lie',len(A.row_join(B).row_join(C).nullspace()))
for u,v in [(A,B),(A,C),(B,C)]:
 print('nuc',len(u.row_join(v).nullspace()))
for x,y,z in [(0,1,2),(1,2,0),(2,0,1)]:
 print('assoc',sum(any(mul(mul(i,j),k)!=mul(i,mul(j,k))) for i,j,k in product(I,repeat=3)))
 break
for l in range(3):
 N=[np.array([mul(i,j) for i,j in [(i,j) for i in I for j in I]])]
 def assoc(x,y,z):return mul(mul(x,y),z)-mul(x,mul(y,z))
 print('elem nuc',len(s.Matrix.hstack(*[s.Matrix(np.concatenate([assoc(*([u,v][:l]+[i]+[u,v][l:])) for u,v in product(I,repeat=2)])) for i in I]).nullspace()))
for n in ['444','245','347']:
 d=json.load(open('deliverable/data/q'+n+'.json'))
 m,t,p=d['shape']
 U,V,W=[np.array([[F(q) for q in row] for row in d[key]]) for key in 'UVW']
 H=np.array([x[:,None,None]*y[None,:,None]*z for x,y,z in zip(U,V,W)])
 from math import lcm
 D=np.array([lcm(*(v.denominator for v in a.flat)) for a in H])
 print(n, np.unique(D,return_counts=True),np.argwhere(H.sum(0))[:10])
 Y=H[D>1].sum(0)
 print('ranks',[s.Matrix(np.moveaxis(Y,i,0).reshape(l,-1)).rank() for i,l in enumerate(Y.shape)])
 A=np.array([np.array([int(8*q) for q in h.flat]) for h in H[D>1]])
 for t in (1,2,4):
  if np.max(A% (2*t))>0:
   X=(A//t)%2
   b={}
   for i,row in enumerate(X):
    y=int.from_bytes(np.packbits(row).tobytes(),'big');v=1<<i
    while y and y.bit_length() in b:
     a,c=b[y.bit_length()];y^=a;v^=c
    if y:b[y.bit_length()]=(y,v)
    else:print('dependency',t,v.bit_count())
   break
