import numpy as np,json,math,random
from fractions import Fraction as F
from pathlib import Path
from flint import fmpz_mat,nmod_mat
D=Path('deliverable/data')
d=json.loads((D/'q444.json').read_text())
q=json.load(open('../fmm_ternary_search/work/whypeel_TA_TB.json'))
r=json.load(open('ref.json'))
T=np.array(r['T_core'])
L=[np.array([[F(t) for t in x] for x in d[k]]) for k in 'UVW']
B=np.array([x[:,None,None]*y[None,:,None]*z for x,y,z in zip(*L)])
for a in ['A','B']:
 if not np.array_equal(B[q[a+'_indices']].sum(0),q['T_'+a]):raise ValueError
ids=[[list(map(int,y)).index(1) for y in r['Q'+str(i)]] for i in [1,2,3]]
print(ids)
g=random.Random(493)
for _ in range(500):
 mix=sorted(g.sample(q['A_indices'],16))+q['B_indices']
 if all(fmpz_mat((4*U[mix]).astype(int).tolist()).rank()==16 for U in L):break
print(mix)
def comm(S):
 for _ in range(10000):
  X=np.array([[g.randrange(2) for i in range(8)] for j in range(3)])
  A,B,C=[fmpz_mat(y.tolist()) for y in (X@S.reshape(8,-1)).reshape(3,8,8)]
  if math.gcd(int(B.det()),6)!=1:continue
  M=A*B.inv()*C-C*B.inv()*A
  if math.gcd(int(M.det().numerator),6)==1:print(X.tolist());return X.tolist()
def kos():
 exec(open('kos.py').read().split('g=')[0],globals())
 for _ in range(200):
  A=np.array([[g.randrange(2) for j in range(8)] for i in range(7)])
  M=kos((A@T.reshape(8,-1)).reshape(7,8,8),3)
  if nmod_mat(M.tolist(),3).rank()==280:
   print(A.tolist(),nmod_mat(M.tolist(),2).rank());return A.tolist()
cert=dict(rows=ids,embeddings=[r['P'+str(i)] for i in [1,2,3]],minor=[[0,1,2,5,9,11,17,21],[2,1,3,5,8,9,10,11],[1,2,3,7,8,9,10,14]],mixed=mix,comm=comm(T),koszul=kos())
print(cert['comm'])
cert['lines3']=[[[2,2,0,1,0,0,0,1],[2,2,1,1,2,2,2,0],[2,0,2,0,1,1,1,0],3],[[2,0,0,0,0,1,2,1],[2,2,1,2,0,1,0,2],[2,0,1,0,2,2,0,2],0],[[2,0,2,1,1,1,2,1],[2,0,2,0,1,0,1,2],[0,0,1,0,2,0,2,1],0]]
cert['lines2']=[[8,[2,6,5,3,3,6,1,7],[0,0,1,3,2,3,0,2]],[4,[3,2,0,0,0,1,0,3],[0,3,3,0,0,2,2,3]],[4,[1,3,3,3,2,0,2,1],[3,1,0,1,1,3,2,1]]]
(D/'structure.json').write_text(json.dumps(cert,indent=1)+'\n')
(D/'core.json').write_text(json.dumps(T.tolist())+'\n')
h=np.loadtxt('hit172',dtype=int).reshape(-1,3,8)
print('ambient',max(abs(h[:,i]@np.array(p).T).max() for i,p in enumerate(cert['embeddings'])))
