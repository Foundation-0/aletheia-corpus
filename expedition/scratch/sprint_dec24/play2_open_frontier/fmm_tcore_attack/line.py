import numpy as np,json,itertools,random
from flint import nmod_mat,nmod_poly
T=np.array(json.load(open('ref.json'))['T_core'])
g=random.Random(555)
for i in range(3):
 S=np.moveaxis(T,i,0).reshape(8,-1)
 for p in [2,3,5]:
  def M(v):return nmod_mat(8,8,(v@S%p).tolist(),p)
  def rnd():return [g.randrange(p) for j in range(8)]
  L=[]
  for t in range(5000):
   a=rnd();A=M(a)
   if not A.det():continue
   b=rnd();B=M(b)
   if not B.det():continue
   f=(A.inv()*B).charpoly()
   if len(f.factor()[1])==1 and f.factor()[1][0][1]==1:break
  print(i,p,t,a,b,f)
  for j in range(5000):
   c=rnd();C=M(c)
   if C.rank()==7:
    for h in range(8):
     D=M(np.eye(8,dtype=int)[h])
     if sum(nmod_mat(8,8,[int((D if u==l else C)[u,v]) for u in range(8) for v in range(8)],p).det() for l in range(8)):break
    else:continue
    print(c,h);break
