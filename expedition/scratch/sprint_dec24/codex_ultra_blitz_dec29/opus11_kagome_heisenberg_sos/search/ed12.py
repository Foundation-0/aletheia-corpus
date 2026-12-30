# independent float check: exact diagonalisation of the 2x2 kagome torus (12 sites) in S^z=0
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import eigsh
S=[(u,v) for u in range(4) for v in range(4) if u%2 or v%2];ix={s:i for i,s in enumerate(S)}
E=sorted({tuple(sorted((ix[(u,v)],ix[((u+a)%4,(v+b)%4)]))) for u,v in S for a,b in((1,0),(0,1),(1,-1)) if ((u+a)%4,(v+b)%4) in ix})
B=[x for x in range(1<<12) if bin(x).count('1')==6];p={x:i for i,x in enumerate(B)};r=[];c=[];d=[]
for x in B:
    for i,j in E:
        f=(x>>i^x>>j)&1;r.append(p[x]);c.append(p[x]);d.append(-.25 if f else .25)
        if f:r.append(p[x]);c.append(p[x^(1<<i)^(1<<j)]);d.append(.5)
H=coo_matrix((d,(r,c)),shape=(len(B),)*2).tocsr();print('sites',len(S),'bonds',len(E),'E0/N',eigsh(H,k=1,which='SA')[0][0]/12)
