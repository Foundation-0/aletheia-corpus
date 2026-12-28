import sys
sys.path.insert(0,'../deliverable/src/python')
from search_audit import *
def params(q):
 a=list(map(int,open('planted6').readlines()[q].split(':')[1].split()))
 z=[[(2,0),(4,32),(19,5),(27,17),(28,1)],[(2,0),(9,13),(10,19),(27,4),(28,35)]][q-2]
 R,P=template(6,1,a)
 d=[37*P[j]+(-s)%37 for j,s in z]
 return R,d
def lin(q):
 R,d=params(q)
 print(d)
 for jlen in range(1,7):
    for U in combinations(range(36),jlen):
        if sum((i//37) in U for i in d)%2 and all(sum(j in U for j in x)%2==0 for x in R):
            print("block dual",U)
            break
    else:continue
    break
 mat=[]
 for a in R:
    for i in range(37):mat.append([37*j+(s+i)%37 for j,s in a.items()])
 with open('d'+str(q),'w') as out:
    for x in mat+[d]:print(*x,file=out)
lin(2);lin(3)
