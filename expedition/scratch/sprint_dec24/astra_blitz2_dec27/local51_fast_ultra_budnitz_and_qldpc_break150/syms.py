import sys
sys.path.insert(0,'deliverable/src/python')
from replay import six
from itertools import combinations
from functools import cache
allrows=[six(*[int(i==j) for i in range(4)])[0] for j in range(4)]
M=[{j:sum(v[r][t][1]*50**i for i,v in enumerate(allrows)) for t,(j,_) in enumerate(row)} for r,row in enumerate(allrows[0])]
@cache
def det(J):
 if not J:return {0}
 row=M[len(J)-1]
 s=set()
 for j in J:
    if j in row:s.symmetric_difference_update(x+row[j] for x in det(tuple(i for i in J if i!=j)))
 return s
for k in range(8,0,-1):
 z=0;zc={}
 for J in combinations(range(18),k):
    t=det(J)
    zc[len(t)]=zc.get(len(t),0)+1
    if len(t)==1:
        z+=1
        if z==1:print(k,J,t)
 print('count',k,z,'sizes',sorted(zc.items())[:9])
