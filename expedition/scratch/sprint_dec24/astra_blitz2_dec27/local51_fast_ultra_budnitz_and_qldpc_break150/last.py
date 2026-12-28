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
def unpack(v):
 z=[]
 for _ in range(4):
  a=(v+25)%50-25;z.append(a);v=(v-a)//50
 return tuple(z)
J=(0,1,2,3,4,6,7)
for j in range(18):
 if j in J:continue
 t=det(tuple(sorted(J+(j,))))
 print(j,len(t),sorted(unpack(x) for x in t))
from poly import mul,rem
def m(*a):return rem(mul(*a),59)
def po(t,k):
 z=1
 for i in range(k%31):z=m(z,t)
 return z
y=2;B=m(3,po(m(4,11),-1));R=m(B,7);C=m(B,4,po(R,-1));E=m(1^m(R,4),po(1^R^m(B,y),-1))
print('vals',B,C,y,E,'logs',[next(i for i in range(31) if po(y,i)==v) for v in [B,C,y,E]])
for j in range(18):
 if j in J:continue
 t=det(tuple(sorted(J+(j,))))
 z=0
 for e in t:z^=m(*[po(x,k) for x,k in zip((B,C,y,E),unpack(e))])
 print(j,z)
