import math,itertools
import numpy as np
g=2-math.sqrt(2);k=math.sqrt(2)-1
# d3>=6 exclusion: three hubs with exactly 4 private-to-W edges each
w=9
for t in range(5):
 for x,y,z in itertools.product(range(5),repeat=3):
  a,b,c=4-t-x-y,4-t-x-z,4-t-y-z
  if min(a,b,c)<0: continue
  cols=[(0,1,2)]*t+[(0,1)]*x+[(0,2)]*y+[(1,2)]*z+[(0,)]*a+[(1,)]*b+[(2,)]*c
  n=3+len(cols);L=np.zeros((n,n))
  for j,s in enumerate(cols):
   for h in s: L[h,h]+=1;L[3+j,3+j]+=1;L[h,3+j]-=1;L[3+j,h]-=1
  e=np.linalg.eigvalsh(L);w=min(w,12-e[-1]-e[-2])
print("min m-S2 over 3x4 hubs",w)
print("univar margin",min((1-u)*(2-u)*(1-u*u)*(u+k)**2-(1+u+k)*(2+u+k)*(1-(u+k)**2)*u*u for u in [g*i/100000 for i in range(100001)]))
# limit P4 with D having a zero, n=5 trees
def lim(E,n,D):
 L=np.diag(np.array(D,float))
 for i,j in E: L[i,i]+=1;L[j,j]+=1;L[i,j]-=1;L[j,i]-=1
 return len(E)+2-np.linalg.eigvalsh(L)[-1]
print("P4",sorted(round(lim([(0,1),(1,2),(2,3)],4,D),4) for D in itertools.product((0,1),repeat=4))[:4])
print("n5",min(lim(E,5,D) for E in([(0,1),(1,2),(2,3),(3,4)],[(0,1),(0,2),(0,3),(3,4)]) for D in itertools.product((0,1),repeat=5)))
def gap(a,c,t):
 n=2+a+c+t;L=np.zeros((n,n))
 def ed(i,j): L[i,i]+=1;L[j,j]+=1;L[i,j]-=1;L[j,i]-=1
 for i in range(a): ed(0,2+i)
 for i in range(c): ed(1,2+a+i)
 for i in range(t): ed(0,2+a+c+i);ed(1,2+a+c+i)
 e=np.linalg.eigvalsh(L);return a+c+2*t+3-e[-1]-e[-2]
print("two hub",sorted((gap(a,c,t),a,c,t) for a in range(16) for c in range(a+1) for t in range(12) if t>=2 or (a and c))[:4])
