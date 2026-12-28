from parse import *
from scipy.optimize import linprog
from functools import cache
def holes(s,b):
 t,a=divmod(b,s)
 return max(0,s**3-3*s*b+2*(s*t*t+2*a*t+a)) if b<= (s*s+1)//2 else 0
@cache
def pts3(q):
 return [(holes(q-a,b),b,a) for a in range(q) for b in range(((q-a)**2+1)//2+1)]+[(0,0,q)]
def shell(q,n,r,m):
 return [(math.comb(n-m,r-i)*(q-1)**(r-i) if i<=r else 0) for i in range(m)]+[sum(math.comb(n-m,j)*(q-1)**j for j in range(r-m+1))]
def calc(q,n,r,m,pts):
 v=shell(q,n,r,m)
 lp=linprog(v[:-1],A_ub=[[-y for y in a] for a in pts], b_ub=[-1]*len(pts),bounds=(0,1),options={'threads':1})
 return math.ceil(q**(n-m)/(lp.fun+v[-1])-1e-6),lp.x
if __name__=='__main__':
 for (q,n,r),(low,hi) in sorted(P.items()):
  if q<4 or r<2:continue
  z,c=calc(q,n,r,3,pts3(q))
  if z>low:print(q,n,r,low,z,c)
