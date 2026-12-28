from parse import *
from scipy.optimize import linprog
import numpy as np
def solve(t,b,r):
 V=lambda i,j:math.comb(t,i)*2**i*math.comb(b,j)
 U=sum(V(i,j) for i in range(r) for j in range(r-i))
 T=[i for i in range(r+1) if V(i,r-i)]
 W=[i for i in range(r+2) if V(i,r+1-i)]
 c=[V(i,r-i) for i in T]+[V(i,r+1-i) for i in W]
 # minimize coefficients p_i, u_j for covering fractional lower bound
 J=[(2*i,r-i) for i in T]+[(i,r+1-i) for i in W]
 seen=set()
 def rec(a,h,d,j):
  if a<=0 and h<=0 and sum(d[:len(T)])>0: seen.add(tuple(d));return
  for i in range(j,len(J)):
   if not sum(d[:len(T)]) and i>=len(T):break
   x,y=J[i]
   if (a<=0 or not x) and (h<=0 or not y):continue
   d[i]+=1;rec(a-x,h-y,d,i);d[i]-=1
 rec(2*t,b,[0]*len(c),0)
 if not seen:return 0,[],0
 lp=linprog(c,A_ub=-np.array(list(seen)),b_ub=-np.ones(len(seen)),bounds=(0,1),options={'threads':1})
 z=math.ceil(3**t*2**b/(U+lp.fun)-1e-6)
 return z,lp.x,len(seen)
for (t,b,r),(lo,hi) in M.items():
 z,x,k=solve(t,b,r)
 if z>lo:print(t,b,r,lo,z,x,k,flush=True)
