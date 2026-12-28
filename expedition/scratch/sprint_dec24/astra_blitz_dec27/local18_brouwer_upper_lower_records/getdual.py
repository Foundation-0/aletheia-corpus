from fractions import Fraction as F
from math import lcm
import runpy
m=runpy.run_path('deliverable/scripts/scan.py')
def K(n,w,i,j):
 if j==0:return 1
 return (w-i)*(n-w-i)*K(n-2,w-1,i,j-1)-i*i*K(n-2,w-1,i-1,j-1)
for n,w in [(31,7),(33,7),(29,11),(30,11),(30,12),(31,12),(32,12)]:
 rows=m['delsarte'](n,w,5)+list(m['local_rows'](n,w,5))
 opt,x,y=m['lp'](rows,w-4)
 for j,v in enumerate(y[:w],1):
    if not v: continue
    for i in range(5,w+1):
        if F(K(n,w,i,j),K(n,w,0,j))!=-rows[j-1][0][i-5]:raise ArithmeticError((n,w,i,j))
 z=[F(v,K(n,w,0,j)) for j,v in enumerate(y[:w],1) if v]+[y[w]]
 r=lcm(*(t.denominator for t in z))
 print(n,w,int(opt),r,[int(t*r) for t in z],int(r*(1+sum(y[:w]))),rows[w][1])
