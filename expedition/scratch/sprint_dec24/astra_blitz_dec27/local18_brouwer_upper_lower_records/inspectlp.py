import runpy
from fractions import Fraction as F
m=runpy.run_path('deliverable/scripts/scan.py')
shell=m['shell']
def why(n,u,v,z,h,level=0):
 u,z=min(u,n-u),min(z,v-z)
 if u+z<h:return
 M=shell(n,u,v,z,h)
 print('  '*level,(n,u,v,z),M,end=' ')
 for N,U,V,Z,t,r in [(n-1,u-1,v,z,n,u),(n-1,u,v,z,n,n-u),(n,u,v-1,z-1,v,z),(n,u,v-1,z,v,v-z)]:
    if t and r and t!=r and t*shell(N,U,V,Z,h)//r==M:
        print(t,r)
        why(N,U,V,Z,h,level+1)
        return
 print('moment')
for n,w in [(31,7),(33,7),(29,11),(30,11),(30,12),(31,12),(32,12)]:
 print(n,w)
 rows=m['delsarte'](n,w,5)+list(m['local_rows'](n,w,5))
 opt,x,y=m['lp'](rows,w-4)
 print(opt,[(j+1 if j<w else 'shell'+str(j-w+5),str(v))for j,v in enumerate(y) if v])
 for j,v in enumerate(y[w:]):
  if v:why(w,j+5,n-w,j+5,5)
