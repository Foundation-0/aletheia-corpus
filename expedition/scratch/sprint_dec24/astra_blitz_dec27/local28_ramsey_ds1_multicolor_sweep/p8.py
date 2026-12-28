import sys,itertools as I
sys.path.insert(0,'tmp/python')
from pysat.solvers import Solver
for n in (13,15,17,19,22,25):
 edges=[(x,y)for x,y in I.combinations(range(n),2) if y-x<=8]
 vid={e:j*3+1 for j,e in enumerate(edges)}
 def lit(x,y,c):return vid[min(x,y),max(x,y)]+c
 cls=[]
 for (x,y),q in vid.items():
  cls.append([q,q+1,q+2])
  for a,b in I.combinations(range(3),2):cls.append([-q-a,-q-b])
 for a,b,c,d in I.combinations(range(n),4):
  for e,f,g,h in ((a,b,c,d),(a,b,d,c),(a,c,b,d)):
   if max(f-e,abs(g-f),abs(g-h),h-e)<=8:
    for k in range(3):cls.append([-lit(e,f,k),-lit(f,g,k),-lit(g,h,k),-lit(h,e,k)])
 cls.append([1]);cls.append([-6])
 # one edge of each triple is either repeated or the prefix is rainbow
 with Solver(name='cadical195',bootstrap_with=cls)as solver:
  solver.conf_budget(300000)
  val=solver.solve_limited()
  print(n,val,solver.accum_stats(),flush=True)
