import sys,itertools as I
sys.path.insert(0,'tmp/python')
from pysat.solvers import Solver
def test(n,s,t):
 g=open('deliverable/p%d.txt'%n).read().split()
 clauses=set()
 for c in '01':
  adj=[{j+1 for j,y in enumerate(x)if y==c}for x in g]
  d=1 if c=='0' else -1
  for a,b in {(s-1,t),(t-1,s)}:
   if a>b:
    a,b=b,a
    for w in I.combinations(adj,a):
     for l in I.combinations(set.intersection(*w),b):
      clauses.add(tuple(sorted(i*d for i in l)))
   else:
    for w in I.combinations(adj,a):
     for l in I.combinations(set.intersection(*w),b):
      clauses.add(tuple(sorted(i*d for i in l)))
 print(n,s,t,len(clauses),flush=True)
 with Solver(name='cadical195',bootstrap_with=list(clauses))as u:
  u.conf_budget(400000)
  ok=u.solve_limited()
  print(n,s,t,ok,u.get_model()if ok else '-',flush=True)
for (n,s,t) in [(49,4,6),(49,3,8),(49,4,5),(61,4,7),(49,5,5)]:test(n,s,t)
