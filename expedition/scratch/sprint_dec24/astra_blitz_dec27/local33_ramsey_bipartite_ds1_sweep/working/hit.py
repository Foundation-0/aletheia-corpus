import sys
sys.path.insert(0,'lib')
from pysat.solvers import Solver
from itertools import combinations
S=Solver('cadical195')
def f(i,j):return 17*min(i,j)+max(i,j)+1
a=[{(i+j*j)%17 for j in range(1,17)}for i in range(17)]
for i,j in combinations(range(17),2):
 if i in a[j]:
  for k in a[i]&a[j]:S.add_clause([f(i,j),f(i,k),f(j,k)])
 for x,y in combinations(a[i]&a[j],2):
  S.add_clause([-f(i,x),-f(i,y),-f(j,x),-f(j,y)])
if S.solve():
 p=set(S.get_model());print([(i,j) for i,j in combinations(range(17),2) if i in a[j] and f(i,j) in p])
else:print('unsat')
