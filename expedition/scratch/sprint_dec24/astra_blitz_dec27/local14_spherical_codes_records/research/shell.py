from fractions import Fraction as F
from itertools import combinations
def candidates():
 for z in ['best','best2']:
  P=[tuple(map(int,row.split())) for row in open(z).read().splitlines()[1:]]
  def score(P,r):
   D=[sum(x*y for x,y in zip(a,b)) for a,b in combinations(P,2)]
   return max(D)*100000//r,[sum(F(r,2*(r-t))**k for t in D)*1000//1 for k in [1,2,3,4,6,8,10,12,16]]
  print(score(P,10**10))
candidates()
