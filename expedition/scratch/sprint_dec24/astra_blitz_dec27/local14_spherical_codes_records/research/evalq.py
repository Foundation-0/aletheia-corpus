from fractions import Fraction as F
from collections import Counter
from itertools import combinations,product
def eval(points):
 P=[]
 for a,b,c,d in points:
  R=a*a+b*b+c*c+d*d
  for y in [(a,b,c,d),(-b,a,-d,c),(-c,d,a,-b),(-d,-c,b,a)]:
   P.extend([y,tuple(-t for t in y)])
 h=Counter(sum(a*b for a,b in zip(x,y)) for x,y in combinations(P,2))
 print(R,len(P),h)
 print([sum(n*F(R,2*(R-t))**k for t,n in h.items())*1000//1 for k in [1,2,3,4,6,8,12]])
eval([(7,6,6,0),(7,-6,0,6),(7,0,-6,-6),(11,0,0,0)])
eval([(1,1,1,0),(1,1,-1,0),(1,1,0,-1),(1,1,0,1)])
eval([(8,5,5,-1),(8,5,-5,1),(8,5,-1,-5),(8,5,1,5),(9,-3,-4,-3),(9,-3,-3,4),(9,-3,3,-4),(9,-3,4,3)])
for a,b in [(5,2),(12,5),(7,3),(9,4),(2,1),(8,3)]:
 eval([(a,*x) for x in product([-b,b],repeat=3)])
