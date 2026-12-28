from fractions import Fraction as F
from itertools import product,permutations
from math import lcm,gcd
def rows():
 for i in range(4): yield tuple(2*int(i==j) for j in range(4))
 yield from ((1,*t) for t in product([1,-1],repeat=3))
 for p in permutations([0,1,2,3]):
  if sum(i>j for k,i in enumerate(p) for j in p[k+1:])%2:continue
  for s,t in product([1,-1],repeat=2):
   it=iter((1,s,t))
   yield tuple(next(it)*[0,1,3,4][x] if x else 0 for x in p)
P=list(rows())
def co(x):
 return ((abs(x)==1)+2*(abs(x)==2)-(abs(x)==4))*(1 if x>0 else -1),int(abs(x)>2)*(1 if x>0 else -1)
def lab(x,y):
 i=j=0
 for a,b in zip(map(co,x),map(co,y)):
  i+=a[0]*b[0]+a[1]*b[1]
  j+=a[1]*(b[0]+b[1])+a[0]*b[1]
 return [(-4,0),(0,-2),(-2,0),(2,-2),(0,0),(-2,2),(2,0),(0,2),(4,0)].index((i,j))
M=[[-1000,1500,-4,5,-6],[-809,809,-1,0,1],[-500,0,1,-1,0],[-309,-309,1,0,-1],[0,-500,0,1,0],[309,-309,-1,0,1],[500,0,-1,-1,0],[809,809,1,0,-1],[1000,1500,4,5,6]]
def fac(k):
 A=[[F(M[lab(x,y)][k]) for y in P] for x in P]
 W=[];L=[]
 while any(A[i][i] for i in range(60)):
  j=min((i for i in range(60) if A[i][i]), key=lambda i: (A[i][i].numerator, -sum(x==0 for x in A[i])))
  p=A[j][j]
  if p<=0: raise ValueError
  r=A[j]
  d=lcm(*(x.denominator for x in r))
  h=F(gcd(*(int(x*d) for x in r)),d)
  W.append(h*h/p)
  L.append([int(x/h) for x in r])
  A=[[a-b*c/p for a,c in zip(row,r)] for row,b in zip(A,r)]
 if any(any(x) for x in A):raise ValueError
 D=lcm(*(x.denominator for x in W))
 return D,[int(x*D) for x in W],list(zip(*L))
if __name__=='__main__':
 for k in range(5):
  d,w,l=fac(k);print(d,len(w),w,max(max(map(abs,t)) for t in l))
