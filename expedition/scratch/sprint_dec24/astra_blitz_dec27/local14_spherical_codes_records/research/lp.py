from itertools import combinations
from fractions import Fraction as F
from math import isqrt
p=F(10**30+isqrt(5*10**60),2*10**30)
X=(-2,-p,-1,1-p,0,p-1,1,p,2)
def U(u):
 a,b=1,u
 out=[]
 for i in range(15):
  out.append(a)
  a,b=b,u*b-a
 return out
def solve(A):
 n=len(A)
 for i in range(n):
  j=max(range(i,n),key=lambda j:abs(A[j][i]))
  if abs(A[j][i])<F(1,10**10): return
  A[i],A[j]=A[j],A[i]
  A[i]=[F(a,A[i][i]) for a in A[i]]
  for k in range(n):
   if k!=i:A[k]=[c-A[k][i]*d for c,d in zip(A[k],A[i])]
 return [r[-1] for r in A]
def sh(x):return x*10000//1/10000
def lp(n,s):
 # primal: length of ordered pair counts per point by dot
 best=10**50
 for l in range(1,9):
  for ix in combinations(range(8),l):
   for m in combinations(range(1,9),l-1):
    a=solve([[U(X[i])[k] for i in ix]+[n-1 if k==0 else -k-1] for k in (0,)+m])
    if not a or min(a)<-F(1,10**12):continue
    if any(sum(b*U(X[i])[k] for b,i in zip(a,ix))+k+1<-F(1,10**12) for k in range(1,9)):continue
    e=sum(b/F(2-X[i])**s for b,i in zip(a,ix))*n/2
    if e<best:
     best=e
     print(n,2*s,sh(e),ix,m,[sh(x) for x in a],flush=True)
for n in (16,32,64):lp(n,3)
