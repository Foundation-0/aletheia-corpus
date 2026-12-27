from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import factorial
def require(b):
 if not b:raise ValueError()
def interval(a,b,c,d,S):
 u=(a*c,a*d,b*c,b*d)
 return min(u)//S,-((-max(u))//S)
for S in [1,3,16,2**80]:
 w=list(combinations_with_replacement(range(-8,9),2))
 wrong=wrong_pos=0
 for (a,b),(c,d) in product(w,repeat=2):
  corners=[F(i*j,S) for i,j in product((a,b),(c,d))]
  lo,hi=interval(a,b,c,d,S)
  require(lo<=min(corners)<lo+1 and hi-1<max(corners)<=hi)
  if a*c//S>min(corners) or -((-b*d)//S)<max(corners):
   wrong+=1;wrong_pos+=int(a>=0 and c>=0)
 require(wrong_pos==0)
 print(S,'pairs',len(w)**2,'original invalid',wrong,'nonnegative invalid',wrong_pos,'four-corner invalid 0')
print('[-S,S] squared as independent intervals, S=16',interval(-16,16,-16,16,16))
def logbracket(t,n):
 s=sum((-1)**(i+1)*t**i/i for i in range(1,n+1))
 e=abs(t)**(n+1)/((n+1)*(1-abs(t)))
 return s-e,s+e
n=0
for j in range(-16,17):
 t=F(j,64);ref=logbracket(t,80)
 for k in range(1,25):
  lo,hi=logbracket(t,k);require(lo<=ref[0]<=ref[1]<=hi);n+=1
print('log nested finite comparisons',n)
print('t=-1/4 first 3 sums',*[sum(-F(1,4)**k/k for k in range(1,i+1)) for i in range(1,4)])
print('local exp remainder bound',F(3,4**17*factorial(17)))
print('PASS')
