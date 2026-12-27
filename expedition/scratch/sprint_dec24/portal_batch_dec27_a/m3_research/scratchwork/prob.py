from math import *
def p(k,j):
 def C(i):
  return (2**i+2*(-1)**i)//3
 n=2**k
 prob=prod(1-i/n for i in range(j))
 if prob==0:return 0
 z=sum(comb(j,i)*C(i)*((1+2**-i)/2)**k for i in range(2,j+1))
 z=max(0,(z-2*comb(j,2)/n)/prob)
 return prob*prod(max(0,1-3**-c-sqrt(z*3**-c*(1-3**-c))) for c in range(1,j))
