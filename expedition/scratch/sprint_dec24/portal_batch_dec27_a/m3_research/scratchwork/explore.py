from math import *
def p(k,j):
 def C(i):
  return (2**i+2*(-1)**i)//3
 z=sum(comb(j,i)*C(i)*((1+2**-i)/2)**k for i in range(2,j+1))
 # use product Jensen in sqrt z
 return prod(max(0,1-3**-c-sqrt(z*3**-c*(1-3**-c))) for c in range(1,j))
for k in range(9,19):
 pr=[p(k,j) for j in range(1,17)]
 print(k,[round(r,3) for r in pr])
 b,j=max((t/1000*log(1+sum(pr[i-1]*(1000/t)**(2*i)/factorial(i)**2 for i in range(1,17)))/.80475,t) for t in range(50,700))
 print('gen fun',b,j,'need',2**(.1*k)-1)
