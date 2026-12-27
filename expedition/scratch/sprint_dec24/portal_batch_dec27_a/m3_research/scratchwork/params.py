exec(open('explore.py').read().split('for k in range')[0])
from types import SimpleNamespace
def mini(f,bounds,method):
 a,b=bounds
 for _ in range(45):
  x=(a*2+b)/3;y=(a+b*2)/3
  if f(x)<f(y):b=y
  else:a=x
 return SimpleNamespace(x=x,fun=f(x))
def soft(t):
 return log1p(exp(-abs(t)))+max(0,t)
def defect(x,d):
 return (expm1(x/d)-x/d)*d*d if d else x*x/2
def lower(k,d):
 n=2**k
 pr=[p(k,j) for j in range(1,15)]
 def val(t):
  den=soft(-t)
  slope=1/(1+exp(t))
  def frac(x):
   return (soft(x-t)-den-slope*x)/defect(x,d)
  mx=-mini(lambda x:-frac(x),bounds=(.001,70),method='bounded').fun
  lhs=log(1+sum(pr[j-1]*(n*n*exp(-t))**j/factorial(j)**2 for j in range(1,15)))
  return (lhs-n*den)/mx/n
 r=mini(lambda t:-val(t),bounds=(.5,log(n*n)+1),method='bounded')
 return -r.fun,r.x
p0=p
def p(k,j):
 if j==2:return 2/3*(1-(5/8)**k)
 return p0(k,j)
exec(open('p3.py').read())
p3=list(p3s())
pold=p
def p(k,j):
 if j==3:return float(p3[k-1])
 return pold(k,j)
for d,kr in [(2,15),(3,10),(4,8),(5,8),(6,7),(7,7),(8,7),(9,7),(0,6)]:
 for k in range(1 if d in {2,0} else 6,kr+1):
  a,t=lower(k,d)
  b=k*log(2)/4 if d==0 else (2**(k/(4*d*d) if d!=2 else k/10)-1)*d*d
  B=max(4,round(exp(t)))
  z=log(1+sum(p(k,j)*(4**k/B)**j/factorial(j)**2 for j in range(1,13)))-2**k*log1p(1/B)
  A=z/(b*(2**k))*d*d
  if d:
   A2=d*d*max((soft(i/100-log(B))-log1p(1/B)-i/100/(1+B))/defect(i/100,d) for i in range(1,3000))
   print(d,k,'B=',B,'a in',round(A2,7),round(A,7),'C=',round(z/2**k*d*d/A2,4),'u=',round(d/(B+1),5))
  else:
   C=z/2**k*2*(B+1)*log(B)/(B-1)
   print(k,B,'uniform',C,b,9*expm1(b/9))
