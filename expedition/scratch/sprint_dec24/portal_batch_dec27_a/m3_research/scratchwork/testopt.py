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
for k in range(1,9):
 print(k, [round(p(k,j),4) for j in range(1,7)],lower(k,0),k*log(2)/4)
