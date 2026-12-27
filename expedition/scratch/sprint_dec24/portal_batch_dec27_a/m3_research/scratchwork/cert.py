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
data={2: [(10,.4),(11,.39),(25,.23),(59,.14),(150,.08),(411,.046),(1192,.026),(3452,.015),(9405,.009),(26211,.0053),(81301,.003),(264781,.00165),(905319,.0009),(3204818,.00047),(11418134,.000245)],3:[(170,.29),(404,.21),(953,.15),(2258,.105),(6341,.07)],4:[(116,.8),(241,.6),(552,.45)],5:[(180,1.24)],6:[(150,2.1)],7:[(132,3.2)],8:[(121,4.47)]}
for d,arr in data.items():
 for k,(B,a) in enumerate(arr,[0,0,1,6,6,7,7,7,7][d]):
  u=d/(B+1)
  def f(y):return a*(y-1)-(a-u)*log(y)-log((B+y**d)/(B+1))
  def der(y):return (a*y-a+u)*(B+y**d)-d*y**d
  low=next((i/100 for i in range(101,1000000) if der(i/100)<0),None)
  if (not low) or low is None: print(d,k,'no');continue
  upper=100000
  for _ in range(60):
   mid=(low+upper)*.5
   if der(mid)<0:low=mid
   else:upper=mid
  z=log(1+sum(p(k,j)*(4**k/B)**j/factorial(j)**2 for j in range(1,13)))-2**k*log1p(1/B)
  print(d,k,next(((i-1)/100 for i in range(101,1000000) if der(i/100)<0),0),round(low,4),round(f(low),5),round((1+z/2**k/a)/2**(k/(4*d*d) if d!=2 else k/10),4),low/B**(1/d))
