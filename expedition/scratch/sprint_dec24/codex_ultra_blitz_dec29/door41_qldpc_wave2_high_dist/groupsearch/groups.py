from itertools import product, permutations
from math import gcd
from board import score

def make(name,els,mul):
 E=list(els)
 I={a:i for i,a in enumerate(E)}
 m=[[I[mul(x,y)] for y in E] for x in E]
 if m[0]!=list(range(len(E))) or any(sorted(r)!=m[0] or r[0]!=i for i,r in enumerate(m)):
  raise ValueError(name)
 return name,m

def linear():
 for n in range(10,73):
  yield from abelian2(n)
  for q in range(2,n):
   if n%q:continue
   p=n//q
   for u in range(2,p):
    if pow(u,q,p)!=1:continue
    if any(pow(u,t,p)<u for t in range(1,q) if gcd(t,q)==1):continue
    yield make('C%d:C%d.%d'%(p,q,u),product(range(p),range(q)),lambda a,b:((a[0]+b[0]*pow(u,a[1],p))%p,(a[1]+b[1])%q))
  if n%4==0:
   p=n//2
   yield make('Dic%d'%(p//2),product(range(p),range(2)),lambda a,b:((a[0]+(-1)**a[1]*b[0]+a[1]*b[1]*(p//2))%p,(a[1]+b[1])%2))

def abelian2(n):
 def grow(l,r):
  if r==1:
   yield make('x'.join('C%d'%q for q in l),product(*(range(q) for q in l)),lambda a,b:tuple((x+y)%q for x,y,q in zip(a,b,l)))
   return
  for i in range(l[-1] if l else 2,r+1,l[-1] if l else 1):
   if r%i==0: yield from grow(l+[i],r//i)
 yield from grow([],n)

def special():
 for s in (4,5):
  def even(p):
   return sum(i<j and x>y for i,x in enumerate(p) for j,y in enumerate(p))%2==0
  yield make('A%d'%s,filter(even,permutations(range(s))),lambda a,b:tuple(a[i] for i in b))
  if s==4:
   yield make('S4',permutations(range(s)),lambda a,b:tuple(a[i] for i in b))
 for q in (3,):
  el=[a for a in product(range(q),repeat=4) if (a[0]*a[3]-a[1]*a[2])%q==1]
  el.sort(key=lambda a:a!=(1,0,0,1))
  yield make('SL2.%d'%q,el,lambda a,b:tuple((a[2*i]*b[j]+a[2*i+1]*b[2+j])%q for i in range(2) for j in range(2)))
 for t in range(2,10):
  yield make('Q8xC%d'%t,product(range(4),range(2),range(t)),lambda a,b:((a[0]+(-1)**a[1]*b[0]+2*a[1]*b[1])%4,(a[1]+b[1])%2,(a[2]+b[2])%t))
 yield make('Q8',product(range(4),range(2)),lambda a,b:((a[0]+(-1)**a[1]*b[0]+2*a[1]*b[1])%4,(a[1]+b[1])%2))

if __name__=='__main__':
 with open('thresholds','w') as f:
  for d in range(4,11):
   for w in range(5,8):
    for l in range(3):
     print(*score(w,d,l),file=f)
 with open('groups','w') as f:
  for name,m in sorted([*linear(),*special()],key=lambda x:len(x[1])):
   print(name,len(m),file=f)
   for r in m:print(*r,file=f)
