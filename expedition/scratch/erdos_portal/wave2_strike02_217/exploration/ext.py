from itertools import combinations,product
from collections import Counter
from fractions import Fraction as F
exec(open('test.py').read().split("if __name__")[0])
S=[(0,0), (-2,1), (-1,-1), (0,2), (2,0), (-2,-1), (1,-3), (3,-2)]
def extend(S,bound):
 old={dist(p,q) for p,q in combinations(S,2)}
 eq=set()
 for p,q in combinations(S,2):
  a,b=p[0]-q[0],p[1]-q[1]
  for d in {x-y for x,y in product(old,repeat=2)}:
   eq.add((2*a+b,2*b+a,norm(p)-norm(q)-d))
 print('eq',len(eq))
 possible=set()
 for (a,b,c),(d,e,f) in combinations(eq,2):
  k=a*e-b*d
  if not k: continue
  x=c*e-b*f
  y=a*f-c*d
  den=k*k
  new=set()
  for i,j in S:
   u,v=x-i*k,y-j*k
   z=u*u+u*v+v*v
   if z%den or z//den not in old:
    new.add(z)
    if len(new)>bound:break
  else: possible.add((F(x,k),F(y,k)))
 print('before',len(possible))
 out={}
 for p in possible-set(S):
  if stats(S+[p])==(0,0):
   out[p]={dist(p,q) for q in S}-old
 print('gp',Counter(map(len,out.values())))
 for p,T in sorted(out.items(),key=lambda pair:len(pair[1]))[:5]:print(p,T)
 return old,out
def go(S,bound):
 old,out=extend(S,bound)
 print(len(old))
 hist=Counter()
 examples={}
 def rec(Y,T,extra):
  hist[len(Y),len(T)]+=1
  examples.setdefault((len(Y),len(T)),Y)
  while extra:
   p=extra.pop()
   if stats(S+Y+[p])!=(0,0):continue
   U=T|out[p]|({dist(p,q) for q in Y}-old)
   if len(U)>bound:continue
   rec(Y+[p],U,[q for q in extra if len(U|out[q]|({dist(q,r) for r in Y+[p]}-old))<=bound])
 rec([],set(),list(out))
 print(hist)
 for key in sorted(examples):print(key,examples[key])
if __name__=='__main__':go(S,4)
