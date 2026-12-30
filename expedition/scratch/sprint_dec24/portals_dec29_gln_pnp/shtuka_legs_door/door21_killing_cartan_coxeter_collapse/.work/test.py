from itertools import combinations,product
from math import factorial,prod
from collections import Counter
def parts(s,k,lo=0,hi=120,step=1):
 if k==1:
  if lo<=s<=hi and (s-lo)%step==0: yield (s,)
  return
 for i in range(lo,min(hi,(s-step*k*(k-1)//2)//k)+1,step):
  for p in parts(s-i,k-1,i+step,hi,step):yield (i,)+p

def cosets():
 root=tuple(range(0,14,2))+(46,)
 signs=[s for s in product((1,-1),repeat=8) if s[-1]==1 and prod(s)==-1]
 seen={root:1}
 stack=[root]
 while stack:
  v=stack.pop()
  for s in signs:
   d=sum(x*y for x,y in zip(v,s))//4
   w=tuple(x-y*d for x,y in zip(v,s))
   a=tuple(map(abs,w))
   c=-seen[v]*(-1)**sum(x>y for i,y in enumerate(a) for x in a[:i])
   b=sorted(a)
   if prod(w)<0:b[0]=-b[0]
   b=tuple(b)
   if b in seen:
    if seen[b]!=c: raise ValueError(b,v,s)
   else:
    stack.append(b)
    seen[b]=c
 return seen

def calc():
 cs=cosets()
 print('cosets',len(cs),flush=True)
 # evaluate first k=4 rows and last k=4 rows, combine over column splits
 rr=range(8)
 pairs=[]
 for c in combinations(rr,4):
  e=tuple(i for i in rr if i not in c)
  pairs.append((c,e,(-1)**sum(c)))
 A={}
 for p in (0,1):
  tt=list(parts(120,8,p,78,2))
  dd=dict.fromkeys(tt,0)
  print(len(tt),flush=True)
  # use Laplace expansion on last row with memoized minors
  tables=[]
  for k in range(1,9):
   old=list(combinations(rr,k-1))
   tables.append([[(old.index(cols[:i]+cols[i+1:]),j,(-1)**(k-1-i)) for i,j in enumerate(cols)] for cols in combinations(rr,k)])
  for v,c in cs.items():
   if p and not v[0]:continue
   powers=[[x**a for x in v] for a in range(79)]
   cache={():[1]}
   def wedge(t):
    if t in cache: return cache[t]
    w=wedge(t[:-1])
    h=powers[t[-1]]
    a=[sum(w[i]*h[j]*z for i,j,z in l) for l in tables[len(t)-1]]
    cache[t]=a
    return a
   for t in tt: dd[t]+=c*wedge(t)[0]
  for t,d in dd.items():
   if d:
    b=prod(factorial(x) for x in t)
    if d*128%b:raise ValueError(t,d)
    A[t]=d*128//b
  print('count',len(A),flush=True)
 return A
def val(x,p):
 if x==0: raise ValueError
 t=0
 while x%p==0:x//=p;t+=1
 return t
def stat(A,scale,ps):
 for p in ps:
  h=Counter()
  for t,x in A.items():
   v=val(x,p)+sum(val(factorial(a),p) for a in t)-(scale if p==2 else 0)
   h[v]+=1
  print(p,sorted(h.items())[:9],flush=True)
if __name__=='__main__':
 A=calc()
 stat(A,120,[2,3,5,7,11,13,17,19,23,29,31])
 open('a.txt','w').write(repr(A))
