from math import gcd
from collections import Counter
D=5040
g=gcd(pow(2,D)-1,pow(3,D)-1)
p=5
rows=[]
while g>1:
 if g%p==0:
  while g%p==0:g//=p
  d=D
  for q in [2,3,5,7]:
   while d%q==0 and pow(2,d//q,p)==1 and pow(3,d//q,p)==1:d//=q
  for x in range(2,p):
   if pow(x,d,p)==1 and all(d%q or pow(x,d//q,p)!=1 for q in [2,3,5,7]):break
  a,b=[next(i for i in range(d) if pow(x,i,p)==v) for v in [2,3]]
  rows.append((p,d,x,a,b))
 p+=2

def mask(q):
 return [(gcd(q,d),a,b) for _,d,_,a,b in rows]

from random import Random
r=Random(13)
def prepare():
 return [r.randrange(d) for _,d,*_ in rows]
def freq(q,shifts):
 return Counter(sum((1<<i) for i,(d,a,b) in enumerate(mask(q)) if (k*a+l*b-shifts[i])%d==0) for k in range(q) for l in range(q))
if __name__=='__main__':
 for _ in range(2):
  s=prepare()
  f={q:freq(q,s) for q in [16,9,5,7]}
  for q,m in f.items():print(q,len(m))
  for q,m in f.items():
   for p,h in f.items():
    if p<q:
     print(q,p,len(set(i&j for i in m for j in h)))
  for q,m in f.items():
   A={2**31-1}
   for p,h in f.items():
    if p!=q:A={i&j for i in A for j in h}
   print('other than',q,len(A),Counter(i.bit_count() for i in A))
qs=[16,9,5,7]
ss={(i,q):q0 for q in qs for i,(q0,_,_) in enumerate(mask(q))}
basis={q:[ [sum(1<<(q*k+l) for k in range(q) for l in range(q) if (a*k+b*l-u)%d==0) for u in range(d)] for d,a,b in mask(q)] for q in qs}
def rem(A,M,T):
 if A not in T:T[A]=rem(A&(A-1),M,T)&~M[(A&-A).bit_length()-1]
 return T[A]
def others(F,q):
 m={2**31-1:1}
 for p in sorted(F):
  if p!=q:
   t={}
   for a,w in m.items():
    for b,v in F[p].items():
     h=a&b
     t[h]=t.get(h,0)+w*v
   m=t
 return m
def solve(s,n=4):
 F={q:freq(q,s) for q in qs}
 for step in range(n):
  shuffled=qs[:]
  r.shuffle(shuffled)
  for q in shuffled:
   B=basis[q]
   M=[z[c%len(z)] for c,z in zip(s,B)]
   m=others(F,q)
   idx=[i for i,z in enumerate(B) if len(z)>1]
   r.shuffle(idx)
   for i in idx:
    T={0:(1<<(q*q))-1}
    H={}
    for a,w in m.items():
     if a&(1<<i):
      b=rem(a^(1<<i),M,T)
      H[b]=H.get(b,0)+w
    gains=[sum((z&b).bit_count()*w for b,w in H.items()) for z in B[i]]
    t=len(gains)
    j=s[i]%t
    u=max(gains)
    if gains[j]!=u:
     new=r.choice([j for j,a in enumerate(gains) if a==u])
     M[i]=B[i][new]
     d=rows[i][1]
     s[i]=(s[i]+(d//t)*pow(d//t,-1,t)*(new-j))%d
   F[q]=freq(q,s)
  E=D**2-others(F,0).get(0,0)
  print(E,E*1000000//D**2,s,flush=True)

if __name__=='__main__':
 for _ in range(216):
  solve(prepare(),6)
