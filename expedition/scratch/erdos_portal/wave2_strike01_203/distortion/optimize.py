from dist2 import *
def series(G):
 T=defaultdict(Counter)
 B=sorted(G[2]+G[3])
 H=sum(F(1,x[0])*restrict([x],B[:i]) for i,x in enumerate(B))
 H2=sum(F(1,x[0]) -max([F(1,x[0]*y[0]) for y in B[:i] if pair(x,y)==x[0]*y[0]]+[0]) for i,x in enumerate(B))
 print('base',repr_f(H),repr_f(H2))
 L=10**16
 for q in sorted(G):
  if q<5:continue
  A=G[q]
  P=[frozenset(s for s in fac(k) if s>3) for k,_,_,_ in A]
  for i,(m,a,b,d) in enumerate(A):
   for j in range(i,len(A)):
    n,c,f,e=A[j]
    z=gcd(m,n,a*f-b*c)
    u=z*(1+(i!=j))*L
    v=d*e
    T[q][P[i]|P[j]]+=(u+v-1)//v
 return T,L
def optimize(T,L):
 D={q:40 for q in T}
 for r in range(3):
  A=Counter();B=Counter()
  for q in T:
   for S,x in T[q].items():
    u=x*100**(len(S)+2)
    v=4*D[q]*(100-D[q])*prod(100-D[s] for s in S)
    y=(u+v-1)//v
    A[q]+=y
    for s in S:B[s]+=y
  print(repr_f(F(sum(A.values()),L)))
  for q in T:
   d=D[q]
   D[q]=min(range(10,51),key=lambda t:(A[q]*d*(100-d)+B[q]*t*(100-d))//(t*(100-t)))
  print({q:D[q] for q in T if D[q]<49})
if __name__=='__main__':
 import sys
 optimize(*series(groups2(json.load(open(sys.argv[1])))))
