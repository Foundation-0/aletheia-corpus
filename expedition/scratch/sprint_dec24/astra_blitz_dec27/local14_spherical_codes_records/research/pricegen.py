exec(open('derive.py').read().split('for i,x in enumerate(X):')[0])
from math import lcm
from itertools import combinations
out=open('deliverable/duals.txt','w')
src=open('defs','w')
P=[list(map(int,x.split())) for x in open('points')]
def dot(x,y):return sum(a*b for a,b in zip(x,y))
for n,a in [(16,0),(32,16),(64,48)]:
 Q=P[a:a+n]; R=dot(Q[0],Q[0])
 print(f'def code{n} : List Vec := ['+',\n  '.join('⟨'+','.join(map(str,t))+'⟩' for t in Q)+']',file=src)
 print(n,sum(t[0] for t in Q),8*sum(t[0]**4 for t in Q)-n*R*R)
 for k in ([1,2,3,4,8] if n==16 else [1,2,3,4]):
  D=[dot(x,y) for x,y in combinations(Q,2)]
  u=sum(-(-(R**k*10**6)//(2*(R-d))**k) for d in D)
  print(n,k,u, 'exact floor',sum(F(R,2*(R-d))**k for d in D)*10**6//1,'max',max(D))
for k,sub in [(k,r) for r in [False,True] for k in range(1,5)]+[(8,False)]:
 ix=[0,2,4,6] if sub else [1,2,3,4,6,7] if k!=8 else [0,1,2,5,6]
 e=[10**6//(2-x)**k for i,x in enumerate(X[:-1])]
 a=solve([[*row(i)[:len(ix)],e[i]] for i in ix])
 d=lcm(*(x.denominator for x in a))
 aa=[int(v*d) for v in a]+[0]*(6-len(a))
 print(k,int(sub),*e,d,*aa,file=out)
 name=('dc' if sub else 'hc')+str(k)
 print(f'def {name} : Dual := ⟨{k}, {str(sub).lower()}, {e}, {d}, {aa[0]}, ⟨'+','.join(map(str,aa[1:]))+'⟩⟩',file=src)
 for n in ([16] if sub or k==8 else [32,64]):
  print(name,n,n*(n*aa[0]-sum(v*c for v,c in zip(aa,row(8))))//(2*d))
