from verify_braid_b_exact import *
import numpy as np
from scipy.optimize import linprog

m=Model()
U=[[1,0,0],[1,1,-1],[0,1,0],[0,1,1],[1,0,1]]
mask=((0,),(1,8),(2,4),(5,10),(9,))
def planted():
 for i,j in product(range(5),repeat=2):
  for a,b in product(mask[i],mask[j]):
   w=dot(U[i],U[j])*4//(len(mask[i])*len(mask[j]))
   if not w:continue
   g=BIT[0,1]+BIT[1,2]+BIT[2,3]
   for k in range(4):
    if a>>k&1:g+=BIT[k,4]
    if b>>k&1:g+=BIT[k,5]
   yield (g,15),w
def canon(m,s):
 return min((sum(BIT[p[i],p[j]] for i,j in PAIRS if m&BIT[i,j]), min(z,63-z)) for p in permutations(V) for z in [sum(1<<p[i] for i in V if s>>i&1)])
def has(g,s):
 for p in permutations(V,4):
  if all((s>>i&1)==(s>>p[0]&1) for i in p) and all(bool(g&BIT[p[i],p[j]])==(j==i+1) for i,j in combinations(range(4),2)):return True
 return False
seeds=Counter()
for (g,s),w in planted():seeds[m.cols.index(canon(g,s))]+=w
print(seeds)
ids=[i for i,c in enumerate(m.cols) if not has(*c)]
d=Q(5,16);f=Q(3,64)
e=m.equations(d,f)
pool=[(t,s) for t in (0,1) for s in [(0,-1,1,-1),(-1,1,1,-1),(-1,1,1,1),(-1,-1,1,1),(-1,-1,1,-1)]]
for it in range(20):
 def row(r):return [r[j] for j in ids]+[sum(r[j]*v for j,v in seeds.items())]
 eq=np.array([row(r) for r,b in e]);h=[b for r,b in e]
 a=np.array([row(m.cut(rule)) for rule in pool])
 v=[float(720*mass(rule[0],d)*(f+Q(1,1000))) for rule in pool]
 fit=linprog([0]*len(ids)+[-1],A_ub=-a,b_ub=-np.array(v),A_eq=eq,b_eq=h)
 print(fit.message)
 if not fit.success:break
 S=[ids[j] for j,x in enumerate(fit.x[:-1]) if x>1e-9]
 z={j:x for j,x in zip(ids,fit.x) if x>1e-9}
 z.update({j:y*fit.x[-1] for j,y in seeds.items()})
 value,s,n=price(m.aggregate({i:round(w*10**12) for i,w in z.items()},2),2); value/=10**12
 print(fit.fun,len(S),[(i,x) for i,x in enumerate(fit.slack) if x<1e-9],value/720,s)
 if value>720*float(f):
  print(S)
  print([(t,s) for (t,s),u in zip(pool,fit.slack) if u<1e-9])
  print('rk',np.linalg.matrix_rank(eq[:,[ids.index(j) for j in S]+[-1]]))
  print('stationary zero',np.where(~eq[:,[ids.index(j) for j in S]+[-1]].any(axis=1))[0])
  break
 pool.append((2,s))
sel=S
a=[row(r) for r,b in e]
den,w=cramer([[r[ids.index(j)] for j in S]+[r[-1]] for r in a],h)
if den<0:den,w=-den,[-x for x in w]
z=dict(zip(S,w));z.update({k:v*w[-1] for k,v in seeds.items()})
for k in range(3):
 v,s,n=price(m.aggregate(z,k),k)
 print(k,Q(v,720*den)/mass(k,d),float(Q(v,720*den)/mass(k,d)),s)
print('sum',sum(z.values())==den, 's',Q(w[-1],den),'L2',Q(sum(v*sum(comb(sum(bool(g&BIT[i,j]) for i in V if i!=j),2) for j in V) for j0,v in z.items() for g,s in [m.cols[j0]]),den*60))
