exec(open('sat.py').read().split('sat(tri(')[0].replace(" analyze([['3' if j in B[i] else '-' for j in range(n)] for i in range(n)])"," return B"))
def quotient(A):
 B=sat(A)
 reps=[]
 for i in range(len(A)):
  if all(B[i]!=B[j] for j in reps):reps.append(i)
 return [[int(j in B[i]) for j in reps] for i in reps]
from math import comb
def score(g,w):
 n=len(g)
 return sum((w[i]*w[j] if i!=j else comb(w[i],2))*comb(sum(w[k] for k in range(n) if not (g[i][k] or g[j][k]))-2*(1-g[i][j]),2) for i in range(n) for j in range(i+1))//2
def cliques(g):
 def rec(t,a):
  if not a:yield t
  for i in a:
   yield from rec(t+[i],[j for j in a if j>i and not g[i][j]])
 return [p for p in rec([],list(range(len(g)))) if all(i in p or any(g[i][j] for j in p) for i in range(len(g)))]
def weights(g):
 C=cliques(g)
 print(C)
 n=len(g)
 def rec(t,a,fix):
  i=len(t)
  if a<0 or fix>F or a<3*(n-i)-(F-fix)*2:return
  if any(sum(t[j] for j in p if j<i)+sum(1 for j in p if j>=i)>10 for p in C):return
  if i==n:
   if a==0:yield tuple(t)
   return
  for j in range(1,11):
   yield from rec(t+[j],a-j,fix+j%3)
 return rec([],N,0)
def write(g,w,fp):
 a=[i for i,s in enumerate(w) for j in range(s//3*3)];t=len(a)
 a+=[i for i,s in enumerate(w) for j in range(s%3)]
 print(t,''.join(str(g[x][y]) for x in a for y in a),file=fp)
g=quotient(tri('r2'))
for N in (37,38):
 F=N-33
 cand={}
 for w in weights(g):
  s=score(g,w)
  cand[s]=w
 print(len(cand),sorted(cand.items())[:10])
 with open(f'pats{N}','w') as fp:
  for s,w in sorted(cand.items())[:100]:write(g,w,fp)
