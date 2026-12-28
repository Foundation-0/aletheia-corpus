import sys
sys.path.insert(0,'lib')
from pysat.solvers import Solver
from itertools import combinations
S=Solver('cadical195')
V={}
def var(t):
 if t not in V:V[t]=len(V)+1
 return V[t]
n=87
rows=[]
for x in range(n):
 row=[]
 for y in range(n):
  i,j=sorted((x,y))
  if i==j:row.append(None);continue
  if j>=85:
   token=(i%5 if i<85 else 7,j)
   colors=range(4)
  else:
   d=j//5-i//5
   if d>8:d=17-d;i,j=j,i
   token=(i%5,j%5,d)
   colors=(0,1,2 if d in (1,2,4,8) else 3) if d else (0,1)
  opts={c:var((token,c)) for c in colors}
  row.append(opts)
  if x<y:
   S.add_clause(list(opts.values()))
   for a,b in combinations(opts.values(),2):S.add_clause([-a,-b])
 rows.append(row)
def ban(c,e):
 S.add_clause(list({-rows[a][b][c] for a,b in e}))
S.add_clause([rows[85][86][0],rows[85][86][2]])
for i in range(5):
 for c in (0,1):S.add_clause([-rows[i][85][c],-rows[i][86][c]])
for it in range(100000):
 if not S.solve(): print('unsat');break
 p=set(S.get_model())
 R=[[next((c for c,z in e.items() if z in p),None) if e else None for e in row] for row in rows]
 count=0
 for c in range(4):
  a=[{j for j,x in enumerate(r) if x==c} for r in R]
  if c<2:
   for i in range(5):
    for j in range(i+1,n):
     for u,v in combinations(a[i]&a[j],2):
      ban(c,[(i,u),(i,v),(j,u),(j,v)]);count+=1
  else:
   for i in (85,86):
    for j in a[i]:
     if j>=5:continue
     for u,v in combinations(a[i]&a[j],2):
      if v in a[u]:ban(c,combinations([i,j,u,v],2));count+=1
 if it%100==0:print(it,count,flush=True)
 if count==0:
  print('SUCCESS',it)
  open('grow.txt','w').write(''.join(''.join('x' if x==None else str(x) for x in r)+'\n' for r in R));break
