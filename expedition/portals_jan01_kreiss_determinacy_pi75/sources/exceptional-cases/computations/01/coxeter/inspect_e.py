"""Read the supplied Chevie.jl E-type data at q=v=1; never execute Julia source.
Indices of exterior powers follow the 1-based source; Python families are 0-based.
"""
import ast,re,numpy as np, collections
from pathlib import Path
def scan(n):
 src=(Path(__file__).resolve().parent / ('weyle%d.jl'%n)).read_text()
 def br(d):
  i=d.index('['); depth=0
  for j in range(i,len(d)):
   depth+=(d[j]=='[')-(d[j]==']')
   if not depth:return d[i:j+1]
 def get(key):
  return br(src.split(key,1)[1])
 sizes=ast.literal_eval(get(':classes'))
 params=ast.literal_eval(get(':charparams,'))
 assert len(sizes)==len(params)
 dim=len(params); g=sum(sizes)
 ext=ast.literal_eval(get(':extRefl'))
 pol=get(':vpolheckeirreducibles,').replace('nothing','None')
 if n==6:
  pol=pol.replace('Pol()','1')
  pol=re.sub(r'Pol\((\[[^\]]*\])[^)]*\)',lambda m:str(sum(ast.literal_eval(m.group(1)))),pol)
  lines=ast.literal_eval(pol)
 else:
  words=ast.literal_eval(br(src[src.index('[Int[]'):].replace('Int[]','[]')))
  sign=[(-1)**(len(w)+(n-1)*w.count(0)) for w in words]
  lines=[]
  for r in ast.literal_eval(pol):
   if r is None: lines.append([a*b for a,b in zip(lines[-1],sign)])
   else: lines.append([sum(c) for c,v in r])
 assert len(lines)==len(sizes)
 assert all(row[0]==par[0] for row,par in zip(lines,params))
 X=np.array(lines,dtype=object)  # Python integers, including all matrix products
 assert np.all((X*sizes)@X.T==np.eye(dim,dtype=int)*g)
 h=X[ext[1]-1]
 N={6:36,7:63,8:120}[n]
 j=next(j for j in range(dim) if sizes[j]==N and h[j]==n-2)
 assert not np.any((N*X[:,j])%X[:,0])
 E=N*X[:,j]//X[:,0]
 M=(X*(h*sizes))@X.T
 assert not np.any(M%g) and np.min(M)>=0
 M=M//g
 fams=[]
 for s in re.findall(r'Family\(:\w+,\s*(\[[^\]]*\])',br(src.split(':families =>',1)[1])):
  fams.append(sorted([i-1 for i in ast.literal_eval(s) if i<=dim]))
 assert sorted(sum(fams,[]))==list(range(dim)),fams
 assert all(len(set(E[f]))==1 for f in fams)
 return src,sizes,params,ext,X,E,M,fams

def cc(I,M):
 pool=set(I); comps=[]
 while pool:
  c={pool.pop()}
  while True:
   a={i for i in pool if any(M[k,i] for k in c)}
   if not a: break
   c|=a; pool-=a
  comps.append(sorted(c))
 return sorted(comps)
