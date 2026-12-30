import json,csv,itertools,math,collections,sys
from pathlib import Path
def template(src):
  n=src['n']; mx,mz=[len(src['checks'][s]) for s in 'XZ']
  for p in reversed(range(3,math.gcd(n,mx,mz)+1)):
   if n%p or mx%p or mz%p:continue
   for rev in [False,True]:
    L=n//p
    template=[]
    for side in 'XZ':
     norms=collections.Counter()
     for row in src['checks'][side]:
      ids=sorted((q%L,q//L) if rev else divmod(q,p) for q in row)
      if len(set(c for c,r in ids)) != len(ids):break
      norms[tuple((c,(r-ids[0][1])%p) for c,r in ids)] += 1
     else:
      if set(norms.values())=={p}:
       template.extend(norms)
       continue
     break
    else:
     return p,L,mx//p,mz//p,template

def pairs(form):
 p,L,mx,mz,rows=form
 ix={}
 for i,row in enumerate(rows):
  for c,e in row:ix[i,c]=len(ix)
 eq=[]
 for i,x in enumerate(rows[:mx]):
  for j,z in enumerate(rows[mx:],mx):
   a=collections.defaultdict(list)
   for c,u in x:
    for t,v in z:
     if c==t:a[(u-v)%p].append(c)
   for v in a.values():
    if len(v)%2:raise ValueError
    for a,b in zip(v[::2],v[1::2]):eq.append((ix[i,a],ix[i,b],ix[j,a],ix[j,b]))
 return ix,eq
def gauge(ix,L):
 forest=list(range(max(i for i,j in ix)+1+L))
 def find(i):
  while i!=forest[i]:i=forest[i]
  return i
 out=[]
 for (i,j),a in ix.items():
  u=find(i+L);v=find(j)
  if u!=v:
   forest[u]=v
   out.append(a)
 return out
def solve(ix,eq,g):
 n=len(ix);mat=[]
 for a,b,c,d in eq:
  t=[0]*n;t[a]=t[d]=1;t[b]=t[c]=-1;mat.append(t)
 for i in g:
  t=[0]*n;t[i]=1;mat.append(t)
 piv=[]
 for r in range(len(mat)):
  pos=next(((i,a) for i in range(r,len(mat)) for a,u in enumerate(mat[i]) if abs(u)==1),None)
  if pos is None:break
  i,a=pos
  mat[i],mat[r]=mat[r],mat[i]
  if mat[r][a]==-1:mat[r]=[-x for x in mat[r]]
  for j,t in enumerate(mat):
   if j!=r and t[a]:
    mat[j]=[v-t[a]*w for v,w in zip(t,mat[r])]
  piv.append(a)
 if any(any(t) for t in mat[len(piv):]):return
 out=[]
 for a in range(n):
  if a not in piv:
   t=[0]*n;t[a]=1
   for b,v in zip(piv,mat):
    t[b]=-v[a]
   out.append(t)
 return out

def get():
 for x in csv.DictReader(open('results/inventory/board.csv')):
  if x['code_type']!='CSS' or x['source']!='main' or int(x['w'])>8 or int(x['d'])<8 or int(x['n'])>500:continue
  doc=json.load(open('.work/main/codes/'+x['slug']+'.json'))
  if doc.get('family')!='pair-partition-cpm':continue
  f=template(doc)
  if not f:continue
  p,L,mx,mz,rows=f
  if L>30 or mx!=mz:continue
  ix,eq=pairs(f)
  out=solve(ix,eq,gauge(ix,L))
  if not out:continue
  yield x,f,ix,eq,out
if __name__=='__main__':
 for x,f,ix,eq,out in get():
  p,L,mx,mz,rows=f
  print(x['slug'],x['w'],f'{mx}x{L}',p,len(out))
