import json,itertools,sys,math
def dual(h,p):
 a=[dict(row)for row in h['X']]
 b=[dict(row)for row in h['Z']]
 m=len(a)
 n=max(max(r) for r in a)+1
 for perm in itertools.permutations(range(m)):
  by={}
  for j in range(n):by.setdefault(tuple(i for i in range(m) if j in b[perm[i]]),[]).append(j)
  mat=[by.get(tuple(i for i in range(m) if j in a[i]),[])for j in range(n)]
  if not all(mat):continue
  for f in itertools.product(*mat):
   if len(set(f))!=n:continue
   for t in [-1,1]:
    s=[None]*n;u=[None]*m
    u[0]=0
    for _ in range(2):
     for i in range(m):
      for j,x in a[i].items():
       z=(b[perm[i]][f[j]]-t*x)%p
       if u[i]!=None:s[j]=(z+u[i])%p
       elif s[j]!=None:u[i]=(s[j]-z)%p
    if all((b[perm[i]][f[j]]-t*x+u[i]-s[j])%p==0 for i in range(m) for j,x in a[i].items()):
     if all(any({f[j]:(s[j]+t*x+q)%p for j,x in r.items()}==row for q in range(p)for row in a)for r in b):
      print(perm,f,t,s);return
 print('none')
for tag,s in json.load(open('deliverable/data/patterns.json')).items():
 if tag.endswith(('14','15','13')) and len(s['base']['X'])==4:
  print(tag,end=' ');dual(s['base'],s['period'])
