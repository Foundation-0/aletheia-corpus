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
  for f in itertools.permutations(range(n)):
   if len(set(f))!=n:continue
   for t in [-1,1]:
    if any((b[perm[1]][f[i]]-b[perm[0]][f[i]]-t*(a[1][i]-a[0][i])-b[perm[1]][f[0]]+b[perm[0]][f[0]]+t*(a[1][0]-a[0][0]))%p for i in range(1,n)):continue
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
 if tag in ['336-88-14','272-72-12','344-90-14']:
  print(tag,end=' ');dual(s['base'],s['period'])
