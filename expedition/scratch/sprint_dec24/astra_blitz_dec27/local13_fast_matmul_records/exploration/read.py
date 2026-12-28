import glob,re
for path in glob.glob('refs/*-rank*z.txt'):
 f=path.split('/')[1]
 n=int(f[3])
 rk=int(f.split('rank')[1].split('-')[0])
 def pairs(s):
  return [(i,j) for i in range(n) for j in range(n) if s=='g' or i<j or (i==j and s!='k')]
 IX=[pairs(s) for s in f[:2]+'g']
 def row(x,d):
  v=[0]*d
  for s,a,b in re.findall(r'([+\-]?)(\d*)[abm](\d+)',x.replace(' ','')):v[int(b)-1]=(-1 if s=='-' else 1)*int(a or 1)
  return v
 U,V,C=[],[],[]
 for l in open(path):
  if l.startswith('m'):
   a,b=re.findall(r'\(([^)]+)\)',l)
   U.append(row(a,len(IX[0])));V.append(row(b,len(IX[1])))
  if l.startswith('c'): C.append(row(l.split('=')[1],rk))
 W=list(zip(*C))
 def terms(a,s):
  yield *a,1
  if s in 'ks' and a[0]!=a[1]: yield *a[::-1], (1 if s=='s' else -1)
 def check():
  for i,x in enumerate(IX[0]):
   for j,y in enumerate(IX[1]):
    t=[0]*n**2
    for r in range(rk):
     q=U[r][i]*V[r][j]
     if q:
      for k,w in enumerate(W[r]): t[k]+=q*w
    for a,b,h in terms(x,f[0]):
     for c,d,k in terms(y,f[1]):
      if b==c:t[a*n+d]-=h*k
    if any(t):return (i,j,t)
 print(f,check(),[sum(z!=0 for y in X for z in y) for X in (U,V,W)],max(abs(z) for X in (U,V,W) for y in X for z in y))
 with open('refs/'+f[:4]+'_'+str(rk)+'.seed','w') as out:
  print(f[:2],n,rk,file=out)
  for a,b,c in zip(U,V,W):print(*a,*b,*c,file=out)
