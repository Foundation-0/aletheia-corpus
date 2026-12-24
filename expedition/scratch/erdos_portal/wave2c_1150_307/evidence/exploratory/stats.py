from math import isqrt,prod
qs=[i for i in range(2,26000) if all(i%j for j in range(2,isqrt(i)+1))]
L=10**35
for r in [11,13,7,19,29,37,41,47,53,61,79,83]:
 d=6*r
 u=5*r+6
 q=[x for x in qs if d*u%x]
 s=[0]
 v=[L//x for x in q]
 for x in v:s.append(s[-1]+x)
 a=d*L//u
 n=next(i for i in range(60,65) if s[i]>a)
 if n==62:
  def dfs(i,left,need):
   mn=L
   if left==1:
    if need<=L//26000:raise ValueError
    t=L//need
    return min(abs(need-L//k) for k in [t,t+1])
   while s[i+left]-s[i]>=need-100-2*L//10**10:
    mn=min(mn,dfs(i+1,left-1,need-v[i]))
    i+=1
   return mn
  mn=dfs(0,62,a)
  print('min',r,mn,'cap',2*L//mn,flush=True)
 for h in range(0,14):
  e=64-n+h
  if s[n-h]+s[n+e]-s[n]<a:continue
  H=prod(q[n-h:n])
  mx=[min(10**10 if i==e-2 else 10**30,(e-i)*L//max(1,a-100-s[n-h]-s[n+i]+s[n])) for i in range(e)]
  X=prod(mx[:-1])
  M=prod(q[:n])
  cap0=M//(u*H**3*X*d*d*mx[-1])
  cap1=isqrt(M//(2*(u*X)**3*H*d*d))
  print(h, '0',len(str(cap0))-1,'1',cap1, 'mx',mx[-2:], flush=True)
