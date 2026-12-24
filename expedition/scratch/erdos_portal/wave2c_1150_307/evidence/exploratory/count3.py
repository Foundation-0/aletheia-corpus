exec(open("k3.py").read().split("for j in range(4)")[0])
from functools import lru_cache
for j in [2,3]:
 for h in (range(8,15) if j==2 else range(3,7)):
  e=3-j+h
  T=10**7
  a=Q(6,5)-Q(1,10**20)-Q(j,T)
  if s[n-h]+s[n+e]-s[n]<a:break
  t=10**7
  room=int((s[n+e]-a-Q(h,q[n-1]))*t)
  vals=[int((Q(1,i)-1/Q(q[n-1]))*t) for i in q[:n][::-1]]
  for z in range(max(1,2*h-16) if j==2 else h-2,h+1):
   @lru_cache(None)
   def cnt(k,m,b):
    if k+m>n or sum(vals[k:k+m])>b:return 0
    if m==h-z:return 1
    return cnt(k+1,m-1,b-vals[k])+cnt(k+1,m,b)
   print(j,h,z,cnt(0,h,room),flush=True)
