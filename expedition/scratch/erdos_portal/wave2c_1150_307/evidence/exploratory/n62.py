from math import isqrt
qs=[i for i in range(2,26000) if all(i%j for j in range(2,isqrt(i)+1))]
def scan(r):
 d=6*r
 u=5*r+6
 q=[x for x in qs if d*u%x]
 L=10**32
 s=[0]
 v=[L//x for x in q]
 for x in v:s.append(s[-1]+x)
 a=d*L//u-100-L//10**18
 def dfs(i,left,need):
  if left==1:
   from bisect import bisect_left
   return max(0,bisect_left(q,(2*L)//need+1)-i)
  n=0
  while s[i+left]-s[i]+v[i+left-1]>=need:
   n+=dfs(i+1,left-1,need-v[i])
   i+=1
  return n
 print(r,dfs(0,62,a),flush=True)
for r in (7,19,13,11):scan(r)
