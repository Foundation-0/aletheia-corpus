from collections import Counter,defaultdict
from math import comb,factorial,gcd,prod
from functools import lru_cache
def val(x,p):
 if not x:return 9999
 if p==2:return (x&-x).bit_length()-1
 a=0
 while x%p==0:a+=1;x//=p
 return a
def shift(e,d):
 # Δ n+1 restricted last -sum + d*z
 A=Counter()
 for i,x in enumerate(e):
  U={e[:i]+e[i+1:]:(-1)**i}
  for j in range(x+1):
   if d or j==x:
    for t,h in U.items():A[t+(x-j,)]+=h*comb(x,j)*d**(x-j)*(-1)**j
   V=Counter()
   for t,h in U.items():
    for k,y in enumerate(t):
     if k+1==len(t) or y+1<t[k+1]:
      V[t[:k]+(y+1,)+t[k+1:]]+=h
   U=V
 return {k:h for k,h in A.items() if h}
def classical(typ,n,p):
 if typ=='A':
  if (n+1)%p==0:return shift(tuple(range(n+1)),0)
  return {tuple(range(1,n+1))+(0,):1}
 e=tuple(2*i+(typ!='D') for i in range(n))
 if p==2 and typ!='C':return shift(e,2)
 return {e+(0,):2**n if typ=='C' else 1}
def search(A,p,base=0,stop=0):
 # minimum Σ val polar(a) + polar(b) + carries(A,B) +mult!
 U={t:c*prod(map(factorial,t)) for t,c in A.items() if c}
 lo=min(val(x,p) for x in U.values())
 mm=max(map(max,U))*2
 f=[val(factorial(k),p) for k in range(mm+len(next(iter(U)))+2)]
 B=defaultdict(list)
 for t,x in U.items():B[val(x,p)-lo].append((t[:-1],t[-1],x//p**lo))
 n=len(next(iter(A)))-1
 # ambient single pair case -> try low k
 for level in range(base,stop or 100):
  total=Counter()
  count=0
  for i in range(level+1):
   for j in range(i,level-i+1):
    for a,z,v in B[i]:
     for b,y,w in B[j]:
      if i==j and (a,z)>(b,y):continue
      budget=level-i-j-(f[z+y]-f[z]-f[y])
      if budget<0:continue
      same=a==b and z==y
      if p==2 and not same:budget-=1
      if budget<0:continue
      cost=[[f[x+r]-f[x]-f[r] for r in b] for x in a]
      order=sorted(range(n),key=lambda l:sum(c<=budget for c in cost[l]))
      sign=(-1)**sum(x>y for l,y in enumerate(order) for x in order[:l])
      choices=[[(k,r+x,cost[l][k]) for k,r in enumerate(b) if cost[l][k]<=budget] for l in order for x in [a[l]]]
      if not choices[0]:continue
      @lru_cache(None)
      def lower(mask):
       l=mask.bit_count()
       if l==n:return 0
       return min((c+lower(mask|1<<k) for k,u,c in choices[l] if not mask>>k&1),default=999)
      single=len(U)==1
      def go(l,mask,t,rem,s):
       nonlocal count
       if l==n:
        count+=1
        idx=tuple(sorted(t))+(z+y,)
        total[idx]+=s
        return
       if single and lower(mask)>rem:return
       for k,u,c in choices[l]:
        if mask>>k&1 or c>rem:continue
        m=t.count(u)
        cc=c+f[m+1]-f[m]
        if cc<=rem:go(l+1,mask|1<<k,t+[u],rem-cc,-s if (mask>>k).bit_count()%2 else s)
      go(0,0,[],budget,sign*(1+int(not same))*(U[a+(z,)]//prod(map(factorial,a+(z,))))*(U[b+(y,)]//prod(map(factorial,b+(y,)))))
  for t,c in total.items():
   if c and val(c,p)+sum(f[q] for q in t)+sum(f[m] for m in Counter(t[:-1]).values())==2*lo+level:
    return 2*lo+level,t,lo,count,len(total)
  if count>200000:print('big',count,len(total),level,flush=True)
if __name__=='__main__':
 for typ in 'ABD':
  for n in range(2,13 if typ=='A' else 11):
   for p in [2,3,5,7,11,13,17,19,23]:
    if p>(n+1 if typ=='A' else 2*n):continue
    A=classical(typ,n,p)
    print(typ,n,p,len(A),end=' ',flush=True)
    print(search(A,p),flush=True)
