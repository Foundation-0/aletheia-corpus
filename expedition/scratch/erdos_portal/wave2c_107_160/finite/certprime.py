from math import isqrt
from collections import Counter
q=Counter()
ans={}
def sieve(p,m):
 for a in range(2,p):
    x=pow(a,(p-1)//m,p)
    h=x
    ab=set()
    for i in range(m-1):
        if h==1:break
        t=pow(h-1,-1,p)
        ab.update((t,(t-1)%p,(t-2)%p,2*t%p,(2*t-1)%p,3*t%p))
        if len(ab)!=6*(i+1):return False
        h=x*h%p
    else:return True
 raise AssertionError
for p in range(5,21728,2):
 if any(p%t==0 for t in range(2,isqrt(p)+1)):continue
 q['primes']+=1
 for k in range(2,min(p-1,102)+1,2):
    if (p-1)%k:continue
    m=(p-1)//k
    if m%2==0:continue
    q['tried']+=1
    if not sieve(p,m):continue
    q['good']+=1
    c=k+(len({pow(s,m,p) for s in (1,2,3)})<3 or len({pow(s,m,p) for s in (-1,1,2)})<3)
    ans[c]=max(ans.get(c,(0,0)),(p,m))
print(q,sorted(ans.items()))
v=0
for k,(p,m) in sorted(ans.items()):
 if p>v:
    print(k,p,m)
    v=p
