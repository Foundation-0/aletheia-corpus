from math import isqrt
from sys import argv
from collections import Counter
MAX=int(argv[1])
n=(MAX+1)**4
flags=bytearray([1])*n
for i in range(2,isqrt(n-1)+1):
    if flags[i]:flags[i*i::i]=bytes((n-1-i*i)//i+1)
q=Counter()
def check(p,k,m):
    if m==1:return True
    h=pow(2,k,p)
    s=h
    z=set()
    for t in range(1,m):
        if s==1:break
        x=pow(s-1,-1,p)
        z.update((x,(x-1)%p,(x-2)%p,2*x%p,(2*x-1)%p,3*x%p))
        if len(z)!=6*t:return False
        s=s*h%p
    else:return True
    q['slow']+=1
    a,b,c=0,1,pow(2,m,p)
    for t in range(3,p+3):
        d=pow(t,m,p)
        if len({a,b,c,d})<3:return False
        a,b,c=b,c,d
    return True
ans={}
for k in range(2,MAX+1,2):
 for p in range(k+1,(k+1)**4,2*k):
    if not flags[p] or p==3:continue
    m=(p-1)//k
    q['primes']+=1
    if (m*m-p)>0 and (m*m-p)**2>(p-m)**3:continue
    q['tests']+=1
    if not check(p,k,m):continue
    q['good']+=1
    c=k+(len({pow(s,m,p) for s in (1,2,3)})<3 or len({pow(s,m,p) for s in (-1,1,2)})<3)
    ans[c]=max(ans.get(c,(0,0)),(p,m))
 print(k,q,ans.get(k),ans.get(k+1),flush=True)
v=0
for k,(p,m) in sorted(ans.items()):
 if p>v:
    print(k,p,m)
    v=p
