from math import isqrt
from sys import argv

def good(p,k,m):
    for a in range(2,p):
        b=pow(a,k,p)
        if b==1:continue
        h=b
        aa=set()
        for t in range(m-1):
            if h==1:
                break
            x=pow(h-1,-1,p)
            y=2*x%p
            z=3*x%p
            x0=x%p
            x1=(x-1)%p
            x2=(x-2)%p
            y1=(y-1)%p
            if x0 in aa or x1 in aa or x2 in aa or y in aa or y1 in aa or z in aa:
                return False
            aa.update((x0,x1,x2,y,y1,z))
            if len(aa)<6*(t+1):
                return False
            h=b*h%p
        else:return True
    raise AssertionError

lo,hi,s=map(int,argv[1:])
n=hi*hi*s+2
flags=bytearray([1])*n
for i in range(2,isqrt(n-1)+1):
    if flags[i]:flags[i*i::i]=bytes((n-1-i*i)//i+1)

for k in range(lo,hi+1,2):
 for m in range(k*s-1,k-2,-2):
    p=1+k*m
    if flags[p] and good(p,k,m):
        print(k+1,m,p,p**9>(k+1)**20,p**4>(k+1)**9,p**5>(k+1)**12,flush=True)
        break
