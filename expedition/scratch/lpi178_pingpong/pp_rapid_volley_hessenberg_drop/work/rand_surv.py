from math import gcd
import random

def cnorm(x,n):
    r=x%n
    return r if r<=n-r else n-r

m=15; n=m**3+1; t=m*m
def minnorm(c):
    best=n
    for j in range(1,n):
        v=max(cnorm(j*x,n) for x in c)
        if v<best:
            best=v
            if best<=1: break
    return best

random.seed(1)
cnt=0; trials=40
for _ in range(trials):
    a=random.randrange(1,n); b=random.randrange(1,n)
    if gcd(gcd(a,b),n)!=1: continue
    c=(1,a,b)
    mn=minnorm(c)
    if mn>=t:
        cnt+=1
        print("FOUND survivor", c, mn)
print("survivors in",trials,":",cnt)
