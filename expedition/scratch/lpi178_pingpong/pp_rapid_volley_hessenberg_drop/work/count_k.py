from math import gcd
import random

def cnorm(x,n):
    r=x%n
    return r if r<=n-r else n-r

m=15; n=m**3+1; t=m*m
random.seed(2)
counts=[]
for _ in range(200):
    a=random.randrange(1,n); b=random.randrange(1,n)
    c=0
    for k in range(1,t):
        if cnorm(k*a,n)<t and cnorm(k*b,n)<t:
            c+=1
    counts.append(c)
from collections import Counter
print(Counter(counts))
print("zero frac", sum(1 for c in counts if c==0)/len(counts))
