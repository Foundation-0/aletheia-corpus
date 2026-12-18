"""Inverse comparison from the square part rather than the shape."""
from pathlib import Path
from math import gcd, isqrt
from collections import Counter
from hashlib import sha256

def square_part(n):
    value=1
    i=2
    while i*i<=n:
        while not n%(i*i):
            value*=i
            n//=i*i
        if not n%i:
            n//=i
        i+=1
    return value

def witnesses(n):
    s=square_part(n)
    for g in range(7,s+1):
        if s%g:
            continue
        b=n//(g*g)
        for d in range(1,isqrt(b//3)+1):
            r,rem=divmod(b,d)
            if rem or r<=3*d or (d+r)%2:
                continue
            v=(r+d)//2
            u=v-d
            if gcd(d,u)==1 and (g-v)//2*d>=u:
                yield u,v,g

updated={int(s.split()[0]) for s in Path("v8.tsv").read_text().splitlines()[1:]}
filtered=sorted({int(x) for x in Path("open6").read_text().splitlines()[1:] if int(x)>400} - updated)
counts=Counter()
catalogue=dict()
for n in filtered:
    hits=sorted(witnesses(n))
    counts[len(hits)]+=1
    if hits:
        catalogue[n]=hits[0]
scratch="N\tu\tv\tg\n"+"".join(f"{n}\t{u}\t{v}\t{g}\n" for n,(u,v,g) in catalogue.items())
if scratch!=Path("replay/census.tsv").read_text():
    raise ValueError("Inverse discrepancy")
print(len(filtered), sorted(counts.items()), len(catalogue), sum(catalogue), sha256(scratch.encode()).hexdigest())
