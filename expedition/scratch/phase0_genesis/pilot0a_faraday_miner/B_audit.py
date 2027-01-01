"""Independent integer audit and motif sensitivity. Run after B_repro.py."""
from B_repro import *
from time import process_time
import csv
start = process_time()
def no_pairs(t):
    for m in (t,list(zip(*t))):
        s = set()
        for row in m:
            g = gcd(*row)
            if not g: return False
            if next(x for x in row if x)<0: g = -g
            s.add(tuple(x//g for x in row))
        if len(s) < len(t): return False
    return True

print('n trace rankGap nullity(-2) nullity(-1) nullity(+1) nullity(A00=0) full_q rank_minors no_pairs')
for n in range(4,33):
    a,b = make(n)
    u,v = coeff(a,b)
    t = pencil(u,v,-2)
    z = pencil(a,b,1)
    gap = rank(z)
    assert gap == (n+1)//4 and rank(mul(z,z))==0
    assert rank(u+v)==rank(list(zip(*u))+list(zip(*v)))==n
    # At n+1 distinct q all minors of size n-nu+1 vanish.
    # Their degrees are at most n. Thus the generic nullity is at least nu.
    nu = 1 + int(n%8 in (0,2))
    samples = [n-rank(pencil(u,v,q)) for q in range(-2,n-1)]
    assert samples[0]==nu and min(samples)==nu
    assert rank(mul(t,t))==n-nu
    assert rank(pencil(t,[list(c) for c in zip(*t)],1))>1
    a[0][0]=0
    p = n-rank(pencil(*coeff(a,b),-2))
    assert p == nu-1
    print(n,sum(t[i][i] for i in range(n)),gap,nu,samples[1],samples[3],p,len(samples),n-nu+1,no_pairs(t))
print('one-sign flips, nullities n=4..12, q=-2')
for h,(op,offset) in enumerate(((0,0),(1,0),(1,1),(0,-1),(1,-1))):
    for k in range(4):
        sig=[]
        for n in range(4,13):
            a,b=make(n)
            for i in range(k,n,4): (a,b)[op][i][(i+offset)%n]*=-1
            sig.append(n-rank(pencil(*coeff(a,b),-2)))
        print(4*h+k,''.join(map(str,sig)))
# The killed fixed-right tests include small sizes. Verify their counts exactly.
def pair(id,n):
    a,b=make(n)
    for i in range(n):
        for h,(op,off) in enumerate(((0,0),(1,0),(1,1),(0,-1),(1,-1))):
            (a,b)[op][i][(i+off)%n]=2*((id>>(4*h+i%4))&1)-1
    return a,b
hist=[0]*10
for row in csv.DictReader(open('B_screen.tsv'),delimiter='\t'):
    if row['status'].startswith('KILLED'):
        count=sum(rank(sum(coeff(*pair(int(row['id']),n)),[]))<n for n in range(4,13))
        hist[count]+=1
print('fixed right sizes histogram 0..9',hist)
print('CPU_seconds',round(process_time()-start,6))
