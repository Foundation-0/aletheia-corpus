"""Process faraday_density's rank screen. All local certificates are over Z."""
from functools import cache
from time import process_time
from collections import Counter
import sys
import math

@cache
def lift(v):
    # Select a short signed representative with final coefficient in 1..34.
    return min((tuple((q*j+125)%251-125 for j in v) for q in range(1,35)),
               key=lambda w:sum(t*t for t in w))

def histogram(v):
    return [sum(t for j,t in enumerate(v) if (x&(2*j+1))==2*j+1) for x in range(16)]

def out(r,x,n):
    return sum((r>>((x>>i)&31)&1)<<i for i in range(n))

def certificate(r,F):
    # Zero-extend the high end. Every word reaches 0 after 7 deletions.
    h=[0]*128
    for x in range(256):
        delta=F[out(r,x,4)]-F[x&15]
        if 0<x<128:
            h[x]=delta+h[x>>1]
        elif delta!=h[x&127]-h[x>>1]:
            return None
    return h

def graph(r,n,F):
    m=1<<n
    s=[out(r,x*(m+1),n) for x in range(m)]
    charge=[sum(F[(x*(m+1)>>i)&15] for i in range(n)) for x in range(m)]
    assert all(charge[x]==charge[y] for x,y in enumerate(s))
    ind=[0]*m
    for y in s:ind[y]+=1
    sources=[x for x in range(m) if ind[x]==0]
    for x in sources:
        ind[s[x]]-=1
        if not ind[s[x]]:sources.append(s[x])
    core={x for x in range(m) if ind[x]}
    p=1
    for x in core:
        if not ind[x]:continue
        y=x
        k=0
        while ind[y]:ind[y]=0;k+=1;y=s[y]
        p=math.lcm(p,k)
    return (len(set(s)),len(core),sum(x.bit_count()!=s[x].bit_count() for x in core),p)

def main():
    t=process_time()
    target=(-4,4,2,-4,2,-2,-2,3)
    H=[int(i in (0,6,9)) for i in range(16)]
    h=[0]*8
    F=histogram(target)
    for i in range(1,8):h[i]=F[i]+1-H[i]+h[i>>1]
    assert all(F[i]+1-H[i]==h[i&7]-h[i>>1] for i in range(16))
    ranks=Counter()
    keep=[]
    pool=[]
    for line in sys.stdin:
        ranks[int(line[9])]+=1
        if line[9]!='7':
            pool.append(int(line[:8],16))
            continue
        v=lift(tuple(map(int,line[11:].split())))
        if v==target:pool.append(int(line[:8],16))
        if all(v) and sum(t*t for t in v)>=70:keep.append((int(line[:8],16),v))
    print('ranks',sorted(ranks.items()),'projective lines',lift.cache_info().currsize)
    print('full_support_norm2_ge70',len(keep))
    for r,v in sorted(keep):
        F=histogram(v)
        if certificate(r,F) is None:
            print(f'REJECTED_LOCAL_CERTIFICATE {r:08x}',v)
            continue
        rows=[graph(r,n,F) for n in range(4,13)]
        active=all(m<1<<n and ch for n,(m,_,ch,_) in enumerate(rows,4) if n>=6)
        same=[i for i in range(32) if certificate(r^(1<<i),F) is not None]
        print('DENSITY_SIGNAL' if active else 'REJECTED_WEAK',f'{r:08x}',v,'flip_keeps',same,'graphs',*rows)
    laws=[r for r in pool if certificate(r,H) is not None]
    print('H valid',len(laws),'of',len(pool),'eligible.')
    for r in sorted(laws):
        shifts=[k for k in range(5) if all(H[out(r,x,4)]==H[x>>k&15] for x in range(256))]
        print('KILLED_TRIVIAL pointwise_shift' if shifts else 'H_TABLE',f'{r:08x}',shifts)
    for r in (0xf4f690f4,0xf4f6d0f4):
        print(f'Rule {r:08x} potential',certificate(r,H))
        for n in range(13,19):
            print(n,*graph(r,n,H))
    print('cpu_seconds',format(process_time()-t,'.6f'))
if __name__=='__main__':main()
