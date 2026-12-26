from a import *
from itertools import product
from collections import Counter
from functools import reduce
from operator import and_
from time import monotonic_ns as ns
def hnf(prod,pr):
    a,b,c=prod
    d,p,x,y=pr
    A=x*a
    B=x*b+y*c
    n=gcd(d,A)
    m=n//gcd(n,B)
    k=-(B*m//n)*pow(A//n,-1,d//n)%(d//n)
    return a*(d//n), b*m+a*k, c*m

def filt(choices, P, rem):
    H=[(1,0,1)]
    for pr in P:
        H.append(hnf(H[-1],pr))
    moduli=[pr[0]*(a*c)//(u*w) for pr,(a,b,c),(u,v,w) in zip(P,H,H[1:])]
    a,b,c=H[-1]
    print('H',H,'N',a*c,'mods',moduli)
    def bits(x,y,d):
        M=bytearray((a*c+7)//8)
        patt=[]
        for j in range(d):
            J=bytearray(len(M))
            for l in range(c):
                for k in range((j-y*l)*pow(x,-1,d)%d,a,d):
                    i=l*a+k
                    J[i//8]|=1<<(i%8)
            patt.append(int.from_bytes(J,'little'))
        return patt
    def data(pr,d):
        _,_,x,y=pr
        G=[bytearray((a*c+7)//8) for j in range(d)]
        for l in range(c):
            for k in range(a):
                i=l*a+k
                G[(x*k+y*l)%d][i//8]|=1<<(i%8)
        return [int.from_bytes(J,'little') for J in G]
    M=[data(pr,pr[0]) for pr in P]
    Q=[]
    for pr in rem:
        d,p,x,y=pr
        h=gcd(d,a*x,b*x+c*y)
        Q.append((d//h,data(pr,h)))
    powers=[]
    for r in [4,3,5]:
        t={((a*i+b*j)%r,(c*j)%r) for i in range(r) for j in range(r)}
        G={}
        for l in range(c):
            for k in range(a):
                i=l*a+k
                j=min(((k+u)%r,(l+v)%r) for u,v in t)
                if j not in G:
                    G[j]=bytearray((a*c+7)//8)
                G[j][i//8]|=1<<(i%8)
        powers.append((len(t),[int.from_bytes(J,"little") for J in G.values()]))
    best=None
    for I in product(*(range(v) for v in moduli)):
        U=(1<<(a*c))-1
        for B,i in zip(M,I):
            U^=U&B[i]
        occ=F(a*c-U.bit_count(),a*c)
        score=occ+sum(F(max((U&w).bit_count() for w in B),s*a*c) for s,B in Q)
        extra=[F(max((U&w).bit_count() for w in B),s*a*c) for s,B in powers]
        added=score+sum(extra)+(1-occ)*F(52,1000)
        if best is None or added>best[0]:
            best=(added,score,I,occ,extra,int(added*1000000))
    print(best)
if __name__=='__main__':
    from sys import argv
    D=int(argv[1])
    P=family(D)
    core=[int(i) for i in argv[2:]]
    filt(None,[r for r in P if r[1] in core],[r for r in P if r[1] not in core])
