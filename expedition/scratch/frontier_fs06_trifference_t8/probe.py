from itertools import product, combinations
from collections import Counter
from time import monotonic
t=monotonic()
W=list(product(range(3),repeat=6))
R=[[sum(1<<i for i,w in enumerate(W) if w[j]==a) for a in range(3)] for j in range(6)]
T=[[0]*729 for _ in W]
for i,x in enumerate(W):
 for j,y in enumerate(W[:i]):
    z=0
    for a,b,r in zip(x,y,R):
        if a!=b:z|=r[3-a-b]
    T[i][j]=T[j][i]=z
print('setup',monotonic()-t,flush=True)
def read(q):
 for l in open(str(600+q)+'.txt'):
    yield tuple(map(int,l.split()))
def ext(B,q):
    k=14-q
    rows=[[T[i][j] for j in B] for i in B]
    near={}
    def lift(J,S):
        if len(J)==k-1:
            while S:
                b=S&-S;S-=b
                yield J+(b.bit_length()-1,)
            return
        while S.bit_count()>=k-len(J):
            b=S&-S;S-=b
            x=b.bit_length()-1
            if x not in near:
                z=U
                r=T[x]
                for y in B:z&=r[y]
                near[x]=z
            v=S&near[x]
            for y in J:v&=T[x][y]
            if v.bit_count()>=k-len(J)-1:
                yield from lift(J+(x,),v)
    def rec(i,A,D,S):
        if i==q:
            stats['split']+=1
            for J in lift((),S):
                stats['raw']+=1
                if all(all(k<=c.count(a)<=7 for a in range(3)) for c in zip(*(W[x] for x in B+J))):
                    yield A,J
            return
        row=rows[i]
        if len(A)<7:
            v=S
            for j in A:v&=row[j]
            if v.bit_count()>=k:yield from rec(i+1,A+(i,),D,v)
        if len(D)<7:
            v=S
            for j in D:v&=row[j]
            if v.bit_count()>=k:yield from rec(i+1,A,D+(i,),v)
    U=(1<<729)-1
    for r in R:
        for mask in r:
            size=sum(mask>>x&1 for x in B)
            if size>7:return
            if size==7:U&=~mask
            if size==0:U&=mask
    yield from rec(1,(0,),(),U)
for q in (11,12,13,10):
 stats=Counter()
 for i,B in enumerate(read(q)):
    L=list(ext(B,q))
    C=Counter(a for a,j in L)
    stats['alive']+=len(C)
    stats['total']+=len(L)
    stats['num']+=bool(L)
    stats['pairs']+=(len(L)**2-sum(z**2 for z in C.values()))//2
    if i in (99,999,4999,19999) or i%10000==9999:print(q,i,stats,monotonic()-t,flush=True)
 print(q,i,stats,monotonic()-t,flush=True)
