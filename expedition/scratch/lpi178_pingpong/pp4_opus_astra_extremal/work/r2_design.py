"""Construct signed targets and remove the negative coefficients with uniform blocks.
The optional --emit K N prints an actual optimal colouring as decimal column masks
when N is above the constructive threshold (or sometimes much smaller).
"""
from itertools import combinations
from collections import Counter
import sys
from r2_audit import target, check

def edge(a,b):
    return (a,b) if a<b else (b,a)

def graph(k,n):
    V=range(2*k)
    P=4*k-2
    q=(k-1)*n//P
    R={}
    d=[(n+int(i<k))//2 for i in V]
    if n%2==0:
        degree=((k-1)*(n//2))%(2*k-1)
        for a,b in combinations(V,2):
            z=min(b-a,2*k+a-b)
            R[a,b]=q+int(z<=degree//2 or (degree%2 and z==k))
    elif (n%P)%4==3:
        g=k-1-(n%P)//4
        for a,b in combinations(V,2):
            R[a,b]=q+int(b<k or (a<k<=b and (b-a)%k<g))
    else:
        j=(n%P)//4
        m=j+(n//P)*(k-1)
        h=k-1-j
        eps=k&h&1
        E={edge(i,(i+z)%k) for i in range(k) for z in range(1,h//2+1)}
        if h%2:
            # For odd k omit vertex zero from the near-perfect matching.
            E.update((i,i+k//2) for i in range(eps,eps+k//2))
        for a,b in combinations(V,2):
            if a<k<=b:
                R[a,b]=m+eps*int(a==0 and b==k)
            else:
                R[a,b]=m-int(a>=k)+int((a%k,b%k) in E)
    check(all(sum(R[edge(i,l)] for l in V if i!=l)==(k-1)*d[i] for i in V),(k,n,'vertex sums'))
    counts=Counter(t for (a,b),x in R.items() for t in (x,x+n-d[a]-d[b]))
    check(counts==target(k,n),(k,n,counts,target(k,n)))
    return R

def factors(k):
    for j in range(1,k):
        yield [(i,k+(i+j)%k) for i in range(k)]
    if k%2:
        for j in range(k):
            yield [(j,j+k)]+[(i+(j+r)%k,i+(j-r)%k) for i in (0,k) for r in range(1,k//2+1)]
    else:
        yield [(i,k+i) for i in range(k)]
        for j in range(k-1):
            yield [(j,k-1),(k+j,2*k-1)]+[(i+(j+r)%(k-1),i+(j-r)%(k-1))
                           for i in (0,k) for r in range(1,k//2)]

def family(k,M):
    for z in range(1<<k.bit_length()):
        yield sum(1<<ab[(s&z).bit_count()%2] for s,ab in enumerate(M,1))

def uniform(k):
    return Counter(c for M in factors(k) for c in family(k,M))

def incidences(k,y):
    R=Counter()
    d=Counter()
    for c,m in y.items():
        check(0<=c<1<<(2*k) and c.bit_count()==k,(k,c,m))
        S=[i for i in range(2*k) if c>>i&1]
        for i in S:
            d[i]+=m
        for p in combinations(S,2):
            R[p]+=m
    return R,d

def constants(k):
    L=1<<k.bit_length()
    H=(2*k-1)*L
    r=2*k-2
    M=r*(r-1)//2
    # Number of distinct negative columns, then negative occurrences.
    U=2*(M+r-1)
    W=6*M*(k+3)
    return L,H,U,W

def threshold(k):
    _,H,U,W=constants(k)
    return H*(U+W//(k-1))

def signed(k,b):
    R=graph(k,b)
    L,H,U,W=constants(k)
    check(0<=b<H,(k,b))
    f,t=divmod(b,L)
    y=Counter(c for M in list(factors(k))[:f] for c in family(k,M))
    A=(1<<k)-1
    y[A]+=(t+1)//2
    y[A<<k]+=t//2
    mat,d=incidences(k,y)
    check(all(d[i]==(b+int(i<k))//2 for i in range(2*k)),(k,b,d))
    err={p:x-mat[p] for p,x in R.items()}
    check(max(map(abs,err.values()))<=k+3,(k,b,'discrepancy'))
    def fix(a,b,c,d,z):
        if not z:
            return
        spare=[x for x in range(2*k) if x not in (a,b,c,d)]
        T=sum(1<<x for x in spare[:k-2])
        for i,j,m in ((a,b,z),(c,d,z),(a,c,-z),(b,d,-z)):
            err[edge(i,j)]-=m
            y[T|(1<<i)|(1<<j)]+=m
    u,v=2*k-2,2*k-1
    for a,c in combinations(range(u),2):
        fix(a,c,u,v,err[a,c])
    check(err[u,v]==0,(k,b,'pivot error'))
    for a in range(1,u):
        fix(a,u,v,0,err[a,u])
    check(not any(err.values()),(k,b,err))
    check(sum(y.values())==b and incidences(k,y)[0]==Counter(R),(k,b,'signed'))
    check(len(-y)<=U and sum((-y).values())<=W,(k,b,'bound'))
    return y

def shifted(k,b):
    y=signed(k,b)
    L,H,U,W=constants(k)
    standard=uniform(k)
    count=0
    for c,f in (-y).items():
        mult=(f+k-2)//(k-1)
        count+=mult
        perm=[i for j in (1,0) for i in range(2*k) if (c>>i)&1==j]
        for mask,num in standard.items():
            t=sum(1<<perm[i] for i in range(2*k) if (mask>>i)&1)
            y[t]+=mult*num
    n=b+count*H
    check(min(y.values())>=0 and sum(y.values())==n and count<=U+W//(k-1),(k,b,n))
    check(incidences(k,y)[0]==Counter(graph(k,n)),(k,n,'shift'))
    return y,n

def emit(k,n):
    L,H,U,W=constants(k)
    y,n0=shifted(k,n%H)
    check(n>=n0,('need at least',n0))
    for c,m in uniform(k).items():
        y[c]+=m*((n-n0)//H)
    check(sum(y.values())==n and incidences(k,y)[0]==Counter(graph(k,n)),(k,n))
    print(*y.elements())

if __name__=='__main__':
    if len(sys.argv)==4 and sys.argv[1]=='--emit':
        emit(int(sys.argv[2]),int(sys.argv[3]))
    else:
        for k in range(2,21):
            L,H,U,W=constants(k)
            z=uniform(k)
            R,d=incidences(k,z)
            check(sum(z.values())==H and z[(1<<k)-1]>=k-1 and
                  set(d.values())=={H//2} and len(R)==k*(2*k-1) and
                  set(R.values())=={(k-1)*L//2},(k,'block'))
            if k<=7:
                samples=range(H)
            else:
                samples=sorted({0,1,5,4*k-3,4*k-1,H//2,H-1})
            tops=[]
            for b in samples:
                if k<=7 or b==5:
                    y,n=shifted(k,b)
                    tops.append(n)
                else:
                    signed(k,b)
            print(k,'H',H,'signed cases',len(samples),'full shifts',len(tops),
                  'max tested width',max(tops),'threshold',threshold(k),flush=True)
