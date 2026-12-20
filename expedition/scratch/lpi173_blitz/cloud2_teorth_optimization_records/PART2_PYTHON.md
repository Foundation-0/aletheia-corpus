```python
from fractions import Fraction as F

def check(ok):
    if not ok:
        raise ValueError("bad certificate")

def canon(z):
    b={0:0}
    for x in z:
        a=x^z[0]
        if a not in b:
            k=len(b)
            b.update({v^a:y^k for v,y in b.items()})
    return tuple(b[x^z[0]] for x in z)

def rows(n,L):
    pool={(0,):1}
    for _ in range(n-1):
        d={}
        for h,m in pool.items():
            k=1<<max(h).bit_length()
            for x in range(k+(k<L)):
                d[h+(x,)]=m*(L-k if x==k else 1)
        pool=d
    while pool:
        h=next(iter(pool))
        stack=[h]
        weight=0
        while stack:
            z=stack.pop()
            if z in pool:
                weight+=pool.pop(z)
                for i in range(1,n):
                    stack.append(canon(z[:i-1]+(z[i],z[i-1])+z[i+1:]))
        yield h,weight

def vertices(n,cols=(),lo=0):
    if len(cols)==4:
        m=24
        for x in set(cols):
            m//=(1,1,2,6,24)[cols.count(x)]
        v=(0,)+tuple(sum(((x>>i)&1)<<j for j,x in enumerate(cols))
                     for i in range(n-1))
        yield v,m
    else:
        for x in range(lo,1<<(n-1)):
            yield from vertices(n,cols+(x,),x)

def dimension(s,E,n):
    r=0
    labels=list(range(n))
    for i,(a,b) in enumerate(E):
        if s>>i&1:
            u,v=labels[a],labels[b]
            if u==v: r+=1
            else: labels=[u if x==v else x for x in labels]
    return r

def count(n):
    L=1<<(n-3)
    E=[(i,j) for i in range(n) for j in range(i)]
    allmask=(1<<len(E))-1
    V=[]
    for v,m in vertices(n):
        q=s=0
        for j,(i,k) in enumerate(E):
            t=(v[i]^v[k]).bit_count()
            if t in (1,2): q|=1<<j
            if t==1: s|=1<<j
        V.append((q,s,m))
    check(sum(m for q,s,m in V)==16**(n-1))
    check(sum(w for h,w in rows(n,L))==L**(n-1))
    hist={}
    dim={}
    rank=[0,0,0]
    for h,w in rows(n,L):
        eq=sum(1<<j for j,(a,b) in enumerate(E) if h[a]==h[b])
        D={0}
        for i in range(1,n):
            for j in range(n-3):
                col=sum(1<<e for e,(a,b) in enumerate(E) if i in (a,b) and (h[a]^h[b])>>j&1)
                D.update({z^col for z in D})
        weight=w*L**(n-1)//len(D)
        for q,s,m in V:
            a=eq&s
            for c,d in ((0,allmask^q),(1,q^a)):
                if d in D:
                    if a not in dim: dim[a]=dimension(a,E,n)
                    ws=[0]*L
                    for j,(i,k) in enumerate(E):
                        if a>>j&1: ws[h[i]]+=1
                    z=sorted((x for x in ws if x),reverse=True)
                    key=(c,*z,*([0]*(3-len(z))),dim[a])
                    hist[key]=hist.get(key,0)+weight*m
                    if c and dim[a]:
                        j=max(h).bit_length()
                        rank[j]+=weight*m*dim[a]*2**(dim[a]-1)
    scale=1<<(10 if n==5 else 16)
    if n==6:
        check(rank==[scale*x for x in (2320,4515,1890)])
        check(2*rank[2]>rank[0])
    check(all(w%scale==0 for w in hist.values()))
    return {k:w//scale for k,w in hist.items()}


def phase(x,i):
    return (x%(1<<i)).bit_count()&1

def signs(f):
    for x in range(16):
        for i in range(4):
            check(f(x,i)==f(x^(1<<i),i))
            for j in range(i):
                check(f(x,i)^f(x^(1<<j),i)^f(x,j)^f(x^(1<<i),j)==1)

def balanced(M):
    for A in (M,tuple(zip(*M))):
        for row in A:
            check(sum(row)==2 and min(row)>=0)

def verify(n,H,old,prior,r,poly,g):
    k=22 if n==5 else 34
    check(0<r<=F(1,2))
    T=W=R=A=K=U=0
    z=[0]*10
    for (c,a,b,h,d),w in H.items():
        e=a+b+h
        if (a,b,h)==(2,0,0): T+=w
        W+=(w<<d)*(a*b+a*h+b*h)
        if c==0:
            p=[w]
            for _ in range(e):
                p=[y-x for x,y in zip([0]+p,p+[0])]
            for j,t in enumerate(p): z[j]+=t
            if d:
                check((a,b,h,d)==(4,0,0,1))
                R+=w
                z[4]-=w
        else:
            z[e]+=w<<d
            if d:
                if (a,b,h)==(4,0,0): A+=w
                u=w*d*2**(d-1)
                K+=u
                U+=F(u,2**(a-4))
    check(z==poly and 2*A>=R>U)
    gap=T-W-4*max(0,K-R)
    check(gap==(2040 if n==5 else 90500))
    def value(x):
        return sum(t*x**j for j,t in enumerate(z))/(1<<k)
    def derivative(x):
        return sum(j*t*x**(j-1) for j,t in enumerate(z) if j)
    check(derivative(F(0))<0<derivative(F(3,8)))
    check(value(old)==prior and value(r)+F(1,10**g)<prior)
    return gap,value(r)

def reject(f,*args):
    try:
        f(*args)
    except ValueError:
        return
    raise RuntimeError("control accepted")

cases=[
 (5,F(3417,9883),F(1610998912284106855769456749,977085763430832241672736210944),
  F(15033,43480),[7459,-3220,5010,-770,185,0,40,0,0,0],18),
 (6,F(1609,5682),F(74914549705283230600451866438529054135,
  1657108492662805434606443703473304860884992),
  F(19547,69028),[801256,-175500,320700,-30420,12420,1002,2640,0,240,320],22)]
signs(phase)
balanced(((2,0),(0,2)))
reject(balanced,((2,2),(0,0)))
reject(balanced,((2,0),(2,0)))
reject(balanced,((3,-1),(-1,3)))
check(F(2**2+0**2,2)==2)
check(F(sum((1+2*a*b)*(1+2*b*c)*(1+2*c*d)*(1-2*d*a)
            for a in (-1,1) for b in (-1,1)
            for c in (-1,1) for d in (-1,1)),16)==-15)
reject(signs,lambda x,i:0)
reject(signs,lambda x,i:phase(x,i)^(x==0 and i==0))
for n,old,prior,r,z,g in cases:
    H=count(n)
    gap,v=verify(n,H,old,prior,r,z,g)
    print("K",n,"rows",len(H),"gap",gap,"upper",v)
    reject(verify,n,H,old,prior,old,z,g)
    reject(verify,n,H,old,prior,F(3,5),z,g)
    reject(verify,n,H,old,prior+F(1,10**60),r,z,g)
    reject(verify,n,H,old,prior,r,z,g-1)
    bad=H.copy()
    bad[0,4,0,0,1]-=1
    reject(verify,n,bad,old,prior,r,z,g)
print("PASS 15 controls rejected")
```

```json
{
  "title": "Improved rational upper bounds for five- and six-clique Ramsey multiplicities",
  "tex": "c_5\\le\\frac{1168152889275177906235096808569}{708495548270167254878283366400000},\\qquad c_6\\le\\frac{215900042162730926088628274586379576970198961019}{4775705051176300900732593966454836906269086029185024}.",
  "text": "Rational refinements of balanced signed graphons improve the recorded five-clique and six-clique Ramsey multiplicity upper bounds by more than 10^{-18} and 10^{-22}, respectively. A four-cycle inequality gives a proposed exact algebraic minimum within the specified balanced refinement families. Both unrestricted constants remain open.",
  "evidence": "Two exact enumerations agree on all 41 coefficient rows. Three isolated Python replays reproduce both previous fractions and reject all 15 negative controls. The Pure-Init rational certificate compiled under Lean 4.28.0 WebAssembly. Native Lean 4.36.0 replay and independent confirmation of priority remain outstanding.",
  "problem": "Ramsey multiplicity constants of K5 and K6 (teorth/optimizationproblems C_89b and C_89c)"
}
```