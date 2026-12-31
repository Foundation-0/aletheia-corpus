from itertools import product, permutations, combinations
from functools import lru_cache
cache=lru_cache(None)
def check(x):
    if not x: raise RuntimeError('verification failed')
@cache
def coords(x):
    return tuple(x//p**i%p for i in range(n))
def num(t):
    return sum(j%p*p**i for i,j in enumerate(t))

# One field and one ambient vector size per process.
def init(q,d):
    global p,n,pts,add,neg,norm,wt,outer,pack,op
    p,n=q,d

    N=p**n
    add=[[num(x+y for x,y in zip(coords(i),coords(j))) for j in range(N)] for i in range(N)]
    neg=[num(-x for x in coords(i)) for i in range(N)]
    norm=[min(i,neg[i]) for i in range(N)]
    pts=[[x for x in range(1,p**k) if x==norm[x]] for k in range(n+1)]
    wt=[sum(bool(i) for i in coords(x)) for x in range(N)]
    def pack(t):
        return sum(1<<(i+(v%p-1)*n*n) for i,v in enumerate(t) if v%p)
    outer=[[pack(x*y for x in coords(i) for y in coords(j)) for j in range(N)] for i in range(N)]
    if p==2:
        def op(x,y): return x^y
    else:
        m=(1<<(n*n))-1
        def op(x,y):
            a,b,c,d=x&m,x>>(n*n),y&m,y>>(n*n)
            return ((a&~(c|d))|(c&~(a|b))|(b&d))|(((b&~(c|d))|(d&~(a|b))|(a&c))<<(n*n))
def minus(z):
    if p==2:return z
    return z>>(n*n)|((z&((1<<(n*n))-1))<<(n*n))
def reducev(D,z):
    for i,w in D:
        if z>>i&1:z=op(z,minus(w))
        elif p==3 and z>>(i+n*n)&1:z=op(z,w)
    return z
def basis(R):
    D=[]
    for x,y in R:
        z=reducev(D,outer[x][y])
        if z:
            i=(z&-z).bit_length()-1
            D.append((i%(n*n),z if i<n*n else minus(z)))
    return D
def cosets(a,b,R):
    D=basis(R)
    C={}
    for x in pts[a]:
        for y in pts[b]:
            z=reducev(D,outer[x][y])
            C.setdefault(min(z,minus(z)),[]).append((x,y))
    return C
def full(a,b,R):
    D=basis(R)
    # Compute inverse images of zero using the b unit images
    S=[]
    for x in pts[a]:
        L=[reducev(D,outer[x][p**j]) for j in range(b)]
        V=[0]
        for z in L:
            h=len(V)
            g=[op(i,z) for i in V]
            S.extend((x,h+t) for t,v in enumerate(g) if not v)
            V+=g+([op(i,minus(z)) for i in V] if p==3 else [])
    return tuple(sorted((x,norm[y]) for x,y in S))
def tr(R):return tuple(sorted((y,x) for x,y in R))
def linear(images):
    f=[0]
    for x in images:
        g=[add[i][x] for i in f]
        f+=g+([add[i][x] for i in g] if p==3 else [])
    return f
def extend(f,x,y):
    return {add[i][u]:add[j][v] for i,j in f.items() for u,v in ([(0,0),(x,y)] if p==2 else [(0,0),(x,y),(neg[x],neg[y])])}

# Circuit normal forms.
def reps(a,b):
    # monomial orbits of unordered nonbasis sets
    G=[]
    for perm in permutations(range(a)):
        for signs in product((1,-1) if p==3 else (1,),repeat=a-1):
            G.append([norm[x] for x in linear([s*p**i if s==1 else neg[p**i] for i,s in zip(perm,(1,)+signs)])])
    allowed=[x for x in pts[a] if wt[x]>=2]
    seen=set()
    for U in combinations(allowed,b):
        if U in seen:continue
        if min(sum(coords(x)[i]!=0 for x in U) for i in range(a))<2:continue
        seen.update(tuple(sorted(g[x] for x in U)) for g in G)
        for x in U:
            if any(sum(wt[add[y][x] if coords(y)[i]!=u else add[y][neg[x]]]-wt[y]+1 for y in U if y!=x and coords(y)[i])<0 for i,u in enumerate(coords(x)[:a]) if u):break
        else:yield U
@cache
def atoms(a,b):
    if a>b:return [tr(R) for R in atoms(b,a)]
    if a==1:return [tuple((1,y) for y in pts[2])] if b==2 else []
    out=[]
    for U in reps(a,b):
        R=tuple([(x,p**i) for i,x in enumerate(U)]+[(p**i,norm[num(coords(x)[i] for x in U)]) for i in range(a)])
        if len(basis(R))!=a+b-1:continue
        S=full(a,b,R)
        if len(S)==a+b:insert(out,S)
    return out
@cache
def profile(X):
    D={}
    for x in X:D[x]=D.get(x,0)+1
    return {x:(D[x],tuple(sorted(D[y] for y in D if x!=y and norm[add[x][y]] in D))) if p==2 else (D[x],tuple(sorted(D[y] for y in D if x!=y and (norm[add[x][y]] in D or norm[add[x][neg[y]]] in D)))) for x in D}
def info(R):
    A,B=(profile(tuple(sorted(X))) for X in zip(*R))
    return (tuple(sorted((A[x],B[y]) for x,y in R)),A,B,set(R))
def iso(R,I,J):
    _,A,B,E=I
    _,C,F,H=J
    def rec(f,g):
        for x,y in R:
            if x in f and y in g and (norm[f[x]],norm[g[y]]) not in H:return False
        opts=[(sum(v==w for w in K.values()),i,x) for i,(D,K,h) in enumerate(((A,C,f),(B,F,g))) for x,v in D.items() if x not in h]
        if not opts:return True
        _,i,x=min(opts)
        D,K,h=(B,F,g) if i else (A,C,f)
        for y in K:
            if K[y]!=D[x] or y in h.values():continue
            for u in ([y,neg[y]] if p==3 and len(h)>1 else [y]):
                hh=extend(h,x,u)
                if all(D.get(t)==K.get(norm[z]) for t,z in hh.items() if norm[t]==t):
                    if rec(f,hh) if i else rec(hh,g):return True
        return False
    return rec({0:0},{0:0})
def insert(out,R):
    I=meta(R)
    for S in out:
        J=meta(S)
        if I[0]==J[0] and iso(R,I,J):return
    out.append(R)
meta=cache(info)
@cache
def glue(a,x,b,y):
    i=next(i for i,z in enumerate(coords(y)) if z)
    L=[p**j for j in range(a,a+b-1)]
    L.insert(i,0)
    u=add[x][neg[linear(L)[y]]]
    L[i]=u if coords(y)[i]==1 else neg[u]
    return [norm[z] for z in linear(L)]
@cache
def spaces(a,b):
    if a>b:return [tr(R) for R in spaces(b,a)]
    if a==1:return [tuple((1,y) for y in pts[b])]
    out=atoms(a,b).copy()
    for i in range(1,a+1):
        for j in range(1,b+1):
            if (i,j) in ((1,1),(a,b)):continue
            for S in atoms(a-i+1,b-j+1):
                for R in spaces(i,j):
                    for x,y in (R[:1] if min(i,j)==1 else R):
                        for u,v in (S[:1] if min(a-i,b-j)==0 else S):
                            f,g=glue(i,x,a-i+1,u),glue(j,y,b-j+1,v)
                            T=set(R)|{(f[s],g[t]) for s,t in S}
                            if i==a or j==b:
                                U={v for u,v in T if u==x} if i==a else {u for u,v in T if v==y}
                                for c in U:
                                    for d in U:
                                        for e in (norm[add[c][d]],norm[add[c][neg[d]]]):
                                            if e:T.add((x,e) if i==a else (e,y))
                            insert(out,tuple(sorted(T)))
    return out

# Fundamental relations, then the simultaneous tangent equations.
def relations(R):
    D=[]
    H=[]
    for j,(x,y) in enumerate(R):
        z=outer[x][y]
        c=[0]*len(D)
        for t,(i,w,v) in enumerate(D):
            k=((z>>i)&1)-((z>>(i+n*n))&1)
            if k:
                z=op(z,minus(w) if k==1 else w)
                for h,m in enumerate(v):c[h]=(c[h]-k*m)%p
        if z:
            i=(z&-z).bit_length()-1
            D.append((i%(n*n),z if i<n*n else minus(z),c+[1] if i<n*n else [(-k)%p for k in c]+[p-1]))
            H.append(j)
        else:yield [(j,1)]+[(i,t) for i,t in zip(H,c) if t]
def solve(a,b,R,extra=None):
    # Additional factorization with independent correction variables.
    D=basis(R)
    cols={}
    target=0
    rel=list(relations(R))
    if extra:
        S=R+extra
        D0,F0,H0,E0=sysbase(R)
        v=0
        for x,y in extra:v^=outer[x][y]
        mask=red(D0,v<<12)
        check(mask<1<<len(H0))
        rel.append([(R.index(pair),1) for i,pair in enumerate(H0) if mask>>i&1]+[(len(R)+i,1) for i in range(len(extra))])
    else:S=R
    for l,L in enumerate(rel):
        err=pack(sum(k*coords(S[i][0])[u]*coords(S[i][1])[v] for i,k in L)//p for u in range(n) for v in range(n))
        target|=reducev(D,err)<<(l*n*n*2)
    if not target:return True
    used=[{p**i for i in range(a)},{p**i for i in range(b)}]
    cacheq={}
    for l,L in enumerate(rel):
        tmp={}
        for i,k in L:
            x,y=S[i]
            for t,(z,d) in enumerate(((x,a),(y,b))):
                if i<len(R) and z in used[t]:continue
                for h in range(d):
                    w=outer[p**h][y] if not t else outer[x][p**h]
                    if w not in cacheq:cacheq[w]=reducev(D,w)
                    w=cacheq[w]
                    if not w:continue
                    w=w if k==1 else minus(w)
                    key=t,z if i<len(R) else -i,h
                    tmp[key]=op(tmp[key],w) if key in tmp else w
        for key,w in tmp.items():cols[key]=cols.get(key,0)|(w<<(l*n*n*2))
    if p==2:
        B={}
        for v in cols.values():
            while v:
                i=v.bit_length()
                if i not in B:
                    B[i]=v
                    break
                v^=B[i]
        while target:
            i=target.bit_length()
            if i not in B:return False
            target^=B[i]
        return True
    m=sum(((1<<(n*n))-1)<<(2*n*n*l) for l in range(len(rel)))
    def negv(x):return ((x&m)<<(n*n))|((x>>(n*n))&m)
    def plus(x,y):
        a,b,c,d=x&m,(x>>(n*n))&m,y&m,(y>>(n*n))&m
        return ((a&~(c|d))|(c&~(a|b))|(b&d))|(((b&~(c|d))|(d&~(a|b))|(a&c))<<(n*n))
    B={}
    for v in list(cols.values())+[target]:
        while v:
            u=(v|(v>>(n*n)))&m
            i=(u&-u).bit_length()-1
            if not (v>>i)&1:i+=n*n
            if i not in B:
                s=n*n if (i//(n*n))%2==0 else -n*n
                B[i],B[i+s]=negv(v),v
                break
            v=plus(v,B[i])
    return not v
@cache
def span(X):
    if not X:return frozenset([0])
    x=X[-1];U=span(X[:-1])
    if x in U:return U
    return U.union((add[i][x] for i in U), (add[i][neg[x]] for i in U) if p==3 else ())
def leaves(a,b,R):
    for i,d in enumerate((a,b)):
        F={}
        for t in R:F.setdefault(t[1-i],[]).append(t[i])
        for y,X in F.items():
            if len(X)<2:continue
            U=span(tuple(sorted({t[i] for t in R if t[1-i]!=y})))
            if len(U)<p**d:yield i,y,U
def skip(Q,L):
    return any(all(t[1-i]==y or t[i] in U for t in Q) for i,y,U in L)
@cache
def autos(d,X):
    # only test maps fixing each fiber as a set
    for_gen=[]
    for T in X:
        U=span(tuple(sorted(set().union(*[set(V) for V in X if V!=T]))))
        if len(U)==p**d:continue
        x=next(t for t in T if t not in U)
        for y in T:
            if y in U:continue
            for z in ([y,neg[y]] if p==3 else [y]):
                if z==x:continue
                G=extend({t:t for t in U},x,z)
                if len(G)==p**d:
                    for_gen.append([norm[G[i]] for i in range(p**d)])
    return for_gen
def unique(a,b,R,C):
    ids={}
    for z,Q in C.items():
        if z and len(Q)>1:
            for t in Q:ids[t]=z
    par={z:z for z in ids.values()}
    def find(z):
        while par[z]!=z:
            par[z]=par[par[z]]
            z=par[z]
        return z
    def union(t,u):
        i,j=find(ids[t]),find(ids[u])
        if i!=j:par[i]=j
    for i,(d,S) in enumerate(((a,R),(b,tr(R)))):
        D={}
        for x,y in S:D.setdefault(y,[]).append(x)
        X=tuple(sorted({tuple(sorted(T)) for T in D.values()}))
        gens=autos(d,X)
        for g in gens:
            check(all({g[x] for x in T}==set(T) for T in X))
            for z in par:
                x,y=C[z][0]
                union((x,y),(x,g[y]) if i else (g[x],y))
    return [C[z] for z in par if find(z)==z]
def pool(a,b,stream):
    D={}
    for S in stream:
        I=info(S)
        T=D.setdefault(I[0],[])
        if not any(iso(S,I,J) for R,J in T):T.append((S,I))
    return [S for T in D.values() for S,I in T]
def plus1(a,b):
    for R in spaces(a,b):
        C=cosets(a,b,R)
        check(tuple(C[0])==R)
        for Q in unique(a,b,R,C):
            yield tuple(sorted(R+tuple(Q)))
def trim(R):
    A,B={},{}
    for x,y in R:
        A.setdefault(x,[]).append(y)
        B.setdefault(y,[]).append(x)
    T=set()
    for i,(D,F) in enumerate(((A,B),(B,A))):
        for x,Y in D.items():
            if len(Y)==1:
                if not i and len(F[Y[0]])==1:T.add((x,Y[0]))
                continue
            U=tuple(y for y in Y if len(F[y])>1)
            for y in Y:
                if len(F[y])==1 and y not in span(U):U+=(y,)
            T.update((y,x) if i else (x,y) for y in U)
    return tuple(sorted(T))

# Additional rank-two and four-point conditions.
def circ(a,b,idx=0,parts=1):
    if a>b:
        for R in circ(b,a): yield tr(R)
        return
    if a+b+1>(1<<a)-1:return
    for ii,U in enumerate(reps(a,b+1)):
        if ii%parts!=idx:continue
        for j in range(b+1):
            for t in range(1,1<<j):
                Z=[1<<i for i in range(b)]
                Z.insert(j,t)
                R=tuple([(x,y) for x,y in zip(U,Z)]+[(1<<i,num(sum(coords(x)[i]*coords(y)[k] for x,y in zip(U,Z)) for k in range(b))) for i in range(a)])
                if len({y for x,y in R if y})==a+b+1 and len(basis(R))==a+b:
                    if a==b==5:
                        C=cosets(a,b,R)
                        if len(C[0])!=11 or not any(z and len(T)>=5 for z,T in C.items()):continue
                        yield tuple(sorted(R))
                    else:yield full(a,b,R)

# Attachments preserving the excess.
def same(a,b,cat):
    for i in range(2,a+1):
        for j in range(2,b+1):
            if (i,j)==(a,b):continue
            if min(a-i,b-j)==0 and max(a-i,b-j)>1:continue
            for S in atoms(a-i+1,b-j+1):
                if a==i or b==j:
                    for R in cat(i,j):
                        for x,y in R:
                            yield full(a,b,R+(((1<<i,y) if i<a else (x,1<<j)),))
                else:
                    for R in cat(i,j):
                        for x,y in R:
                            for u,v in S:
                                f,g=glue(i,x,a-i+1,u),glue(j,y,b-j+1,v)
                                yield full(a,b,R+tuple((f[s],g[t]) for s,t in S))

@cache
def matrices(x,y):
    # Pair columns for a rank-two sum, x and y fresh coordinates
    # over a shared 2 by 2 block. First x columns and next y have
    # unit new directions and zero old part on their respective sides.
    k=x+y+2
    out=set()
    for u,v in product(range(1<<x),repeat=2):
        for s,t in product(range(1<<y),repeat=2):
            for z in range(1<<(x*y)):
                A=[4<<i for i in range(x)]+[((z>>(x*j))%(1<<x))*4+((s>>j)&1)+2*((t>>j)&1) for j in range(y)]+[1+4*u,2+4*v]
                B=[((u>>i)&1)+2*((v>>i)&1)+4*sum(((((z>>(x*j+i))&1)^(((u>>i)&1)*((s>>j)&1))^(((v>>i)&1)*((t>>j)&1))))<<j for j in range(y)) for i in range(x)]+[4<<j for j in range(y)]+[1+4*s,2+4*t]
                if 0 in A+B or min(len(set(A)),len(set(B)))<k: continue
                out.add(tuple(sorted(zip(A,B))))
    return sorted(out)
def rank2forms(R):
    V=[0]
    for i,t in basis(R):V+=[v^t for v in V]
    for z in V:
        rows=[(z>>(n*h))%32 for h in range(n)]
        U=sorted(set(rows)-{0})
        if len(U) not in (2,3) or len(U)==3 and U[0]^U[1]!=U[2]:continue
        s,t=U[:2]
        u=sum((v in (s,s^t))<<i for i,v in enumerate(rows))
        v=sum((w in (t,s^t))<<i for i,w in enumerate(rows))
        yield u,v,s,t
def grow2(a,b,x,y,cat):
    i,j=a-x,b-y
    if min(i,j)<2:return
    for R in cat(i,j):
        A,B=map(set,zip(*R))
        for u,v,s,t in rank2forms(R):
            if not x and {u,v,u^v}&A:continue
            if not y and {s,t,s^t}&B:continue
            for h,l in permutations([u,v,u^v],2):
                g=next(z for z in (s,t,s^t) if any(outer[h][z]^outer[l][w]==outer[u][s]^outer[v][t] for w in (s,t,s^t)))
                m=next(w for w in (s,t,s^t) if outer[h][g]^outer[l][w]==outer[u][s]^outer[v][t])
                f=linear([h,l]+[1<<(i+d) for d in range(x)])
                q=linear([g,m]+[1<<(j+d) for d in range(y)])
                for S in matrices(x,y):
                    if any(f[c] in A or q[d] in B for c,d in S):continue
                    Q=tuple((f[c],q[d]) for c,d in S)
                    if len(basis(R+Q))!=a+b:continue
                    T=full(a,b,R+Q)
                    if len(T)==len(R)+len(Q):yield T
def overlap(a,b):
    # A six-point circuit meets the old spaces in dimensions two and one.
    i,j=a-1,b-2
    if min(i,j)<2 or a+b<9:return
    for R in spaces(i,j):
        A,B=map(set,zip(*R))
        for h,l in R:
            for S in atoms(3,3):
                for u,v in S:
                    f,g=glue(i,h,3,u),glue(j,l,3,v)
                    for c,d in product(pts[i],range(1)):
                        if c==h:continue
                        F=linear([1<<t for t in range(i)]+[c,(1<<i)^(c*d)])
                        Q=tuple((F[f[z]],g[w]) for z,w in S if z!=u)
                        if any(z in A or w in B for z,w in Q):continue
                        if len(basis(R+Q))!=a+b:continue
                        T=full(a,b,R+Q)
                        if len(T)==len(R)+5:yield T
                    for c in pts[i]:
                        if c==h:continue
                        F=linear([1<<t for t in range(i)]+[1<<i,(1<<i)^c])
                        Q=tuple((F[f[z]],g[w]) for z,w in S if z!=u)
                        if any(z in A or w in B for z,w in Q):continue
                        if len(basis(R+Q))!=a+b:continue
                        T=full(a,b,R+Q)
                        if len(T)==len(R)+5:yield T
                    # Also allow only the second complementary vector to be old.
                    for c in pts[i]:
                        if c==h:continue
                        F=linear([1<<t for t in range(i)]+[1<<i,c])
                        Q=tuple((F[f[z]],g[w]) for z,w in S if z!=u)
                        if any(z in A or w in B for z,w in Q):continue
                        if len(basis(R+Q))!=a+b:continue
                        T=full(a,b,R+Q)
                        if len(T)==len(R)+5:yield T
def gen1(a,b):
    yield from overlap(a,b)
    for R in overlap(b,a):yield tr(R)
    yield from plus1(a,b)
    yield from same(a,b,cat1)
    yield from circ(a,b)
    for x,y in [(1,0),(0,1),(1,1),(1,2),(2,1)]:
        if a+b<2*(x+y+2): continue
        yield from grow2(a,b,x,y,spaces)
@cache
def cat1(a,b):
    if a>b:return [tr(R) for R in cat1(b,a)]
    return pool(a,b,gen1(a,b))
# An individual tangent for each basis pair, and optional matrix.
def ins(D,v):
    while v:
        i=v.bit_length()
        if i not in D:
            D[i]=v
            return
        v^=D[i]
def red(D,v):
    z=0
    while v:
        i=v.bit_length()
        if i in D:v^=D[i]
        else:
            w=1<<(i-1)
            z|=w
            v^=w
    return z
@cache
def tang(x,y):
    return tuple([outer[x][1<<j] for j in range(5)]+[outer[1<<j][y] for j in range(5)])
def sysbase(R):
    D={}
    H=[]
    E=[]
    for x,y in R:
        p=outer[x][y]
        s=red(D,p<<12)
        if s>>12:
            ins(D,s|1<<len(H))
            H.append((x,y))
        else:E.append((s,((x,y),)))
    F={i-12:v>>12 for i,v in D.items()}
    return D,F,H,E
def ok(U,M=None):
    D,F,H,E=U
    J={}
    for mask,Q in E+([M] if M else []):
        G=F.copy()
        p=0
        t=0
        for x,y in Q:
            for v in tang(x,y):ins(G,v)
            a=outer[x][y]
            t^=a&p
            p^=a
        T=[i for i in range(len(H)) if mask>>i&1]
        for i in T:
            x,y=H[i]
            a=outer[x][y]
            t^=a&p
            p^=a
        check(p==0)
        t=red(G,t)
        if not J and not t and len(E)==0:return True
        W={i:1 for i in range(25) if t>>i&1}
        for i in T:
            for j,v in enumerate(tang(*H[i])):
                w=red(G,v)
                while w:
                    q=w.bit_length()-1
                    W[q]=W.get(q,0)|(1<<(1+i*10+j))
                    w^=1<<q
        for v in W.values():ins(J,v)
        if 1 in J:return False
    return True
def first(U,shared=False):
    D,F,H,E=U
    for mask,Q in E:
        G=F.copy()
        p=0
        t=0
        for x,y in Q:
            if not shared:
                for v in tang(x,y):ins(G,v)
            a=outer[x][y]
            t^=a&p
            p^=a
        for i,(x,y) in enumerate(H):
            if mask>>i&1:
                a=outer[x][y]
                t^=a&p
                p^=a
        if red(G,t):return False
    return True
def finalhyper(S,a,b,L):
    count=hard=0
    for R in S:
        A,B=map(set,zip(*R))
        if any(len([1 for u,v in R if u==x])==31 for x in A) or any(len([1 for u,v in R if v==y])==(1<<a)-1 for y in B):continue
        D=cosets(a,b,R)
        le=list(leaves(a,b,R))
        for z,Q in D.items():
            if not z or len(Q)<2 or len(R)+len(Q)<L:continue
            T=R+tuple(Q)
            count+=1
            U=sysbase(T)
            if not first(U):
                hard+=1
                if not ok(U):raise RuntimeError((a,b,T))
    return count,hard

def scanmat(R,u):
    U=sysbase(R)
    D,F,H,E=U
    V=[0]
    for x,y in H:
        V+=[z^outer[x][y] for z in V]
    seen={0}
    for x,y in R:
        for s,t in R:
            w=outer[x][y]^outer[s][t]
            seen.add(w)
            if u==3:
                for i,j in R:
                    if x!=s and y!=t and i not in (x,s,x^s) and j not in (y,t,y^t):seen.add(w^outer[i][j])
    for k,z in enumerate(V):
        if z in seen:continue
        M={}
        for i in range(5):
            v=(z>>(5*i))&31
            ins(M,v)
        if not 2<=len(M)<=u:continue
        C=list(M.values())
        X=[0]*len(C)
        for i in range(5):
            v=(z>>(5*i))&31
            while v:
                m=M[v.bit_length()]
                X[C.index(m)]|=1<<i
                v^=m
        Q=tuple(zip(X,C))
        yield k,Q
def multi(a,b,S,u):
    count=hard=0
    for R in S:
        T=trim(R)
        U=sysbase(T)
        check(solve(a,b,T))
        simple=first(U,True)
        for k,Q in scanmat(T,u):
            count+=1
            if not simple or not first((U[0],U[1],U[2],[(k,Q)])):
                hard+=1
                if not solve(a,b,T,Q): raise RuntimeError(('matrix',R,Q))
    return count,hard
def coh(a,b,S):
    count=hard=0
    for R in S:
        D=cosets(a,b,R)
        L=list(leaves(a,b,R))
        for Q in unique(a,b,R,D):
            if skip(Q,L):continue
            T=trim(R+tuple(Q))
            count+=1
            if not first(sysbase(T),True):
                hard+=1
                if not solve(a,b,T): raise RuntimeError(('coh',R,Q))
    return count,hard

def wholepart(i):
    streams=[lambda:plus1(5,5), lambda:same(5,5,cat1), lambda:overlap(5,5), lambda:(tr(R) for R in overlap(5,5))] + [lambda x=x,y=y:grow2(5,5,x,y,spaces) for x,y in [(1,0),(0,1),(1,1),(1,2),(2,1)]]
    S=pool(5,5,streams[i]() if i<len(streams) else circ(5,5,i-len(streams),6))
    return len(S),*finalhyper(S,5,5,16)

def smallpart(i):
    C=[0]*6
    for a in range(2,6):
        for b in range(a,6):
            if a<5:
                S=cat1(a,b)[i::8]
                for j,v in enumerate(coh(a,b,S)):C[j]+=v
                if a>=3:
                    for j,v in enumerate(multi(a,b,S,2)):C[j+2]+=v
            if a>=3:
                for j,v in enumerate(multi(a,b,spaces(a,b)[i::8],3)):C[j+4]+=v
    return C

def dispatch(i):
    return smallpart(i-15) if i>=15 else wholepart(i)

if __name__=='__main__':
    import multiprocessing
    init(2,5)
    print('binary catalogs',[(a,b,len(cat1(a,b))) for a in range(2,5) for b in range(a,6)],flush=True)
    with multiprocessing.get_context('fork').Pool(10) as workers:
        B=workers.map(dispatch,range(23),chunksize=1)
    print('binary hyperplanes',tuple(map(sum,zip(*B[:15]))))
    print('binary lower',tuple(map(sum,zip(*B[15:]))))
