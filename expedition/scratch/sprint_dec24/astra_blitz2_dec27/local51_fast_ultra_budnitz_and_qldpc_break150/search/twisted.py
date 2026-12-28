import itertools
from collections import defaultdict,Counter
def six(b,c,d,e):
    A = [
        [(0,0),(6,0),(7,0),(8,0),(10,0),(17,-2*d)],
        [(4,0),(8,0),(9,-2*d),(13,-b-d),(16,-d),(17,-d)],
        [(2,0),(5,0),(6,0),(10,e),(11,c-2*d),(14,-b+c-3*d)],
        [(2,0),(4,b),(5,b+d),(7,0),(9,b+e),(16,b+e)],
        [(3,0),(6,0),(8,2*d),(13,d),(14,0),(15,0)],
        [(0,0),(1,b),(2,b-c+2*d),(4,b-d),(11,b+e),(15,b)],
        [(3,0),(10,2*d),(11,c),(12,c),(15,c),(16,c)],
        [(1,0),(3,d),(7,d),(12,2*d),(14,e),(17,0)],
    ]
    return [dict(row) for row in A], [(j+9)%18 for j in range(18)]
def eight(F,G,H,J,K,L):
    u = [0,G-K,-F+G-K,G-H+J-L,J-L,
         G-H+J-K-L,-F+G+J-K-L,G]
    v = [0,-F+G+J-K,-F+G,-H+J,-H+J-L,
         -F+G-H+J-K,-F+G-H+J-L,J]
    x,y = F-G+K,H-J+L
    h=[0,x,x,y,y,x+y,x+y,0]
    pi=[7,2,1,4,3,6,5,0]
    A = [{j:-s-(h[j] if j<pi[j] else 0) for j,s in enumerate(row)}
         for row in ([0]*8,u,v)]
    return A,pi

def ker(matrix,n,p):
    piv={}
    for r in matrix:
        u=[r.get(i,0)%p for i in range(n)]
        for i in range(n):
            if not u[i]:continue
            if i in piv:
                u=[(a-u[i]*b)%p for a,b in zip(u,piv[i])]
            else:
                t=pow(u[i],-1,p)
                piv[i]=[(t*a)%p for a in u]
                break
    for f in range(n):
        if f in piv:continue
        v=[0]*n
        v[f]=1
        for i,u in sorted(piv.items(),reverse=True):
            v[i]=-sum(a*b for a,b in zip(v,u))%p
        yield v

def equations(A,pi):
    X=[(i,j) for i,row in enumerate(A) for j in row]; n=len(X)
    rows=[]
    for i,l in itertools.combinations_with_replacement(range(len(A)),2):
        groups=defaultdict(list)
        for j,a in A[i].items():
            if pi[j] in A[l]:
                groups[a+A[l][pi[j]]].append((X.index((i,j)),X.index((l,pi[j]))))
        for pair in groups.values():
            assert len(pair)==2,pair
            (a,b),(c,d)=pair
            rows.append((a,b,c,d))
    gauge=[]
    for j,k in enumerate(pi):
        if j>=k:continue
        gauge.append({next(i for i,(_,q) in enumerate(X) if q in (j,k)):1})
    piv={i:i for i,_ in X}
    for j,k in enumerate(pi):
        if j>=k: continue
        for v,u in itertools.combinations([p for p,(_,q) in enumerate(X) if q in (j,k)],2):
            i=X[v][0]; l=X[u][0]
            if piv[i]!=piv[l]:
                gauge.append({v:1,u:1})
                a,b=piv[i],piv[l]
                piv={k:(a if v==b else v) for k,v in piv.items()}
    return X,rows,gauge
def mats(rows,s):
    out=[]
    for a,b,c,d in rows:
        r=Counter()
        k=(-1)**(s[a]^s[b])
        r[a]+=1;r[b]+=k;r[c]-=1;r[d]-=k
        out.append(r)
    return out
def collect(f,p):
    m=4 if f==six else 6
    A,pi=f(*(10**i for i in range(m)))
    X,rows,gauge=equations(A,pi);n=len(X)
    K=list(ker(mats(rows,[0]*n)+gauge,n,2))
    print("parity dim",len(K))
    out=Counter()
    for z in itertools.product(range(2),repeat=len(K)):
        s=[sum(a*b for a,b in zip(z,u))%2 for u in zip(*K)]
        # Compute actual twist before taking gauge quotient.
        M=mats(rows,s)
        L=list(ker(M,n,p))
        out[len(L)-(len(A)+len(pi)//2)]+=1
    print(out)
if __name__=='__main__':
    collect(eight,97)
    collect(six,43)
def independent(T,p):
    piv={}
    for r in T:
        u=r[:]
        for i in range(len(u)):
            if not u[i]:continue
            if i in piv:
                u=[(a-u[i]*b)%p for a,b in zip(u,piv[i])]
            else:
                t=pow(u[i],-1,p)
                piv[i]=[(t*a)%p for a in u]
                yield r
                break
def twists(f,p):
    m=4 if f==six else 6
    A,pi=f(*(10**i for i in range(m)))
    X,rows,gauge=equations(A,pi);n=len(X)
    K=list(ker(mats(rows,[0]*n)+gauge,n,2))
    invariant=list(ker(mats(rows,[0]*n)+gauge,n,p))
    for z in itertools.product(range(2),repeat=len(K)):
        s=[sum(a*b for a,b in zip(z,u))%2 for u in zip(*K)]
        if not any(s):continue
        M=mats(rows,s)
        L=list(ker(M,n,p))
        G=[]
        for i in range(len(A)):G.append([int(i==j) for j,_ in X])
        for j,k in enumerate(pi):
            if j<k:G.append([(((1 if q==j else -1)*(-1)**b)%p) if q in (j,k) else 0 for b,(_,q) in zip(s,X)])
        G=list(independent(G,p))
        basis=list(independent(G+L,p))[len(G):]
        if basis:yield s,basis,invariant,A,pi,X
def evaluate(f,p):
    for q,(s,L,K,A,pi,X) in enumerate(twists(f,p)):
        if f==eight and len(L)<2:continue
        E=[[y[i] for y in K+L] for i in range(len(X))]
        # Check generic rank of repeated shift differences
        mat=[{} for _ in range(2*len(A))]
        for i,(u,j) in enumerate(X):
            for t in range(2):
                mat[2*u+t][2*j+(s[i]^t)]=tuple(e*(-1 if t and h>=len(K) else 1)%p for h,e in enumerate(E[i]))
        def dif(x,y):return tuple((a-b)%p for a,b in zip(x,y))
        delta=[[{j:dif(a[j],b[j]) for j in a.keys()&b.keys()} for b in mat] for a in mat]
        t4=0;t6=0
        for i,j in itertools.combinations(range(len(mat)),2):
            h=Counter(delta[i][j].values());t4+=sum(a*(a-1)//2 for a in h.values())
        for i,j,k in itertools.combinations(range(len(mat)),3):
            for h,x in delta[i][j].items():
                for l,y in delta[j][k].items():
                    if h!=l:t6+=sum(1 for m,z in delta[i][k].items() if m not in (h,l) and dif(z,y)==x)
        print(f.__name__,q,len(L),len(K),''.join(map(str,s)),t4,t6)
def adjacency8(Y):
    adj={}
    for u in itertools.permutations(Y):
        h=[]
        for i,j in enumerate(u[1:]):
            v=list(u);v[0],v[i+1]=v[i+1],v[0]
            h.append((i,tuple(v)))
        adj[u]=h
    return adj
def adjacency6():
    p=84
    js=list(map(int,open('../inputs/84').readlines()[1].split()))
    A,_=six(47,1,69,56)
    pairs=defaultdict(list)
    for q in js:
        j,z=divmod(q,p)
        for i,row in enumerate(A):
            if j in row:pairs[(i,(z-row[j])%p)].append((j,z))
    out=defaultdict(list)
    for (i,_),h in pairs.items():
        if len(h)!=2:
            print(h)
        a,b=h
        out[a].append((i,b));out[b].append((i,a))
    return out
def testlift(s,L,X,adj,p):
    src=next(iter(adj))
    known={src:(0,(0,)*len(L))}
    Q=[src]
    while Q:
        u=Q.pop()
        t,x=known[u]
        for i,v in adj[u]:
            a=X.index((i,u[0]));b=X.index((i,v[0]))
            t1=t^s[a]^s[b]
            x1=tuple((z+(-1)**(t^s[a])*(y[b]-y[a]))%p for z,y in zip(x,L))
            if v not in known:known[v]=(t1,x1);Q.append(v)
            elif known[v]!=(t1,x1):return False
    assert len(known)==len(adj)
    return True
