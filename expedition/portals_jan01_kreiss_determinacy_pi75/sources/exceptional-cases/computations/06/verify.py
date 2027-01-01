"""Parabolic BGG differentials on the alleged exceptional sequences."""
from modules import *
from itertools import permutations
from math import factorial

def raising(mu,j,u):
    for r,i in enumerate(u):
        if i==j:
            c=mu[j]-sum(roots[k][j] for k in u[r+1:])
            if c:yield u[:r]+u[r+1:],c

@cache
def gram(mu,u,v):
    if not u:return int(not v)
    return sum(c*gram(mu,u[1:],r) for r,c in raising(mu,u[0],v))

@cache
def word_count(k):
    # At any given length these dot-translates of zero enumerate W_L backslash W.
    rho=(1,)*n
    A={rho}
    for j in range(k):
        A={sr(x,i) for x in A for i in V if x[i]>0}
    return sum(all(x[i]>0 for i in L) for x in A)
@cache
def coeff(x,y):
    # Write x-y in the simple root basis via the Cartan matrix.
    diff=sub(x,y)
    for r in range(1,5):
        for I in itertools.combinations_with_replacement(V,r):
            if tuple(sum(roots[i][j] for i in I) for j in V)==diff:
                return I
    raise AssertionError((x,y))

def rank(cols):
    P={}
    for v in cols:
        a,_=echelon(v,P)
        if a:
            i=min(a)
            P[i]=scale(a,Fraction(1,a[i]))
    return len(P)

@cache
def bgg(x,y):
    I=coeff(x,y)
    assert p in I
    W=sorted(set(permutations(I)))
    mu=twist(x,len(I)-x[p])
    rows=[]
    for j in set(I)-{p}:
        K=list(I); K.remove(j)
        for v in sorted(set(permutations(K))):
            row={}
            for u in W:
                q=sum(c*gram(mu,v,r) for r,c in raising(mu,j,u))
                if q:row[u]=q
            rows.append(row)
    out=[]; check=[]
    for z in kernel(rows,W):
        q={v:sum(c*gram(mu,v,u) for u,c in z.items()) for v in W}
        q={v:c for v,c in q.items() if c}
        if q:out.append(z);check.append(q)
    assert rank(check)==1
    return out[0]

def eval_op(U,V,op,a):
    z={}
    for word,c in op.items():
        t=a
        for j in reversed(word):t=comm(V,U,j,t)
        plus(z,t,c)
    return z

def embedding(a,b,i,j,x,t):
    s=highest(a[1][i],b[1][j],twist(x,t))
    return {(u+b[2][j],v+a[2][i]):c for (u,v),c in s.items()}

@cache
def pairs(x,y,t):
    r=[]
    for z,m in mul(dual(x),twist(y,-t)).items():
        l=bb(z)
        if l:
            r.append((l[0],l[1],z,m))
    return r

def verify(a,b,t,expected):
    G=defaultdict(lambda:defaultdict(list))
    for i,x in enumerate(a[1]):
        for j,y in enumerate(b[1]):
            for z,k,v,m in pairs(x,y,t):
                assert m==1
                G[z][k].append((i,j,v))
    if expected is not None:assert O in G
    for z,R in G.items():
        Dims=[]; Ranks=[]
        prev=0
        for k in range(max(R)+1):
            source=R.get(k,[]); target=R.get(k+1,[])
            rows=[]
            if source and target:
                assert word_count(k)==1
                assert len(set(x for _,_,x in source))==1
                assert len(set(x for _,_,x in target))==1
                op=bgg(source[0][-1],target[0][-1])
                for i,j,x in source:
                    A=embedding(a,b,i,j,x,t)
                    out=eval_op(a[3],b[3],op,A)
                    rows.append(out)
            r=rank(rows)
            Dims.append(len(source)); Ranks.append(r)
            want=int(k==expected and z==O)
            if len(source)-prev-r!=want:
                raise AssertionError((a[0],b[0],t,label(z),k,len(source),prev,r,want))
            prev=r
        if max(R)>0: print(a[0],b[0],t,label(z),Dims,Ranks[:-1],flush=True)
    return sum(len(R.get(i,[])) for R in G.values() for i in R),len(G)

def run():
    C=collections()+[cartan(3)]
    if n==7:C.append(build('V4',[w(7777)],[]))
    extra={('C3','C3'):{3:6,5:10,8:16},
           ('C3','V4'):{3:5,6:11},
           ('V4','C3'):{2:5,5:11},
           ('V4','V4'):{4:8,8:16}} if n==7 else {}
    N=T=J=0
    for i,a in enumerate(C):
        for j,b in enumerate(C):
            start=int(i<j and not (n==7 and i>=7))
            for t in range(start,1+h//2):
                expected=0 if i==j and not t else extra.get((a[0],b[0]),{}).get(t)
                g,q=verify(a,b,t,expected)
                J+=1; N+=g; T+=q
    print('E',n,'cases',J,'multiplicities',N,'complexes',T,'operators',bgg.cache_info().currsize,'OK')
if __name__=='__main__':run()
