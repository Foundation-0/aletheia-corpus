"""Count the exact integer signings among all Strassen-square mod-4 lifts."""
from collections import Counter
from functools import reduce
from itertools import product
from operator import xor
from astra_walsh import bits, solve
from astra_ghost import S

def rows():
    def join(i,j):return 4*(2*(i//2)+j//2)+2*(i%2)+j%2
    cells=[[] for _ in range(4096)]
    k=0
    for u,v in product(S,repeat=2):
        term=[]
        for t,(p,q) in enumerate(zip(u,v)):
            coords={}
            for a in sorted(join(i,j) for i in p for j in q):
                if t==2 or coords:
                    k+=1;coords[a]=1<<k
                else:coords[a]=0
            term.append(coords)
        for a,b,c in product(*term):
            cells[256*a+16*b+c].append(term[0][a]^term[1][b]^term[2][c])
    T=[int(a%4==b//4 and c==a//4*4+b%4) for a,b,c in product(range(16),repeat=3)]
    assert all(len(s)%2==t for s,t in zip(cells,T))
    rank,X,_=solve([reduce(xor,s,(len(s)//2)%2) for s in cells],k)
    assert (k,rank)==(334,289)
    bad={}
    for j,(s,t) in enumerate(zip(cells,T)):
        F=Counter({0:-t})
        for v in s:
            w=reduce(xor,(X[i] for i in bits(v)),0)
            F[w>>1]+=1-2*(w&1)
        if any(F.values()):bad[j]={a:b for a,b in F.items() if b}
    return bad

def rank(V):
    P={}
    for v in V:
        while v and v.bit_length() in P:v^=P[v.bit_length()]
        if v:P[v.bit_length()]=v
    return len(P)

def split(F):
    # Each four-frequency residual is a signed character times (1-chi_p)(1-chi_q).
    # The two factors are the two differences to terms with opposite coefficients.
    def at(s):return 2*(s//8)+s//2%2,2*(s//4%2)+s%2
    coords={}
    appearances={}
    for k,v in F.items():
        i,j,h=k//256,k//16%16,k%16
        z=tuple(zip(at(i),at(j),at(h)))
        a=min(v)
        assert sorted(v.values())==[-1,-1,1,1]
        p,q=[a^b for b in v if v[b]!=v[a]]
        assert v[a^p^q]==v[a]
        coords[k]=[p,q]
        for w in (p,q):appearances.setdefault(w,[]).append(z)
    U,V=set(),set()
    for w,L in appearances.items():
        assert len(L)==2
        (a,b),(c,d)=L
        assert (a==c) != (b==d)
        (U if a==c else V).add(w)
    assert rank(U)==rank(V)==18 and rank(U|V)==36 and len(U)==len(V)==72
    def compress(W):
        P={};out={}
        for u in sorted(W):
            x=u;y=0
            while x:
                h=x.bit_length()
                if h not in P:P[h]=x,1<<len(P)
                z,b=P[h];x^=z;y^=b
            out[u]=y
        return out
    A,B=compress(U),compress(V)
    out={}
    for k,(p,q) in coords.items():
        if p in V:p,q=q,p
        out[k]=A[p],B[q]
    return out

def exact_count(L):
    # Fix all horizontal forms. Each active row imposes homogeneous vertical equations.
    from collections import defaultdict
    byrow=defaultdict(list)
    for p,q in L.values():byrow[p].append(q)
    assert set(map(len,byrow.values()))=={2}
    # Tabulate rank distribution over the first half. Nullity in the second gives multiplicity.
    hist=Counter()
    for y in range(1<<18):
        piv=[0]*19
        r=0
        for p,qs in byrow.items():
            if (p&y).bit_count()&1:
                for v in qs:
                    while v and piv[v.bit_length()]:v^=piv[v.bit_length()]
                    if v:piv[v.bit_length()]=v;r+=1
        hist[r]+=1
    print('vertical rank frequencies',dict(sorted(hist.items())))
    exact=sum(n<<(27-r) for r,n in hist.items())
    print('total, exact, ghost',1<<45,exact,(1<<45)-exact)
    return exact

def obstruction(L):
    # Pack 18*18 quadratic monomials into low bits of the derivative system.
    # Higher bits are all 49*48 unrestricted correction coordinates.
    J=[0]*4096
    def join(i,j):return 4*(2*(i//2)+j//2)+2*(i%2)+j%2
    for h,(u,v) in enumerate(product(S,repeat=2)):
        term=[{join(i,j) for i in p for j in q} for p,q in zip(u,v)]
        for t in range(3):
            for a,b,c in product(*(range(16) if j==t else d for j,d in enumerate(term))):
                J[256*a+16*b+c]^=1<<(324+48*h+16*t+(a,b,c)[t])
    for k,(p,q) in L.items():J[k]^=sum(q<<(18*i) for i in bits(p))
    piv={}
    for x in J:
        while x and x.bit_length() in piv:x^=piv[x.bit_length()]
        if x:piv[x.bit_length()]=x
    B=[v for k,v in piv.items() if k<=324]
    assert len(piv)-len(B)==2101
    print('full mod8 constraints on sign space',len(B),'ranks',Counter(rank([(w>>(18*i))%2**18 for i in range(18)]) for w in B))
    return B

def extendible(B):
    # Tabulate the evaluations of both halves to avoid repeatedly forming 72 matrix products.
    def table(offset):
        X=[[0]*len(B)]
        for i in range(offset,offset+9):
            mask=[(w>>(18*i))&((1<<18)-1) for w in B]
            X+=[[x^y for x,y in zip(row,mask)] for row in X]
        return X
    lo,hi=table(0),table(9)
    hist=Counter()
    for a,b in product(lo,hi):
        piv=[0]*19
        r=0
        for x,y in zip(a,b):
            v=x^y
            while v and piv[v.bit_length()]:v^=piv[v.bit_length()]
            if v:piv[v.bit_length()]=v;r+=1
            if r==18:break
        hist[r]+=1
    print('extension vertical rank frequencies',dict(sorted(hist.items())))
    count=sum(n<<(27-r) for r,n in hist.items())
    print('all mod8 extendible',count)
    return count

if __name__=='__main__':
    F=rows()
    assert len(F)==144
    L=split(F)
    B=obstruction(L)
    assert len(B)==72
    exact=exact_count(L)
    assert exact==311907840
    count=extendible(B)
    print("extendible ghosts, obstructed ghosts",count-exact,(1<<45)-count)
