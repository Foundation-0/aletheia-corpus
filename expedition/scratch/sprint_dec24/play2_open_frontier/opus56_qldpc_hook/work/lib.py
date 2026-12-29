import itertools, collections
from pysat.solvers import Cadical153
def perm_group(gens):
    n=len(gens[0]); e=tuple(range(n)); S=[e]; seen={e}
    for x in S:
        for g in gens:
            y=tuple(x[g[i]] for i in range(n))
            if y not in seen: seen.add(y); S.append(y)
    ix={x:i for i,x in enumerate(S)}
    return [[ix[tuple(x[y[i]] for i in range(n))] for y in S] for x in S]
def abel(*ms):
    els=list(itertools.product(*[range(m) for m in ms])); ix={e:i for i,e in enumerate(els)}
    return [[ix[tuple((a+b)%m for a,b,m in zip(x,y,ms))] for y in els] for x in els]
def q8():
    # +-1,i,j,k as quaternion tuples
    U=[(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)]; U+= [tuple(-c for c in u) for u in U]
    def m(p,q):
        a,b,c,d=p;e,f,g,h=q
        return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
    ix={u:i for i,u in enumerate(U)}
    return [[ix[m(x,y)] for y in U] for x in U]
GR={'S3':perm_group([(1,0,2),(1,2,0)]),'D4':perm_group([(1,2,3,0),(0,3,2,1)]),'Q8':q8(),'A4':perm_group([(1,2,0,3),(1,0,3,2)]),
 'D5':perm_group([(1,2,3,4,0),(0,4,3,2,1)]),'D6':perm_group([(1,2,3,4,5,0),(0,5,4,3,2,1)]),'S4':perm_group([(1,2,3,0),(1,0,2,3)])}
for ms in [(2,2),(4,),(5,),(6,),(7,),(8,),(2,4),(2,2,2),(9,),(3,3),(10,),(12,),(2,6),(16,),(4,4)]: GR['Z'+'x'.join(map(str,ms))]=abel(*ms)
def inv(m,g): return m[g].index(0)
def twin(m,a,b):
    n=len(m); E=[]
    for g in range(n):
        for r in (0,1):
            for s in a: E.append(('X',g,(r,m[g][s])))
            for t in b: E.append(('Z',g,(r,m[g][t])))
    return E
def tbga(m,a,b):
    n=len(m);E=[]
    for g in range(n):
        for s in a: E.append(('X',g,(0,m[s][g]))); E.append(('Z',g,(1,m[inv(m,s)][g])))
        for t in b: E.append(('X',g,(1,m[g][t]))); E.append(('Z',g,(0,m[g][inv(m,t)])))
    return E
class Sched:
    def __init__(S,E,T):
        S.E=E;S.T=T;n=len(E);S.nv=n*T;S.s=Cadical153();S.bef={}
        inc=collections.defaultdict(list)
        for i,(k,c,q) in enumerate(E):
            inc[k,c].append(i);inc['Q',q].append(i)
            S.s.add_clause([S.v(i,t) for t in range(T)])
            for a in range(T):
                for b in range(a): S.s.add_clause([-S.v(i,a),-S.v(i,b)])
        for L in inc.values():
            for a,b in itertools.combinations(L,2):
                for t in range(T): S.s.add_clause([-S.v(a,t),-S.v(b,t)])
        S.inc=inc
        P=collections.defaultdict(list)
        for q,L in inc.items():
            if q[0]!='Q': continue
            for i in L:
                for j in L:
                    if E[i][0]=='X' and E[j][0]=='Z': P[E[i][1],E[j][1]].append(S.b(i,j))
        for xs in P.values():
            xs=list(xs)
            while len(xs)>5:
                S.nv+=1;y=S.nv;S.even(xs[:4]+[y]);xs=xs[4:]+[y]
            S.even(xs)
    def v(S,e,t): return e*S.T+t+1
    def even(S,xs):
        for bits in itertools.product((0,1),repeat=len(xs)):
            if sum(bits)%2: S.s.add_clause([-l if b else l for l,b in zip(xs,bits)])
    def b(S,i,j):
        if (i,j) in S.bef: return S.bef[i,j]
        if (j,i) in S.bef: return -S.bef[j,i]
        S.nv+=1;o=S.nv;S.bef[i,j]=o
        for a in range(S.T):
            for c in range(S.T):
                if a!=c: S.s.add_clause([-S.v(i,a),-S.v(j,c), o if a<c else -o])
        return o
    def solve(S):
        if not S.s.solve(): return None
        M=set(x for x in S.s.get_model() if x>0)
        return [next(t for t in range(S.T) if S.v(i,t) in M) for i in range(len(S.E))]
def rref(rows):
    piv={}
    for r in rows:
        for p in sorted(piv,reverse=True):
            if r>>p&1: r^=piv[p]
        if r:
            p=r.bit_length()-1
            for q in piv:
                if piv[q]>>p&1: piv[q]^=r
            piv[p]=r
    return piv
class Side:
    """errors of type k (X or Z) on data; code data"""
    def __init__(S,E,k):
        qs=sorted({e[2] for e in E},key=str);S.ix={q:i for i,q in enumerate(qs)};S.n=len(qs)
        o={'X':'Z','Z':'X'}[k]
        def rows(k):
            R=collections.defaultdict(int)
            for kk,c,q in E:
                if kk==k: R[c]^=1<<S.ix[q]
            return list(R.values())
        S.stab=rref(rows(k)); S.H=list(rref(rows(o)).values())
        S.r=len(S.H); 
        # signature: syndrome bits then logical coordinates: use basis of ker(stab)=dual functionals
        # functionals vanishing on stab: ker of S.stab matrix
        free=[i for i in range(S.n) if i not in S.stab]
        F=[]
        for f in free:
            v=1<<f
            for p,r in S.stab.items():
                if r>>f&1: v|=1<<p
            F.append(v)
        # F spans stab^perp contains H; complete H to basis
        piv=dict();base=[]
        def red(r,add):
            for p in sorted(piv,reverse=True):
                if r>>p&1: r^=piv[p]
            if r and add: piv[r.bit_length()-1]=r
            return r
        for h in S.H: red(h,True); base.append(h)
        for f in F:
            if red(f,True): base.append(f)
        S.base=base; S.k=len(base)-S.r
        S.col=[sum((base[j]>>i&1)<<j for j in range(len(base))) for i in range(S.n)]
    def sig(S,v): return sum((bin(b&v).count('1')&1)<<j for j,b in enumerate(S.base))
    def dist(S,extra=(),cap=99):
        """min faults to reach syndrome 0 nonzero logical. extra: list of (label,vector). returns (d, fault labels)"""
        cols={}
        for i in range(S.n): cols.setdefault(S.col[i],('q',i))
        for l,v in extra:
            s=S.sig(v)
            if s: cols.setdefault(s,('h',l))
        par={0:None};fr=[0];d=0;mask=(1<<S.r)-1
        cl=list(cols.items())
        while fr and d<cap:
            d+=1;nf=[]
            for x in fr:
                for c,l in cl:
                    y=x^c
                    if y not in par:
                        par[y]=(x,l);nf.append(y)
                        if y&mask==0:
                            path=[];z=y
                            while par[z]: path.append(par[z][1]);z=par[z][0]
                            return d,path
            fr=nf
        return None,None
def hooks(E,S,sched,k):
    """list of (label=(c,suffix edge frozenset),vector)"""
    inc=collections.defaultdict(list)
    for i,(kk,c,q) in enumerate(E):
        if kk==k: inc[c].append(i)
    out=[]
    for c,L in inc.items():
        L=sorted(L,key=lambda i:sched[i])
        for t in range(1,len(L)):
            v=0
            for i in L[t:]: v^=1<<S.ix[E[i][2]]
            out.append(((c,frozenset(L[t:]),frozenset(L[:t])),v))
    return out
def best(E,T,target,sides=('X','Z'),maxit=100000):
    """is there a depth-T commuting schedule whose hook distance on given sides is >= target?"""
    sc=Sched(E,T);SD={k:Side(E,k) for k in sides};it=0
    while True:
        it+=1
        s=sc.solve()
        if s is None: return None,it
        ok=True
        for k in sides:
            d,p=SD[k].dist(hooks(E,SD[k],s,k),cap=target-1)
            if d is not None and d<target:
                ok=False
                cl=[]
                for ty,l in p:
                    if ty=='h':
                        c,suf,pre=l
                        cl+= [-sc.b(i,j) for i in pre for j in suf]
                sc.s.add_clause(cl)
        if ok: return s,it
        if it>=maxit: return 'cap',it
