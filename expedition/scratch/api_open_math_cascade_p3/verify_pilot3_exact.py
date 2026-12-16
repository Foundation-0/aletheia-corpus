"""Offline exact certificate. No imports from discovery or batch code."""
from collections import Counter,deque
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb,isqrt,factorial,prod
from pathlib import Path
import hashlib,json
ROOT=Path(__file__).resolve().parent
def test(cond,reason):
    if not cond:raise ArithmeticError(reason)
def digest(path):
    return hashlib.sha256((ROOT/path).read_bytes()).hexdigest()
def read(path):
    return json.loads((ROOT/path).read_text())
def shapes(n):
    E=[()]
    for k in range(1,n):
        T={}
        for tree in E:
            for i in range(k):
                edges=tree+((i,k),)
                adj=[[] for _ in range(k+1)]
                for a,b in edges:adj[a].append(b);adj[b].append(a)
                def label(x,p):
                    return '('+''.join(sorted(label(y,x) for y in adj[x] if y!=p))+')'
                T[min(label(x,-1) for x in range(k+1))]=edges
        E=list(T.values())
    return E

def swap_table(n,tree):
    return [tuple(s^(1<<i)^(1<<j) for i,j in tree if ((s>>i)^(s>>j))&1) for s in range(1<<n)]
def reset(moves,f):
    n=len(f)
    full=(1<<n)-1
    back=[0]*8
    for i,j in enumerate(f):back[j]|=1<<i
    lo=[back[0],back[1],back[2],back[3]]
    hi=back[4:]
    def tab(b):
        x=[0]
        for u in b:x.extend([a|u for a in x])
        return x
    l=tab(lo);h=tab(hi)
    seen=bytearray(256)
    layer=[1<<x for x in range(n)]
    for x in layer:seen[x]=1
    dist=0
    while layer:
        dist+=1
        nxt=[]
        for s in layer:
            t=l[s&15]|h[s>>4]
            if t==full:return dist
            if t and not seen[t]:seen[t]=1;nxt.append(t)
            for t in moves[s]:
                if not seen[t]:seen[t]=1;nxt.append(t)
        layer=nxt
    raise ArithmeticError('not synchronizing')
def eight(trial=False):
    n=8
    trees=shapes(n)
    test(len(trees)==23,'tree count')
    V=range(n)
    counts=Counter()
    best=[]
    for tree in trees:
        moves=swap_table(n,tree)
        for a,b in combinations(V,2):
            mask=(1<<a)|(1<<b)
            d=[0 if s&mask==mask else 99 for s in range(256)]
            queue=deque(s for s in range(256) if not d[s])
            while queue:
                u=queue.popleft()
                for v in moves[u]:
                    if d[v]==99:d[v]=d[u]+1;queue.append(v)
            for r,w in permutations(V,2):
                mx=[0]*8
                for s in range(1,255):
                    if s>>r&1 and not s>>w&1 and s.bit_count()>1:
                        k=s.bit_count()
                        if mx[k]<d[s]:mx[k]=d[s]
                bound=7+sum(mx)
                if bound<34:counts['pruned']+=720;continue
                if trial:counts[bound]+=720;continue
                for perm in permutations(i for i in V if i!=r and i!=w):
                    it=iter(perm)
                    f=tuple(r if i in (a,b) else next(it) for i in V)
                    z=reset(moves,f)
                    test(z<=bound and z<=34,'reset upper')
                    counts['bfs']+=1
                    if z==34:best.append([tree,f])
    test(sum(counts.values())==23*28*factorial(8),'coverage')
    return dict(counts=dict(counts),extremizers=best)

def positive(f,degree,a,b):
    """Bernstein subdivision using exact differences and de Casteljau."""
    vals=[Q(f(a+(b-a)*Q(j,degree))) for j in range(degree+1)]
    p=[Q(1)];co=[Q(0)]*(degree+1)
    for j in range(degree+1):
        for i,c in enumerate(p):co[i]+=vals[0]*c
        p=[(degree*u-j*v)/(j+1) for u,v in zip([0]+p,p+[0])]
        vals=[v-u for u,v in zip(vals,vals[1:])]
    test(sum(c*Q(1,3)**i for i,c in enumerate(co))==f(a+(b-a)*Q(1,3)),'polynomial reconstruction')
    B=[sum(co[j]*Q(comb(i,j),comb(degree,j)) for j in range(i+1)) for i in range(degree+1)]
    def prove(c,d):
        if min(c)>0:return [1,d]
        test(d<32 and min(c[0],c[-1])>0,('failed sign',a,b,d,c[0],c[-1]))
        l=[];r=[]
        while c:
            l.append(c[0]);r.append(c[-1])
            c=[(u+v)/2 for u,v in zip(c,c[1:])]
        m,i=prove(l,d+1);n,j=prove(r[::-1],d+1)
        return [m+n,max(i,j)]
    return prove(B,0)

def cuts():
    unit=10**7
    A=[6611478,1953711,4164729,414207,1324705,-523615,2118248,-321126,5000000]
    B=[0,992182,1475600,1542165,1224334,723949,261688,-45778,-90225]
    C=[3767895,0,-344153,0,3198412,0,6128012,0,8125000]
    def evals(x,y):
        r=1;s=0;u=v=0
        for i in range(9):
            u+=A[i]*r+B[i]*s;v+=C[i]*r
            r,s=x*r-y*s,x*s+y*r
        return u,v
    def arc(i,c,k=1,l=1):
        def polynomial(t):
            d=1+t*t
            return d**8*(evals(k*(1-t*t)/d,l*2*t/d)[i]+c)
        return polynomial
    pieces=[]
    for k,l in product([-1,1],repeat=2):pieces.append(positive(arc(0,0,k,l),16,0,1))
    pieces.append(positive(arc(1,unit),16,0,1))
    # The right cap in quadrant one. The circle meets x=2/3 at t^2=1/5.
    test(Q(11,25)**2<Q(1,5)<Q(23,50)**2,'arc cover')
    pieces.append(positive(arc(0,-unit),16,0,Q(23,50)))
    pieces.append(positive(arc(1,0),16,Q(11,25),1))
    pieces.append(positive(lambda x:evals(x,0)[0]-unit,8,Q(2,3),1))
    test(Q(3,4)**2>Q(5,9),'chord cover')
    pieces.append(positive(lambda y:evals(Q(2,3),y)[0]-unit,8,0,Q(3,4)))
    pieces.append(positive(lambda y:evals(Q(2,3),y)[1],8,0,Q(3,4)))
    test(all(not C[i] for i in range(1,9,2)),'reflections')
    def trace(p):return 553*p[0]-sum(p[i]*2**(i+1) for i in (2,4,6,8))
    test(trace(A)<75*unit and trace(C)<-296*unit,'incompatible cap counts')
    return dict(A=A,B=B,C=C,scale=unit,U_sum=trace(A),V_sum=trace(C),bernstein=pieces)

def det(M):
    m=[list(map(Q,row)) for row in M];d=Q(1)
    for j in range(len(m)):
        i=next((a for a in range(j,len(m)) if m[a][j]),None)
        if i is None:return Q(0)
        if i!=j:d=-d;m[i],m[j]=m[j],m[i]
        d*=m[j][j]
        for a in range(j+1,len(m)):
            f=m[a][j]/m[j][j]
            for k in range(j,len(m)):m[a][k]-=f*m[j][k]
    return d

def schur(counts,real,r,tail):
    # Truncated reciprocal product; recover the residual by series division.
    p=[Q(1),0,0,0,0]
    for m,x in zip(counts,real):
        test(abs(x)<=r<1,'conjugate pair')
        for _ in range(m):
            p=[a-2*x*b+r*r*c for a,b,c in zip(p,[0]+p,[0,0]+p)]
    f=[]
    for i in range(5):
        f.append(4**i-sum(p[i-j]*f[j] for j in range(i)))
    f+=tail
    gaps=[]
    while len(f)>1:
        gaps.append(f[0]-abs(f[-1]))
        if gaps[-1]<=0:break
        f=[f[i]*f[0]-f[~i]*f[-1] for i in range(len(f)-1)]
    return gaps

def disk():
    result=cuts()
    r=Q(9999,10000)
    gaps=schur([74,63],[Q(623,1000)*r,-Q(943,1250)*r],r,[])
    test(min(gaps)>0 and 2*(2*(74+63)+4)+2==558,'upper')
    result['schur']=gaps
    result['d9_d10']=[556,558]
    # Symmetric Gram matrix for the continuous relaxation at mass 553.
    gram=[[553 if i==j else -2*4**abs(i-j) for i in range(5)] for j in range(5)]
    minors=[det([row[:i] for row in gram[:i]]) for i in range(1,6)]
    test(min(minors)>0,'positive continuous relaxation')
    m=[4424,-64,2084,-304,1019]
    hankel=[det([m[j:j+i] for j in range(i)]) for i in range(1,4)]
    test(min(hankel)>0 and det([[585,60],[60,Q(1065,4)]])>0,'real moments')
    test(553*137-576-1280-8192-65536==177,'old cut')
    result.update(gram=minors,hankel=hankel)
    # Independent Taylor expansion of the first row in z=t^M.
    # e=1-u/t=A z+B z^2+..., A=1-t^2, B=t^2 A-(M+1)A^2.
    for t,M in product(map(Q,['1/4','4/9','3/4','9/10']),range(1,21)):
        A=1-t*t
        B=t*t*A-(M+1)*A*A
        # S=sum_{k<M} (tu)^k = [1-z^2(1-e)^M]/(1-tu)
        s=[1/A,-t*t/A,(t**4-t*t*B/A-1)/A]
        # plus z sum_{j=1}^M (1-e)^j, divide by 1+z(1-e)^M
        c0=s[0];c1=s[1]+M-c0;c2=s[2]-A*M*(M+1)/2-c1+M*A*c0
        test(c1==M-(1+t*t)/A and c2==(M+1)*t*t+t*t/A-A*M*(M+1)/2,'scaled coefficients')
        u=t/2;q=1/t
        mu=q/(u-q)+q*u/(1-q*u)
        for i in range(M+1):
            val=sum(q**abs(i-j)*u**j for j in range(M+1) if j!=i)
            test(val==mu*u**i-q**(i+1)/(u-q)-q**(M-i+1)*u**(M+1)/(1-q*u),'geometric sum')
    test(2*Q(9,10)>1,'failed root bracket condition')
    return result

def wells():
    # sites in units .01, centers in units 10^-15
    cases=[
      (1,[(-81,0),(-14,10),(55,-3),(81,-69),(14,-79),(-55,-66)],[(125207110312014,-312048656848480),(456666319205128,-443989583799501)]),
      (2,[(-147,0),(-29,24),(81,17),(147,-75),(29,-99),(-81,-92)],[(192551886235430,-295229861943063),(816944304137251,-548165963076762)]),
      (1,[(-96,0),(-26,10),(26,10),(96,0),(67,-62),(0,-85),(-67,-62)],[(202513244144323,-430383076661240),(628616870411081,-201002389170634)]),
      (2,[(-125,35),(-45,41),(45,41),(125,35),(80,-35),(0,-36),(-80,-35)],[(385261267062863,-67957889734616),(861197277591578,115806571411885)])]
    out=[]
    for alpha,S,M in cases:
        def reflect(x,y,h):
            return -x,S[3][1]*h-y if len(S)==6 else y
        test({reflect(x,y,1) for x,y in S}==set(S),'reflection')
        P=[(Q(x,100),Q(y,100)) for x,y in S]
        mids=M+[reflect(x,y,10**13) for x,y in M]
        centers=[(Q(x,10**15),Q(y,10**15)) for x,y in mids]
        radius=Q(1,10**10)
        for p,q in combinations(centers,2):
            test(max(abs(u-v) for u,v in zip(p,q))>2*radius,'disjoint')
        for i,(u,v) in enumerate(P):
            a,b=P[i-1]
            for x,y in P+centers:
                if (x,y) in ((a,b),(u,v)):continue
                test((u-a)*(y-v)-(v-b)*(x-u)<-radius*(abs(u-a)+abs(v-b)),'convex and inside')
        cert=[]
        for x,y in centers:
            # Enclose gradient at center and Hessian on closed square,
            # dividing by alpha. Round each entry outwards separately.
            scale=10**30
            lo=[0]*5;hi=[0]*5
            for u,v in P:
                a=u-x;b=v-y
                R=a*a+b*b
                for j in range(5):
                    e=radius if j>=2 else 0
                    l=R-2*e*(abs(a)+abs(b));h=R+2*e*(abs(a)+abs(b))+2*e*e
                    test(l>0,'pole')
                    def inverse(z):
                        return isqrt(scale**2*z.denominator**(alpha+2)//z.numerator**(alpha+2))
                    w=[Q(inverse(h),scale),Q(inverse(l)+1,scale)]
                    if j<2:vals=[t*(a,b)[j] for t in w]
                    else:
                        c,d=[(a,a),(a,b),(b,b)][j-2]
                        vals=[t*((alpha+2)*i*k/r-int(j!=3)) for t,i,k,r in product(w,[c-e,c+e],[d-e,d+e],[l,h])]
                    lo[j]+=min(vals)*scale//1
                    hi[j]-=(-max(vals)*scale)//1
            f,g,A,B,C=[Q(h+l,2*scale) for h,l in zip(hi,lo)]
            ef,eg,eA,eB,eC=[Q(h-l,2*scale) for h,l in zip(hi,lo)]
            D=A*C-B*B
            lower=(A-eA)*(C-eC)-(abs(B)+eB)**2
            test(min(A-eA,C-eC,lower,D)>0,'definite')
            err=max(abs(i*f+j*g)+abs(i)*(ef+radius*(eA+eB))+abs(j)*(eg+radius*(eC+eB)) for i,j in ((C,-B),(-B,A)))
            test(100*err<radius*D,'strict Krawczyk')
            cert.append([lower*10**10//1,1+err*10**12//(radius*D)])
        out.append(dict(alpha=alpha,sites=P,centers=centers,radius=radius,det_floor_1e10_and_ratio_ceil_1e12=cert))
    def kite(x,y):
        dx=dy=xx=yy=0
        for a,b in [(-1,0),(1,0),(0,-2),(0,4)]:
            u=Q(a)-x;v=Q(b)-y;r=u*u+v*v
            dx+=8*u/r**5;dy+=8*v/r**5
            xx+=8*(10*u*u-r)/r**6;yy+=8*(10*v*v-r)/r**6
        return dx,dy,xx,yy
    seed=kite(0,Q(-1,3))
    side=kite(Q(1,2),Q(1,4))
    test(seed[0]==0 and 3<seed[1]<4 and seed[2]>75 and side[0]>1000,'rejected seeds')
    test(abs(side[0]-4*Q(16,5)**5)<1,'side error')
    # Additional strict axial minima via signs and reflection.
    axial=[]
    for a in range(-199,399):
        l=Q(a,100);h=l+Q(1,100)
        if kite(0,l)[1]<0<kite(0,h)[1]:
            # Vyy = 16(9y²-1)/(1+y²)^6 plus positive pole terms.
            bound=16*(9-max(l*l,h*h))/(1+max(l*l,h*h))**6-8/(l+2)**10-8/(4-h)**10
            if l*h>0 and min(l*l,h*h)>Q(1,9) and bound>0:axial.append([l,h])
    test(len(axial)>=1,'axial minimum')
    return dict(polygons=out,kite_axial_intervals=axial,seed=seed,side=side,quoted=kite(0,Q(-76697,100000)))

def vp(x,p):
    test(x!=0,'zero valuation')
    h=0
    while not x%p:x//=p;h+=1
    return h
def carry():
    rows={};exceptions={};traces={}
    for p in range(3,200,2):
        if any(p%k==0 for k in range(2,isqrt(p)+1)):continue
        q=(2**(p-1)-1)//p
        weights=[comb(2*i,i)*pow(i*4**(i-1),-1,p)%p for i in range(1,1+p//2)]
        test(sum(weights)%p==8*q%p!=0 and (comb(2*p,p)-2)%p**2==0,'prime congruences')
        coeff=[comb(p,j)*comb(2*j,j)*(-4)**(p-j) for j in range(p+1)]
        digits=[]
        for s in range(3,p+1):
            k=(p-1)//s
            A=4+sum(coeff[j]*(-1)**(s*j)*comb(p-1,s*j) for j in range(k+1))
            digit=(sum(weights[:k])-8*q)%p
            test(A%p**2==p*digit,'first digit')
            digits.append(digit)
            if digit:continue
            test(s<p,'unit steps')
            # Higher quotient identity using product factors instead of factorials.
            U=(1+p*q)**2
            higher=Q(-8*q-4*p*q*q)
            for j in range(1,k+1):
                factors=prod(1-Q(p,i) for i in range(1,j))*prod(1-Q(p,i) for i in range(1,s*j+1))
                higher+=Q(comb(2*j,j),j*4**(j-1))*U*factors
            test(higher*p==A,'higher digits')
            if 2*s>p:
                H=sum(Q(1,i) for i in range(1,s+1))
                J=sum(Q(1,i*i) for i in range(1,s+1))
                expr=2-8*q+p*(4*q-4*q*q-2*H)+p*p*(2*q*q-4*q*H+H*H-J)
                test((expr-higher).numerator%p**3==0,'harmonic formula')
                c=(-1)**s*comb(p-1,s)
                test(2*(U-1)%p==0 and (p*c*U-2*(U-1))*2==A,'single prefix')
            # Modular product for binom(p(X-1)+sj,sj), no division by a nonunit.
            mod=p**6
            def evaluate(x):
                ans=4+coeff[0];z=1;cor=1
                for i in range(1,p*s+1):
                    if i%p: z=z*(1+p*(x-1)*pow(i,-1,mod))%mod
                    else:
                        cor=cor*(1+(x-1)*pow(i//p,-1,mod))%mod
                        z=z*(1+(x-1)*pow(i//p,-1,mod))%mod
                    if not i%s:ans+=z*coeff[i//s]
                return (ans-2*cor)%mod
            a=vp(A,p)
            test(evaluate(0)==A%mod and a<5,'constant')
            values=[evaluate(p**h) for h in range(1,a+1)]
            test(all((z-A)%p**(h+1)==0 for h,z in enumerate(values,1)),'height bound')
            v=[vp(z,p) for z in values]
            expected=[3]*a if (p,s)==(7,4) else [min(a,h+1) for h in range(1,a+1)]
            test(v==expected,'exception orders')
            exceptions.setdefault(p,[]).append(s)
            traces[f'{p},{s}']=dict(A_order=a,A_unit=A//p**a%p,orders=v,units=[z//p**h%p for z,h in zip(values,v)],residues_mod_p6=values)
        rows[p]=dict(fermat=q%p,digits_from_s3=digits)
    test(len(rows)==45 and sum(map(len,exceptions.values()))==26,'range')
    test([i for i in range(9,17) if sum(pow(j,-1,17) for j in range(1,i+1))%17==5]==[10],'harmonic hit')
    test((1-4*3855)==-17*907 and (2**16-1)//17==3855,'quotient')
    return dict(rows=rows,exceptions=exceptions,traces=traces,count=sum(len(r['digits_from_s3']) for r in rows.values()))

def cores():
    tables={2:[-2,-1,0,1],3:[-3,-1,0,1,0,2,3,4],
            4:[-4,-1,0,1,0,2,3,4,0,3,4,5,4,6,7,8],
            5:[-5,-1,0,1,-1,2,3,4,0,3,4,5,3,6,7,8,0,4,5,6,4,7,8,9,5,8,9,10,8,11,12,13]}
    maps=[(1,1),(2,2,1),(3,3,1,2),(3,3,2,1),(4,4,2,1,3),(4,4,2,3,1)]
    for f in maps:
        n=len(f);p=tables[n]
        test(set(f)==set(range(1,n)) and f[0]==f[1]==n-1,'core range')
        moves=swap_table(n,[(i,i+1) for i in range(n-1)])
        for s in range(1<<n):
            t=sum(1<<j for j in {f[i] for i in range(n) if s>>i&1})
            test(all(p[s]<=p[u]+1 for u in moves[s]+(t,)),'Bellman core')
            if s<1<<(n-1):test(n<=p[s+(1<<(n-1))]-p[s]<=n+2,'tail interface')
        test(p[-1]==n*(n+1)//2-2==reset(moves,f) and p[1<<(n-1)]==0,'core attainment')
    # A new comparison with the oriented adjacent idempotents.
    M=swap_table(4,[(0,1),(1,2),(2,3)])
    examples=[(1,1,2,3),(0,0,2,3),(3,3,2,1),(0,0,1,2),(2,2,1,3)]
    costs=[reset(M,f) for f in examples]
    test(costs[:3]==[8,6,8] and costs[3]==3,'gain and loss')
    return dict(maps=maps,potential=tables,examples=examples,costs=costs)
from functools import lru_cache
from itertools import product,combinations,permutations
from collections import Counter
@lru_cache(None)
def cube(n):
    W=list(product(range(3),repeat=n))
    A=[[sum(1<<i for i,u in enumerate(W) if u[j]==s) for s in range(3)] for j in range(n)]
    T=[[0]*len(W) for _ in W]
    for i,u in enumerate(W):
        for k in range(i):
            z=0
            for a,b,row in zip(u,W[k],A):
                if a!=b:z|=row[3-a-b]
            T[i][k]=T[k][i]=z
    return W,T
def bits(s):
    while s:
        b=s&-s;s-=b;yield b.bit_length()-1
def normalized(L,n):
    W=list(product(range(3),repeat=n))
    cols=list(zip(*(W[i] for i in L)))
    # canonicalize independently by sorting letter frequencies, breaking ties by prefix
    def visit(a,used):
        if len(used)==n:return tuple(sorted(a))
        best=None
        choices=[]
        for j,b in enumerate(cols):
            if j in used:continue
            for p in permutations(range(3)):
                c=tuple(3*x+p[y] for x,y in zip(a,b))
                key=tuple(sorted(c))
                if best==None or key<best:best=key;choices=[]
                if key==best:choices.append((c,used|{j}))
        return min(visit(*arg) for arg in choices)
    return visit([0]*len(L),set())
def splits(B,m,n):
    W,T=cube(n)
    k=m-len(B)
    if k<1 or k>m//3:return
    for a in range(k,len(B)//2+1):
        for A in combinations(B,a):
            if 2*a==len(B) and B[0]!=A[0]:continue
            D=tuple(i for i in B if i not in A)
            S=(1<<len(W))-1
            for side in (A,D):
                for x,y in combinations(side,2):
                    S&=T[x][y]
                    if not S:break
            yield A,D,S
def extensions(base,n,m):
    W,T=cube(n);out=set();total=0
    for B in base:
        for A,D,S in splits(B,m,n):
            k=m-len(B)
            def add(J,U):
                if len(J)==k:
                    yield A+tuple(i+len(W) for i in D)+tuple(i+2*len(W) for i in J);return
                for i in bits(U):
                    if U.bit_count()<k-len(J):return
                    U^=1<<i
                    rest=U
                    for j in B+J:rest&=T[i][j]
                    yield from add(J+(i,),rest)
            for L in add((),S):
                total+=1;out.add(normalized(L,n+1))
    return sorted(out)
def base3():
    W,T=cube(3)
    group=set()
    for k in [4,5,6]:
        for rest in combinations(range(1,27),k-1):
            if all(T[i][j]>>l&1 for i,j,l in combinations((0,)+rest,3)):
                group.add(normalized((0,)+rest,3))
    return sorted(group)
def dual(base,n,m):
    W,T=cube(n)
    hist=Counter()
    for B in base:
        for A,D,S in splits(B,m,n):
            k=m-len(B)
            # Partition admissible words into cliques of incompatibility.
            parts=[]
            for v in bits(S):
                for J in parts:
                    if all(any(T[w][v]>>i&1==0 for i in B) for w in J):
                        J.append(v);break
                else:parts.append([v])
            if len(parts)>=k:
                for order in [list(bits(S))[::-1],sorted(bits(S),key=lambda v:sum(all(T[w][v]>>i&1 for i in B) for w in bits(S)),reverse=True)]:
                    parts=[]
                    for v in order:
                        for J in parts:
                            if all(any(T[w][v]>>i&1==0 for i in B) for w in J):
                                J.append(v);break
                        else:parts.append([v])
                    if len(parts)<k:break
            test(len(parts)<k,"dual gap")
            test(sum(map(len,parts))==S.bit_count(),"cover size")
            for J in parts:
                test(all(any((T[u][i]>>j)&1==0 for i in B) for u,j in combinations(J,2)),"dual clique")
            hist[f"{k},{len(parts)}"]+=1
    return dict(hist)

def triff():
    # The single-coordinate recursion gives T1..4 <=3,4,6,9.
    B=base3()
    C=sum((extensions(B,3,m) for m in [6,7,8,9]),[])
    F=sum((extensions(C,4,m) for m in [8,9,10]),[])
    H=extensions(F,5,12)+extensions(F,5,13)
    test(list(map(len,[B,C,F,H]))==[10,31,329,96],'projection classes')
    output={}
    for n,base,m,s in [(5,C,11,4),(6,F,14,6),(7,H,17,9)]:
        hist=dual(base,n-1,m)
        test(sum(hist.values())=={5:428,6:1680,7:127776}[n],('splits',sum(hist.values())))
        w=max(F if n==5 else H,key=len) if n<7 else (0,13,110,286,370,399,870,902,961,1318,1355,1429,1769,1901,1941,2124)
        words=[format3(i,n) for i in w]
        test(len(w)==len(set(words))==m-1 and rainbow(words),'primal code')
        # Symmetric 27-variable three-column relaxation, 27 avoidance inequalities.
        masks=list(product(range(3),repeat=3))
        test(all(sum(all(i!=j for i,j in zip(a,b)) for b in masks)==8 for a in masks),'regular cover')
        for cols in combinations(range(n),3):
            for a in masks:
                test(sum(all(int(x[j])!=b for j,b in zip(cols,a)) for x in words)<=s,'box cut')
        output[n]=dict(dual_clique_histogram=hist,branches=sum(hist.values()),attained=words,block_LP=Q(27*s,8))
    # Check the supplied bare pair LP optima by primal and dual inequalities.
    for n,x,y in [(5,[0,0,Q(22,5),Q(36,5),0],[Q(1,5),0,0,0,0,Q(48,5)]),
                  (6,[0,0,Q(4,23),Q(348,23),0,Q(48,23)],[Q(31,138),Q(5,138),0,0,0,0,Q(288,23)])]:
        K=[[sum((-1)**h*2**(j-h)*comb(i,h)*comb(n-i,j-h) for h in range(j+1)) for i in range(n+1)] for j in range(1,n+1)]
        L=[[-a for a in row[1:]] for row in K]+[[Q(1,2**i) for i in range(1,n+1)]]
        b=[row[0] for row in K]+[1]
        dot=lambda a,b:sum(i*j for i,j in zip(a,b))
        test(min(x+y)>=0 and all(dot(v,x)<=w for w,v in zip(b,L)) and all(dot(y,col)>=1 for col in zip(*L)),'pair LP')
        test(sum(x)==dot(y,b) and len(output[n]['attained'])<1+sum(x),'pair duality')
        output[n]['pair_LP']=1+sum(x)
    # Verify column table argument independently.
    tables=[]
    for a,b,c,d in product(range(2),repeat=4):
        mat=[[a,b,4-a-b],[c,d,4-c-d],[4-a-c,4-b-d,a+b+c+d-3]]
        if all(0<=mat[i][j]<=1+(i==2)+(j==2) for i,j in product(range(3),repeat=2)):tables.append(mat)
    test(tables==[[[1,1,2],[1,1,2],[2,2,1]]] and 25**2>13*45,'heavy class')
    # Fourth moment algebra and row envelope.
    for u,v in product(range(40),repeat=2):
        diff=2+Q(u+v,2)-Q(2*(u+1)*(v+1),u+v+1)
        test(diff*2*(u+v+1)==u+v+(u-v)**2 and 3*diff>=int(u+v>0),'slack')
    z=Q(7,18)
    test(Q(1,2)-Q(1,9)==z and Q(3,9)+Q(1,4)*Q(8,27)-Q(1,27)<z and Q(8,27)<z,'rows')
    test((2+Q(2,3))*Q(4,5)<2+z==Q(43,18)<Q(22,9)<Q(5,2),'envelope')
    for m in range(6,80):
        test((m-1)<=6*3**(m-3) and m<=3*(m-1),'absorption')
    output['fourth_leading']=2+z
    return output

def format3(i,n):
    test(0<=i<3**n,'word index')
    return ''.join(str(i//3**j%3) for j in reversed(range(n)))
def rainbow(W):
    return all(any(len(set(col))==3 for col in zip(*C)) for C in combinations(W,3))

def lap(n,kind,t,a):
    L=[[Q(0)]*n for _ in range(n)]
    for i in range(n):
        for j in range(i):
            if kind==0 and (i-j)%n not in (1,n-1):continue
            if kind==1 and j:continue
            w=-t if (j,i)==(0,1) else a
            L[i][j]=L[j][i]=-w
            L[i][i]+=w;L[j][j]+=w
    return [row[1:] for row in L[1:]]
def cliffs():
    rows=[]
    for n in range(3,18):
        for kind,(count,critical) in enumerate([(n-1,Q(1,n-1)),(1,Q(0)),(2*n**(n-3),Q(n-2,2))]):
            for a in [Q(4,5),Q(1),Q(6,5)]:
                for gap in [Q(-1,2**60),0,Q(1,2**60)]:
                    t=a*critical+gap
                    M=lap(n,kind,t,a)
                    test(det(M)==-gap*count*a**(n-2),'cofactor')
                    # Remove both endpoints. Positive interior Dirichlet block.
                    if not gap:
                        test(det([r[1:] for r in M[1:]])==count*a**(n-2),'Schur block')
            rows.append([n,kind,count,critical])
    for d in range(3,41):
        n=d+1
        modes=[k for j in range(1,(n+1)//2) for k in (j,-j)]
        if n%2==0:modes.append(n//2)
        test(sorted(k%n for k in modes)==list(range(1,n)),'Fourier basis')
        for H in [Q(1,3),Q(2,3),Q(1),Q(4),Q(7)]:
            R=2+(d-2)*H
            s=R/min(1,H)
            test(s-2==max((d-2)*H,d-4+2/H),'weak mode')
            m=2 if H>1 else d if H==1 else d-2
            if H==1:
                test(1-d*Q(1,d)**3>0 and s==d,"simplex cubic")
                continue
            test(3*s*s-6*s*(s+2)+(s+2)*(s+4)*Q(3*m,m+2)==6*(s+4)*(m-s)/(m+2)<0,'mean quartic')
    test((2+14*4)-2==56 and Q(7-2,2)==Q(5,2),'selected')
    return dict(cofactors=rows,dimensions=[3,40],offset=Q(1,2**60))

def trials(carry_data):
    full=read('STAGE2_ORACLE_VERDICTS.json')
    listed={r['id']:r for r in full['verdicts']}
    raw={};costs={};states=read('STATE.json')
    recorded=[json.loads(s) for s in (ROOT/'SPEND_LEDGER.jsonl').read_text().splitlines()]
    history={};reserve=0
    for event in recorded:
        history.setdefault(event['stage'],{}).update(event['data'])
        reserve=max(reserve,sum(Q(t.get('usd',t.get('reserve','0'))) for t in history.values()))
    test(history==states and reserve<=10,'journal')
    files={}
    for stage in ['stage1','fill','stage3']:
        st=states[stage]
        req=stage+'_requests.json';res=stage+'_results.jsonl'
        test(st['sha256']==digest(req) and st['results_sha256']==digest(res) and st['status']=='ended','batch hashes')
        files[stage]=[st['batch_id'],digest(req),digest(res)]
        data={r['custom_id']:r['params'] for r in read(req)}
        money=0
        for s in (ROOT/res).read_text().splitlines():
            r=json.loads(s);cid=r['custom_id'];p=data.pop(cid)
            msg=r['result']['message']
            test(p['model']==msg['model'] and p['output_config']['format']['type']=='json_schema','request')
            u=msg['usage']
            rate={'claude-haiku-5-5':Q(1,10),'claude-sonnet-5-5':2,'claude-opus-5-5':4}[msg['model']]
            test(not u.get('cache_creation_input_tokens') and not u.get('cache_read_input_tokens'),'cache')
            money+=Q(rate*(u['input_tokens']+5*u['output_tokens']),2000000)
            obj=None
            if msg['stop_reason']=='end_turn':obj=json.loads(''.join(c['text'] for c in msg['content'] if c['type']=='text'))
            else:test(msg['stop_reason']=='max_tokens','completion reason')
            if stage=='stage3':
                test(set(obj)=={'claim','derivation','limits'} and cid[2:] in listed,'synthesis')
                test(str(listed[cid[2:]]['detail'])!='None','diagnostic')
            else:
                test(obj==None or set(obj)=={'data'} and all(type(x)==str for x in obj['data']),'numeric schema')
                raw[cid]=obj and obj['data']
        test(not data and money==Q(st['usd'])<=Q(st['reserve']),'settlement')
        costs[stage]=money
    test(sum(costs.values())==Q('0.6147817') and set(raw)==set(listed) and len(raw)==76,'cost and coverage')
    test({cid for cid in raw if raw[cid]==None or 'Q3' in cid and len(raw[cid])!=8}=={cid[1:] for cid in raw if cid.startswith('F')},'fills')
    moves=swap_table(8,[(i,i+1) for i in range(7)])
    hist=Counter();final=Counter()
    for cid,data in raw.items():
        r=listed[cid];test(r['data']==data,'unaltered candidate')
        q,j=map(int,cid.split('Q')[1].split('_'))
        val='FAIL'
        if data:
            z=list(map(Q,data))
            if q==1:
                if j<10:
                    a,b,c,d,e,f,g,x,y,k,l=z
                    P=[(a,0),(b,c),(d,e),(f,g),(f,-g),(d,-e),(b,-c)]
                else:
                    b,c,B,C,y,x,t=z
                    test(min(B,C)>0,'kite charge')
                    P=[(-1,0),(0,-b),(1,0),(0,c)]
                for i,(h,k) in enumerate(P):
                    u,v=P[i-1]
                    test(all((h-u)*(b-v)>(k-v)*(a-u) for a,b in P if (a,b) not in ((h,k),(u,v))),'convex proposal')
                val='PARTIAL'
            if q==2:
                a,b,rho,c=z
                if max(abs(a),abs(b))<=rho<1:
                    m=71+j%6
                    g=schur([m,136-m],[a,b],rho,[c])
                    test(g[-1]<=0 and g==list(map(Q,r['detail']['schur_gaps'])),'rejected quintic')
            if q==3 and len(z)==8:
                f=tuple(map(int,z))
                test(list(f)==z and len(set(f))==7,'rank')
                h=reset(moves,f)
                test(h==r['detail']['reset'],'BFS diagnostic')
                if h>=33:val='PARTIAL'
            if q==4:
                n=5+j%3
                words=[format3(int(a),n) for a in z]
                if rainbow(words):val='PARTIAL'
                else:test(not rainbow([format3(k,n) for k in r['detail']['forbidden']]),'bad triple')
            if q==5:
                p=[7,17,29,31,37,41,43,47,53,59,61,67][j]
                s,k=z
                order={i:carry_data['traces'][f'{p},{i}']['A_order'] for i in carry_data['exceptions'].get(p,[])}
                if not order and s==k==0 or s in order and order[s]==k==max(order.values()):val='PASS_EXACT'
                elif s in order:val='PARTIAL'
            if q==6:
                t,a=z;n=j+5;H=Q(j+1,3)
                val=['FAIL','PARTIAL','PASS_EXACT'][int(t==[Q(1,n-1),0,Q(n-2,2)][j%3])+int(a==(2+(n-2)*H)/min(H,1)-2)]
        test(val==r['verdict'],cid)
        hist[val]+=1
        if 'F'+cid not in raw:final[val]+=1
    test(hist==full['counts'] and sum(final.values())==72,'totals')
    return dict(raw_counts=dict(hist),after_fill=dict(final),ledger=digest('SPEND_LEDGER.jsonl'),verdicts=digest('STAGE2_ORACLE_VERDICTS.json'),amounts=costs,batches=files,max_reserved=reserve)

def main():
    c=carry()
    payload=dict(Q1=wells(),Q2=disk(),Q3=cores(),Q4=triff(),Q5=c,Q6=cliffs(),cascade=trials(c))
    enumeration=eight()
    expected=set()
    for f in payload['Q3']['maps']:
        g=f+tuple(range(len(f),8))
        expected.update([g,tuple(7-i for i in g[::-1])])
    test(len(enumeration['extremizers'])==12 and {f for T,f in enumeration['extremizers'] if T==tuple((i,i+1) for i in range(7))}==expected,'tree equality')
    payload['Q3']['n8']=enumeration
    data=json.dumps(payload,default=str,sort_keys=False,indent=1,allow_nan=False)+'\n'
    name='PILOT3_EXACT_CERT.json'
    (ROOT/name).write_text(data)
    print('PASS',name,digest(name))
if __name__=='__main__':main()
