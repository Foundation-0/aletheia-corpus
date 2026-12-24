"""Stand-alone replay. Inputs are integers, rationals, or polynomials over Q.
No harness imports, API calls, or use of model proofs as premises.
"""
import hashlib, json
from math import comb
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
import sympy as S

ROOT=Path(__file__).resolve().parent
cert={}

def test(b,why):
    if not b: raise ArithmeticError(why)

def tao():
    # Work in a rational function field. Use a transformed half-line
    # polynomial to prove strict inequalities on a CLOSED rational interval.
    a,x,z=S.symbols('a x z')
    lo,hi=S.Rational(621925,10**6),S.Rational(621926,10**6)
    m,l=75,65
    c=(-2-m*a)/l
    L,R=S.symbols('L R')
    def moments(t,b):
        v=[S.Integer(2),2*t]
        for i in range(2,5):v.append(2*t*v[-1]-b*v[-2])
        return v
    f,g=moments(a,L),moments(c,R)
    residuals=[m*f[k]+l*g[k]+4**k for k in range(1,5)]
    sol=S.solve(residuals[1:3],[L,R],dict=True)[0]
    for h in residuals[:3]:test(S.cancel(h.subs(sol))==0,'moment')
    A,B=sol[L],sol[R]
    for r in (A-a*a,B-c*c,1-A,1-B):
        u,v=S.cancel(r.subs(a,(lo+x*hi)/(1+x))).as_numer_denom()
        for expr in (u,v):
            test(all(t>0 for t in S.Poly(expr,x).all_coeffs()),'disk interval')
        test(r.subs(a,hi)>0,'right endpoint')
    p,q=S.cancel(residuals[3].subs(sol)).as_numer_denom()
    test(S.Poly(q,a).count_roots(lo,hi)==0 and p.subs(a,lo)*p.subs(a,hi)<0,'IVT')
    test(S.Poly(p,a).count_roots(lo,hi)==1,'root count')
    T=S.Matrix(5,5,lambda i,j:551 if i==j else -2*4**abs(i-j))
    v=S.Matrix([100,26,9,26,100])
    val=(v.T*T*v)[0]
    test(val==-10769,'lower')
    # Harmonic rounding in the disk of the individual v=4u^2.
    b,e=Q(5,8),Q(-3,4)
    gap=b-e
    t=(x-e)/gap
    H=S.Poly((x-b)**2*(x-e)**2,x)
    F=S.Poly(t**2*(3-2*t),x)
    def integrate(poly,seq):
        return sum(poly.nth(i)*v for i,v in enumerate(seq))
    moments=[552,-8,260,-38,127]
    totalH,totalF=integrate(H,moments),integrate(F,moments)
    test(296<totalF-6*totalH<totalF+6*totalH<297,'integer window')
    diameter=[1,0,(1-z)/2,0,(3-4*z+z*z)/8]
    hd,fd=map(lambda poly:integrate(poly,diameter).expand(),(H,F))
    test(S.expand(hd-(z-S.Rational(5,32))**2/8)>0,'diameter constant')
    test(S.expand(hd-(z-S.Rational(5,32))**2/8)>S.Rational(1,8),'diameter lower')
    test(S.degree(fd,z)==1 and 1/Q(4)<fd.subs(z,0)<fd.subs(z,1)<Q(3,4),'diameter range')
    # On the left cap F/H=(3-2t)/(gap^4 (1-t)^2).
    # On the right cap (1-F)/H=(1+2t)/(gap^4 t^2).
    test(3-2*(1-e)/gap>=0 and 1+2*(-1-e)/gap>=0,'nonnegative')
    test(3-2*(-1-e)/gap<6*gap**2*b**2 and 1+2*(1-e)/gap<6*gap**2*e**2,'arc bounds')
    cert['P2']={'D_range':[555,562],'rounding':[str(totalF),str(totalH)],'dual551':int(val),'root_polynomial':str(p),
        'a_interval':[str(lo),str(hi)],'c':str(c),'L':str(A),'R':str(B),'multiplicities':[m,l]}

def trifference():
    # r <= 1/2 + (1/6)*3^(-(M-3)), M>=3
    u=S.symbols('u')
    test(S.expand((1+S.Rational(1,2)+u)/3-S.Rational(1,2)-u/3)==0,'induction')
    test(Q(2,3)**2<Q(1,2),'far case')
    test(Q(1,3)+Q(4,9)/2==Q(5,9),'one neighbor')
    test(2*(1+Q(5,9))==Q(28,9)<Q(10,3),'constant')
    # Enumerate by adding words whose new triples all pass.
    counts=[]
    for n in range(1,4):
        words=list(product(range(3),repeat=n))
        def visit(C,candidates):
            total=1
            for x in C:
                ds=[sum(a!=b for a,b in zip(x,y)) for y in C if y!=x]
                test(sum(Q(1,2**d) for d in ds)<=1,'box')
                if len(C)>=3:
                    test(sum(Q(1,3**d) for d in ds)<=Q(1,2)+Q(1,6*3**(len(C)-3)),'row recursion')
            for i,y in enumerate(candidates):
                nxt=[w for w in candidates[i+1:] if all(any(len(set(t))==3 for t in zip(x,y,w)) for x in C)]
                total+=visit(C+[y],nxt)
            return total
        counts.append(visit([],words)-1)
    cert['P4']={'nonempty_codes_by_length':counts,'row_limit_bound':'1/2','moment_limit_bound':3}

def V(N,m,s,mod):
    return sum(pow(-4,N-i,mod)*comb(N,i)*comb(2*i,i)*comb(N*m+s*i,s*i)
               for i in range(N+1))%mod

def arithmetic():
    digits={}
    for p in (3,5,7,11):
        table=[]
        for s in range(3,p+1):
            # Independent identity w_j = 4*(-1)^j binom((p-1)/2,j)/j mod p.
            r=sum(4*(-1)**(j+1)*comb((p-1)//2,j)*pow(j,-1,p)
                  for j in range((p+s-1)//s,(p+1)//2))%p
            for h in (1,2,3):
                m=p**h-1
                test((V(p,m,s,p*p)-V(1,m,s,p*p))%(p*p)==r*p,'wall')
            table.append(r)
        digits[p]=table
    test(list(digits.values())==[[1],[3,3,1],[6,0,0,0,5],[9,4,4,6,6,6,6,6,4]],'digits')
    lifts={}
    for s,p in [(7,557),(6,1031)]:
        test(S.isprime(p),'prime')
        residue=(V(p,1,s,p**3)-V(1,1,s,p**3))%p**3
        test(residue%p**2==0 and residue!=0,'lift')
        lifts[f'{s},{p}']=residue//p**2
    cert['P5']={'wall':digits,'Delta_over_p2_mod_p':lifts}

def geometry():
    H,t,s=S.symbols('H t s',positive=True)
    b=(1-t)/(2*(1+H*t*t))
    test(S.cancel((1-3*b)*2*(1+H*t*t)-(2*H*t*t+3*t-1))==0,'isotropy')
    test(S.cancel(1/b-2-2*t*(1+H*t)/(1-t))==0,'transverse')
    test(S.cancel(1/(1-2*b)-2-(1-2*t-H*t*t)/(t+H*t*t))==0,'axial')
    # Fourth derivative along a minimal coordinate after rescaling distance to 1.
    x=S.symbols('x')
    f=sum((1+2*j*x/S.sqrt(s)+x*x)**(1-s/2) for j in [-1,1])/2
    test(S.simplify(S.diff(f,x,2).subs(x,0))==0,'flat')
    quartic=S.factor(S.diff(f,x,4).subs(x,0))
    test(S.cancel(quartic+2*(s-2)*(s+4)*(s-1)/s)==0,'quartic')
    cert['P6']={'pyramid':'2 H t^2+3 t-1','disphenoid_alpha':['2/H-1','H'],'flat_D4':str(quartic)}

def graph_types(n):
    # All labelled trees by Prüfer sequences. Equal rooted encodings give
    # an explicit isomorphism by matching the child subtrees recursively.
    classes={}
    for seq in product(range(n),repeat=n-2):
        adj=[[] for _ in range(n)]
        order=[1+seq.count(i) for i in range(n)]
        for j in seq:
            i=order.index(1)
            order[i]-=1
            order[j]-=1
            adj[i].append(j)
            adj[j].append(i)
        a,b=[i for i in range(n) if order[i]]
        adj[a].append(b)
        adj[b].append(a)
        def shape(k,p):return '('+''.join(sorted(shape(i,k) for i in adj[k] if i!=p))+')'
        classes.setdefault(min(shape(i,-1) for i in range(n)),[(i,j) for i in range(n) for j in adj[i] if i<j])
    return list(classes.values())

def forward(adj,bits):
    full=len(adj)-1
    image=[0]*(full+1)
    for i,t in enumerate(bits):
        size=1<<i
        image[size:size*2]=[z|t for z in image[:size]]
    seen={full}
    todo=[(full,0)]
    for x,k in todo:
        for y in adj[x]+[image[x]]:
            if y not in seen:
                if y&(y-1)==0:return k+1
                todo.append((y,k+1))
                seen.add(y)
    raise ArithmeticError('no reset')

def transitions(n,E):
    masks=[(1<<i)|(1<<j) for i,j in E]
    return [[s^m for m in masks if (s&m).bit_count()==1] for s in range(1<<n)]

def exhaust():
    from itertools import permutations
    from math import factorial
    n=7
    trees=graph_types(n)
    test(len(trees)==11,'tree count')
    # Partitions of the domain as disjoint bit masks.
    partitions=[()]
    for i in range(n):
        bit=1<<i
        partitions=[t for P in partitions for t in
            [P+(bit,)]+[P[:j]+(x+bit,)+P[j+1:] for j,x in enumerate(P)]]
    full=(1<<n)-1
    masks=range(1,full)
    parts={k:[x for x in masks if x.bit_count()==k] for k in range(1,n)}
    images={x:[[y for y in parts[i] if y|x==x] for i in range(2,x.bit_count()+1)] for x in masks}
    direct=easy=0
    returning=0
    j,z=S.symbols('j z',integer=True)
    test(S.expand(1+S.summation(j+2,(j,1,z-2))-z*(z+1)/2+2)==0,'routing sum')
    worst=0
    for E in trees:
        adj=transitions(n,E)
        # Multi-source layer expansion from all sets containing a collision.
        for partition in partitions:
            k=len(partition)
            if k==n:continue
            idx=[next(j for j,p in enumerate(partition) if p>>i&1) for i in range(n)]
            steps=[0]*(full+1)
            layer={s for s in masks if any((s&p).bit_count()>1 for p in partition)}
            for s in layer:steps[s]=1
            cost=1
            while layer:
                cost+=1
                layer={y for x in layer for y in adj[x] if steps[y]==0}
                for y in layer:steps[y]=cost
            test(all(steps[x] for x in masks if x.bit_count()>1),'routing')
            if k==n-1:
                pair=next(b for b in partition if b.bit_count()==2)
                for mask in masks:
                    if mask.bit_count()>=2 and mask&pair:
                        test(steps[mask]<=n-mask.bit_count()+2,'returning pair')
                        returning+=(mask&pair).bit_count()
            for R in parts[k]:
                if 1+sum(max(map(steps.__getitem__,group)) for group in images[R])<=26:
                    easy+=factorial(k)
                else:
                    for perm in permutations([1<<i for i in range(n) if R>>i&1]):
                        direct+=1
                        worst=max(worst,forward(adj,[perm[j] for j in idx]))
    test(easy+direct==11*(7**7-factorial(7)) and worst<=26,'all singular')
    rt=forward(transitions(n,[(i,i+1) for i in range(n-1)]),[2,2,4,8,16,32,64])
    test(rt==26,'sharp')
    cert['P3']=dict(tree_types=11,returning_checks=returning,by_bound=easy,by_search=direct,maximum=rt)

def two_wells(d,details):
    # Reflection reduces the gradient to the axial equation. Bracket its
    # sign directly by squaring, then bound both Hessian eigenvalues.
    test(d==[9,4,1,0,1,0,7,10**7,-1,0,1,0,-9,10**8,0,1,0,-1,0,0],'unexpected sites')
    test(details['minima']==len(details['centers'])==2,'two centers')
    intervals=[]
    for x0,y0 in details['centers']:
        test(Q(x0)==0,'axis')
        y=Q(y0)
        l,h=y-Q(1,2**60),y+Q(1,2**60)
        def sign(t):
            p=Q(10**7)/(7-t)**10-Q(10**8)/(9+t)**10
            test(t*p>0,'squared sign')
            return t*(p**2*(1+t*t)**11-4*t*t)
        test(sign(l)<0<sign(h),'bracket')
        u,v=sorted([l*l,h*h])
        # side contribution horizontal 2(10-y²)/(1+y²)^(13/2)
        # and axial 2(10y²-1)/(1+y²)^(13/2).
        loss=Q(10**7)/(7-h)**11+Q(10**8)/(9+l)**11
        test(u>Q(1,10) and v<10 and 4*(10-v)**2>loss**2*(1+v)**13,'Hessian')
        intervals.append((l,h))
    intervals.sort()
    test(intervals[0][1]<0<intervals[1][0],'disjoint')
    cert['P1']={'two_only_certified':[[str(a),str(b)] for a,b in intervals]}

def replay():
    doc=json.loads((ROOT/'STAGE2_ORACLE_VERDICTS.json').read_text())
    raw={}
    for src in ['stage1','fill']:
        for line in (ROOT/(src+'_results.jsonl')).read_text().splitlines():
            if line.strip():
                r=json.loads(line)
                raw[r['custom_id']]=r['result']['message']
    done=[]
    for r in doc['verdicts']:
        if r['verdict']=='FAIL':continue
        cid=r['id']
        message=raw[r.get('source',cid)]
        obj=json.loads(''.join(item['text'] for item in message['content'] if item['type']=='text'))
        test(obj['data']==r['data'] and obj['kind']==r['kind'],'source')
        d=list(map(Q,obj['data']))
        k=obj['kind']
        if k=='sites':
            two_wells(d,r['details'])
        elif k=='dual':
            n,*v=d
            value=n*sum(x*x for x in v)-sum(4**(i+1)*sum(x*y for x,y in zip(v,v[i:])) for i in range(1,5))
            test(n<=551 and value==r['details']['quadratic']<=0,'dual')
        elif k=='tree':
            test(all(t.denominator==1 for t in d),'labels')
            E=list(zip(map(int,d[:12:2]),map(int,d[1:12:2])))
            test(forward(transitions(7,E),[1<<int(x) for x in d[12:]])==r['details']['rt'],'word')
        elif k=='row':
            test(d==[1,Q(4,9),Q(5,9),Q(28,9),Q(1,9),0],'majorant')
        elif k=='wall':
            test(d[1:]==cert['P5']['wall'][int(d[0])],'wall data')
        elif k=='lift':
            s,p=map(int,d)
            test(S.isprime(p) and (V(p,1,s,p*p)-V(1,1,s,p*p))%(p*p)==0,'base lift')
        elif k=='pyramid':
            a,b,c,H,t,u,critical=d
            test([a,b,c]==[2,3,-1] and 3*(1-t)==2*(1+H*t*t) and H>0 and 0<t<1,'pyramid point')
            test(critical==max(2*u*(1+H*u)/(1-u),(1-2*u-H*u*u)/(u+H*u*u)),'pyramid eigenvalues')
        elif k=='disphenoid':
            H,a,b,c,alpha=d
            test((2+H)*a==1 and b==a and c==1-2*a and alpha==max(H,2/H-1),'axial scale')
        elif k=='disk':
            m,n,*co=d
            test(n==len(co)==4 and m>0 and int(m)==m,'quartic')
            z=S.Symbol('z')
            f=1+sum(S.Rational(a)*z**i for i,a in enumerate(co,1))
            test(S.series(f**int(m)*(1-4*z),z,0,5).removeO().expand()==1,'disk moments')
            # Schur-Cohn by Hurwitz determinants after Cayley transformation.
            g=S.Poly(S.cancel((1+z)**4*f.subs(z,(1-z)/(1+z))),z)
            A=g.all_coeffs()
            test(len(A)==5 and all(a>0 for a in A),'Cayley')
            test(A[1]*A[2]*A[3]>A[0]*A[3]**2+A[1]**2*A[4],'Hurwitz')
        else: raise ArithmeticError(k)
        done.append(cid)
    test(set(doc['selected'])<=set(done) and len(doc['selected'])<=12,'survivor gate')
    cert['replayed']=done
    cert['selected']=doc['selected']

def simplex():
    # Taylor algebra for a power mean along a barycentric segment.
    # Y is the centered logarithmic slope of each linear coordinate.
    r,m,V,B,C=S.symbols('r m V B C')
    moments=[1,m,m*m+V,m**3+3*m*V+B,m**4+6*m*m*V+4*m*B+C]
    y=S.symbols('y')
    def falling(a,k):
        return S.prod(a-i for i in range(k))/S.factorial(k)
    coefficients=[falling(r,i)*moments[i] for i in range(1,5)]
    a,b,c,d=coefficients
    fourth=24*(d/r+falling(1/r,2)*(2*a*c+b*b)+falling(1/r,3)*3*a*a*b+falling(1/r,4)*a**4)
    rhs=(12*V*(m+(2-r)*B/(3*V))**2+(1+r)*(3-2*r)*V**2+
         (2-r)*(3-r)*(C-V**2-B**2/V)+(1+r)*(2-r)*B**2/(3*V))
    test(S.cancel(fourth-(r-1)*rhs)==0,'power mean fourth derivative')
    test(S.cancel(2*(b/r+falling(1/r,2)*a*a)-(r-1)*V)==0,'power mean second derivative')
    t,H,s=S.symbols('t H s')
    D=1+H*t*t
    z=(t+H*t*t)/D
    test(S.cancel(1/t-(s-1)/(1-t)-s*H*t/D-(1-s*z)/(t*(1-t)))==0,'axis monotonicity')
    test(S.cancel(z-H*t*t/D-t/D)==0,'vertical cubic')
    # Opposite squared lengths of a disphenoid in the isotropic Gram relation.
    x1,x2,x3,x4,K=S.symbols('x1 x2 x3 x4 K')
    def length(a,b):return a+b+K*a*b
    test(S.expand(length(x1,x2)-length(x3,x4)+length(x1,x3)-length(x2,x4)
                 -(x1-x4)*(2+K*(x2+x3)))==0,'equal radii')
    cert['P6']['power_mean']='second and fourth derivative identities, 0<r<1'
    cert['P6']['isotropic_radii']='opposite edge elimination'

class I:
    """Closed rational intervals with directed square root enclosure."""
    def __init__(self,x,y=None):
        self.a=Q(x)
        self.b=Q(y) if y is not None else self.a
        test(self.a<=self.b,'interval orientation')
    def __add__(self,y):
        if not isinstance(y,I):y=I(y)
        return I(self.a+y.a,self.b+y.b)
    __radd__=__add__
    def __neg__(self):return I(-self.b,-self.a)
    def __sub__(self,y):return self+-y
    def __rsub__(self,y):return -self+y
    def __mul__(self,y):
        if not isinstance(y,I):y=I(y)
        v=[x*z for x in (self.a,self.b) for z in (y.a,y.b)]
        return I(min(v),max(v))
    __rmul__=__mul__
    def inverse(self):
        test(self.a>0,'positive denominator')
        return I(1/self.b,1/self.a)
    def root(self):
        from math import isqrt
        scale=10**35
        return I(Q(isqrt(int(self.a*scale**2)),scale),Q(isqrt(int(self.b*scale**2))+1,scale))
    def mid(self):return (self.a+self.b)/2
    def mag(self):return max(abs(self.a),abs(self.b))

def pentagons():
    examples=[
        (1,[(111,0,4),(145,169,1),(0,213,3),(-145,169,1),(-111,0,4)],
         [('0','93.511641827'),('94.016006455','127.907865993'),('-94.016006455','127.907865993')]),
        (2,[(63,0,6),(64,117,1),(0,124,2),(-64,117,1),(-63,0,6)],
         [('0','64.473105092'),('36.215825935','74.022495069'),('-36.215825935','74.022495069')])]
    records=[]
    for alpha,P,points in examples:
        def evaluate(X,Y):
            A,B,D,g,h=[I(0) for _ in range(5)]
            for x,y,q in P:
                u,v=x-X,y-Y
                R=u*u+v*v
                inv=R.inverse()
                f=q*inv*(R.root().inverse() if alpha==1 else inv)
                k=(alpha+2)*f*inv
                A+=k*u*u-f
                B+=k*u*v
                D+=k*v*v-f
                g+=f*u
                h+=f*v
            return A,B,D,g,h
        bounds=[]
        radius=Q(1,10**6)
        delta=I(-radius,radius)
        for x0,y0 in points:
            x,y=I(x0),I(y0)
            for i,(a,b,q) in enumerate(P):
                c,d,_=P[(i+1)%5]
                test(q>0 and all((c-a)*(v-b)>(d-b)*(u-a) for u,v,_ in P if (u,v) not in [(a,b),(c,d)]),'convex')
                test(((c-a)*(y+delta-b)-(d-b)*(x+delta-a)).a>0,'interior')
            a,b,d,g,h=evaluate(x,y)
            A,B,D,_,_=evaluate(x+delta,y+delta)
            det=A*D-B*B
            test(A.a>0 and det.a>0,'positive Hessian')
            a,b,d=a.mid(),b.mid(),d.mid()
            k=a*d-b*b
            e,f,j=d/k,-b/k,a/k
            sx=-(e*g+f*h)+(1-e*A-f*B)*delta-(e*B+f*D)*delta
            sy=-(f*g+j*h)-(f*A+j*B)*delta+(1-f*B-j*D)*delta
            test(max(sx.mag(),sy.mag())<radius/100,'strict Krawczyk inclusion')
            bounds.append(dict(center=[x0,y0],det_lower_scaled=int(det.a*10**20),
                krawczyk_upper_scaled=1+int(max(sx.mag(),sy.mag())*10**12)))
        test(all(abs(Q(a[0])-Q(b[0]))>2*radius for a,b in combinations(points,2)),'disjoint')
        records.append(dict(alpha=alpha,sites=P,boxes=bounds,radius=str(radius),
                            determinant_scale=10**20,krawczyk_scale=10**12))
    cert['P1']['pentagons']=records

def main():
    tao()
    exhaust()
    trifference()
    arithmetic()
    geometry()
    simplex()
    replay()
    pentagons()
    test(cert['P4']['nonempty_codes_by_length']==[7,102,4770],'code census')
    cert['status']='PASS'
    cert['scope']='Exact objects and proof identities. No certification of free-form prose.'
    cert['sources']={name:hashlib.sha256((ROOT/name).read_bytes()).hexdigest() for name in
                     ('stage1_results.jsonl','fill_results.jsonl','STAGE2_ORACLE_VERDICTS.json','stage3_requests.json','stage3_results.jsonl')}
    requests=json.loads((ROOT/'stage3_requests.json').read_text())
    test(sorted(x['custom_id'] for x in requests)==sorted('S3-'+cid for cid in cert['selected']),'gate')
    raw=(json.dumps(cert,sort_keys=True,indent=1)+'\n').encode()
    path=ROOT/'PILOT2_SURVIVORS_CERT.json'
    path.write_bytes(raw)
    print('PASS',len(cert['replayed']),'survivors',hashlib.sha256(raw).hexdigest())

if __name__=='__main__':main()
