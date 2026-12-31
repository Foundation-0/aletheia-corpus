#!/usr/bin/env python3
"""ASTRA-95 batch 5. Run alongside the ten original ASTRA workspaces."""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, permutations, product
from math import comb as C, factorial, isqrt
from pathlib import Path
import json
import re

HERE = Path(__file__).resolve().parent
P = HERE.parent


def need(test, why):
    if not test:
        raise ValueError(why)


def bad(x):
    raise ValueError(x)


def unique(pairs):
    data = dict(pairs)
    need(len(data) == len(pairs), 'duplicate key')
    return data


def read(path):
    return json.loads(path.read_bytes(), object_pairs_hook=unique,
                      parse_float=bad, parse_constant=bad)


def folder(i):
    d, = P.glob(f'astra{i}_*')
    return d


def docs(i, pattern='*'):
    for path in sorted((folder(i) / 'certificates').glob(pattern+'.json')):
        yield read(path)


def psd(a):
    """Exact symmetric elimination, skipping only a completely null row."""
    n = len(a)
    need(all(len(r) == n for r in a) and a == list(map(list, zip(*a))), 'symmetry')
    b = [list(map(Q, row)) for row in a]
    rank = 0
    for i, row in enumerate(b):
        p = row[i]
        need(p >= 0 and (p or not any(row[i:])), 'negative principal minor')
        if p:
            rank += 1
            for j in range(i+1, n):
                if row[j]:
                    q = row[j]/p
                    for k in range(j, n):
                        b[j][k] -= q*row[k]
    return rank


def detection(o, K, improved, save=None):
    # Shell-by-shell debits directly from the even and odd formulas.
    n = o['theorem']['n']
    N = n-1
    h = Q(2**(n-2), K)
    g = 2*(N-1)
    b = 3*N*n*h*h-(3*N*N+15*N-4)*h+8*N
    z = {k: Q(*val) for k, val in o['dual'].items()}
    need(1 <= h <= Q(6,5) and z['spin'] == g, 'shadow')
    B, E = z['edge'], z['energy']
    need(B > 0 and E > 0, 'costs')
    psi = [0]+[4*(i-2)*(N-i) if i%2 == 0 else 2*(3*N-2-2*i)*(n-i)
               for i in range(1, n+1)]
    psi[1] -= (3*N-4)*h+N*(3*h-2)+(B+E)*(2*h-1)
    for i in range(1,n):
        f = 4*i-2*N if i%2 else 4*(N-i)
        a = z['price'+str(i)]
        need(E >= f and a >= 0 and a*(E-f if i%2 else B) >= f*f, 'shell Gram')
        psi[i if i%2 else i+1] -= a*(n-i if i%2 else i+1)
    need(min(psi) >= 0, 'odd residual')
    if o['method'] == 'shell':
        return -b
    c, t = N-2, (N-1)*h-N
    A = (t-b/8)/c
    v,w,p,r,l,L = (z[k] for k in ('cubic','quartic','p','r','lambda','tangent'))
    need(b > 0 and t > 0 and p >= r and min(v,w,r,l)>0 and 2*g>=8, 'moment signs')
    for i in range(1,n+1):
        if i == 2:
            continue
        a = n-i-(i%2==0)-(h if i == 1 else 0)
        if improved and i==1 and psi[i]:
            z["odd"] = max(z["odd"], Q(a*a,psi[i]))
        need(0 <= 8*a <= psi[i] and a*a <= z['odd' if i%2 else 'even']*psi[i], ('rate',n,K,i,a,psi[i]))
    need(psi[4] == 8*(N-4), 'fourth weight')
    u = Q(isqrt((A*10**24)//1), 10**12) if improved and A>0 else z['root']
    if not 0 < u*u <= A or u <= 0:
        return Q(-1)
    cubic = 8-Q(23,2*n)
    quartic = 6-Q(12,n)
    I = 1-(cubic*t/c+v*v)/(2*v)-w/2
    s = quartic/(2*w*psi[4])-cubic/(16*c*v)
    M = 2*c*u+2*p*L-2*(p+r)*h-h/(l*g)
    bound = max(z['even']/p+M*s,z['odd']/r)
    mu = bound if improved else z['budget']
    if not (s>=0 and c*(I-s*b)>t and M>0 and mu>=bound and mu>l):
        return Q(-1)
    if save is not None:
        z.update(root=u,budget=mu)
        save.update(z)
    Dsq = 16 if improved else 25
    return M*I-2*t*u+p*(A-L*L)-mu*b-Dsq*((p-r)*h)**2/((mu-l)*g)


def quantum():
    # 2 sqrt(8(1-z) * 4z/3) <= 1-z + 32z/3
    for z in (0,1):
        need(1+15*(1-z)+12*z <= 16, 'affine HS bound')
    results = []
    for o in docs(37,'detect*'):
        K = o['theorem']['K']
        need(detection(o,K,False) == Q(*o['gap']) > 0, 'old moment gap')
        target = K
        if o['method']=='moment':
            while detection(o,target-1,True)>0:
                target -= 1
            need(detection(o,target,True)>0,'new gap')
        results.append(target-1)
    need(results==[108,449,1835,7453,30159,121735,490504,1973810,7934894], 'new ceilings')
    for row in read(HERE/'replay'/'quantum_refinements.json'):
        n,K=row['n'],row['K']
        o,=docs(37,'detect'+str(n))
        z={}
        gap=detection(o,K,True,z)
        need(z=={k:Q(v) for k,v in row['dual'].items()} and
             gap==Q(row['gap'])>0 and K==results[(n-9)//2]+1, 'new quantum witness')
    print('37  dimension ceilings in order', results)


def classical():
    best = {}
    witnesses = blocks = gains = 0
    for o in docs(53):
        s = o['statement']
        q,n,d,w = key = tuple(s['params'])
        upper = s['upper']
        best[key] = min(best.get(key, upper), upper)
        gains += upper < int(Q(s['lp']))
        need(upper == int(Q(s['bound'])) and min(map(Q,o['slacks'].values())) >= 0, 'slack')
        for m in o['matrices'].values():
            psd(m)
            blocks += 1
        # Johnson eigenvalues by picking one of each of k signed pairs.
        def eigen(k,i):
            if w:
                return sum((-1)**j*C(k,j)*C(w-k,i-j)*C(n-w-k,i-j)
                           for j in range(min(i,k)+1))
            return sum((-1)**j*C(k,j)*C(n-k,i-j)*(q-1)**(i-j)
                       for j in range(min(i,k)+1))
        m = w or n
        idx = [0]+list(range(d//2 if w else d,m+1))
        x,y = [Q(1),*map(Q,o['lp_primal'])],[Q(1),*map(Q,o['lp_dual'])]
        E = [[eigen(k,i) for i in idx] for k in range(m+1)]
        need(len(y)==len(E) and len(x)==len(idx) and min(x+y)>=0,'LP signs')
        val = [sum(a*b for a,b in zip(x,row)) for row in E]
        need(min(val)>=0 and val[0]==sum(y)==Q(s['lp']), 'paired objectives')
        need(all(sum(a*b for a,b in zip(y,col))<=0 for col in list(zip(*E))[1:]),'dual')
        if s['level']=='odd':
            need((q,n,d,w,upper)==(2,17,6,0,340) and any(t.startswith('O.') for t in o['cuts']),
                 'odd subcode')
        if o['words']:
            witnesses += 1
            points = []
            for word in o['words']:
                need(len(word)==n and all(0<=int(t)<q for t in word)
                     and (not w or word.count('1')==w),'word')
                points.append(sum(1<<(q*i+int(t)) for i,t in enumerate(word)))
            need(len(points)==upper and all((u^v).bit_count()>=2*d
                                               for u,v in combinations(points,2)), 'packing')
    need((len(best),witnesses,blocks,gains)==(71,20,4828,75),'portfolio')
    need(best[2,18,6,0]==682 and 2*best[2,17,6,0]==680, 'coordinate fibers')
    print('53  101 LP optima, 4828 PSD, 20 codes; A(18,6) <= 680 by shortening')


def fh():
    d = folder(63)
    w = read(d/'witnesses.json')
    I = [1,1]
    for j in range(2,34):
        I.append(sum(factorial(j)//(factorial(j-2*a)*2**a*factorial(a))
                     for a in range(j//2+1)))
        need(I[j]==I[j-1]+(j-1)*I[j-2], 'telephone recurrence')
    need(I[14] == 2390480 > 8**7 and I[14]**2==5714394630400 and
         all(I[2*m]<=8**m for m in range(7)) and
         all(I[m]<=4**m for m in range(32)) and all(I[m]>4**m for m in (32,33)), 'cutoffs')
    need(sum(len(z) for z in w['degree_cases'].values())==41, 'degree cases')
    for label,panel in w['panels'].items():
        if re.fullmatch('C[4-8]',label):
            m = int(label[1])
            need(Counter(sum(panel['h'],[]))==Counter({i:2 for i in range(m)}) and
                 panel['group']==[2*m,1], 'cycle degrees')
        t = panel['copies']
        for a,row in enumerate(panel['ratios'],1):
            q = Q(a,4)**(len(panel['h'])//t)
            for j,b in enumerate(row,1):
                need(Q(b)==sum(C(t+2*j,i)*q**(2*j-i)*(1-q)**i for i in range(j+1)), 'panel')
    # Verify each common intersection for the actual seven-point host and the substitute.
    def pairs(vec):
        name,host,masks = vec
        e = list(zip(host[::2],host[1::2]))
        need(name=='0123' and len(masks)==len(set(masks)), 'two matching')
        for a,b in product(masks,repeat=2):
            left = [edge for i,edge in enumerate(e) if not ((a|b)>>i)&1]
            need(any(len(set(u+v))==4 for u,v in combinations(left,2)), 'matching in common')
        return len(set(host)),Q(len(masks),2**len(e)),len(masks)**2
    need(pairs(w['extras']['seven'])==(7,Q(17,64),289), 'seven')
    w['extras']['seven']=['0123','01234567',[0,1,2,4,8]]
    need(pairs(w['extras']['seven'])==(8,Q(5,16),25), 'replacement')
    w['panels']['C4']=w['panels']['C5']
    t=w['long']
    t['AAA'],t['EEEEE']=t['EEEEE'],t['AAA']
    need(len(t['AAA'][0])==5 and len(t['EEEEE'][0])==6 and
         w['panels']['C4']['group']==[10,1], 'wrong labels')
    # Recorded full-CLI experiment is distinct from this independent check.
    root=HERE/'replay'/'fh'
    need(w==read(root/'witnesses.json') and (root/'survey.json').read_bytes()==
         (d/'survey.json').read_bytes(), 'fixture')
    ship=(d/'FH3644_SHIP_RECEIPT.md').read_text()
    for name in ('verify_fh3644.py','independent_recheck.py'):
        need(sha256((d/name).read_bytes()).hexdigest() in ship, 'PR 517 digest')
        need((root/(name+'.status')).read_text().strip()=='0' and
             (root/(name+'.err')).stat().st_size==0 and
             '3278' in (root/(name+'.out')).read_text(), 'adversarial receipt')
    # Petersen = Kneser(5,2). Exhibit a 6-cycle avoiding one fixed edge.
    V=list(combinations(range(5),2))
    E={p for p in combinations(range(10),2) if set(V[p[0]]).isdisjoint(V[p[1]])}
    def cycle(c):
        return {tuple(sorted(x)) for x in zip(c,c[1:]+c[:1])}
    need(not any(cycle(c)<=E for c in permutations(range(10),4)), 'no square')
    c=next(c for c in permutations(range(10),6) if cycle(c)<=E-{min(E)})
    need(cycle(c[:4])^cycle((c[0],*c[3:]))==cycle(c), 'four-cycle span')
    print('63  I14=2390480; mislabeled full-run mutant 3278 vs 3542; Petersen C6',c)


def flags():
    o,=docs(35,'G3')
    def bit(a,b):
        i,j=sorted((a,b))
        return j*(j-1)//2+i
    def win(x,i,j):
        return ((x>>bit(i,j))&1)^(i>j)
    def mask(g):
        return sum(1<<bit(i,j) for i,j in g['edges'] if i<j)
    def induced(x,p):
        return sum(win(x,a,b)<<bit(i,j) for j,b in enumerate(p) for i,a in enumerate(p[:j]))
    tables={}
    for block in o['blocks']:
        t=block['type']['n']
        r=mask(block['type'])
        m=(7+t)//2
        h=C(t,2)
        lookup={}
        for x in range(r,1<<C(m,2),1<<h):
            if x not in lookup:
                idx=len(set(lookup.values()))
                for p in permutations(range(t,m)):
                    lookup[induced(x,tuple(range(t))+p)]=idx
        matrix=block['Q']
        need(len(matrix)==len(set(lookup.values())), 'flag basis')
        psd(matrix)
        if t==1:
            v=[0]*len(matrix)
            for x,j in lookup.items():
                v[j]=3 if sum(win(x,0,i) for i in (1,2,3)) in (0,3) else -1
            psd([[1000*z-o['D']*v[i]*v[j] for j,z in enumerate(row)]
                 for i,row in enumerate(matrix)])
        tables[t,r]=lookup,matrix
    # Precompute the 5040 signed bit permutations in three chunks.
    perms=[]
    for p in permutations(range(7)):
        flips=induced(0,p)
        bitmaps=[0]*21
        for j,b in enumerate(p):
            for i,a in enumerate(p[:j]):
                bitmaps[bit(a,b)]=1<<bit(i,j)
        parts=[]
        for k in range(0,21,7):
            tab=[flips if not k else 0]
            for y in bitmaps[k:k+7]:
                tab.extend([a^y for a in tab])
            parts.append(tab)
        perms.append(parts)
    target=mask(o['H'][0])
    hits=zero=0
    ratio=[]
    seen=bytearray(1<<21)
    circular=Counter(sum((sign[i]==sign[j])<<bit(i,j) for i,j in combinations(range(7),2))
                     for sign in product(range(2),repeat=7))
    # For each t, tabulate the ordered two-flag score by masking away cross edges.
    grid=[]
    for t in (1,3,5):
        m=(7+t)//2
        h=C(t,2)
        ids=tuple(range(t))+tuple(range(m,7))
        positions=[bit(i,j) for j in ids[t:] for i in ids if i<j]
        right=[sum(((x>>j)&1)<<e for j,e in enumerate(positions))
               for x in range(1<<len(positions))]
        values={}
        cmask=(1<<C(m,2))-1
        for (u,r),(indices,M) in tables.items():
            if t==u:
                for x,i in indices.items():
                    for y,j in indices.items():
                        values[x|right[y>>h]]=M[i][j]
        grid.append((cmask|right[-1],values))
    (ma,A),(mb,B),(mc,D)=grid
    for x,aut,slack in o['models']:
        orbit=[a[x&127]^b[(x>>7)&127]^c[x>>14] for a,b,c in perms]
        need(min(orbit)==x and not seen[x] and len(set(orbit))*aut==5040, 'model orbit')
        score=0
        for y in orbit:
            seen[y]=1
            score+=A[y&ma]+B.get(y&mb,0)+D.get(y&mc,0)
        if target in orbit:
            score+=5040*o['D']
            hits=sum(circular[y] for y in set(orbit))
        scale=64*5040*o['D']
        need(slack==7*5040*o['D']-64*score>=0, 'G3 score')
        count=sum(sorted(sum(win(x,i,j) for j in S if i!=j) for i in S)
                  in ([0,2,2,2],[1,1,1,3]) for S in combinations(range(7),4))
        need((count==0)==(slack==0),'tight')
        if count:
            ratio.append(Q(35*slack,scale*count))
        else:
            zero+=1
    need(min(ratio)==Q(66534694309,829440000000), 'diamond penalty')
    need(all(seen) and hits==14 and zero==10 and min(ratio)>Q(1,125), 'stability')
    print('35  G3 14/128, tight 10; diamond coefficient',min(ratio))


def small_rank(k,L,G,A,H,limit,P1,R):
    # Both polygons given as supporting lines. Split at ALL intersections.
    t=k+2
    c=C(k+1,2)-1
    U=L-t
    lines=P1+R+[(Q(0),Q(U))]
    def val(ls,q):
        return max(a*q+b for a,b in ls)
    def obj(q,j):
        p,r=val(P1,q),val(R,q)
        y=(p,U,min(U,max(p,r)))[j]
        return (L*G+(c*k-A*L)*q-H*q*q+(L-G-c)*y+
                max(0,r-y)*(y+q-(k+1)*c))
    cuts={Q(0),limit}
    for (a,b),(u,v) in combinations(lines,2):
        if a!=u and 0<(q:=(v-b)/(a-u))<limit:
            cuts.add(q)
    # A quadratic with three positive Bernstein coefficients is positive.
    def positive(a,b,j,depth):
        mid=(a+b)/2
        x,y,z=obj(a,j),obj(mid,j),obj(b,j)
        need(min(x,y,z)>0 and depth>=0,'small rank minimum')
        if 4*y<=x+z:
            positive(a,mid,j,depth-1)
            positive(mid,b,j,depth-1)
    knots=sorted(cuts)
    for a,b in zip(knots,knots[1:]):
        for j in range(3):
            positive(a,b,j,20)


def hr():
    obj=read(folder(57)/'claims.json')
    need(len(obj['rank_rows'])==594,'rank count')
    for k,record in enumerate(obj['rank_rows'],5):
        b,t,n=k+1,k+2,2*k+3
        L,U=C(n-2,k-1),C(n-2,k-1)-t
        eig=lambda i: Q(C(k,i),C(n-k,i))
        A=Q(k,n)*(1+eig(1))/(eig(1)-eig(3))
        H=k-Q(k*k,n)-(A-Q(k,n))*Q(n-k,n-1)
        need(A==Q(b*t,6*k) and H>0, 'spectrum')
        choose=[C(b,i) for i in range(b+1)]
        i=1
        cost=count=0
        y=1
        for j in range(b):
            while count+(mass:=choose[i-1]*choose[i])<=y:
                count+=mass
                cost+=i*mass
                i+=1
            prod=(j+1)*(j+2)*(j+3)
            if (cost+(y-count)*i)*(prod+6*C(b,3))<b*y*prod:
                break
            y=1+C(b+j,j)
        need(record==[k,j], 'stopping index')
        G=max(1+C(b,3),min(y,L//10))
        c=C(b,2)-1 if k<12 else 0
        need(0<G<L-c and L>=b*c, 'cap')
        def segments(l):
            for a in range(1,(l+1)//2):
                m=C(l-1,a-1)
                first=m*C(n-l,k-a)
                last=m*C(n-l,k+a-l) if k+a>=l else 0
                yield first-last,a*first-(l-a)*last
            yield 2*L,l*L
        def support(l):
            x=y=0
            out=[]
            for dx,dy in segments(l):
                s=Q(dy,dx)
                out.append((s,y-s*x))
                x+=dx
                y+=dy
            return out
        x=y=0
        a0,b0=1,0
        for a,b1 in segments(t):
            need(a>0 and 0<2*b1<=a*t and b1*a0>=b0*a, 'polygon')
            a0,b0=a,b1
            if y+b1>=U:
                end=x+Q((U-y)*a,b1)
                need(t*(L-end-G)>=L+end, 'Z')
                if k<12:
                    small_rank(k,L,G,A,H,end,support(t),support(t+1))
                else:
                    need(L*G+(L-G)*U>end*(A*L+H*end), 'end')
                break
            x+=a
            y+=b1
            if k>=12:
                need(L*G+(L-G)*y>x*(A*L+H*x), 'bend')
        else:
            bad('no endpoint')
    # Normalize log arguments into [1,2] to bound the tail quickly.
    def loglo(x):
        if x<1:
            return loglo(2*x)-loglo(Q(2))-Q(1,10**20)
        z=(x-1)/(x+1)
        need(0<=z<=Q(1,3) and 3*z**51<Q(1,10**20),'log error')
        return sum(2*z**j/j for j in range(1,51,2))
    def hi(x):
        return loglo(x)+Q(1,10**18)
    need(hi(Q(2))<Q(7,10),'log 2')
    for x,v in ((Q(1,5),Q(501,500)),(Q(1,9),Q(3,4)),(Q(27,152),Q(24,25))):
        need(-2*(x*loglo(x)+(1-x)*loglo(1-x))<v, 'entropy')
    for x,v in ((Q(59,100),Q(26,25)),(Q(3,5),Q(21,20))):
        need((1+x)*loglo(1+x)-x*hi(x)>v,'growth')
    need(600**2>70**3 and 624-2-Q(501,500)*601>23*Q(7,10)
         and (Q(24*99,10000)-Q(1,9))*70>7, 'tail junction')
    # Explicit rank-four counterexample built from its ten generating triples.
    triples=[{(i+a)%5 if a<5 else 5 for a in B}
             for B in ((0,1,5),(0,1,3)) for i in range(5)]
    need(all(A&B for A in triples for B in triples),'design')
    for n,expected in ((10,30),(11,35)):
        deg=Counter(i for f in combinations(range(n),4) if any(A<=set(f) for A in triples) for i in f)
        need(sorted(deg.values())[-6]==expected and (expected>C(n-2,2))==(n==10),'gap')
    print('57  594 ranks, six tail comparisons, rank-four gap 2 fails at 30 > 28')


def kraw(n,i):
    # Coefficients via logarithmic derivative of (1+3z)^(n-i)(1-z)^i.
    row=[1,3*n-4*i]
    for j in range(1,n):
        v=(3*n-4*i-2*j)*row[-1]-3*(n-j+1)*row[-2]
        need(v%(j+1)==0, 'integrality')
        row.append(v//(j+1))
    return row


def qec():
    count=Counter()
    for o in docs(56):
        n,d,K,kind,z=(o[a] for a in ('n','d','K','kind','proof'))
        count['total']+=1
        if kind.startswith('ame'):
            count['swap']+=1
            m=n//2
            t=z['minus']
            coeff=[1]
            for i in range(n):
                s=1 if i>=t else -1
                coeff=[x+s*y for x,y in zip(coeff+[0],[0]+coeff)]
            D=o['D']
            val=sum(x*D**abs(m-j) if n%2==0 else x*D**(m-min(j,n-j))
                    for j,x in enumerate(coeff))
            need(t%2==0 and val==z['scaled']<0, 'AME')
            support=sum(max(0,x) for x in coeff[1:-1])
            delta=Q(-val,D**m*support)
            need(delta>0,'robust AME')
            if (n,D)==(12,3):
                example=delta
        if kind in ('sdp','split'):
            for matrix in z['dual']['psd'].values():
                psd(matrix)
                count['blocks']+=1
        if kind=='lp':
            count['lp']+=1
            for i in range(n+1):
                a=kraw(n,i)
                total=0
                for name,v in z['dual'].items():
                    j=int(name[1:])
                    if name[0]=='D':
                        need(j<d or K==1 or v>=0,'distance sign')
                        total+=v*(K*a[j]-(1<<n)*(i==j))
                    elif name[0]=='H':
                        need(v>=0,'shadow sign')
                        total+=v*(-1)**i*a[j]
                    else:
                        need(name[0]=='P' and 0<j<d and K==1,'purity row')
                        total+=v*(i==j)
                need(total<=0 and (i or total<0),'LP Farkas')
        if kind=='witness':
            count['codes']+=1
            S=[0]
            for word in z['rows']:
                g=int(word.replace('|',''),2)
                need(all(((x&(g>>n))^(g&(x>>n))).bit_count()%2==0 for x in S),'commute')
                S.extend([x^g for x in S])
            mask=(1<<n)-1
            A=Counter(((x|(x>>n))&mask).bit_count() for x in S)
            need(len(S)*K==1<<n and A[0]==1 and min(set(A)-{0})==z['minS'], 'rank')
            dual=[sum(v*a for v,a in zip(row,A.values())) for row in zip(*(kraw(n,i) for i in A))]
            need(all(x%len(S)==0 and x>=len(S)*A[j] for j,x in enumerate(dual)), 'normalizer')
            if K>1:
                need(next(j for j,x in enumerate(dual) if x>len(S)*A[j])==d,'logical')
            else:
                need(z['minS']==d,'state')
    need(count==dict(total=350,swap=28,lp=76,blocks=1166,codes=85),'QEC totals')
    need(example==Q(80,248589),'purity excess')
    print('56  76 LP, 85 codes, 1166 PSD, 28 swaps; (12,3) purity excess >=',example)


def sphere():
    obs=read(folder(41)/'lp_obstructions.json')
    eps={}
    floors={}
    for o in docs(41):
        label=o['id']
        d=o['d']
        s=Q(o['s'])
        def sym(rows):
            M=[[Q(rows[max(i,j)][min(i,j)]) for i in range(len(rows))]
               for j in range(len(rows))]
            psd(M)
            return M
        B=sym(o['B'])
        F=list(map(sym,o['F']))
        for p in o['P']:
            sym(p)
        a=list(map(Q,o['a']))
        U=1+sum(a)+B[0][0]+sum(map(sum,F[0]))
        need(U==Q(o['U']) and U//1==o['floor'] and min(a)>=0,'objective')
        floors[label]=o['floor']
        if label not in obs:
            continue
        M,atoms=obs[label]
        atoms=[(Q(x),Q(w)) for x,w in atoms]
        need(M>o['floor'] and all(-1<=x<=s and w>0 for x,w in atoms)
             and sum(w for x,w in atoms)==M-1, 'LP mass')
        moments=[Q(1)]*64
        radius=0
        scale=10**22
        for x,w in atoms:
            u,v=Q(1),x
            for k in range(1,65):
                moments[k-1]+=w*v
                if k<64:
                    u,v=v,x*v+Q(k,k+d-2)*(x*v-u)
            bound=1 if x==-1 else (u*u-2*u*v*x+v*v)/(1-x*x)
            r=isqrt((scale**2*bound*w*w)//1)+1
            need(r*r>=bound*w*w*scale**2, 'tail rounding')
            radius+=r
        # Uniform dilation of all off-diagonal masses, including the tail.
        margin=min(min(moments),1-Q(radius,scale))
        need(0<margin<1, 'uniform strict margin')
        eps[label]=(M-1)*margin
    need(len(floors)==18 and len(eps)==11 and floors['s16']==15,'portfolio')
    s,q=Q(12,25),Q(9,25)
    need((s-q)/(1-q)==Q(3,16) and s**4<Q(3,16)<Q(23,50)**2, 'radial cap')
    need(min(eps.values())>Q(1,250), 'common LP improvement')
    print('41  18 objectives; 11 all-degree LP lifts, min extra x 10^12 floored',
          min(eps.values())*10**12//1,'; local cap radius squared 3/16')


def magnets():
    proofs=blocks=zeros=pivots=0
    opt={}
    for o in docs(45):
        trial=o['trial']
        high=Q(trial['upper'])
        for p in o['proofs']:
            proofs+=1
            low=Q(p['lower'])
            need(low<=high,'magnet sandwich')
            n=len(p['points'])
            total=0
            for b in p['proof']['blocks']:
                blocks+=1
                zeros+=b['null']
                pivots+=b['dim']
                total+=b['dim']
            need(total==C(n,n//2),'sector dimension')
            # Independently assemble the unreduced middle shell on small motifs.
            if n<=8:
                states=[x for x in range(1<<n) if x.bit_count()==n//2]
                A=[[(-4*low if x==y else Q(0)) for y in states] for x in states]
                for i,j,v in p['terms']:
                    q=Q(v)
                    for k,x in enumerate(states):
                        if ((x>>i)^(x>>j))&1:
                            A[k][k]-=q
                            A[k][states.index(x^(1<<i)^(1<<j))]+=2*q
                        else:
                            A[k][k]+=q
                need(total-psd(A)==sum(b['null'] for b in p['proof']['blocks']), 'nullity')
        if o['lattice'] not in ('sc','fcc'):
            continue
        stripe=trial['pattern']=='stripe'
        fcc=o['lattice']=='fcc'
        j=Q(o['couplings'].get('J2','0'))
        # Count signed bonds per site, removing the matched bond.
        signs=(1,0,0) if fcc else (1,1,int(not stripe))
        A=Q(1,2)
        for v in product((-1,0,1),repeat=3):
            r=sum(x*x for x in v)
            if (fcc and r==2) or (not fcc and r in (1,2)):
                A+=(-1)**(sum(x*y for x,y in zip(v,signs))%2)*Q(1,2)*(1 if fcc or r==1 else j)
        def energy(x):
            return -(1+2*x)/8+A*(1-x*x)/4
        t=Q(trial['t'])
        x=-1/(2*A)
        need(0<x<=1 and energy(2*t/(1+t*t))==high and energy(x)<=high, ('dimer',o['id'],x,A,energy(x),energy(2*t/(1+t*t)),high))
        opt[o['id']]=str(energy(x))
    need((proofs,blocks,zeros,pivots)==(40,455,32,15737) and len(opt)==11,'magnet totals')
    print('45  40 proofs, dimer optima',opt)


def isotropic(lat,tile):
    # All intertile spin correlations vanish by fixed weight and reversal.
    sites=tile['sites']
    n=len(sites)
    states=[x for x in range(1<<n) if x.bit_count()==n//2]
    a=tile['amplitudes']
    sign=-1 if lat=='kagome' else 1
    need(len(states)==2*len(a) and (sign==1 or tile['parity']==1),'half filling')
    wave=dict(zip(states,a+[sign*c for c in reversed(a)]))
    norm=sum(x*x for x in wave.values())
    energy=[0,0]
    for i,j in combinations(range(n),2):
        x,y=sites[i]
        u,v=sites[j]
        dx,dy=u-x,v-y
        if lat=='ss':
            if abs(dx)+abs(dy)==1:
                shell=0
            elif abs(dx)==abs(dy)==1 and min(x,u)%2==min(y,v)%2 and dx*dy==(-1)**(min(x,u)%2):
                shell=1
            else:
                continue
        else:
            dist=dx*dx+dx*dy+dy*dy
            if dist not in (1,3):
                continue
            shell=dist//3
        # Four times the exchange is identity minus twice the antisymmetry cost.
        m=(1<<i)|(1<<j)
        loss=sum((c-wave[z^m])**2 for z,c in wave.items() if (z&m)==1<<i)
        energy[shell]+=norm-2*loss
    return tuple(Q(e,4*n*norm) for e in energy)


def honey(tile):
    sites=tile['sites']
    n=len(sites)
    a=tile['amplitudes']
    wave={z:c for z,c in zip((i for i in range(1<<n) if i.bit_count()%2==tile['parity']),a,strict=True)}
    norm=sum(x*x for x in a)
    mag=[norm-2*sum(c*c for z,c in wave.items() if (z>>i)&1) for i in range(n)]
    l,h=tile['period']
    def same(x,y):
        return (2*x+y)%(3*l)==(y-x)%(3*h)==0
    J=K=0
    for i,(x,y) in enumerate(sites):
        if (x-y)%3!=1:
            continue
        for axis,(u,v) in enumerate(((1,0),(0,-1),(-1,1))):
            j,=[j for j,(s,t) in enumerate(sites) if same(s-x-u,t-y-v)]
            if sites[j]!=[x+u,y+v]:
                vals=(0,0,mag[i]*mag[j])
            else:
                m=(1<<i)|(1<<j)
                # Correlations from the two 2-by-2 parity sectors.
                even=odd=mass=0
                for z,c in wave.items():
                    if z&m==0:
                        even+=c*wave[z^m]
                    if z&m==1<<i:
                        b=wave[z^m]
                        odd+=c*b
                        mass+=c*c+b*b
                vals=(2*(odd+even)*norm,2*(odd-even)*norm,(norm-2*mass)*norm)
            J+=sum(vals)
            K+=vals[axis]
    return Q(J,4*n*norm**2),Q(K,4*n*norm**2)


def planes():
    cuts=[]
    for i in (33,39):
        count=blocks=diff=0
        report=next(folder(i).glob('ASTRA*md')).read_text()
        for path in sorted((folder(i)/'certificates').glob('*.json')):
            o=read(path)
            lat=path.name.split('_')[0]
            count+=1
            blocks+=sum(len(p['blocks']) for p in o['patches'])
            low,high=(Q(*o[k]) for k in (('e_lb','e_ub') if i==33 else ('lower','upper')))
            need(low<=high and 10**7*low==o.get('constant',o.get('identity'))+
                 sum(p['floor'] for p in o['patches']), 'plane floor')
            a,b=honey(o['tile']) if lat=='kh' else isotropic(lat,o['tile'])
            keys={'ss':('J','Jp'),'kh':('J','K')}.get(lat,('J1','J2'))
            u,v=[Q(*o.get('couplings',o.get('exchange'))[x]) for x in keys]
            need(a*u+b*v==high, 'trial '+path.name)
            if lat=='ss' and a<0:
                cuts.append(((Q(-3,8)-b)/a,path.name))
            if i==39:
                line,=[s for s in report.splitlines() if '/'+path.name+')' in s and s.startswith('|')]
                L,U=(Q(x.strip()) for x in line.split('|')[2:4])
                up=-((-high*10**9)//1)
                nearest=-((-high*10**9+Q(1,2))//1)
                need(L==low and U==Q(up,10**9), 'outward table')
                diff+=up!=nearest
                if (u,v)==(1,-2):
                    need(high==low==Q(-3,8),'Klein')
            elif lat=='ss' and u==Q(1,2):
                need(high==low==Q(-3,8),'singlet')
        need((count,blocks)==((14,140) if i==33 else (20,184)), 'plane totals')
        if i==33:
            need(min(cuts)==(Q(11223529618243007,15706160136742410),'ss_3_4.json'),'SS crossover')
            print('33  14 trial energies, dimer crossing',*min(cuts))
        else:
            need(diff==12,'rounding audit')
            print('39  20 trial energies, upward vs nearest differences',diff)


def odd_dual():
    """Reconstruct the conditional binary dual that feeds the new length-18 result."""
    from functools import cache
    from math import gcd,prod
    o,=docs(53,'H2-17-6-odd')
    n=17
    @cache
    def cap(groups):
        lim=prod(C(m,r) for m,r in groups)
        for i,(m,r) in enumerate(groups):
            for a in {r,m-r}-{0}:
                if a==m:
                    continue
                rest=groups[:i]+groups[i+1:]+((m-1,a-1),)
                lim=min(lim,m*cap(rest)//a)
        # In a group the largest ordered distance is from balanced column sums.
        while lim>1:
            dist=0
            for m,r in groups:
                if m:
                    a,b=divmod(lim*r,m)
                    dist+=2*((m-b)*a*(lim-a)+b*(a+1)*(lim-a-1))
            if dist>=6*lim*(lim-1):
                return lim
            lim-=1
        return 1
    def pair(i):
        return (0,i,i)
    def binom(m,k):
        return C(m,k) if 0<=k<=m else 0
    co=Counter()
    distances=[0]+list(range(6,18))
    need(not any(o['linear']),'odd LP support')
    for name,Y in o['matrices'].items():
        tag,zero,k=name.split('.')
        k=int(k)
        need(len(Y)==n-2*k+1 and zero=='0' and tag in 'PN','odd shape')
        for l,row in enumerate(Y):
            i=l+k
            for u,y in enumerate(row):
                j=u+k
                for t in range(max(i+j-n,0),min(i,j)+1):
                    # Orient k disjoint pairs, count reversals, then choose free positions.
                    mult=C(n-2*k,i-k)*sum((-1)**a*C(k,a)*binom(i-k,t-k+a)
                        *binom(n-i-k,j-t-a) for a in range(k+1))
                    r=i+j-2*t
                    if r in distances:
                        if tag=='N':
                            co[pair(r)]+=mult*y
                        if i in distances and j in distances:
                            co[tuple(sorted((i,j,r)))]+=mult*y*(1 if tag=='P' else -1)
    for key,w in o['cuts'].items():
        tag,*indices=key.split('.')
        need(w>=0,'nonnegative cut')
        if tag=='O':
            k=int(indices[0])
            for i in distances:
                K=sum((-1)**r*C(k,r)*C(n-k,i-r) for r in range(min(i,k)+1))
                co[pair(i)]+=w*(341*K-(i==0))
        elif tag=='S':
            i=int(indices[0])
            co[pair(0)]+=w*cap(((n,i),))
            co[pair(i)]-=w*C(n,i)
        else:
            need(tag=='T','triple')
            a,b,c,h,i=map(int,indices)
            remaining=[a,b,c]
            remaining.remove(i)
            j,r=remaining
            t=(i+j-r)//2
            need(h==0 and 2*t==i+j-r,'binary overlap')
            groups=((i,t),(n-i,j-t))
            g=C(i,t)*C(n-i,j-t)
            limit=cap(groups)
            factor=gcd(g,limit)
            co[a,b,c]-=w*(g//factor)
            co[pair(i)]+=w*(limit//factor)
    den=o['den']
    value=1+Q(co.pop(pair(0)),den)
    need(value==Q(o['statement']['bound'])<341,'odd constant')
    for (a,b,c),x in co.items():
        scale=C(n,b) if a==0 else 1
        slack=Q(-x,den*scale)-(a==0)
        need(slack==Q(o['slacks'][f'{a}.{b}.{c}.0'])>=0,'odd coefficient')
    need(len(co)==len(o['slacks'])==101,'odd coverage')


def integral():
    # Signed rounding is unnecessary after enclosing pi and sqrt(3).
    # Keep only the accumulated coefficient of M_n as n increases.
    S=10**36
    m=400000
    def atan(d):
        return sum(Q((-1)**i,(2*i+1)*d**(2*i+1)) for i in range(40))
    pi=16*atan(5)-4*atan(239)
    err=Q(20,81*5**81)
    root=isqrt(3*S*S)
    series=sum(Q(1,(2*i+1)*3**(i+1)) for i in range(85))
    def endpoint(upper):
        def rnd(x,y):
            return (x+y-1)//y if upper else x//y
        r=root+upper
        v=series+Q(upper,2*3**85)
        N=rnd(r*v.numerator,v.denominator)
        c=b=S
        total=r
        for j in range(1,m+1):
            # Substitute M_(j-1)=(2j M_j+sqrt(3))/(8j-4).
            total+=rnd(b*r,S*(8*j-4))
            c=rnd(c*(2*j-3)**2,4*j*j)
            b=c+rnd(2*j*b,8*j-4)
            if j>1:
                N=rnd(r+(2*j-3)*N,8*j-8)
            total+=rnd(c*N,S)
        # 0 <= M_m <= 1/(2m); omitted positive series <= 1/(4m^3).
        if upper:
            total+=rnd(b,2*m)+rnd(S,4*m**3)
        return Q(total,S)
    lo=-endpoint(1)/(4*(pi-err))
    hi=-endpoint(0)/(4*(pi+err))
    need(Q(-1968246546939868,10**16)<=lo<hi<=Q(-1968246546939867,10**16),
         'pure point')
    need(-196824654693986708<=lo*10**18<hi*10**18<=-196824654693986707,'refinement')
    print('39  integral x 10^18 outward',lo*10**18//1,-((-hi)*10**18//1))


# Bind each original local manifest and the stdout of its successful primary run.
PINS = {
    33: ('91e13f3f7cf3e11ba2bcde18c30837b3fa840460eb3d17fc47e634d46689f3fc',
         'fccb63b9d2a6aab070e54efa22e5c5ccd62723398615a4ecfd814968dbd70f2c'),
    35: ('9262d607c7ab4cb14ad2c692ff5e4efc807a45e9ce9883b1ef204f4560270f18',
         '307ae4965196eacc2b5113e58fd4573bb5cbac802d68d3e34f4d98345e5fa2ae'),
    37: ('66e827d002bcb87219871399616cbbcf399fa7f71fb919e95962fdd796034a30',
         '2c5ec7a998269e27069fb78e2159051a67cfc046eac464518ad43213b05157f3'),
    39: ('dca833799da9192c9cd153d2af27b7c880af00fffbd6c044a5f1d4ee0098f6be',
         'c3442615aeedf4a9abe79b13526e9bd48de1055e09bd626d1223bf511ca4f91b'),
    41: ('dad1b42537325787a5bc9c0eea8d95fe3e7ec2813d47444528768123d0f481ff',
         'c0322ed201f6530dae48d3b026903c7ebd7253da6eae0a0ff73f32e3e172fab8'),
    45: ('ee2e18e49fc72e0ead1a2e7146b7b03edf767da890ad4ec5df6dbd6261056917',
         '1697adf5a9ae819eaa1702e5f1568625b489b46f3c11c762740226a1f2563350'),
    53: ('f8442fcf7178ae044c5ff9b729c4e082efd14ca7e5525628deeb0c0c8ed24bbb',
         '6d9c5a217393a5cabc3105bacad6466787e516917c5d722949890b5a353357f1'),
    56: ('5d985a822d2c5bea07563005bd3bbbfa52f2d179778e010e29f775385ae35f00',
         '686f43f8e6978e253c64f7e8a1c1b5ca7c33fc1815cfba7a7c93f15a69aaa9af'),
    57: ('65928f4efdfc235ee2847abac6dd23dc3ea41e746966f93aef8a84d8aa49dc04',
         '04e8e7372ce11f7099abca38597d3c9872e6b6726fef40aaf2d35e5e93415d89'),
    63: ('4f2ba4ad98226cfd61724895eade6e26dd32332531be637895945652502f3f63',
         'a03266f4b210458cff406669f40b7f62e16c847789b281777ec673885de7245e'),
}


def provenance():
    total=0
    for i,(seal,output) in PINS.items():
        src=folder(i)
        raw=(src/'SHA256SUMS').read_bytes()
        need(sha256(raw).hexdigest()==seal,'source manifest '+str(i))
        for line in raw.decode().splitlines():
            key,name=line.split('  ',1)
            need(sha256((src/name).read_bytes()).hexdigest()==key,name)
            total+=1
        replay=HERE/'replay'
        need(sha256((replay/f'{i}.out').read_bytes()).hexdigest()==output and
             (replay/f'{i}.status').read_text().strip()=='0' and
             all((replay/f'{i}.{suffix}').stat().st_size==0 for suffix in ('seal','err')),
             'primary run '+str(i))
    print('10 local manifests,',total,'entries, 10 primary run records')


if __name__=='__main__':
    provenance()
    odd_dual()
    classical()
    fh()
    flags()
    hr()
    planes()
    integral()
    magnets()
    qec()
    quantum()
    sphere()
    print('PASS ASTRA95 batch 5')
