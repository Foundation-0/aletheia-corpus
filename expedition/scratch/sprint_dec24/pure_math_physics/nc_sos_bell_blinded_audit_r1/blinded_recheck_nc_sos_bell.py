#!/usr/bin/env python3
"""Standalone audit of the sealed data. No execution or import of release code."""
import hashlib
import json
import sys
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, lcm, prod
from pathlib import Path

ROOT = Path('[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/nc_sos_bell_blinded_r1')
PIN = '33277025734ec0ebaf162149d70657f0a622202c7dda4fa27cc739cadab92fc6'
SHARP = set('A02 A03 A04 A06 A07 C01 C02 C03'.split())
TAGS = set('B04 B05 B06 B07'.split())
LEVELS = dict(zip(
    [f'{s}{k:02d}' for s,n in zip('ABC',(12,9,3)) for k in range(1,n+1)],
    ('1 1+AB 1+AB 1+ABC_terms 1+AB+AC+BC 1+AB+AC+BC+ABC 1+contexts 1 1 1+AB 1 1 '
     '1+AB 2 3 1+AB 2 1+AB 2 1+AB 2 1+AB+E 1+AB+E 1+AB+E').split(), strict=True))


def test(ok, message):
    if not ok:
        raise ValueError(message)


def same(x,y):
    test(type(x) is type(y) and x == y, f'{x!r} differs from {y!r}')


def reject(token):
    raise ValueError(token)


def read(path, digest):
    test(not path.is_symlink(), 'symlink')
    data = path.read_bytes()
    same(hashlib.sha256(data).hexdigest(),digest)
    obj = json.loads(data.decode('ascii'),parse_constant=reject,parse_float=reject)
    # This round trip also excludes duplicate keys at every depth.
    same((json.dumps(obj,sort_keys=True,separators=(',',':'))+'\n').encode('ascii'),data)
    def inspect(v):
        if isinstance(v,str):
            test(v.isascii() and v.isprintable(),'escaped control or unicode')
        if isinstance(v,dict):
            for k,w in v.items():
                inspect(k)
                inspect(w)
        if isinstance(v,list):
            for w in v:
                inspect(w)
    inspect(obj)
    return obj


def rat(s):
    v = F(s)
    same(str(v),s)
    return v


def accumulate(d,k,t):
    if t:
        d[k] = d.get(k,0)+t
        if not d[k]:
            del d[k]


class Poly(dict):
    """Free algebra. Delay quotient reduction until after expansion."""
    def __add__(self,p):
        out = Poly(self)
        for w,t in p.items():
            accumulate(out,w,t)
        return out

    def __sub__(self,p):
        return self + (-1)*p

    def __rmul__(self,t):
        return Poly((w,t*x) for w,x in self.items() if t*x)

    def __mul__(self,p):
        out = Poly()
        for u,x in self.items():
            for v,y in p.items():
                accumulate(out,u+v,x*y)
        return out

    def star(self):
        return Poly((w[::-1],x) for w,x in self.items())


one = Poly({():1})


def letter(x):
    return Poly({(x,):1})


class Algebra:
    def __init__(self,names,projections,commuting,exclusive):
        self.names = set(names)
        self.proj = set(projections)
        self.orth = set(exclusive)
        self.edges = self.orth | set(commuting)
        self.cache = {}
        self.transitions = 0
        self.classes = 0

    def extensions(self,w):
        # Dependence poset. An occurrence is minimal iff every earlier
        # occurrence commutes with it. Equal labels retain their order.
        if not w:
            yield ()
        for i,x in enumerate(w):
            if all(frozenset((x,y)) in self.edges for y in w[:i]):
                for suffix in self.extensions(w[:i]+w[i+1:]):
                    yield (x,)+suffix

    def nf(self,w):
        if w is None:
            return None
        if w in self.cache:
            return self.cache[w]
        test(self.names.issuperset(w),'illegal letter')
        orbit = list(self.extensions(w))
        ends = set()
        # Exhaust all length-decreasing rules in every linear extension.
        # Recursion is well-founded on length, including the absorbing zero.
        for v in orbit:
            for i,(x,y) in enumerate(zip(v,v[1:])):
                if x == y:
                    end = self.nf(v[:i]+v[i+(1 if x in self.proj else 2):])
                elif frozenset((x,y)) in self.orth:
                    end = None
                else:
                    continue
                self.transitions += 1
                ends.add(end)
        test(len(ends)<=1, f'nonconfluent {w}')
        ans = ends.pop() if ends else min(orbit)
        self.classes += 1
        self.cache.update(dict.fromkeys(orbit,ans))
        return ans

    def reduce(self,p):
        r = Poly()
        for w,x in p.items():
            k = self.nf(w)
            if k is not None:
                accumulate(r,k,x)
        return r

    def audit_star(self):
        def rev(w):
            return None if w is None else w[::-1]
        for w in list(self.cache):
            same(self.nf(rev(w)),self.nf(rev(self.nf(w))))
            same(self.nf(rev(self.nf(rev(w)))),self.nf(w))


def specification(key):
    """Build each physical experiment from its inputs, events and payoffs."""
    names, projectors, exclusive, contexts = [],set(),set(),[]
    params, eqs = {},[]
    def settings(p,count,proj=False,start=0):
        out = [p+str(i) for i in range(start,start+count)]
        names.extend(out)
        if proj:
            projectors.update(out)
        return [letter(x) for x in out]
    if key in ('A01','A02','A03','A10') or key.startswith('C'):
        a,b = (settings(p,2,key=='A10') for p in 'AB')
        chsh = a[0]*(b[0]+b[1])+a[1]*(b[0]-b[1])
        if key=='A01':
            name,goal = 'CHSH',chsh
        elif key in ('A02','A03'):
            alpha = F(2,7) if key=='A02' else F(14,17)
            name,params,goal = 'tilted_CHSH',{'alpha':str(alpha)},chsh+alpha*a[0]
        elif key=='A10':
            name,goal = 'Hardy',a[0]*b[0]
            eqs = [('P(A0=0,B1=1)',a[0]*(one-b[1]),0),
                   ('P(A1=1,B0=0)',(one-a[1])*b[0],0),
                   ('P(A1=0,B1=0)',a[1]*b[1],0)]
        else:
            s = {'C01':F(46,17),'C02':F(14,5),'C03':F(82,29)}[key]
            name,params = 'DI_guess_CHSH',{'s':str(s)}
            names.append('E')
            projectors.add('E')
            e = letter('E')
            goal = F(1,2)*((one+a[0])*e + (one-a[0])*(one-e))
            eqs = [('CHSH',chsh,s)]
    elif key in ('A04','A05','A06'):
        name = {'A04':'Mermin3','A05':'Svetlichny3','A06':'GYNI3'}[key]
        abc = [settings(p,2,key=='A06') for p in 'ABC']
        goal = Poly()
        for xyz in product(range(2),repeat=3):
            h = sum(xyz)
            ops = [p[t] for p,t in zip(abc,xyz)]
            if key=='A04':  # real part of the product of X+iY
                goal += (1,0,-1,0)[h]*prod(ops,start=one)
            elif key=='A05':
                goal += (1 if h<2 else -1)*prod(ops,start=one)
            elif h%2==0:
                win = [one-op if bit else op for op,bit in zip(ops,xyz[1:]+xyz[:1])]
                goal += F(1,4)*prod(win,start=one)
    elif key=='A07':
        name = 'PeresMermin'
        rows = [[f'M{i}{j}' for j in range(1,4)] for i in range(1,4)]
        names = sum(rows,[])
        contexts = rows + list(zip(*rows))
        goal = Poly((tuple(ctx),-1 if i==5 else 1) for i,ctx in enumerate(contexts))
    elif key=='A08':
        name = 'KCBS'
        goal = sum(settings('P',5,True),Poly())
        exclusive = {frozenset((names[i-1],names[i])) for i in range(5)}
    elif key=='A09':
        name = 'Elegant'
        a = settings('A',3,start=1)
        b = settings('B',4,start=1)
        goal = sum((x*y if j in (0,i+1) else -1*(x*y)
                    for i,x in enumerate(a) for j,y in enumerate(b)),Poly())
    elif key in ('A11','A12'):
        n = 3 if key=='A11' else 4
        name,params = 'Chained',{'N':n}
        a,b = (settings(p,n) for p in 'AB')
        goal = sum(((a[j]+(a[j+1] if j+1<n else -1*a[0]))*b[j]
                    for j in range(n)),Poly())
    elif key in TAGS:
        d = 3 if key in ('B04','B05') else 4
        name,params = 'CGLMP',{'d':d}
        def measurement(p):
            basis = settings(p+'_',d-1,True)
            exclusive.update(frozenset(t) for t in combinations(names[-(d-1):],2))
            return basis+[one-sum(basis,Poly())]
        a,b,c,e = map(measurement,('A0','B0','A1','B1'))
        goal = Poly()
        # Directed differences A0-B0, B0-A1-1, A1-B1, B1-A0.
        for left,right,shift in ((a,b,0),(b,c,1),(c,e,0),(e,a,0)):
            for j,k in product(range(d),repeat=2):
                payoff = 1-F(2*((j-k-shift)%d),d-1)
                goal += payoff*(left[j]*right[k])
    else:
        n = 3 if key in ('B01','B02','B03') else 4
        name = f'I{n}{n}22'
        a,b = (settings(p,n,True,1) for p in 'AB')
        goal = -1*a[0]
        for j,y in enumerate(b):
            goal += (j+1-n)*y
            for i,x in enumerate(a):
                goal += (1 if i+j<n else -1 if i+j==n else 0)*(x*y)
    commute = {frozenset((x,y)) for x,y in combinations(names,2)
               if x[0]!=y[0] or any(x in c and y in c for c in contexts)}
    alg = Algebra(names,projectors,commute,exclusive)
    level = LEVELS[key]
    if key in ('A04','A07'):
        expected = {(),*goal}
    elif level.isdigit():
        expected = {alg.nf(w) for n in range(int(level)+1) for w in product(names,repeat=n)}
        expected.discard(None)
    else:
        # One measurement per party. C levels tensor the AB list with {1,E}.
        expected = {tuple(w) for i in range(3 if key=='A05' else 4)
                    for w in combinations(sorted(names),i) if len({x[0] for x in w})==i}
    return alg,{'name':name,'params':params},goal,eqs,expected


def psd(m):
    """Positive rescalings of successive Schur complements, integer only.
    Strip their common content, without relying on minor divisibility.
    Take even positions before odd positions to vary principal submatrices.
    """
    n = len(m)
    idx = list(range(0,n,2))+list(range(1,n,2))
    test(all(len(row)==n for row in m) and all(m[i][j]==m[j][i]
         for i,j in combinations(idx,2)), 'asymmetric matrix')
    denom = lcm(*(x.denominator for row in m for x in row))
    z = [[(denom//m[i][j].denominator)*m[i][j].numerator for j in idx] for i in idx]
    zeros = []
    for k in idx:
        d,*v = z[0]
        test(d>=0,'negative Schur pivot')
        if d==0:
            test(not any(v) and not any(row[0] for row in z),'nonzero Schur row')
            zeros.append(k)
            z = [row[1:] for row in z[1:]]
        else:
            z = [[d*x-row[0]*y for x,y in zip(row[1:],v)] for row in z[1:]]
            content = gcd(*(x for row in z for x in row))
            if content>1:
                z = [[x//content for x in row] for row in z]
    return {'rank':n-len(zeros),'zero_indices':zeros,'negative':0}


# Sparse Gaussian matrices, indexed by (row, column), values (real,imag).
def adj(m):
    return {(j,i):(a,-b) for (i,j),(a,b) in m.items()}


def madd(terms):
    r = {}
    for t,m in terms:
        for ij,(x,y) in m.items():
            a,b = r.get(ij,(0,0))
            r[ij] = a+t*x,b+t*y
    return {ij:z for ij,z in r.items() if any(z)}


def mm(p,q):
    out = {}
    by_row = {}
    for (k,j),z in q.items():
        by_row.setdefault(k,[]).append((j,z))
    for (i,k),(a,b) in p.items():
        for j,(c,d) in by_row.get(k,()):
            x,y = out.get((i,j),(0,0))
            out[i,j] = x+a*c-b*d,y+a*d+b*c
    return {ij:z for ij,z in out.items() if any(z)}


def trace(m):
    return tuple(sum(z[k] for (i,j),z in m.items() if i==j) for k in (0,1))


def witness(alg,real,goal,eqs,ideal):
    n = real['dim']
    test(type(n) is int and n>0,'dimension')
    eye = {(i,i):(1,0) for i in range(n)}
    def matrix(obj):
        same(set(obj),{'re','im'})
        test(all(len(a)==n and all(len(r)==n for r in a) for a in obj.values()),'shape')
        m = {}
        for i,j in product(range(n),repeat=2):
            z = tuple(rat(obj[c][i][j]) for c in ('re','im'))
            if any(z):
                m[i,j] = z
        test(m==adj(m),'Hermiticity')
        return m
    rho = matrix(real['rho'])
    same(trace(rho),(1,0))
    # Real quadratic form in interleaved Re/Im coordinates.
    real_form = [[0]*(2*n) for _ in range(2*n)]
    for (i,j),(a,b) in rho.items():
        real_form[2*i][2*j:2*j+2] = [a,-b]
        real_form[2*i+1][2*j:2*j+2] = [b,a]
    proof = psd(real_form)
    test(proof['rank']%2==0,'complex rank')
    ops = {x:matrix(m) for x,m in real['operators'].items()}
    same(set(ops),alg.names)
    for x,m in ops.items():
        test(mm(m,m)==(m if x in alg.proj else eye),'square '+x)
    for x,y in alg.edges:
        xy = mm(ops[x],ops[y])
        test(xy==mm(ops[y],ops[x]),'commutation')
        if frozenset((x,y)) in alg.orth:
            test(not xy,'orthogonality')
    # Reconstruct even the omitted outcomes explicitly.
    for s in {x.split('_')[0] for x in ops if '_' in x}:
        group = [m for x,m in ops.items() if x.startswith(s+'_')]
        last = madd([(1,eye)]+[(-1,m) for m in group])
        test(last==adj(last)==mm(last,last) and all(not mm(last,m) for m in group),'completion')
        test(madd([(1,m) for m in group+[last]])==eye,'completeness')
    def evaluate(p):
        def word(w):
            m = eye
            for x in w:
                m = mm(m,ops[x])
            return m
        return madd((t,word(w)) for w,t in p.items())
    for (_,eq,target),f in zip(eqs,ideal,strict=True):
        c = evaluate(eq)
        test(c==adj(c) and trace(mm(rho,c))==(target,0),'constraint expectation')
        if f:
            test(not mm(c,rho) and not mm(rho,c),'Hardy support')
            test(trace(mm(rho,evaluate(f*eq+eq*f.star())))==(0,0),'ideal expectation')
    objective = evaluate(goal)
    test(adj(objective)==objective,'observable')
    value,imag = trace(mm(rho,objective))
    test(not imag,'complex L')
    if 'E' in ops:
        # Independent probability computation as sum of two disjoint event weights.
        branch = []
        for sign,e in [(1,ops['E']),(-1,madd([(1,eye),(-1,ops['E'])]))]:
            event = mm(madd([(F(1,2),eye),(F(sign,2),ops['A0'])]),e)
            test(event==adj(event)==mm(event,event),'event projector')
            branch.append(trace(mm(rho,event))[0])
        test(0<=sum(branch)==value<=1,'guessing')
    return F(value),dict(dimension=n,rho_rank=proof['rank']//2,rho_real_psd=proof,
                         operator_count=len(ops),commuting_pairs=len(alg.edges),
                         orthogonal_pairs=len(alg.orth),trace='1',
                         guess_events=list(map(str,branch)) if 'E' in ops else None)


def local(alg,goal,eqs):
    order = sorted(alg.names)
    best = None
    for bits in product(*[(0,1) if x in alg.proj else (-1,1) for x in order]):
        v = dict(zip(order,bits))
        if any(all(v[t] for t in pair) for pair in alg.orth):
            continue
        def score(p):
            return sum(t*prod(v[x] for x in w) for w,t in p.items())
        if 'E' in v:
            result = score(eqs[0][1])  # here the claimed classical value is for CHSH
        else:
            if any(score(c)!=s for _,c,s in eqs):
                continue
            result = score(goal)
        if best is None or result>best:
            best = result
    return str(best)


def i4_interval():
    """Ioannou and Rosset (137)-(138). Isolate all eight roots by signs."""
    def p(x):
        y = 0
        for a in (1,-8,12,24,-34,-24,12,8,1):
            y = x*y+a
        return y
    for right in (-135,-64,-29,-20,74,156,338,483):
        test(p(F(right-1,100))*p(F(right,100))<0,'root isolation')
    lo,hi = F(73,100),F(74,100)
    for _ in range(90):
        mid = (lo+hi)*F(1,2)
        if p(mid)*p(lo)>0:
            lo = mid
        else:
            hi = mid
    a = b = 0
    for t in (-1,7,-4,-37,17,51,-8,-9):
        corners = [x*y for x in (lo,hi) for y in (a,b)]
        a,b = t+min(corners),t+max(corners)
    return a*F(1,3),b*F(1,3)


def check_reference(k,params,l,u,mus,ref):
    if k in SHARP:
        same(l,u)
        if k.startswith('C'):
            s = F(params['s'])
            r = 2*u-1
            test(0<r<=1 and r*r==2-s*s*F(1,4),'DI reference')
            same(mus,[F(-s,8*r)])
        elif k in ('A02','A03'):
            a = F(params['alpha'])
            test(u>0 and u*u==8+2*a*a,'tilt reference')
        else:
            same(u,{'A04':F(4),'A06':F(1,4),'A07':F(6)}[k])
        test(ref['kind']=='rational' and rat(ref['value'])==u and ref['tolerance']=='0','sharp')
    elif ref is not None:
        eps = F(1,10000000 if k in ('B04','B05') else 10000000000)
        same(rat(ref['tolerance']),eps)
        if k=='A12':
            same([ref[t] for t in ('kind','p','q','r')],['nested_sqrt','32','16','2'])
            def compare(x):
                y = x*x-32
                test(x>0 and y>0,'nested root sign')
                return y*y-512
        else:
            a,c,r = {'A01':(0,2,2),'A05':(0,4,2),'A08':(0,1,5),'A09':(0,4,3),
                     'A10':(F(-11,2),F(5,2),5),'A11':(0,3,3),
                     'B04':(1,1,F(11,3)),'B05':(1,1,F(11,3))}[k]
            same([ref[t] for t in ('kind','a','c','r')],['sqrt',str(a),str(c),str(r)])
            def compare(x):
                test(x>=a,'root sign')
                return (x-a)*(x-a)-c*c*r
        test(compare(max(l,u-eps))<=0<=compare(u),'reference enclosure')
    else:
        test(k in ('B01','B02','B03','B06','B07','B08','B09'),'missing reference')


def decimal15(x):
    k = x.numerator*1000000000000000//x.denominator
    a,b = divmod(k,1000000000000000)
    return f'{a}.{b:015d}'


def verify(k,d,entry):
    same(d['schema'],'nc-sos-bell-cert/v1')
    same(d['id'],entry['id'])
    same(d['family'],k[0])
    same(d['npa_level'],LEVELS[k])
    same(d['novelty'],'N1_provisional' if k in TAGS else 'N0')
    alg,problem,goal,eqs,expected = specification(k)
    same(d['problem'],problem)
    basis = [tuple(w) for w in d['basis']]
    n = len(basis)
    same(set(basis),expected)
    same(n,len(expected))
    for w in basis:
        same(alg.nf(w),w)

    def unpack(items):
        p = Poly()
        for w,v in items:
            w,t = tuple(w),rat(v)
            test(w not in p and t and alg.nf(w)==w,'noncanonical term')
            p[w] = t
        return p
    b = unpack(d['objective'])
    same(b,alg.reduce(goal))
    same(b,alg.reduce(b.star()))
    u = rat(d['upper_bound'])
    target = u*one-b
    mus = list(map(rat,d['multipliers']))
    ideal = list(map(unpack,d['ideal_multipliers']))
    for obj,(name,c,s),mu,f in zip(d['constraints'],eqs,mus,ideal,strict=True):
        same(obj['name'],name)
        same(str(s),obj['value'])
        same(unpack(obj['poly']),alg.reduce(c))
        same(alg.reduce(c.star()),alg.reduce(c))
        test(bool(f)==(k=='A10'),'ideal scope')
        target += mu*(c-s*one)
        if f:
            test(s==0 and alg.reduce(c*c)==alg.reduce(c),'invalid ideal')
            left = f*c
            right = c*f.star()
            same(alg.reduce(left.star()),alg.reduce(right))
            target += left+right
    target = alg.reduce(target)
    same(target,alg.reduce(target.star()))
    g = d['gram']
    same(g['size'],n)
    m = [[0]*n for _ in basis]
    prev = (-1,-1)
    for i,j,s in g['entries']:
        test(type(i) is type(j) is int and 0<=i<=j<n and prev<(i,j),'index')
        m[i][j] = m[j][i] = rat(s)
        test(m[i][j]!=0,'explicit zero')
        prev = i,j
    proof = psd(m)
    rhs = Poly()
    seen = set()
    zero_products = 0
    for i,a in enumerate(basis):
        for j,bword in enumerate(basis):
            w = alg.nf(a[::-1]+bword)
            same(alg.nf(None if w is None else w[::-1]),alg.nf(bword[::-1]+a))
            if w is None:
                zero_products += 1
            else:
                seen.add(w)
                accumulate(rhs,w,m[i][j])
    same(rhs,target)
    alg.audit_star()
    l,details = witness(alg,d['realization'],goal,eqs,ideal)
    test(l<=u and (l==u)==(k in SHARP),'gap')
    check_reference(k,problem['params'],l,u,mus,d['reference'])
    classical = local(alg,goal,eqs)
    claims = d['claims']
    for label,x in [('upper_bound',u),('lower_bound',l),('gap',u-l)]:
        same(claims[label],str(x))
        same(claims[label+'_decimal'],decimal15(x))
    same(claims['classical_bound'],classical)
    same(claims['basis_size'],n)
    same(claims['gram_rank'],proof['rank'])
    same(claims['gram_nonzeros'],len(g['entries']))
    same(claims['sharp'],u==l)
    same(claims['constraint_values'],[str(s) for _,_,s in eqs])
    same(entry,dict(id=d['id'],family=k[0],file=d['id']+'.json',npa_level=LEVELS[k],
                    upper_bound=str(u),lower_bound=str(l),sha256=entry['sha256']))
    payload = dict(id=d['id'],U=str(u),mu=d['multipliers'],ideal=d['ideal_multipliers'],
                   basis=d['basis'],gram=g['entries'])
    serial = json.dumps(payload,separators=(',',':'),sort_keys=True)+'\n'
    same(claims['reduced_digest'],hashlib.sha256(serial.encode('ascii')).hexdigest())
    ref = d['reference']
    same(claims['reference_check'],None if ref is None else
         'L <= {label} <= U <= {label} + {tolerance}'.format(**ref))
    if k in ('B06','B07'):
        lo,hi = i4_interval()
        test(l<lo<hi<u,'CGLMP4 literature enclosure')
        details['mu4_enclosure'] = [str(lo),str(hi)]
        details['mu4_floor15'] = decimal15(lo)
        same(decimal15(lo),decimal15(hi))
    return dict(id=d['id'],level=LEVELS[k],L=str(l),U=str(u),gap=str(u-l),sharp=l==u,
                stored_tag=d['novelty'],classical=classical,basis_size=n,ordered_pairs=n*n,
                zero_products=zero_products,distinct_nonzero_words=len(seen),residual_terms=0,
                target_support=len(target),words_checked=len(alg.cache),commutation_classes=alg.classes,
                reductions=alg.transitions,gram_psd=proof,gram_entries=len(g['entries']),
                ideal_projectors=sum(map(bool,ideal)),constraints=claims['constraint_values'],
                multipliers=d['multipliers'],**details)


def lift(small,large):
    """Reindex with zeros on extra words, then recheck PSD and the identity."""
    key = large['id'][:3]
    alg,_,goal,eqs,full = specification(key)
    test(not eqs and small['problem']==large['problem'],'different optimizations')
    same(small['realization'],large['realization'])
    words = list(map(tuple,large['basis']))
    same(set(words),full)
    indices = [words.index(tuple(w)) for w in small['basis']]
    matrix = [[0]*len(words) for _ in words]
    for i,j,v in small['gram']['entries']:
        a,b = indices[i],indices[j]
        matrix[a][b] = matrix[b][a] = rat(v)
    proof = psd(matrix)
    same(proof['rank'],small['claims']['gram_rank'])
    poly = Poly()
    for i,a in enumerate(words):
        for j,b in enumerate(words):
            accumulate(poly,a[::-1]+b,matrix[i][j])
    same(alg.reduce(poly),alg.reduce(rat(small['upper_bound'])*one-goal))
    return dict(from_id=small['id'],to_level=large['npa_level'],rank=proof['rank'],
                additional_words=len(words)-len(indices),upper_bound=small['upper_bound'],
                residual_terms=0,improves=rat(small['upper_bound'])<rat(large['upper_bound']))


def main():
    if len(sys.argv)>2:
        reject('usage: blinded_recheck_nc_sos_bell.py [snapshot]')
    root = Path(sys.argv[1]) if len(sys.argv)>1 else ROOT
    manifest = read(root.joinpath('MANIFEST.json'),PIN)
    same(manifest['schema'],'nc-sos-bell-manifest/v1')
    folder = root.joinpath('certificates')
    test(not folder.is_symlink(),'directory link')
    entries = manifest['certificates']
    same(sorted(p.name for p in folder.iterdir()),[r['file'] for r in entries])
    result,inputs = {},{}
    for k,entry in zip(LEVELS,entries,strict=True):
        same(entry['id'][:3],k)
        try:
            inputs[k] = read(folder.joinpath(entry['file']),entry['sha256'])
            result[k] = verify(k,inputs[k],entry)
        except Exception as error:
            raise ValueError(k+' failed') from error
    totals = {label:sum(r[label] for r in result.values()) for label in
              ('sharp','ordered_pairs','zero_products','words_checked','reductions','gram_entries',
               'basis_size','operator_count','commuting_pairs','orthogonal_pairs','ideal_projectors')}
    totals.update(certificates=len(result),constraints=sum(len(r['constraints']) for r in result.values()),
                  gram_rank=sum(r['gram_psd']['rank'] for r in result.values()),
                  gram_zero=sum(len(r['gram_psd']['zero_indices']) for r in result.values()))
    lifts = {b:lift(inputs[a],inputs[b]) for a,b in
             [('B01','B02'),('B02','B03'),('B04','B05'),('B06','B07'),('B08','B09')]}
    same([k for k,v in lifts.items() if v['improves']],['B07'])
    print(json.dumps(dict(level_embeddings=lifts,pass_math=True,manifest_sha256=PIN,totals=totals,certificates=result,
                          B07_minus_B06=str(F(result['B07']['U'])-F(result['B06']['U']))),
                     sort_keys=True,indent=2))


if __name__=='__main__':
    main()
