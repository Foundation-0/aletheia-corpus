#!/usr/bin/env python3
"""Independent exact replay. Input is data only. Write a deterministic JSON record to stdout."""
import ast
import hashlib
import itertools
import json
import math
import random
import sys
from fractions import Fraction as R

COUNTS = {}
RESULT = {}
section = 'input'


def test(ok, label):
    if not ok:
        raise ValueError(section + ' / ' + str(label))
    COUNTS[section] = COUNTS.get(section, 0) + 1


def illegal(token):
    raise ValueError('illegal number ' + token)


def unique(entries):
    d = dict(entries)
    test(len(d) == len(entries), 'duplicate key')
    return d


def same(got, want, path=''):
    """Deep comparison, including type, exact dimensions, order of arrays and every leaf."""
    test(type(got) is type(want), path)
    if isinstance(want, dict):
        test(got.keys() == want.keys(), path + ' fields')
        for key in want:
            same(got[key], want[key], path + '.' + key)
    elif isinstance(want, list):
        test(len(got) == len(want), path + ' length')
        for j, v in enumerate(want):
            same(got[j], v, path + '[' + str(j) + ']')
    else:
        test(got == want, path)


def read_data(name):
    with open(name, 'rb') as stream:
        raw = stream.read(65537)
    test(len(raw) < 65537, 'size')
    RESULT['certificate_sha256'] = hashlib.sha256(raw).hexdigest()
    return json.loads(raw.decode('utf8'), object_pairs_hook=unique,
                      parse_float=illegal, parse_constant=illegal,
                      parse_int=lambda s: illegal(s) if s == '-0' else int(s))


# Encode a monomial by a positive integer, with a distinct prime for each variable.
# Multiplicative encoding needs no bound on degrees. Only rationals are coefficients.
primes = {}


def letter(name):
    if name not in primes:
        p = 2
        while p in primes.values() or any(p % j == 0 for j in range(2, math.isqrt(p)+1)):
            p += 1
        primes[name] = p
    return Form({primes[name]: R(1)})


def symbols(s):
    return tuple(map(letter, s.split()))


def lift(v):
    return v if isinstance(v, Form) else Form({1: R(v)})


class Form:
    def __init__(self, data):
        self.c = {m: a for m, a in data.items() if a}

    def __add__(self, rhs):
        c = self.c.copy()
        for m, a in lift(rhs).c.items():
            c[m] = c.get(m, 0) + a
        return Form(c)

    __radd__ = __add__

    def __neg__(self):
        return Form({m: -a for m, a in self.c.items()})

    def __sub__(self, rhs):
        return self + (-rhs)

    def __rsub__(self, lhs):
        return (-self) + lhs

    def __mul__(self, rhs):
        c = {}
        other = lift(rhs).c
        for i, a in self.c.items():
            for j, b in other.items():
                c[i*j] = c.get(i*j, 0) + a*b
        return Form(c)

    __rmul__ = __mul__

    def __pow__(self, exp):
        if type(exp) is not int or exp < 0:
            raise ValueError('degree')
        return math.prod([self]*exp, start=lift(1))

    def __eq__(self, rhs):
        return self.c == lift(rhs).c

    def terms(self, names):
        out = {}
        for m, value in self.c.items():
            exps = []
            for name in names:
                e = 0
                while m % primes[name] == 0:
                    e += 1
                    m //= primes[name]
                exps.append(e)
            test(m == 1, 'unlisted variable')
            out[tuple(exps)] = value
        return out

    def spec(self, names):
        order = names.split()
        terms = self.terms(order)
        return dict(vars=order, terms=[[list(e), str(terms[e])] for e in sorted(terms, reverse=True)])

    def coefficients(self, name='x'):
        d = self.terms([name])
        return [d.get((j,), R(0)) for j in range(max(d, default=(0,))[0]+1)]


def determinant(rows):
    a, b, c = rows
    return sum(a[i]*(b[i-2]*c[i-1]-c[i-2]*b[i-1]) for i in range(3))


def operator():
    global section
    section = 'operator and volume'
    p, q, prev, z = symbols('P Q Pprev z')
    x, y, h = symbols('g0 g_1 g_2')
    test((z-R(1,3))**3 == z**3-z*z+R(1,3)*z-R(1,27), 'triple root')
    # Scale the characteristic operator then apply it to the formal local jet 1,D,D^2.
    def next_value(scale, u, v, w):
        return scale*w + scale**2*p*v + scale**3*q*u
    def third(u, d, dd):
        return next_value(3, u, u+d, u+2*d+dd) - u - 3*d - 3*dd
    A, B = third(1,0,0), third(0,1,0)
    test(third(0,0,1) == 0 and B == 9*p+3 and A == 9*p+27*q+2, 'jet coefficients')
    b = 3+9*prev
    w = next_value(3, x,y,h)
    test(w-3*h+3*y-x == A*x+B*(y-x), 'raw forward differences')
    a = B-A-b
    V = h-2*y+x-b*x
    test((w-2*h+y-B*y)-V == -a*x, 'V index')
    test(h-y == y-x+V+b*x and a+b == 1-27*q, 'state')
    test((w-2*h+y-b*y)-V != -a*x, 'off-by-one mutant')
    test(determinant([[1,1,0],[b,1,1],[-a,0,1]]) == 27*q, 'state determinant')
    T = [symbols('u'+str(i)+' v'+str(i)+' w'+str(i)) for i in range(3)]
    advanced = [[v,t,next_value(3,u,v,t)] for u,v,t in T]
    test(determinant(advanced) == 27*q*determinant(T), 'formal Casoratian')
    test(determinant([[u,3*v,9*t] for u,v,t in T]) == 27*determinant(T), 'initial scale')
    test((9*q)**3 == 27*q*(27*q*q), 'vanishing Q comparison')
    test((1-z)**3+3*z*(1-z) == 1-z**3, 'strict gap')
    return dict(g_scale=3, A=A.spec('P Q'), B=B.spec('P Q'), a_plus_b=(a+b).spec('P Q'))


def dot(row, col):
    return sum(u*v for u,v in zip(row,col,strict=True))


def transport(t):
    # Newton binomial for the free transition matrix U, valid at negative integers too.
    return [[1,t,R(1,2)*t*(t-1)], [0,1,t], [0,0,1]]


def response(t,a,b):
    return dot(transport(t)[0], [0,b,-a])


def evolve(state, a, b):
    u,d,v = state
    return u+d, d+v+b*u, v-a*u


def kernels():
    global section
    section = 'two-sided discrete variation of constants'
    n,k,a,b,i,M,t = symbols('n k a b i M t')
    origin,u,d,v = symbols('n1 g1 D1 V1')
    for row, want in zip(transport(n), transport(n+t), strict=True):
        for col, entry in zip(zip(*transport(t)), want, strict=True):
            test(dot(row, col) == entry, 'group law')
    test(transport(0) == [[1,0,0],[0,1,0],[0,0,1]], 'U^0')
    test([dot(r,[u,d,v])+s for r,s in zip(transport(1),[0,b*u,-a*u])]
         == list(evolve((u,d,v),a,b)), 'single step')
    test(response(0,a,b) == 0, 'last forward impulse')
    test(response(n-1-k,a,b) == (n-1-k)*(b-R(1,2)*a*(n-2-k)), 'window')
    wb,wa = -response(n-i-1,0,1), -response(n-k-1,1,0)
    test(wb == i-n+1 and wa*2 == (k-n+1)*(k-n+2), 'reverse impulses')
    direct = dict(kappa=response(n-k-1,a,b).spec('n k a b'),
                  p=dot(transport(n-origin)[0],[u,d,v]).spec('n n1 g1 D1 V1'),
                  random_depth=60, random_trials=8, seed=20261230, symbolic_depth=6)
    tail = dict(cD=transport(n-M)[0][1].spec('n M'), cV=transport(n-M)[0][2].spec('n M'),
                wa=wa.spec('k n'), wb=wb.spec('i n'), depth=50, random_trials=8, seed=4242)
    # Fully iterated feedback with no independent forcing assumption.
    rng = random.Random(3991)
    def draw():
        return R(rng.randrange(-21,22),rng.randrange(1,25))
    for trial in range(14):
        formal = trial == 0
        depth = 10 if formal else 67
        states = [(u,d,v) if formal else (draw(),draw(),draw())]
        forces = []
        for j in range(depth):
            aj,bj = symbols('a%d b%d' % (j,j)) if formal else (draw(),draw())
            forces.append((aj,bj))
            states.append(evolve(states[-1],aj,bj))
        for end in range(1,depth+1):
            for start in (range(end) if formal else sorted({0,end//2,end-1})):
                lhs = dot(transport(end-start)[0],states[start])
                rhs = dot(transport(start-end)[0],states[end])
                for j in range(start,end):
                    lhs += response(end-1-j,*forces[j])*states[j][0]
                    rhs -= response(start-1-j,*forces[j])*states[j][0]
                test(lhs == states[end][0] and rhs == states[start][0], 'interval')
    RESULT['feedback'] = dict(indeterminate_steps=10,rational_trials=13,rational_steps=67)
    return direct,tail


def sums():
    global section
    section = 'weights and rates'
    n,m,u = symbols('n m u')
    def weight(j):
        return -response(-j-1,1,0)
    def total(j):
        return R(1,6)*(j+1)*(j+2)*(j+3)
    test(total(-1)==0 and total(n)-total(n-1)==weight(n), 'antidifference')
    test(weight(0)==1 and weight(1)==3 and weight(2)==6, 'renewal starts')
    test(weight(m)-3*weight(m-1)+3*weight(m-2)-weight(m-3)==0,'series all degrees')
    running = 0
    for j in range(401):
        running += weight(j)
        test(total(j) == running, 'finite sums')
        test(sum((-1)**i*math.comb(3,i)*weight(j-i) for i in range(min(j,3)+1))
             == int(j==0), 'inverse coefficients')
    gap = total(n)*6-n**3
    test(gap == 6*n*n+11*n+6, 'doubling gap')
    test(6*4==24, 'dyadic constant')
    return (dict(F=total(n).spec('n'), doubling_gap=gap.spec('n'), w=weight(m).spec('m'),
                 check_upto=300,renewal_series_depth=40),
            dict(gap_poly=(1-u**3-(1-u)**3).spec('u')))


def thresholds():
    global section
    section = 'Laurent reductions'
    x,p,e,h,j,f,r = symbols('x p1 e p2 p3 F r')
    # Multiply through before substituting the shifted P.
    y = x-1
    den = x*y**2
    rem = den - (x-9*p)*y**2 - 9*x*(p*y+e)
    test(rem == -9*(p*y+e*x), 'II2 remainder')
    c27 = 9*(h+j)+2*r
    RP27 = x**4-9*h*x*x-c27*x
    correction = RP27-x**4+9*(h*x*x+j*x+f)
    cprime = c27-9*j
    test(correction == -cprime*x+9*f, 'II3 A')
    # Numerator of a at the exact II3 threshold with independent remainder F at x-1.
    shifted = (x**4-RP27)*y**4-9*x**4*(h*y*y+j*y+f)
    remainder = (shifted-(2*r-9*h)*x**5).terms(['x','p2','p3','F','r'])
    test(max(k for k,*_ in remainder) <= 4,
         'II3 shifted leading term')
    test(4*(1+9*h)**3-27*(9*h)**2 == (9*h-2)**2*(36*h+1), 'exceptional coefficient')
    return (dict(remainder_den=den.spec('x p1 e'), remainder_num=rem.spec('x p1 e')),
            dict(c_prime=cprime.spec('x p2 p3 F r'), remainder_x4=correction.spec('x p2 p3 F r')))


def sufficiency():
    global section
    section = 'independent positive cone'
    # H_n = g(n+1) - (1+c/n)g(n), J_n = H_(n+1) - H_n.
    # Derive J_(n+1) by eliminating g(n+1),g(n+2), with common denominator n(n+1)(n+2).
    n,c,u,h,j,B,q = symbols('n const u H J B q')
    first = (n+c)*u+n*h
    second = (n+1+c)*first+n*(n+1)*(h+j)
    third = (n+2)*(3*second+(B-3)*(n+1)*first+q*n*(n+1)*u)
    den = n*(n+1)*(n+2)
    jnext = third-(n+2+c)*second-den*(h+j)
    from_j = n*(n+1)*(n+2-c)
    from_h = den*B+n*c*(2-c)
    from_u = den*(B+q-1)+c*(n+1)*(n+2)*B-c*(c-1)*(c-2)
    test(jnext == from_j*j+from_h*h+from_u*u,'scaled certificate')
    # Positive examples in the failure half-space: strict positivity need not be robust.
    x = letter('x')
    for rho in [R(1,100),R(1,2),R(99,100)]:
        t = x+10
        Qnum = (1-(1-rho)**3)*t-rho
        strict_tail(Qnum,0)
        test(rho**3*t == 3*rho**2*t+(1-3*t)*rho+Qnum, 'geometric g')
        a_num = (t-Qnum)*(t-1)-t
        test(eventually(a_num-t) and eventually(x*x*a_num-t*(t-1)), 'geometric example K=1')
    # Exact threshold equality example, B=9/(x+10), A=0, g=1.
    test(3*(x+10)+(9-3*(x+10))+(x+1)==x+10,'constant threshold solution')
    RESULT['additional_controls'] = dict(positive_nonrobust=3,constant_at_boundary=1)


def sub(poly, arg):
    return sum(c*arg**i for i,c in enumerate(lift(poly).coefficients()))


def encoded(num, den):
    return {label:list(map(str,lift(poly).coefficients())) for label,poly in [('num',num),('den',den)]}


def no_integer_root(poly):
    c = lift(poly).coefficients()
    test(c[0] != 0 and all(z.denominator==1 for z in c), 'integer polynomial')
    m = abs(int(c[0]))
    test(all(sub(poly,i) != 0 for i in range(1,m+1) if m%i==0), 'integer roots')


def strict_tail(poly, start):
    cs = lift(sub(poly,letter('x')+start)).coefficients()
    test(cs[0]>0 and min(cs)>=0,'coefficient sign')


def primitive(num, den_roots):
    for root in den_roots:
        test(sub(num,root)!=0,'reduced fraction')
    coeffs = sub(num,letter('x')+1).coefficients()
    test(min(coeffs)>=0 and coeffs[-1]>0 and all(z.denominator==1 for z in coeffs),
         'nonnegative in shifted variable')
    ints = list(map(int,coeffs))
    content = math.gcd(*ints)
    return [str(i//content) for i in ints]


def examples():
    global section
    section = 'rational identities and signs'
    x = letter('x')
    pn,pd = 2-x,3*(x+1)
    no_integer_root(pd)
    strict_tail(pd,0)
    test(3*pn+pd==9 and pd==3*x+3, 'p1=1')
    test((9*sub(pn,x-1)+3*sub(pd,x-1))*x == 9*sub(pd,x-1), 'b')
    out = []
    for idx,(qn,qd,role) in enumerate([
            (2*x-53,27*(2*x+1),'theorem_applies'),
            (18*x-53,27*(18*x+1),'control_hagihara_success'),
            (x*x-7*x-9,27*(x+1)**2,'trap_A_negative_but_a_negative')],1):
        no_integer_root(qd)
        no_integer_root(qn)
        strict_tail(qd,0)
        ad = x*qd*R(1,27)
        an = ad-x*qn-qd*R(1,3)
        test(an*27 == x*qd-27*x*qn-9*qd, 'a clearing')
        strict_tail(ad,1)
        strict_tail(an if idx==1 else -an,1)
        # Leading coefficients of the numerator of x*(Q-R) over 27*qd.
        z = (27*x*qn-(x-9)*qd).coefficients()
        h = (27*qd).coefficients()
        test(len(z)<=len(h), 'finite first limit')
        limit = z[-1]*R(1,h[-1]) if len(z)==len(h) else R(0)
        item = dict(name='E'+str(idx), P=encoded(pn,pd), Q=encoded(qn,qd), role=role,
                    n_start=1, p1='1', a_closed=encoded(an,ad), b_closed=encoded(9,x),
                    x_times_Q_minus_RP_limit=str(limit), hagihara_II2_holds=limit>=0)
        if idx==1:
            diff = an-qd*R(1,3)
            gap = x*an-qd*R(1,27)
            test(diff==18*(x-1) and gap==36*x*x-11*x-1,'E1 gaps')
            roots = [0,R(-1,2)]
            item.update(K='1', Lambda='1', cert_Lambda_a_minus_b=primitive(diff,roots),
                        cert_a_minus_K_over_n2=primitive(gap,roots))
        if idx==3:
            test(len(z)+1==len(h),'second limit')
            test((9*pn+2*pd)*qd+27*qn*pd == -27*pd,'unshifted A')
            item.update(A_closed=encoded(-1,(x+1)**2),
                        x2_times_Q_minus_RP_limit=str(z[-1]*R(1,h[-1])))
        out.append(item)
    return out


def orbit():
    global section
    section = 'integer fundamental matrix'
    # A single integer row per n encodes evaluation on ALL initial triples.
    # Denominators are cumulative products of local denominators.
    rows = [[1,0,0],[0,1,0],[0,0,1]]
    scale = [1,1,1]
    for n in range(297):
        p,q = 3*(n+1),27*(2*n+1)
        z = scale[-1]*p*q
        row = [sum(w*rows[n+j][i] for j,w in enumerate((
            (2*n-53)*(z//(q*scale[n])), (2-n)*(z//(p*scale[n+1])), p*q)))
               for i in range(3)]
        rows.append(row)
        scale.append(z)
    basis = [[R(3**n*c,s) for c in row] for n,(row,s) in enumerate(zip(rows,scale))]
    W = [determinant(basis[n:n+3]) for n in range(298)]
    test(W[0]==27,'W(0)')
    for n in range(297):
        test(W[n+1]*(2*n+1)==W[n]*(2*n-53) and W[n+1]!=0,'volume step')
        test((W[n+1]*W[n]<0) == (n<=26), 'volume sign')
    runs = []
    for init in [[1,1,1],[1,0,0],[0,1,0],[0,0,1],[1,2,3],[3,-1,2]]:
        g = [dot(r,init) for r in basis]
        s = [(x>0)-(x<0) for x in g]
        changes = [j for j in range(1,len(s)) if s[j]!=s[j-1]]
        V = [None]+[g[j+2]-2*g[j+1]+(1-R(9,j))*g[j] for j in range(1,298)]
        for j in range(1,297):
            test(V[j]-V[j+1]==R(36*j-9,j*(2*j+1))*g[j],'orbit V')
        end = next((j for j in range(1,298) if s[j]<=0),298)
        first = next((j for j in range(1,end) if V[j]<0),None)
        later = None if first is None else next((j for j in range(first,300) if g[j]<0),None)
        runs.append(dict(init=init, sign_change_indices=changes, num_negative=s.count(-1),
                         first_V_negative_while_positive=first, first_negative_after=later))
    RESULT['orbits'] = dict(changes=[len(d['sign_change_indices']) for d in runs],
                           negatives=[d['num_negative'] for d in runs],
                           volume_updates=len(W)-1, volume_flips=27)
    test(sum(RESULT['orbits']['changes'])==187,'orbit total')
    return dict(example='E1',nmax=len(rows),runs=runs)


def eventually(poly):
    cs = lift(poly).coefficients()
    return cs[-1]>=0


def boundary():
    global section
    section = 'boundary searches'
    x = letter('x')
    summary = {}
    # t=x+s. B(x)=9p/t^d, 27Q=1-9p/t^d+27*c/t^e+27*h/t^(d+1).
    # Q is strictly positive even at n=0 by a uniform absolute bound.
    for d in (1,2):
        cases = fails = 0
        for p,c,h in itertools.product([R(1,10**18), R(1,9), R(2,9), R(10**6)],
                    [-1,-R(1,10**28),0,R(1,10**28),1],[-10**5,0,10**5]):
            for e in range(1,d+2):
                cases += 1
                s = 10**8
                t = x+s
                test(9*p+27*(abs(c)+abs(h))<s,'positive Q')
                den = t**(d+1)
                q27 = den-9*p*t+27*c*t**(d+1-e)+27*h
                bden = (t-1)**d
                numer = (den-q27)*bden-9*p*den
                # Compare Q to the *untranslated* threshold. Common denominator is
                # 27*x^d*t^(d+1). Compare the leading degree to the cutoff.
                gap = (q27-den)*x**d+9*p*den
                wanted = e<=d and c<0
                actual = len(gap.coefficients())-1>d and not eventually(gap)
                test(actual == wanted,'order comparison')
                if wanted:
                    fails += 1
                    K = -27*c*R(1,2)*min(R(1,10*p),1)
                    test(K>0 and eventually(numer-K*9*p*den)
                         and eventually(x*x*numer-K*den*bden),'both eventual estimates')
                else:
                    test(not eventually(numer) or len(numer.coefficients())-1 <
                         len((den*bden).coefficients())-1-d,'nonfailure control')
        summary['II-'+str(d+1)] = dict(cases=cases,failures=fails)
    # Exact ratio boundary. t=n+s, b=L/t^d, a=epsilon/t^d. P is defined
    # using t+1. s>L+epsilon ensures Q>0 throughout N.
    cnt = long_prefix = 0
    for d,L,eps in itertools.product([1,2],[0,R(1,9),1,9,10**5],[R(1,10**22),R(1,2),1,8]):
        s = 20+int(L)
        K = eps*R(1,max(1,L,2**d))
        test(K>0 and L+eps<s and K*L<=eps and 2**d*K<=eps,'uniform n>=s')
        # For d=1,L=0 the natural comparison is the n^-2 lower bound only.
        for init in [(1,0,0),(1,0,-R(1,10**30)),(1,1,-1)]:
            state = init
            cnt += 1
            for j in range(110):
                a,b = R(eps,(j+s)**d),R(L,(j+s)**d)
                if j>=s:
                    test(a>=K*max(b,R(1,j*j)),'pointwise boundary')
                if state[0]<=0:
                    break
                nxt = evolve(state,a,b)
                test(nxt[2] < state[2] and nxt[2]<0,'negative V stays negative')
                state = nxt
            else:
                long_prefix += int(state[0]>0)
    summary['exact_ratio'] = dict(trials=cnt,positive_through_110=long_prefix)
    # Constant, growing negative, and very small positive Q. In each case b=9/(n+1000)^d.
    generic = 0
    for d in [1,2]:
        for q27,den in [(-x-1,1),(-x**3-1,1),(-1,x+1),(1,x+100),
                         (0-1,1),(1,2),(10**24-1,10**24)]:
            bden = (x+1000)**d
            a = (den-q27)*bden-9*den
            test(eventually(a) and eventually(a-9*den) and eventually(x*x*a-den*bden),
                 'K=1 eventual')
            generic += 1
    summary['other_limits'] = generic
    # V<0 window tests including equality at 2*Lambda, with exact rational b/a.
    for L in [R(1,20),R(1,2),R(4,3),5,10**25]:
        d = math.ceil(2*L)+2
        for lag in [2,d-1,d,d+1,d+9]:
            val = response(lag-1,1,L)
            test(val <= (0 if lag>d else d*L), 'kernel support')
    RESULT['boundaries'] = summary


def main():
    global section
    if len(sys.argv)!=2:
        raise ValueError('supply cert/wave2_certificate.json')
    with open(__file__,encoding='utf8') as f:
        tree = ast.parse(f.read())
    for node in ast.walk(tree):
        if isinstance(node, (ast.Div,ast.Assert)) or (isinstance(node,ast.Constant)
                and type(node.value).__name__ in ('float','complex')):
            raise ValueError('arithmetic policy')
    cert = read_data(sys.argv[1])
    expected = dict(schema='candidate-wave2-cert-v1',
                    target='Hagihara arXiv:2611.10920v2 Conjecture 3.3, case (II-2): p0=-1/3, p1>0',
                    operator=operator())
    expected['lemmaB'],expected['tail'] = kernels()
    expected['sums'],expected['rate'] = sums()
    expected['II2'],expected['II3'] = thresholds()
    sufficiency()
    expected['examples'] = examples()
    expected['orbit'] = orbit()
    section = 'certificate all fields'
    same(cert,expected)
    boundary()
    RESULT.update(status='PASS', predicates=COUNTS,
                  scope='Exact identities, data and boundary checks. Infinite arguments reviewed separately.')
    print(json.dumps(RESULT,sort_keys=True,indent=2))


if __name__=='__main__':
    try:
        main()
    except (ValueError,ArithmeticError,OSError,RecursionError) as err:
        sys.exit('REJECT '+ascii(str(err)))
