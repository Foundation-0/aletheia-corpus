# verify_cloud9_cmi_and_dales_zelazko.py
from fractions import Fraction
F = Fraction
if not __debug__:
    raise RuntimeError("Run without -O")

def mul(x, n):
    assert n >= 0
    y = 1
    for _ in range(n):
        y *= x
    return y

def choose(n, k):
    r = 1
    for j in range(1, k + 1):
        r = r * (n + 1 - j) // j
    return r

def lin(*terms):
    a = b = 0
    for c, (l, h) in terms:
        a += min(c*l, c*h)
        b += max(c*l, c*h)
    return a, b

def inside(I, l, h):
    assert l < I[0] <= I[1] < h

def logbox(x, n=40):
    x = F(x)
    assert x > 0
    z = (x-1)/(x+1)
    t = z
    s = 0
    for j in range(n):
        s += 2*t/(2*j+1)
        t *= z*z
    r = 2*abs(t)/((2*n+1)*(1-z*z))
    return s-r, s+r

def kl(p, q=F(1, 2)):
    p, q = F(p), F(q)
    assert 0 <= p <= 1 and 0 < q < 1
    return lin(*[(a, logbox(a/b)) for a, b in
                 [(p,q), (1-p,1-q)] if a])

def cost(p, q):
    m = p+q-2*p*q
    return lin((m, kl(F(q*(1-p), m)))) if m else (0, 0)

L = logbox(2)
D = 1000000
inside(L, F(693147,D), F(693148,D))
assert 14426*L[1] < 10000 < 14427*L[0]
assert 1201*1201*L[1] < D < 1202*1202*L[0]
assert 14142*14142 < 2*10000*10000 < 14143*14143
assert 383 > 300 and 3*L[0] > 2
s = t = F(1)
for j in range(1, 13):
    t /= j
    s += t
inside((s, s+t/12), F(2718281,D), F(2718282,D))
inside(kl(F(3,4)), F(1308,10000), F(1309,10000))
inside(kl(F(1,2), F(1,3)), F(58,1000), F(59,1000))
for a, sign in [(F(3,5),-1), (F(61,100),1)]:
    u = logbox((1+a)/(1-a))
    v = logbox((1-a*a)/(1+a*a))
    h = cost((1-a)/2, (1+a)/2)
    tang = lin((1,h), (1-a,u), (a*(1-a),v), (-1,L))
    assert min(sign*x for x in tang) > 0
lo, hi = F(1618033,D), F(1618034,D)
assert lo*lo-lo < 1 < hi*hi-hi
assert 2078*logbox(hi)[1] < 1000 < 2079*logbox(lo)[0]
p, q = F(382,100000000), F(1618,100000000)
assert 1000*(q-2*p) > 2078*cost(p,q)[1]
assert F(3,2)+F(1,2) == 2 and F(3,2)*F(1,2) < 1
assert F(1,2)+F(1,64*12) == F(385,768)
assert F(3,2) < F(768,385) < 2
print("PASS rational logs, KL, e, constants, tangent and fast-rate dual")

def bits(n):
    return [tuple((s >> i) & 1 for i in range(n)) for s in range(1 << n)]

def mass(v, p):
    return mul(p, sum(v))*mul(1-p, len(v)-sum(v))

def channel(rows):
    m = len(rows)
    marginal = {}
    for row in rows:
        assert sum(row.values()) == 1
        for w, p in row.items():
            marginal[w] = marginal.get(w, 0)+F(p,m)
    terms = {}
    for row in rows:
        for w, p in row.items():
            if p:
                x = p/marginal[w]
                terms[x] = terms.get(x,0)+F(p,m)
    return terms

def info(terms):
    return lin(*[(p, logbox(x)) for x,p in terms.items()])

def check_cube():
    for n in range(1, 8):
        B = bits(n)
        scores = sorted([n-2*sum(v) for v in B], reverse=True)
        assert sum(map(abs,scores)) == 2*n*choose(n-1,(n-1)//2)
        assert [scores.count(n-2*i) for i in range(n+1)] == [
                choose(n,i) for i in range(n+1)]
        # Independent bit errors, and the common sign example
        law = [mass(v,F(1,4)) for v in B]
        assert sum(law) == 1
        assert sum(p*s for p,s in zip(law,[n-2*sum(v) for v in B])) == F(n,2)
        eps = F(1,1 << (4*n))
        assert 4*n*eps > 4*n*eps*(1-eps)
        if n <= 4:
            rows = [{w:mass(tuple(x^y for x,y in zip(s,w)),F(1,4))
                     for w in B} for s in B]
            ratios = channel(rows)
            assert ratios == {F(mul(3,n-j),1<<n):choose(n,j)*F(mul(3,n-j),1<<(2*n))
                              for j in range(n+1)}
            common = [{s:1-eps,tuple(1-x for x in s):eps} for s in B]
            assert channel(common) == {len(B)*(1-eps):1-eps,len(B)*eps:eps}
            for r in range(n+1):
                rows = [{s[:r]:F(1)} for s in B]
                assert channel(rows) == {1 << r:1}
    print("PASS hypercubes n=1..7 and finite channels n=1..4")
check_cube()

def iid():
    p, q = F(1,4), F(3,4)
    h = cost(p,q)
    inside(h, F(23,100), F(231,1000))
    B, W = bits(2), bits(4)
    # Uniform on four sites, including ties.
    cache = {}
    gap = 0
    for t in range(256):
        z = [(t >> (2*i)) & 3 for i in range(4)]
        rows = []
        for s in B:
            sites = {z[2*i+s[i]] for i in range(2)}
            row = {}
            for w in W:
                prob = F(1)
                for j in range(4):
                    b = p if j in sites else q
                    prob *= b if w[j] else 1-b
                row[w] = prob
                gap += prob*(F(sum(w),4)-F(sum(w[z[2*i+s[i]]] for i in range(2)),2))
            rows.append(row)
        terms = channel(rows)
        key = tuple(sorted(terms.items()))
        if key not in cache:
            cache[key] = info(terms)
        if len(set(z)) == 4:
            # One-row likelihood ratios, multiplied independently
            one = {F(1):F(6,16), F(9,5):F(9,16), F(1,5):F(1,16)}
            both = {}
            for x,a in one.items():
                for y,b in one.items():
                    both[x*y] = both.get(x*y,0)+a*b
            assert terms == both
        else:
            assert cache[key][1] < 2*h[0]
    assert gap/(256*4) == F(9,32)
    # Circle likelihoods on a four-cell grid
    def f(w,x):
        return 3 if x == w else F(1,3)
    K = max(sum(f(w,x)*f(w,y) for w in range(4))*F(1,4)
            for x in range(4) for y in range(4))
    assert K == F(7,3) and K*F(3,7) == 1
    print("PASS iid lookup table: 256 supersamples, gap 9/32, K2=7/3")
iid()

def weight(x):
    k = 0
    while x:
        k += 1
        x &= x-1
    return k

def vc():
    # Two locations, one sample, both labels zero by symmetry
    err = 0
    for x,y in bits(2):
        rows = []
        for i in (x,y):
            row = {w:F(1,2) for w in bits(2) if not w[i]}
            err += sum(p*F(sum(w),2) for w,p in row.items())
            rows.append(row)
        assert channel(rows) == ({1:1} if x == y else {1:F(1,2),2:F(1,2)})
    assert err/8 == F(1,4)
    for r in range(1,4):
        m = 1 << (2*r)
        for d in range(1,4):
            b = d*m
            mu = m*mul(F(b-1,b),b*r)
            second = mu + m*(m-1)*mul(F(b-2,b),b*r)
            assert mu >= 1 and second <= mu+mu*mu
            assert 3*mu*mu >= mu+second
    assert (1-F(1,64)-F(1,16))/2-F(1,8) >= F(1,4)
    assert F(4,32) == F(1,8)
    # Every nonempty class on three points
    for mask in range(1,256):
        V = [i for i in range(8) if mask & (1 << i)]
        dim = max(weight(s) for s in range(8)
                  if len({s & i for i in V}) == 1 << weight(s))
        edges = sum(weight(i ^ j)==1 for i in V for j in V if i<j)
        assert edges <= dim*len(V)
    for n in range(5,100):
        assert n-n//5 <= 4*(n//5+1)
    assert 6*5*4 == 120
    print("PASS shattered domain, coupon witnesses, 255 one-inclusion graphs")

vc()

def local():
    for comm in (0,1):
        for r in range(1,5):
            words = {()}
            for i in range(1,6):
                words = {w+(j,) for w in words for j in range(r)
                         if not comm or not w or w[-1] <= j}
                expected = choose(r+i-1,i) if comm else mul(r,i)
                assert len(words) == expected
    # Field of four elements in the basis 1,u with u*u=1+u
    def prod(x,y):
        a,b = x&1,x>>1
        c,d = y&1,y>>1
        return ((a*c+b*d)&1)+2*((a*d+b*c+b*d)&1)
    for x in (1,2,3):
        assert {prod(x,y) for y in range(4)} == set(range(4))
    # Matrices of order two over three free letters, cut at length four
    W = {()}
    for i in range(3):
        W |= {w+(j,) for w in W for j in range(3)}
    A = {(i,j,w) for i in range(2) for j in range(2) for w in W}
    J = {v for v in A if v[2]}
    M = {v for v in A if v[1] or v[2]}
    def times(X,Y):
        return {(i,k,a+b) for i,j,a in X for h,k,b in Y
                if j == h and len(a)+len(b) < 4}
    P = A
    for l in range(4):
        Q = times(P,J)
        assert len(P-Q) == 4*mul(3,l)
        P = Q
    assert not P and len(A) == 160 and len(M-times(J,M)) == 8
    assert times(A,{(0,0,(0,)),(1,1,()),(0,0,(1,)),(1,0,(2,))}) == M
    print("PASS truncated word layers and field of four elements")

local()

def wedge(a,b):
    if a & b:
        return 0,0
    inv = 0
    x = a
    while x:
        i = x & -x
        inv += weight(b & (i-1))
        x -= i
    return (-1 if inv % 2 else 1), a|b

def matrices():
    # Basis products are signed basis elements or zero
    E = range(16)
    for a in E:
        for b in E:
            s,u = wedge(a,b)
            for c in E:
                t,v = wedge(b,c)
                i,x = wedge(u,c)
                j,y = wedge(a,v)
                assert s*i == t*j and (not s*i or x == y)
    assert [sum(weight(a)==i for a in E) for i in range(5)] == [1,4,6,4,1]
    R = range(3)
    A = {(i,j,a) for i in R for j in R for a in E}
    J = {u for u in A if u[2]}
    M = {u for u in A if u[1] or u[2]}
    def times(X,Y):
        return {(i,k,a|b) for i,j,a in X for h,k,b in Y
                if j == h and not a&b}
    P = A
    for l in range(6):
        assert P == {u for u in A if weight(u[2]) >= l}
        if l == 4:
            assert len(P) == 9
        P = times(P,J)
    assert times(M,M) == M and len(A-M) == 3
    assert len(M-times(J,M)) == 18
    # Two matrices, each row containing exactly one term
    X = {(0,0,1),(1,1,0),(2,2,0)}
    Y = {(0,0,2),(1,0,4),(2,0,8)}
    assert times(A,X)|times(A,Y) == M
    print("PASS exterior associativity and M3(exterior 4), top 18, dim J4=9")
matrices()

def chains():
    for n in range(2,9):
        A = {(i,j) for j in range(n) for i in range(j+1)}
        J = {(i,j) for i,j in A if i < j}
        def times(X,Y):
            return {(i,k) for i,j in X for h,k in Y if j==h}
        P = A
        for l in range(n+1):
            assert P == {(i,j) for i,j in A if j-i >= l}
            P = times(P,J)
        for i in range(n):
            M = A-{(i,i)}
            T = M-times(J,M)
            assert max(sum(x==r for x,y in T) for r in range(n)) == 1+(i>0)
            U = {(j,j) for j in range(n) if j != i}
            assert times(A,U | ({(i-1,i)} if i else set())) == M
    print("PASS triangular algebras of orders 2..8")
chains()
print("ALL FINITE CERTIFICATES PASSED")
