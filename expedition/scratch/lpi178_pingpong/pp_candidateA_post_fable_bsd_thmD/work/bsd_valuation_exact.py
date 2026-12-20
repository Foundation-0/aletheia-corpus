"""Exact descent certificates and finite arithmetic tests. Run with Python 3."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from functools import lru_cache
from math import comb, gcd, isqrt, lcm, prod


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))


def factors(n):
    check(n != 0, "zero factorization")
    n = abs(n)
    out = {}
    i = 2
    while i * i <= n:
        while n % i == 0:
            out[i] = out.get(i, 0) + 1
            n //= i
        i += 1
    if n > 1:
        out[n] = 1
    return out


def vp(x, p):
    x = F(x)
    check(prime(p) and x, "valuation domain")
    n, d = x.numerator, x.denominator
    v = 0
    while n % p == 0:
        v += 1
        n //= p
    while d % p == 0:
        v -= 1
        d //= p
    return v


def mod(x, m):
    return x.numerator * pow(x.denominator, -1, m) % m


def rank2(rows):
    pivots = {}
    for r in rows:
        while r:
            i = r.bit_length()
            if i not in pivots:
                pivots[i] = r
                break
            r ^= pivots[i]
    return len(pivots)


def norm(a, b, c, i, j, k):
    # Columns of multiplication by i+j*z+k*z^2 in the power basis.
    l, m, n = -c*k, i-b*k, j-a*k
    u, v, w = -c*n, l-b*n, m-a*n
    return i*(m*w-n*v)-l*(j*w-k*v)+u*(j*n-k*m)


def cubic_bound(E, delta):
    a1, a2, a3, a4, a6 = E
    if delta == -433:
        check(E == (1, 0, 0, 0, 1), "reciprocal cubic")
        a, b, c = 0, 1, 8
    else:
        check(a1 == 0 and a3 == 1, "scaled cubic")
        a, b, c = 2*a2, 4*a4, 8*a6+2
    def f(x):
        return x**3+a*x*x+b*x+c
    D = a*a*b*b-4*b**3-4*a**3*c-27*c*c+18*a*b*c
    check(D == 4*delta and prime(abs(delta)), "discriminant")
    check(all(f(i) for i in range(-c, c+1)), "irreducibility")
    two = [i for i in (0, 1) if f(i) % 2 == 0]
    check(all((3*i*i+2*a*i+b) % 2 or f(i) % 4 for i in two), "Dedekind at two")
    # Minkowski, using pi > 3. Include all primes up to the rounded-down bound.
    lim = isqrt(4*abs(D))//9 if D > 0 else isqrt(64*abs(D))//27
    primes = [p for p in range(3, lim+1) if prime(p)]
    check(all(D % p for p in primes), "odd unramified")
    roots = [(p, x) for p in primes for x in range(p) if f(x) % p == 0]
    rows = []
    for i, j, k in product(range(-5, 6), range(-5, 6), range(3)):
        if (i, j, k) == (0, 0, 0):
            continue
        n = abs(norm(a, b, c, i, j, k))
        while n % 2 == 0:
            n //= 2
        if n == 1 or any(n % (p*p) == 0 for p in primes):
            continue
        hits = [t for t, (p, x) in enumerate(roots) if (i+j*x+k*x*x) % p == 0]
        if prod(roots[t][0] for t in hits) == n:
            rows.append(sum(1 << t for t in hits))
    rho = rank2(rows)
    bound = (3 if D > 0 else 2) + len(two) + len(roots) - rho - 2
    print("  cubic", (a,b,c), "Minkowski", lim, "generators", len(roots),
          "relation rank", rho, "Sel2 dimension <=", bound)
    return bound


def invariants(E):
    a,b,c,d,e = E
    B,C,D = a*a+4*b, a*c+2*d, c*c+4*e
    H = B*D-C*C
    check(H % 4 == 0, "integral b8")
    return B, C, D, B*B-24*C, -B*B*(H//4)-8*C**3-27*D*D+9*B*C*D


def semistable(E):
    a,b,c,d,e = E
    B,C,D,c4,delta = invariants(E)
    check(gcd(c4, delta) == 1, "minimal semistable")
    local = []
    for q, n in factors(delta).items():
        singular = [(x,y) for x in range(q)
                    for y in (range(2) if q == 2 else [(-(a*x+c)*pow(2,-1,q)) % q])
                    if (2*y+a*x+c) % q == 0 and (a*y-3*x*x-2*b*x-d) % q == 0
                    and (y*y+(a*x+c)*y-x**3-b*x*x-d*x-e) % q == 0]
        check(len(singular) == 1, "unique node")
        x = singular[0][0]
        slopes = [t for t in range(q) if (t*t+a*t-3*x-b) % q == 0]
        check(len(slopes) in (0,2), "nodal tangent")
        local.append((q,n,bool(slopes),n if slopes else gcd(2,n)))
    return local


def ap(E, p):
    B,C,D,_,delta = invariants(E)
    check(p > 2 and prime(p) and delta % p, "good odd prime")
    squares = {x*x % p for x in range(p)}
    values = [(4*x**3+B*x*x+2*C*x+D) % p for x in range(p)]
    return sum(0 if v == 0 else -1 if v in squares else 1 for v in values)


def on(E, P):
    a,b,c,d,e = E
    x,y = P
    return y*y+(a*x+c)*y == x**3+b*x*x+d*x+e


def add(E, P, Q):
    if P is None or Q is None:
        return P if Q is None else Q
    a,b,c,d,_ = E
    x,y = P
    z,w = Q
    if x == z and y+w+a*x+c == 0:
        return None
    s = F(w-y, z-x) if x != z else F(3*x*x+2*b*x+d-a*y, 2*y+a*x+c)
    u = s*s+a*s-b-x-z
    R = (u, -y+s*(x-u)-a*u-c)
    check(on(E,R), "group law")
    return R


def mul(E, n, P):
    R = None
    while n:
        if n % 2:
            R = add(E,R,P)
        n //= 2
        if n:
            P = add(E,P,P)
    return R


def witnesses(E, pts, t):
    B,C,D,_,delta = invariants(E)
    rows, data, g = [], [], 0
    for p in (3,5,7,11,13):
        if delta % p == 0:
            continue
        g = gcd(g, p+1-ap(E,p))
        for z in range(p):
            if (4*z**3+B*z*z+2*C*z+D) % p:
                continue
            row = 0
            for j,(x,_) in enumerate(pts):
                u = (mod(x,p)-z) % p or (12*z*z+2*B*z+2*C) % p
                check(u, "separable")
                row |= int(pow(u,(p-1)//2,p) != 1) << j
            if rank2(rows+[row]) > len(rows):
                data.append((p,z,row))
                rows.append(row)
    check(t == g and len(rows) == len(pts), "torsion and Kummer independence")
    print("  torsion", g, "Kummer (prime, root, bitmask)", data)


def det(M):
    if not M:
        return 1
    return sum((-1)**i*x*det([r[:i]+r[i+1:] for r in M[1:]])
               for i,x in enumerate(M[0]))


def ordinary(E, pts, local, p=7):
    a = ap(E,p)
    m = lcm(p+1-a, *(c for _,_,_,c in local))
    check(a % p and m % p, "ordinary nonanomalous")
    def height(P):
        x,y = mul(E,m,P)
        D = isqrt(x.denominator)
        check(D*D == x.denominator and D % p == 0, "formal point")
        t = F(-x,y)
        u = mod((t/D)*(1+E[0]*t/2), p*p)
        check(u % p, "unit")
        log = (pow(u,p-1,p*p)-1)
        check(log % p == 0, "log")
        return -2*(log//p)*pow((p-1)*m*m,-1,p) % p
    h = [height(P) for P in pts]
    M = [[h[i] if i == j else
          (height(add(E,P,Q))-h[i]-h[j])*pow(2,-1,p) % p
          for j,Q in enumerate(pts)] for i,P in enumerate(pts)]
    for i,P in enumerate(pts):
        check(height(add(E,P,P)) == 4*h[i] % p, "quadratic height")
    alpha = a % p
    for k in range(1,5):
        alpha = (alpha-(alpha*alpha-a*alpha+p)*pow(2*alpha-a,-1,p**(k+1))) % p**(k+1)
    check((alpha*alpha-a*alpha+p) % p**5 == 0, "unit root")
    check(alpha % p != 1 and vp(p+1-a,p) == vp(alpha-1,p), "ordinary multiplier")
    print("  p",p,"m",m,"height/p mod p",M,"det",det(M)%p)
    return det(M) % p


CASES = [
    ("389a1",389,(0,1,1,-2,0),[(-1,1),(0,0)],None,2,1,107),
    ("433a1",433,(1,0,0,0,1),[(-1,0),(0,1)],None,2,1,89),
    ("2454 A",2454,(1,1,0,-6,0),[(-3,3),(-2,4)],(0,0),2,4,13),
    ("2454 B",2454,(1,1,0,24,30),[(-1,3),(1,7)],(F(-5,4),F(5,8)),2,2,13),
    ("5077a1",5077,(0,0,1,-7,6),[(-2,3),(-1,3),(0,2)],None,3,1,37),
]


def curves():
    for label,N,E,P,T,r,C,ss in CASES:
        check(all(on(E,Q) for Q in P), "points")
        if T:
            check(on(E,T) and add(E,T,T) is None, "rational two-torsion")
        local = semistable(E)
        check(prod(z[0] for z in local) == N and prod(z[3] for z in local) == C,
              "conductor and components")
        delta = invariants(E)[-1]
        t = 2 if T else 1
        print(label,"delta",delta,"(q,n,split,c)",local,"v2 arithmetic",vp(F(C,t*t),2))
        witnesses(E,P+([T] if T else []),t)
        if not T:
            check(cubic_bound(E,delta) == r, "sharp cubic bound")
        else:
            A,B = 5,-96
            dual = A*A-4*B
            check(prime(dual) and A*A < dual, "positive dual quadratic")
            for x in range(4):
                X = 4*x+(5 if T[0] else 0)
                b,c,d = invariants(E)[:3]
                check(16*(4*x**3+b*x*x+2*c*x+d) ==
                      X*(X*X+(-2*A if T[0] else A)*X+(dual if T[0] else B)),
                      "isogeny models")
            check(1+len(factors(B))+len(factors(dual)) == r+2, "descent dimension")
        check(len(P) == r and ap(E,ss) == 0, "rank lower bound and supersingular")
        # F has trace zero, determinant 1/ss. Its two coordinates mix.
        frob = [[0,-F(1,ss)],[1,0]]
        mult = [[int(i == j)-frob[i][j] for j in range(2)] for i in range(2)]
        check(det(mult) == F(ss+1,ss) and vp(det(mult)**2,ss) == -2,
              "supersingular determinant")
        print("  supersingular",ss,"v(det(1-F)^2)",vp(det(mult)**2,ss))
        h = ordinary(E,P,local)
        check(h == {389:6,-433:6,14724:6,-1003686:3,5077:1}[delta], "height regression")
        if delta == 14724:
            first = h
        if delta == -1003686:
            check(h == 4*first % 7, "isogeny regulator residue")


def components():
    # Frobenius fixed points by geometric component group.
    def cyclic(n, sign):
        return sum((sign*i-i) % n == 0 for i in range(n))
    def klein_images():
        return {1+sum(i == j for i,j in enumerate(s))
                for s in product(range(3),repeat=3) if len(set(s)) == 3}
    for n in range(1,513):
        check(cyclic(n,1) == n and cyclic(n,-1) == gcd(n,2), "multiplicative")
    check(klein_images() == {1,2,4}, "I0*")
    types = {"II":1,"III":2,"IV":3,"IV*":3,"III*":2,"II*":1}
    for name,n in types.items():
        check({cyclic(n,s) for s in (-1,1)} == (set([n]) if n <= 2 else {1,3}),
              name)
    check({cyclic(4,s) for s in (-1,1)} == {2,4}, "odd I_n star")
    check({2+sum(i == j for i,j in enumerate(s)) for s in [(0,1),(1,0)]}
          == {2,4}, "positive even I_n star")
    groups = [(n,) for n in [*range(1,11),12]]+[(2,2*n) for n in range(1,5)]
    orders = [prod(G) for G in groups]
    check(len(groups) == 15 and lcm(*orders) == 5040, "Mazur orders")
    for p,hi in [(2,8),(3,4),(5,2),(7,2),(11,0)]:
        check(max(2*vp(t,p) for t in orders) == hi, "torsion envelope")
        for G in groups:
            for n in range(1,6):
                killed = prod(gcd(m,p**n) for m in G)
                check(vp(killed,p) == sum(min(n,vp(m,p)) for m in G), "torsion layer")
    print("component fixed points checked through I_512, additive types and 15 torsion groups")


def towers():
    count = 0
    for p in (2,3,5):
        for size in range(4):
            for exps in combinations_with_replacement(range(1,6),size):
                sha = p**(2*sum(exps))
                for r in (2,3,4):
                    # Simulated torsion and lattice defects, including nonsaturation.
                    tors = (2,8)
                    defects = (0,2)+(1,)*(r-2)
                    last, width = 0, len(exps)
                    for n in range(1,8):
                        m = p**n
                        K = m**r*prod(gcd(t,m) for t in tors)
                        X = prod(gcd(m,p**e)**2 for e in exps)
                        Sel = K*X
                        image = K//prod(gcd(m,p**e) for e in defects)
                        b = vp(F(Sel,K),p)
                        loss = sum(min(e,n) for e in defects)
                        check(vp(F(Sel,image),p) == b+loss, "Selmer index")
                        check(b-last == 2*sum(e>=n for e in exps) <= 2*width, "width")
                        check((b == last) == (p**last == sha), "plateau")
                        check(b <= vp(sha,p) <= b+max(0,5-n)*(b-last), "bounded exponent")
                        width,last = (b-last)//2,b
                        count += 1
    # Finite alternating planes, including residue characteristic two.
    for m in (2,3,4,5,8,9):
        plane = list(product(range(m),repeat=2))
        for x,y in plane:
            check((x*y-y*x) % m == 0, "alternation")
            check(all((x*v-y*u) % m == 0 for u,v in plane) == (x == y == 0),
                  "zero radical")
    print(count,"synthetic Selmer layers, 6 alternating planes")


def comparisons():
    # A non-split integral decomposition: gamma swaps two basis vectors.
    # c sends a diagonal generator to twice a coinvariant generator.
    check(abs(det([[1,1],[1,-1]])) == 2, "gluing index")
    for p in (2,3,5,7):
        for f in (1,2,3):
            q = p**f
            # To model weight two with slopes 0,2 use X^2-X+q^2.
            N = 1-F(1,q)+F(q*q,q*q)
            check(vp(N,p) == -f and q*N == 2*q-1, "slope correction")
            for ell in (2,3,5,7,11,13):
                check(vp(N,ell) == vp(2*q-1,ell)-(f if ell == p else 0),
                      "valuation comparison")
    for p in (2,3,5,7):
        for d,r,i,w,c,t in product((1,2),range(2,5),range(7),(-1,0,1),range(-2,3),(-1,0,1)):
            if i > d*r:
                continue
            jump = 2*i-r*d-w-c+2*t
            check((jump % 2 == 0) == ((w+c+r*d) % 2 == 0), "isogeny parity")
            check(F(p)**jump == (F(p)**i)**2*F(p)**(2*t)/(F(p)**(r*d+w+c)),
                  "isogeny exponents")
    # Synthetic quadratic base change. Kernel and cokernel killed by two
    # cancel away from two, even when the source and target orders differ.
    for u,v,k,h in product(range(4),repeat=4):
        if k > 2*u+2*v or (h-k) % 2:
            continue
        X,Y = 6**(2*u),10**(2*v)
        Z = X*Y*F(2)**(h-k)
        check(Z.denominator == 1 and isqrt(Z.numerator)**2 == Z, "twist order")
        for p in (2,3,5,7):
            check(vp(Z,p)-vp(X,p)-vp(Y,p) == (h-k if p == 2 else 0),
                  "quadratic decomposition")
    print("determinant, isogeny and quadratic comparison models passed")


def symbol_test(N, E, r, p=7):
    # Oriented edge {b/d,a/c} with ad-bc=1. Index by [c:d].
    frob_q = next(q for q in (3,5,7,11,13,17,19) if N%q and p!=q and
                  pow(ap(E,q)**2-4*q,(p-1)//2,p) == p-1)
    print("level", N, "p",p,"irreducible Frobenius at",frob_q)
    primes = list(factors(N))
    check(prod(primes) == N, "squarefree level")

    @lru_cache(maxsize=65536)
    def index(c,d):
        idx = 0
        for q in primes:
            if c % q == 0:
                check(d % q, "primitive row")
                z = q
            else:
                z = d*pow(c,-1,q) % q
            idx = idx*(q+1)+z
        return idx

    # Lift primitive bottom rows; find a,b by Euclid.
    size = prod(q+1 for q in primes)
    reps = {}
    for c in range(1,N+1):
        if N % c:
            continue
        for d in range(N//c):
            while gcd(c,d) != 1:
                d += N//c
            reps[index(c,d)] = (c,d)
    check(len(reps) == size, "projective rows")

    piv = {}
    def impose(terms):
        row = {}
        for j,k in terms:
            row[j] = (row.get(j,0)+k) % p
        row = {j:k for j,k in row.items() if k}
        while row:
            i = max(row)
            b = row.pop(i)
            if i not in piv:
                inv = pow(b,-1,p)
                piv[i] = {j:-v*inv % p for j,v in row.items()}
                return
            for j,v in piv[i].items():
                z = (row.get(j,0)+b*v) % p
                if z:
                    row[j] = z
                else:
                    row.pop(j,None)

    for i,(c,d) in reps.items():
        impose([(i,1),(index(d,-c),1)])
        impose([(i,1),(index(d,-c-d),1),(index(-c-d,c),1)])
        impose([(i,1),(index(-c,d),-1)])
    impose([(index(0,1),1)])  # central symbol vanishes, as assumed
    free = [i for i in range(size) if i not in piv]
    print(N,"Manin dimension",len(free))
    for i in range(size):
        if i in piv:
            row = {}
            for j,v in piv[i].items():
                for u,w in piv.get(j,{j:1}).items():
                    row[u] = (row.get(u,0)+v*w)%p
            piv[i] = {j:k for j,k in row.items() if k}
    @lru_cache(maxsize=None)
    def path(x,y):
        # infinity -> x/y, via regular continued fractions
        if not y:
            return ()
        if y < 0:
            x,y = -x,-y
        x %= y
        u,v,sign = 1,0,-1
        out = []
        while y:
            a,b = divmod(x,y)
            x,y = y,b
            u,v = v,u+a*v
            out.append((index(v,sign*u),1))
            sign = -sign
        return tuple(out)

    def hecke(ell, trace, i, c, d):
        a = pow(d,-1,c)
        b = (a*d-1)//c
        terms = [(i,-trace)]
        for x,y,s in ((a,c,1),(b,d,-1)):
            for j in range(ell):
                terms.extend((k,s*v) for k,v in path(x+j*y,ell*y))
            if N % ell:
                terms.extend((k,s*v) for k,v in path(ell*x,y))
        return terms

    tested = []
    for ell in (2,3,5,11,13,17,19):
        if ell == p:
            continue
        if ell == 2:
            a,b,c,d,e = E
            trace = 2-sum((y*y+(a*x+c)*y-x**3-b*x*x-d*x-e)%2==0
                          for x in range(2) for y in range(2))
        elif N % ell:
            trace = ap(E,ell)
        else:
            trace = next(1 if split else -1 for q,_,split,_ in semistable(E) if q==ell)
        tested.append((ell,trace))
        for i in free:
            c,d = reps[i]
            impose(hecke(ell,trace,i,c,d))
            if len(piv) >= size-1:
                break
        print("T",ell,"dimension",size-len(piv))
        if len(piv) >= size-1:
            break
    check(len(piv) == size-1, "symbol line")
    vec = []
    for i in range(size):
        vec.append(sum(v*vec[j] for j,v in piv[i].items())%p if i in piv else 1)
    # Independently evaluate every relation on the resulting line, even
    # for edges not needed to isolate it during elimination.
    for i,(c,d) in reps.items():
        check((vec[i]+vec[index(d,-c)]) % p == 0 and
              (vec[i]+vec[index(d,-c-d)]+vec[index(-c-d,c)]) % p == 0 and
              vec[i] == vec[index(-c,d)], "Manin relation")
        for ell,trace in tested:
            check(sum(vec[j]*v for j,v in hecke(ell,trace,i,c,d)) % p == 0,
                  "Hecke relation")
    check(vec[index(0,1)] == 0 and any(vec), "central and primitive")
    def phi(x,y):
        return sum(vec[j]*v for j,v in path(x,y))%p
    alpha = ap(E,p) % p
    coeff = [0]*p
    for a in range(1,p*p):
        if a%p == 0:
            continue
        z = ((pow(a,p-1,p*p)-1)//p)*pow(p-1,-1,p)%p
        mu = (alpha*phi(a,p*p)-phi(a,p))*pow(alpha,-3,p) if alpha else phi(a,p*p)
        for k in range(p):
            coeff[k] = (coeff[k]+comb(z,k)*mu)%p
    for a in range(1,p):
        check((sum(phi(a+j*p,p*p) for j in range(p))+phi(a,1)
              -alpha*phi(a,p)) % p == 0, "distribution relation")
    print("p",p,"ordinary" if alpha else "theta at p^2",coeff[:7])
    check(coeff[:r] == [0]*r and coeff[r] != 0, "first nonzero residue")
    return coeff[r]


def modular_symbols():
    for _,N,E,_,_,r,_,ss in CASES:
        if N == 2454 and E[3] > 0:
            continue  # same newform
        check((symbol_test(N,E,r),symbol_test(N,E,r,ss)) ==
              {389:(2,64),433:(1,36),2454:(2,12),5077:(6,2)}[N],
              "primitive symbols")


if __name__ == "__main__":
    curves()
    modular_symbols()
    components()
    towers()
    comparisons()
    print("PASS")
