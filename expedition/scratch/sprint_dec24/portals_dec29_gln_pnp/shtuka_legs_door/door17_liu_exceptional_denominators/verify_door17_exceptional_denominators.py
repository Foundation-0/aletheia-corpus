"""Exact checks for Door 17. No claims of integral Satake or of new characteristics."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import product
from math import comb, factorial, gcd, lcm, prod


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def quotient(a, b):
    q, r = divmod(a, b)
    check(r == 0, ("nonintegral", a, b))
    return q


def prime_list(n):
    ps = []
    for a in range(2, n+1):
        if all(a % p for p in ps if p*p <= a):
            ps.append(a)
    return tuple(ps)


PRIMES = prime_list(1000)
TYPES = {
    "G2": (1, 5),
    "F4": (1, 5, 7, 11),
    "E6": (1, 4, 5, 7, 8, 11),
    "E7": (1, 5, 7, 9, 11, 13, 17),
    "E8": (1, 7, 11, 13, 17, 19, 23, 29),
}


def cartan(name):
    # Rows pair simple coroots with roots. G2 short first.
    if name == "G2":
        return ((2, -3), (-1, 2))
    if name == "F4":
        return ((2, -1, 0, 0), (-1, 2, -1, 0), (0, -2, 2, -1), (0, 0, -1, 2))
    r = len(TYPES[name])
    edges = {(1, 3), (2, 4)} | {(i, i+1) for i in range(3, r)}
    return tuple(tuple(2 if i == j else -int((min(i,j), max(i,j)) in edges)
                       for j in range(1, r+1)) for i in range(1, r+1))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def positive(a):
    r = len(a)
    todo = [tuple(int(i == j) for i in range(r)) for j in range(r)]
    seen = set(todo)
    while todo:
        x = todo.pop()
        for i, row in enumerate(a):
            y = x[:i] + (x[i]-dot(row, x),) + x[i+1:]
            if y not in seen:
                todo.append(y)
                seen.add(y)
                check(len(seen) <= 240, "root closure bound")
    pos = sorted((x for x in seen if min(x) >= 0), key=lambda x: (sum(x), x))
    check({tuple(-v for v in x) for x in pos} == seen-set(pos), "root signs")
    check(all(all(t <= b for t, b in zip(x, pos[-1])) for x in pos), "highest root")
    return pos


def evaluations(roots):
    # Linear-size addition circuit for positive-root evaluations.
    r = len(roots[0])
    seen = {tuple(int(j == i) for j in range(r)): i for i in range(r)}
    circuit = []
    for x in roots[r:]:
        i, j = next((i, seen[t]) for i in range(r) if x[i] and
                    (t := x[:i]+(x[i]-1,)+x[i+1:]) in seen)
        seen[x] = len(seen)
        circuit.append((i, j))
    check(set(seen)==set(roots) and len(seen)==len(roots), "root addition circuit")
    return circuit


def alcove(marks, k, slack):
    """Simple-root coordinates >= k with weighted excess <= slack."""
    if not marks:
        yield ()
        return
    a = marks[0]
    for j in range(slack//a+1):
        for tail in alcove(marks[1:], k, slack-a*j):
            yield (j+k,)+tail


def witness(roots, p, d):
    r = len(roots[0])
    theta = roots[-1]
    h = sum(theta)+1
    k, s = divmod(p, h)
    # The alcove excess is s. The degree remaining after k discriminants is r(s-1).
    deg = r*(s-1)
    check(k >= 1 and s >= 1 and deg % 2 == d % 2 == 0, "test degree")
    circuit = evaluations(roots)
    f = [prod(x*x-j*j for j in range(k)) % p for x in range(p)]
    sq = [x*x % p for x in range(p)]
    high = [pow(x, d, p) for x in range(p)]
    rows = []
    for point in alcove(theta, k, s):
        values = list(point)
        for i,j in circuit:
            values.append(values[i]+values[j])
        if not rows:
            check(sorted(values)==sorted(dot(point,x) for x in roots), "circuit evaluation")
        a, b, c = 1, 0, 0
        for x in values:
            a = a*f[x] % p
            b += sq[x]
            c += high[x]
        check(a != 0, "shifted discriminant")
        rows.append((a, b % p, c % p))
    for v in range(deg//d+1):
        u = (deg-d*v)//2
        z = sum(a*pow(b, u, p)*pow(c, v, p) for a,b,c in rows) % p
        if z:
            return len(rows), d, u, v, z
    raise ArithmeticError(("no modular witness",p))


def factors(n):
    check(n > 0, "positive factorization")
    rem = n
    result = Counter()
    for p in PRIMES:
        while rem % p == 0:
            rem //= p
            result[p] += 1
        if rem == 1:
            break
    check(rem == 1 and prod(p**v for p,v in result.items()) == n, ("factor range", rem))
    return result


def fmt(n):
    return " ".join(str(p)+(f"^{v}" if v > 1 else "") for p,v in sorted(factors(n).items())) or "1"


def dims(name, roots):
    r = len(TYPES[name])
    return tuple(quotient(prod(sum(x)+x[i] for x in roots), prod(map(sum, roots)))
                 for i in range(r))


def binary_content(pairs):
    """Gcd of the polar entries of a binary (or unary) product of squares."""
    a = [1]
    for x,y in pairs:
        b = [0]*(len(a)+2)
        for j,w in enumerate(a):
            b[j] += x*x*w
            b[j+1] += 2*x*y*w
            b[j+2] += y*y*w
        a = b
    n = len(a)-1
    g = 0
    left = factorial(n)
    for j,w in enumerate(a):
        g = gcd(g, left*w)
        if j < n:
            left = quotient(left*(j+1), n-j)
    return g


def block_bound(roots, d, classes):
    """Gcd over flags from ordered blocks of one or two simple coordinates."""
    r = len(classes)
    support = [sum(1 << i for i,x in enumerate(beta) if x) for beta in roots]
    entries = [1]
    for mask in range(1, 1 << r):
        avail = [i for i in range(r) if mask >> i & 1]
        sub = [beta for beta,s in zip(roots,support) if s & mask == s]
        # Already used columns may correct any nonzero central character.
        lifted = any(c and not (mask >> i & 1) for i,c in enumerate(classes))
        g = 0
        for i in avail:
            for j in avail:
                if i > j:
                    continue
                tail = mask ^ ((1 << i) | (1 << j))
                ci, cj = (0,0) if lifted else (classes[i], classes[j])
                a, b = (d if ci else 1), (d if cj else 1)
                extra = 0
                if i != j and ci and cj:
                    extra = -cj*pow(ci,-1,d) % d
                    b = 1
                pairs = [(x[i]*a, x[j]*b+x[i]*extra if i != j else 0)
                         for x in sub if x[i] or x[j]]
                g = gcd(g, binary_content(pairs)*entries[tail])
        entries.append(g)
    return entries[-1]


def determinant(a):
    if len(a) == 1:
        return a[0][0]
    return sum((-1)**i*x*determinant(tuple(row[:i]+row[i+1:] for row in a[1:]))
               for i,x in enumerate(a[0]) if x)


def weyl_order(a):
    """Index of a simple parabolic via the orbit of a fundamental weight."""
    if not a:
        return 1
    r = len(a)
    start = (0,)*(r-1)+(1,)
    todo = [start]
    seen = set(todo)
    while todo:
        x = todo.pop()
        for j,c in enumerate(x):
            if c:
                y = tuple(v-c*row[j] for row,v in zip(a,x))
                if y not in seen:
                    seen.add(y)
                    todo.append(y)
                    check(len(seen) <= 10000, "fundamental orbit")
    return len(seen)*weyl_order(tuple(row[:-1] for row in a[:-1]))


def e6_table(roots):
    def twist(x):
        a,b,c,d,e,f = x
        return f,b,e,d,c,a

    def parse(x):
        return tuple(map(int, x))

    fixed = set(map(parse, "010100 001110 011110 101111 011210 111111 111211 112221 112321 122321".split()))
    seen = set()
    for row in ("101000 100000", "001100 001000 101000", "101100 101000",
                "011100 001100 101100 001110", "111100 011100 011110",
                "101110 101100 111100", "111110 111100", "111210 111110 111111",
                "112210 111210 111211", "112211 112210"):
        x,y,*rest = map(parse,row.split())
        near = {z for z in roots if sum(z)==sum(y)+1 and all(a >= b for a,b in zip(z,y))}
        check(y in roots and near == {x,*rest} and set(rest) <= fixed | seen,
              ("Liu (12.34)", row))
        seen.add(x)
    check(fixed == {x for x in roots if sum(x)>1 and x==twist(x)}, "E6 fixed roots")
    check(fixed | seen | set(map(twist, seen)) == {x for x in roots if sum(x)>1},
          "E6 folding orbits")
    print("Lemma 12.7 (12.34) | ten fixed roots, ten triangular rows verified")


def full_content(name, roots):
    r = len(roots[0])
    a = {(0,)*r:1}
    for x in roots*2:
        b = Counter()
        for i,v in enumerate(x):
            if v:
                for j,w in a.items():
                    b[j[:i]+(j[i]+1,)+j[i+1:]] += v*w
        a = b
    check(sum(a.values()) == prod(map(sum,roots))**2, "P(1)")
    g = 0
    for j,w in sorted(a.items()):
        n = w*prod(map(factorial,j))
        g = gcd(n,g)
        if name == "G2":
            i,k = j
            # Independent mixed forward difference.
            diff = sum((-1)**(i+k-u-v)*comb(i,u)*comb(k,v)
                       *prod(x*u+y*v for x,y in roots)**2
                       for u in range(i+1) for v in range(k+1))
            check(diff == n, "G2 mixed finite difference")
            print("G2 (copies w1,copies w2), coefficient, polar entry", j,w,n)
    if name == "G2":
        c4 = a[(4,8)]*factorial(4)*factorial(8)
        c6 = a[(6,6)]*factorial(6)**2
        check(1846*c4-439*c6==g, "G2 Bezout")
    print("expanded nonzero terms",len(a),"full mixed gcd",g,fmt(g))
    return g


def factorial_valuation(n,p):
    v = 0
    while n:
        n //= p
        v += n
    return v


def root_invariants(name, exps):
    a = cartan(name)
    r = len(a)
    roots = positive(a)
    dual = positive(tuple(zip(*a)))
    n = len(roots)
    m = 2*n
    h = sum(roots[-1])+1
    check(n == len(dual) == sum(exps) and m == r*h == r*(1+max(exps)), "sizes")
    heights = Counter(map(sum, roots))
    check(heights == Counter(t for e in exps for t in range(1,e+1)), "height partition")
    twice = tuple(map(sum,zip(*dual)))
    check(tuple(dot(c,twice) for c in zip(*a)) == (2,)*r, "simple pairings")
    pairs = [tuple(dot(row,x) for row in a) for x in roots]
    check(all(gcd(*y)==1 for y in pairs), "primitive characters on coroot lattice")
    check(all(dot(y,twice)==2*sum(x) for x,y in zip(roots,pairs)), "all root evaluations")
    W = weyl_order(a)
    check(W == prod(x+1 for x in exps), "|W| from parabolic indices")
    index = determinant(a)
    check(index == {"E6":3,"E7":2}.get(name,1), "lattice index")
    if index == 1:
        classes = (0,)*r
    else:
        classes = next(x for x in product(range(index),repeat=r)
                       if any(x) and all(dot(row,x) % index == 0 for row in a))
    check((sum(classes) % index == 0) == all(c%2==0 for c in twice) == (name != "E7"),
          "rho in coroot lattice")
    # Squared lengths divided by the long squared length, highest root long.
    scales = {"G2":(3,1),"F4":(1,1,2,2)}.get(name,(1,)*r)
    check(all(a[i][j]*scales[j]==a[j][i]*scales[i] for i in range(r) for j in range(r)),
          "root lengths")
    theta_coroot = tuple(quotient(x,b) for x,b in zip(roots[-1],scales))
    check(theta_coroot in dual, "highest-root coroot")
    hv = 1+sum(theta_coroot)
    check([sum(x[i]**2 for x in pairs) for i in range(r)] == [2*hv*b for b in scales],
          "adjoint trace")
    print("r N m h h_dual index W",r,n,m,h,hv,index,W,fmt(W))
    print("theta",roots[-1],"2rho_dual",twice,"classes",classes)
    print("height counts",*[heights[i] for i in range(1,h)])
    if name == "E6":
        e6_table(roots)
    return roots,h,hv,index,classes,W


def repeated(roots, classes, name, index):
    H = prod(map(sum,roots))
    m = len(roots)*2
    if name == "E7":
        dd = dims(name, roots)
        odd = tuple(i for i,b in enumerate(classes) if b)
        check(odd == (1,4,6) and dd == (133,912,8645,365750,27664,1539,56), "E7 fundamental dimensions")
        check(all((sum(classes)+classes[i]) % index == 0 for i in odd), "shifted descent")
        f = gcd(*(dd[i] for i in odd))
        check(f == 8 and gcd(dd[1]**2,dd[6]**2)==f*f, "E7 central gcd")
        print("E7 fundamental dimensions",dd,"odd gcd",f,"least odd dimension",min(dd[i] for i in odd))
    else:
        f = 1
    return factorial(m)*(H*f)**2


def valuations(m, exps, scalar, rep, lower, mixed):
    full = factors(scalar)
    check(set(full) == {p for p in PRIMES if p<=m}, "full support")
    rr, ll, mm = map(factors,(rep,lower,mixed))
    print("q | m! | 2^m | H^2 | abs(E) | repeated gcd | mixed lower | mixed certificate")
    for p in full:
        a = factorial_valuation(m,p)
        b = m if p==2 else 0
        c = 2*sum(factorial_valuation(e,p) for e in exps)
        check(a+b+c==full[p], "Legendre decomposition")
        check(ll[p]<=mm[p]<=rr[p]<=full[p], "valuation divisibility")
        print(p,a,b,c,full[p],rr[p],ll[p],mm[p])


def test_large_primes(roots, W, index, exps):
    r = len(exps)
    h = max(exps)+1
    m = 2*len(roots)
    check(m == r*h, "degree")
    print("q k s alcove_count u v alcove_sum top_coefficient_mod_q")
    gone = []
    for q in PRIMES:
        if not h < q <= m:
            continue
        k,s = divmod(q,h)
        count,d,u,v,z = witness(roots,q,8)
        # Independent point count via the characteristic polynomial (period coprime).
        check(count*W == index*prod(h+s-e for e in exps), ("alcove count",q))
        check(k*m+2*u+d*v==r*(q-1) and z != 0 and W%q and index%q, ("witness",q))
        top = (-1)**r*quotient(W,index)*z % q
        check(top != 0, "truncated product")
        if r == 2:
            direct = 0
            for x,y in product(range(q),repeat=2):
                vals = [a*x+b*y for a,b in roots]
                direct += (prod(w*w-j*j for w in vals for j in range(k))
                           *sum(w*w for w in vals)**u*sum(w**d for w in vals)**v)
            check(direct%q == top, "G2 direct grid")
        print(q,k,s,count,u,v,z,top)
        gone.append(q)
    return gone


def mixed_bounds(name,roots,h,index,classes,rep,gone):
    r = len(classes)
    m = 2*len(roots)
    base = quotient(rep, factorial(m))
    # Strongest bare factorial obstruction for a degree m polynomial in r variables.
    factorial_gcd = [factorial(a) for a in range(m+1)]
    for _ in range(1,r):
        factorial_gcd = [gcd(*(factorial(j)*factorial_gcd[t-j] for j in range(t+1)))
                         for t in range(m+1)]
    lower = lcm(2*base,factorial_gcd[m])
    block = block_bound(roots,index,classes)
    if r <= 4:
        exact = full_content(name,roots)
        check(exact == {"G2":345600,"F4":1342818994461121865318400000000}[name], "mixed gcd")
        check(block % exact == rep % exact == 0, "block consistency")
        bound = exact
    else:
        bound = gcd(rep,block)
    print("block gcd",fmt(block))
    result = prod(p**e for p,e in factors(bound).items() if p not in gone)
    check(bound % result == result % lower == rep % result == 0, "mixed bounds")
    check(set(factors(result)) == set(factors(lower)) == {p for p in PRIMES if p<=h},
          "exact mixed support")
    if r <= 4:
        check(result==exact,"full expansion agrees with prime tests")
    print("generic lower bound",fmt(lower))
    print("mixed certified multiple",fmt(result))
    if r <= 4:
        lower = result
    print("mixed exponent uncertainty divides",fmt(quotient(result,lower)))
    return lower,result


def g2_single(roots,scalar):
    # Permanent for 12 distinct leg slots by subset recursion, no coefficient expansion.
    labels = [(1,0)]*2+[(0,1)]*6+[(1,5),(1,7),(4,3),(18,5)]
    # Door 14 uses a=A and b=B-A, in character coordinates A,B.
    split = {(1,0),(0,1),(-1,-1),(1,-1),(2,1),(1,2)}
    check(determinant(((1,0),(-1,1)))==1, "Door 14 coordinate index")
    split |= {(-x,-y) for x,y in split}
    check({(sign*(i-j),sign*j) for i,j in roots for sign in (-1,1)}==split, "split roots")
    for x,y in labels+[(2,2)]:
        check(sorted(dot(z,(x,x+y)) for z in split)==
              sorted(sign*dot(z,(x,y)) for z in roots for sign in (-1,1)), "Door 14 pairings")
    print("Door 14 | determinant-one change of coordinates | all 12 root pairings agree")
    a = [0]*(1 << len(labels))
    a[0] = 1
    rows = roots+[(-x,-y) for x,y in roots]
    for mask in range(1,len(a)):
        beta = rows[mask.bit_count()-1]
        a[mask] = sum(a[mask^(1<<i)]*dot(beta,weight)
                      for i,weight in enumerate(labels) if mask >> i & 1)
    total = tuple(map(sum,zip(*labels)))
    size = quotient(prod(dot(x,total)+sum(x) for x in roots),prod(map(sum,roots)))
    check(a[-1]==2548039680000 and quotient(scalar,a[-1])==11088, "G2 single tuple")
    check(total==(26,26) and size==27**6 and gcd(a[-1]*size,77)==1,"G2 simultaneous units")
    print("G2 single tuple",labels,"entry",a[-1],fmt(a[-1]),"ratio",fmt(scalar//a[-1]),
          "Cartan dimension",size)


def audit(name,exps):
    print("\n==",name,"==")
    roots,h,hv,index,classes,W = root_invariants(name,exps)
    n = len(roots)
    r = len(exps)
    m = 2*n
    H = prod(map(sum,roots))
    check(H == prod(map(factorial,exps)), "height factorials")
    root_product = prod(-4*sum(x)**2 for x in roots)
    polar = sum((-1)**(m-i)*comb(m,i)*i**m for i in range(m+1))
    check(polar == factorial(m), "support projection")
    E = polar*root_product
    scalar = abs(E)
    check(E == (-1)**n*factorial(m)*2**m*H**2, "signed formula")
    digest = sha256(str(E).encode("ascii")).hexdigest()
    if name == "G2":
        g2_single(roots,scalar)
        check(E == 28252663971840000 == 2**28*3**7*5**4*7*11, "G2 exact")
    else:
        expected = {
            "F4":"082f87dbfff22ab4ff45c0b4d1047f0f8c47d5b00605fee8ad4807571980ef3c",
            "E6":"0760f40f4fb9c2c42ba19561c679fa0639d4ec6b849b45bc43a500a7698107d1",
            "E7":"d23a1e6a3dffb1e4d451c7141909d294cc8bd8eb24c3891072f3293831429225",
            "E8":"2fe1328ec84abc98fe6e995eb2b47d69906f4f42fd6034946b9696a3cc77620f",
        }
        check(digest==expected[name], "Door 12 full signed-decimal hash")
    check(Fraction(1,E)*E==1 and Fraction(1,E).denominator==scalar, "inverse in Q")
    print("H",H,fmt(H))
    print("signed root product",root_product,"absolute factors",fmt(abs(root_product)))
    print("m!",polar,fmt(polar))
    print("signed E",E)
    print("SHA256(signed E)",digest)
    print("|E|",fmt(scalar))
    print("residue-characteristic exclusion product 1 | newly admitted none | theorem ratio 1")
    rad = prod(factors(scalar))
    check(gcd(rad,scalar)==rad and rad**max(factors(scalar).values()) % scalar==0,"localization")
    print("fixed radical",rad,"|E|/rad",fmt(quotient(scalar,rad)))
    degree = 2**n*factorial(n)
    check(degree==sum((-1)**(n-i)*comb(n,i)*(2*i+1)**n for i in range(n+1)), "flag degree")
    check(scalar%degree==degree%W==0, "trace degrees")
    print("flag degree",degree,fmt(degree),"degree/W",fmt(quotient(degree,W)))
    for b in (1,m):
        dim = (2*b+1)**n
        check(prod(Fraction((2*b+1)*sum(x),sum(x)) for x in roots)==dim, "Cartan dimensions")
        print("dim highest weight",2*b,"rho_dual",fmt(dim))
    if name == "E6":
        edges = [dot(row,roots[-1]) for row in cartan(name)]
        check(edges==[0,1,0,0,0,0], "Lemma 15.8 E6 pairing")
        print("E6 absolute line degree in Lemma 15.8", 2*hv)
    print("pinning 2h_dual",2*hv,fmt(2*hv))
    if name == "E6":
        print("Part 4 E6 | adjoint n!, (n+1)! (ambient antisymmetrizers)",
              fmt(factorial(m+r)),"|",fmt(factorial(m+r+1)))
    rep = repeated(roots,classes,name,index)
    print("repeated gcd",fmt(rep),"ratio",fmt(quotient(scalar,rep)))
    minimum = rep*(49 if name=="E7" else 1)
    check(scalar % minimum == 0 if name!="E7" else scalar % minimum != 0, "single-label divisibility")
    print("least nonzero repeated magnitude",fmt(minimum))
    gone = test_large_primes(roots,W,index,exps)
    lower,bound = mixed_bounds(name,roots,h,index,classes,rep,gone)
    print("removed from scalar gcd",*gone)
    print("certified ratio |E|/multiple",fmt(quotient(scalar,bound)))
    mixed_rad = prod(factors(bound))
    print("minimal mixed localization",mixed_rad,"|E|/mixed_rad",fmt(quotient(scalar,mixed_rad)))
    valuations(m,exps,scalar,rep,lower,bound)
    return len(gone)


def main():
    print("Door 17 | q is an arithmetic test prime, not an excluded characteristic")
    count = sum(audit(name,exps) for name,exps in TYPES.items())
    check(count == 92, "number of prime tests")
    print("\nPASS | 5 types |",count,"mixed witnesses | no newly admitted characteristics")


if __name__ == "__main__":
    main()
