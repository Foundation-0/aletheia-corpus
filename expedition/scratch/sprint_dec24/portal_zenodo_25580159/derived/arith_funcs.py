def arithmetic():
    """Outward-rounded log intervals, finite ray, mod-2 kernels, height audit."""
    from bisect import bisect_right
    from math import gcd, isqrt

    scale = 10**19
    terms = 20
    # 2 atanh(z) on [0,1/3]. Each floor costs < 1 scaled unit.
    check(9 * scale < 4 * (2 * terms + 1) * 3**(2 * terms + 1), "log series tail")

    def log_part(a, b):
        u, v = a-b, a+b
        x, y = u*u, v*v
        total = 0
        for k in range(1, 2*terms, 2):
            total += (2*scale*u)//(k*v)
            u *= x
            v *= y
        return total

    l2 = log_part(2, 1)

    def log_iv(n):
        e = n.bit_length() - 1
        lo = l2*e + log_part(n, 1 << e)
        return lo, lo+(terms+1)*(e+1)

    def lo(n):
        return Q(log_iv(n)[0], scale)

    def hi(n):
        return Q(log_iv(n)[1], scale)

    # Machin's identity, alternating bounds. Euler's constant by integral test.
    def atan_sum(n, m):
        return sum(Q((-1)**j, (2*j+1)*n**(2*j+1)) for j in range(m))

    check(16*atan_sum(5, 6)-4*atan_sum(239, 3) > Q(314159, 100000), "pi lower")
    n = 8192
    hn = sum(scale//j for j in range(1, n+1))
    gmin = Q(hn, scale)-hi(n)-Q(1,n)
    gmax = Q(hn+n, scale)-lo(n)
    lp = lo(2*314159)-hi(100000)
    kmax = 2+gmax-lp-lo(2)
    vmax = -2*gmin-2*lp-25*lo(2)+6*hi(3)+10*hi(5)
    check(kmax < Q(47,1000) and vmax < Q(54,100) and 47*54 < 16**2*10,
          "RH zero sums K,V and sqrt(KV) < 0.16")
    check(Q(14142,10000)**2 < 2 and Q(17321,10000)**2 > 3 and
          2*(2*14142-10000-17321) > 1900, "square term > 0.19")
    check(Q(6,5)**4 > 2 and Q(4,3)**4 > 3 and 1+2*Q(6,5)+Q(4,3) < 5 and
          (19-16)*16 > 47, "RH tail positive for X >= 16^4")

    # Prefix sums of rigorous upper bounds on (log r)/r.
    limit = 200000
    sieve = bytearray([1])*(limit+1)
    for p in range(2, isqrt(limit)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes((limit-p*p)//p+1)
    primes = [p for p in range(2, limit+1) if sieve[p]]
    stop = bisect_right(primes, 2*16**4)
    check(3*primes[stop] <= 2*limit, "prime cutoff includes entire final tent")
    s0, s1 = [0], [0]
    for p in primes:
        weight = (log_iv(p)[1]+p-1)//p
        s0.append(s0[-1]+weight)
        s1.append(s1[-1]+p*weight)
    lower_C = log_iv(27)[0]-log_iv(16)[1]
    for j,p in enumerate(primes[:stop+1], 1):
        i = bisect_right(primes, p//2)
        k = bisect_right(primes, 3*p//2)
        upper_U = 2*(s1[j]-s1[i])-p*(s0[j]-s0[i])+3*p*(s0[k]-s0[j])-2*(s1[k]-s1[j])
        check(p*lower_C > upper_U, "prime-center inequality")
    dmin = 3*(lo(27)-hi(16))-hi(2)/2-hi(3)
    dmax = 3*(hi(27)-lo(16))-lo(2)/2-lo(3)
    check(dmin > 0 and 6*Q("0.050850816057")**2 < dmin**2 <= dmax**2 <
          6*Q("0.050850816058")**2, "upward-rounded mu(3)")
    print(f"RH finite only: {stop+1} centers through {primes[stop]} pass; mu(3)<0.050850816058."
          " Analytic tail constants checked; tail argument assumes RH.")

    pts = [(4,3),(5,-2),(6,-1),(8,7)]
    check(all(y*y+x*y == x**3-x*x-79*x+289 for x,y in pts), "curve points")
    kern, trace = {}, {}
    for p in primes[1:]:
        if p > 3500:
            break
        roots = {}
        for t in range(p):
            roots.setdefault((t*t)%p, []).append(t)
        disc = [(4*x**3-3*x*x-316*x+1156)%p for x in range(p)]
        trace[p] = p-sum(len(roots.get(d,())) for d in disc)
        if p > 493:
            continue

        def add(A, B):
            if A is None or B is None:
                return A if B is None else B
            x,y = A
            u,v = B
            if x != u:
                m = (v-y)*pow(u-x,-1,p)%p
            elif (y+v+x)%p == 0:
                return None
            else:
                m = (3*x*x-2*x-79-y)*pow(2*y+x,-1,p)%p
            z = (m*m+m+1-x-u)%p
            return z, (m*(x-z)-y-z)%p

        doubles = {None}
        for x,d in enumerate(disc):
            for t in roots.get(d,()):
                A = (x, (t-x)*((p+1)//2)%p)
                doubles.add(add(A,A))
        sums = [None]
        for x,y in pts:
            sums += [add(A,(x%p,y%p)) for A in sums]
        kern[p] = {m for m,A in enumerate(sums) if A in doubles}
    check(kern[17] == {0,1,14,15} and kern[29] == {0,6,10,12}, "actual mod-p kernels")
    check(trace[17]*trace[29] == 36 and (trace[17]**2-17)*(trace[29]**2-29) == 133, "Hecke")
    first = {}
    for n in range(1,494):
        kernel = set(range(16))
        for p,K in kern.items():
            if n%p == 0:
                kernel &= K
        first.setdefault(5-len(kernel).bit_length(), n)
    check([first[r] for r in range(5)] == [1,5,17,85,493], "first detection")
    prod = Q(4,2)  # p=2, singular cubic including the singular point and infinity
    for p,ap in trace.items():
        prod *= Q(p+1-ap,p)
    check(prod*10**6//1 == 9012572081, "finite BSD product")
    print(f"BSD actual mod-p reductions: K17/K29 and m0..4 pass. P(3500) incl. 2, floor(10^6 P)={prod*10**6//1}")

    # Degree-seven Bezout certificates. Coefficients in ascending a-power.
    f,g = [7108,-2312,158,0,1], [1156,-316,-3,4,0]
    D = 468892
    certs = [(0,[5065,24,-48,0,-30738,1580,3,12]),
             (7,[-1479254592,168572080,35426656,468892,9095624256,-1508676208,-67306752,-8856664])]
    for r,c in certs:
        for k in range(8):
            check(sum(c[4*i+j]*poly[k-j] for i,poly in enumerate((f,g)) for j in range(4)
                      if 0 <= k-j <= 4) == D*(k == r), "duplication Bezout")
        check(max(sum(map(abs,v)) for v in (c,f,g)) < Q(8,3)**24, "duplication defect < 24")

    def height_interval(x):
        a,b = x.numerator,x.denominator
        for _ in range(8):
            a,b = (a**4+158*a*a*b*b-2312*a*b**3+7108*b**4,
                   4*a**3*b-3*a*a*b*b-316*a*b**3+1156*b**4)
            h = gcd(gcd(a,D),b)
            a,b = a//h,b//h
        k = max(abs(a),abs(b)).bit_length()
        return ((k-1)*lo(2)-8)/(2*4**8), (k*hi(2)+8)/(2*4**8)

    G = [[588241,-83813,108335,62],[-83813,601313,27516,-237953],
         [108335,27516,491856,-213130],[62,-237953,-213130,756377]]
    for i,(x,y) in enumerate(pts):
        for j,(u,v) in enumerate(pts[:i+1]):
            if i == j:
                l,h = height_interval(x)
            else:
                def sum_h(t):
                    m = Q(y-t,x-u)
                    return height_interval(m*m+m+1-x-u)
                a,b = sum_h(v)
                c,d = sum_h(-u-v)
                l,h = (a-d)/4,(b-c)/4
            tol = 70 if i == j else 40
            check(G[i][j]-tol < 10**6*l <= 10**6*h < G[i][j]+tol, "height interval")
    # G0 > 0.1 I via Sylvester. Max row error < 190e-6 < 0.1/500.
    A = [[Q(G[i][j],10**6)-Q(i==j,10) for j in range(4)] for i in range(4)]
    for i in range(4):
        check(A[i][i] > 0, "G0 > 0.1 I")
        for j in range(i+1,4):
            for k in range(i+1,4):
                A[j][k] -= A[i][k]*A[j][i]/A[i][i]
    print("BSD eight duplications: half-height convention; ||G-G0||_2 < 190/10^6, both relative bounds pass.")
