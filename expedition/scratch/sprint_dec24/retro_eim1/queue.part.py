
def check_queue():
    """Direct arrival and load enumeration, matrix determinants and exact null controls."""
    from collections import Counter, defaultdict
    from fractions import Fraction as F
    from itertools import product, combinations_with_replacement
    from math import comb
    from random import Random

    def need(condition, label):
        if not condition:
            raise ArithmeticError("queue/waves: " + str(label))

    # The finite PF matrix, checked against the independently evaluated Sylvester determinant.
    def det(a):
        a = [list(map(F, row)) for row in a]
        z = F(1)
        for i in range(len(a)):
            j = next((j for j in range(i, len(a)) if a[j][i]), None)
            if j is None:
                return F(0)
            if i != j:
                z = -z
                a[i], a[j] = a[j], a[i]
            z *= a[i][i]
            for j in range(i+1, len(a)):
                if a[j][i]:
                    v = a[j][i] / a[i][i]
                    a[j] = [x-v*y for x, y in zip(a[j], a[i])]
        return z

    polynomials = [
        [1,-6,1], [4,-56,24,-3], [27,-680,540,-160,16],
        [256,-10128,12800,-6600,1500,-125],
        [3125,-178542,328125,-257040,98280,-18144,1296]]
    for B, co in enumerate(polynomials, 2):
        A = [[F(j == i+1) for j in range(B)] for i in range(B-1)]
        A.append([F(1, B-1)]+[F(2, B-1)]*(B-1))
        M = [[F(0)]*B for _ in range(B)]
        for k in range(B, 0, -1):
            M = [[sum(a*b for a, b in zip(row, col)) + k*(i == j)
                  for j, col in enumerate(zip(*A))] for i, row in enumerate(M)]
        for z in range(-1, B+2):
            value = sum(v*z**(B-i) for i, v in enumerate(co))
            need(co[0]*det([[z*(i == j)-x for j, x in enumerate(row)]
                            for i, row in enumerate(M)]) == value, ("char", B, z))
            P = [1]*(B-1)+[1-z,z]
            Q = [(B-i)*x for i, x in enumerate(P[:-1])]
            syl = [[0]*i+P+[0]*(B-2-i) for i in range(B-1)]
            syl += [[0]*i+Q+[0]*(B-1-i) for i in range(B)]
            need(-det(syl) == value, ("res", B, z))
        # rational isolation of the unique minimizer, and independently of the log table
        lo, hi = F(1), F(3)
        for _ in range(42):
            x = (lo+hi)/2
            g = sum(x**i for i in range(1, B+1))
            d = sum(i*x**(i-1) for i in range(1, B+1))
            if d*(x-1) > g:
                hi = x
            else:
                lo = x
        der = lambda t: sum(i*t**(i-1) for i in range(1, B+1))
        val = lambda t: sum(v*t**(B-i) for i, v in enumerate(co))
        need(val(der(lo)) < 0 < val(der(hi)), ("isolation", B))
        if B == 2:
            need((lo-1)**2 < 2 < (hi-1)**2 and M == [[1,2],[2,5]], "Pell")
    print("PASS queue.pf B=2..6 companion=elimination, Pell and rational brackets")

    # Independent exponential bracket via Taylor coefficients, on [1,2].
    from math import factorial
    def ex(t):
        e = sum(t**k/factorial(k) for k in range(35))
        return e, e+2*t**35/factorial(35)
    a,b = F(1),F(2)
    for _ in range(48):
        t = (a+b)/2
        u,v = ex(t)
        if u*(2-t)>2:
            a=t
        elif v*(2-t)<2:
            b=t
        else:
            raise ArithmeticError("Taylor interval too wide")
    kl,ku = (ex(a)[0]-1)/b**2,(ex(b)[1]-1)/a**2
    prev = F(0)
    for B in (2,3,4,8,16,32,64):
        lo,hi = F(1),F(3)
        for _ in range(58):
            x = (lo+hi)/2
            if (B-1)*x**B-2*(x**B-x)/(x-1)-1>0:
                hi=x
            else:
                lo=x
        def normalized(t):
            return (1-(B+1)*t**B+B*t**(B+1))/(t-1)**2 / B**2
        low,high = normalized(lo),normalized(hi)
        need(prev < low < high < kl, ("monotonicity", B))
        need((low-ku*(1-a*a/(12*B**2)))*B**4 > -F(1,10)
             and (high-kl*(1-b*b/(12*B**2)))*B**4 < -F(7,100),
             ("second-order residual", B))
        prev = high
    print("PASS queue.asymptotic scaled residual brackets B=2,3,4,8,16,32,64")

    # a+b*y at y^2=3*y-1.  y is the smaller root.
    def critical(poly):
        a = b = 0
        for i in range(max(poly, default=-1), -1, -1):
            a, b = poly[i]-b, a+3*b
        u = 2*a+3*b-2
        # 2*(weight-1)=u-b*sqrt(5)
        return (u <= 0 or u*u <= 5*b*b) if b >= 0 else (u <= 0 and u*u >= 5*b*b)

    def by_blocks(bs, B, drained):
        ans, i = Counter({0:1}), 0
        while i < len(bs):
            j = i
            while j < len(bs) and bs[j] == 1:
                j += 1
            opts = Counter()
            if j == len(bs):
                opts[0] = 1
                if not drained:
                    opts.update(range(1, j-i+1))
                i = j
            elif bs[j] == 0:
                opts[1] = 1
                opts.update(range(1, j-i+1))
                i = j+1
            else:
                if bs[j] < B:
                    opts[1] = 1
                if bs[j] <= B:
                    opts.update(range(2, j-i+2))
                i, q, shift = j+1, bs[j], 0
                while q and i < len(bs):
                    a = 1+bs[i]-q
                    if not 0 <= a <= B:
                        return Counter()
                    shift += int(a != 0)
                    q = bs[i]
                    i += 1
                if q and drained:
                    return Counter()
                opts = Counter({k+shift:v for k,v in opts.items()})
            nxt = Counter()
            for r, x in ans.items():
                for s, y in opts.items():
                    nxt[r+s] += x*y
            ans = nxt
        return ans

    total = 0
    for B,n in [(2,8),(3,6),(4,5)]:
        fibers = defaultdict(Counter)
        seen = set()
        for A in product(range(B+1), repeat=n):
            beats, dots, q = [], [], 0
            for a in A:
                d = q+a-1
                beats.append(abs(d))
                dots.append(int(d >= 0))
                q = max(d, 0)
            key = tuple(beats), tuple(dots)
            need(key not in seen, "joint injection")
            seen.add(key)
            k = sum(a > 0 for a in A)
            fibers[False, key[0]][k] += 1
            if not q:
                fibers[True, key[0]][k] += 1
        for (drained, bs), p in fibers.items():
            need(p == by_blocks(bs,B,drained), (B,bs,p))
            if drained:
                need(critical(p), "Kraft")
        total += len(seen)
        need(sum(fibers[False,(1,)*n].values()) == n+1 and
             fibers[True,(1,)*n] == {0:1}, "terminal")
        # Enumerate every occupancy excursion by a transfer recurrence.
        # Independent of the tree and unit-beat factorization.
        E = [Counter({0:1})]
        for L in range(1,13):
            paths = Counter({(0,0):1})
            pulse, primitive = Counter(), Counter()
            for Aend in range(L):
                new = Counter()
                for (q,k),v in paths.items():
                    for a in range(B+1):
                        if q+a:
                            new[q+a-1,k+int(a>0)] += v
                paths = new
            E.append(Counter({k:v for (q,k),v in paths.items() if not q}))
            if L <= 7:
                for A in product(range(B+1),repeat=L):
                    q, flags, full = 0, [], True
                    for a in A:
                        d = q+a-1
                        full = full and d >= 0
                        flags.append(int(d != 0))
                        q = max(d,0)
                    k = sum(a>0 for a in A)
                    if flags == [1]*(L-1)+[0]:
                        pulse[k] += 1
                        if full:
                            primitive[k] += 1
                if L == 1:
                    cum = Counter()
                cum += primitive
                need(pulse == cum, "pulse reset")
                if L >= 2:
                    need(all(primitive[k+1] >= v for k,v in E[L-2].items()), "wrap")
        for k in range(1, 1+12//B):
            c = Counter({0:1})
            for _ in range(k):
                c = Counter({h:sum(v*max(0, B-max(1,h-q+1)+1) for q,v in c.items())
                             for h in range(k*(B-1)+1)})
            need(c[0] == sum(p[k] for p in E), ("infinite kernel", B,k))
    for r in range(1,30):
        block = Counter(range(1,r+1))
        block[1] += 1
        excess = block.copy()
        excess[r+1] += 2
        need(critical(block) and not critical(excess), "Kraft sharp")
    print("PASS queue.beats", total, "arrivals, terminal/reset/weighted fibers, joint and pulse logs")

    # A counterexample, calculated via both the binomial law and repeated convolution.
    sw = []
    for m in (4,8,16,32):
        mass = [1]
        for _ in range(m):
            mass = [19*a+6*b for a,b in zip(mass+[0],[0]+mass)]
        need(mass == [comb(m,w)*6**w*19**(m-w) for w in range(m+1)], "mass")
        payload = sum(mass[w]*((m-1).bit_length()+(comb(m,w)-1).bit_length())
                      for w in range(1,m+1))
        sw.append((F(1,20)+F(25**m-mass[0]+payload,25**m))/m)
    need([int(10**6*v) for v in sw] == [893718,982012,958426,891707], "SW")
    print("PASS waves.SW m=32 wins, first-increase scan fails")

    def glob(T,C,W,m):
        if T >= W or C < W+T:
            return F(min(T,C,W))
        return max(1+F(T*d*(W-1)//W,d) for d in range(1,m+1))

    rng = Random(344005)
    def stats(cols, W):
        rows = list(zip(*cols))
        N = sum((sum(x>i for x in row)+W-1)//W for row in rows for i in range(max(row)))
        E = sum(map(sum,cols))
        D = max(max(map(sum,cols)), (E+W-1)//W)
        return F(N,D) if D else F(0)
    for T,C,m in [(1,5,3),(2,5,2),(2,6,2),(2,7,1),(3,6,1)]:
        for W in range(1,7):
            vals = product(range(m+1),repeat=T)
            best = max(stats(cols,W) for cols in combinations_with_replacement(vals,C))
            need(best == glob(T,C,W,m), ("global",T,C,W,m))
    for T,C,W,m in [(2,11,9,8),(3,17,13,8),(5,25,19,3)]:
        d = max(range(1,m+1),key=lambda d:F(T*d*(W-1)//W,d))
        e = d-(T*d+W-1)//W
        rows = [[d*(i == j) for j in range(T)] + [e*(i == 0)]*W+[0]*(C-T-W) for i in range(T)]
        peak = glob(T,C,W,m)
        need(stats(list(zip(*rows)),W) == peak, "global witness")
        for _ in range(32):
            for row in rows:
                rng.shuffle(row)
            need(stats(list(zip(*rows)),W) <= peak, "row permutation control")
    need(glob(2,11,9,8) == F(11,4), "cap example")

    def curve(g,W,C):
        H = W+1
        L = 1+W*((C-1)//W)
        s = max(1,int((g+1)/2))
        if g <= H-F(s,W):
            u = s*(g-s)
            return 1+u/(H*(H-g)+u)
        if g <= H-F(1,W):
            j = int(W*(H-g))
            return 1+(j*(j+1)+W*(g-2*j-1))/((H-j)*(H-j-1))
        if g <= 1+F((W-1)*L,W):
            return 2-F(1,W)
        if g <= 1+F((W-1)*C,W):
            return 2-F(1,W)-(W*(g-1)-(W-1)*L)/(W*(C-1))
        return W*(1-(g-1)*F(C-(C+W-1)//W,C*(C-1)))

    # Independent oracle for unbounded depth: convex hull of load-branch vertices,
    # normalized by D=max(R,E/W).  No choice of optimal heights hard-coded.
    def vertices(W,C,m):
        hs = [(i,) for i in range(1,C+1)]
        if m:
            hs = (t for n in range(1,m+1)
                  for t in combinations_with_replacement(range(1,C+1),n))
        else:
            hs += [(i,)*(j-W)+(j,)*(W-i)
                   for i in range(1,W) for j in range(W+1,C+1)]
        out = set()
        for t in hs:
            E = sum(t)
            D = max(len(t), (E+W-1)//W if m else F(E,W))
            out.add((F(E,D),F(sum(x*x for x in t),D),F(sum((x+W-1)//W for x in t),D)))
        return out
    def section(pts,g):
        left, right, ans = [], [], F(0)
        for x,y,z in pts:
            t = y-g*x
            if not t:
                ans = max(ans,z)
            elif t < 0:
                left.append((t,z))
            else:
                right.append((t,z))
        return max([ans]+[(v*z-u*w)/(v-u) for u,z in left for v,w in right])
    for W,C in [(2,3),(2,4),(2,6),(3,7),(4,10),(8,9),(8,20)]:
        pts = vertices(W,C,0)
        for g in [F(n,4) for n in range(4,4*C+1)] + [F(43,5)]*(C==9):
            need(section(pts,g) == curve(g,W,C), ("Gini",g,W,C))
        if C <= 4:
            cap = vertices(W,C,C-1)
            for i in range(4,4*C+1):
                g = F(i,4)
                need(section(cap,g) == curve(g,W,C), "finite interpolation")
    need(curve(F(8),8,9) == F(41,25) and curve(F(43,5),8,9) == F(137,75),
         "byte interpolation")
    print("PASS waves.global finite-depth optimum, 96 row-preserving shuffles, Gini vertex oracle")
