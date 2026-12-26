
def check_clock():
    """Exact clock certificates. All real enclosures are outward integers scaled by S."""
    from fractions import Fraction as F
    from itertools import product
    from math import gcd
    from pathlib import Path
    import re

    def need(ok, why):
        if not ok:
            raise ArithmeticError("clock " + str(why))

    def floor_root(k, scale):
        lo, hi = scale, 2*scale
        # (x-1)(x^k-x^(k-1)-...-1) = x^(k+1)-2x^k+1
        while lo+1 < hi:
            m = (lo+hi)//2
            if (2*scale-m)*m**k > scale**(k+1):
                lo = m
            else:
                hi = m
        need((2*scale-lo)*lo**k > scale**(k+1) > (2*scale-hi)*hi**k, "root bracket")
        return lo

    # z is the upper complex root. R and I enclose Re(z^j), Im(z^j)/Im(z).
    S = 10**170
    b = floor_root(3, S)
    D = 7374
    need(1839*S < b*1000 < 1840*S and D*D*b > S*10**8, "complex norm")
    need(4*S**3 > (b+1)*(S*S+(b+1-S)**2), "Im(z)>1/2")
    R = [S, (S-b)//2, (3*S*S-b*b)//(2*S)]
    I = [0, S, S-b]
    for _ in range(3, 231):
        R.append(sum(R[-3:]))
        I.append(sum(I[-3:]))
    # Absolute coordinate error for a translated prefix of length j < 1000*2^j/S.
    tail = [4*S*D**j//10**(4*j) + 1 + 1000*2**j for j in range(len(R))]
    need(S + min(0, R[1], R[2]) + sum(min(0, v) for v in R[3:16])
         - tail[16] > S//8, "last digit 1 excluded")
    mat = ((3, 1, 3), (1, 3, 7), (3, 7, 11))
    adj = ((-16, 10, -2), (10, 24, -18), (-2, -18, 8))
    need(all(sum(mat[i][h]*adj[h][j] for h in range(3)) == -44*(i == j)
             for i, j in product(range(3), repeat=2)), "trace matrix")
    need(all(11*sum(map(abs, row)) <= 13*44 for row in adj), "translation box")

    def exclusions(v, low, high):
        # Return the first depth with no compatible reversed digit prefix, 0 if
        # already impossible, None if this finite test is inconclusive.
        a, c, d = v
        t = a*S + c*b + d*(b*b//S)
        lo = max(low, -t-100)
        hi = min(high, S-t+100)
        if lo > hi or v in [(1, 0, 0), (-1, 0, 0)]:
            return 0
        r = a*S + c*R[1] + d*R[2]
        i = c*S + d*I[2]
        if abs(r) > 5*S+100 or abs(i) > 10*S+100:
            return 0
        states = [(r, i, 0, hi)]
        for j, rad in enumerate(tail[1:]):
            new = []
            for r, i, run, hi in states:
                for e in range(2):
                    if e and run == 2:
                        continue
                    h = hi
                    if e and run == j:
                        cap = b-S if j == 0 else b*b//S-b-S
                        # x + delta < cap is strict. Resolve the two exact
                        # equalities delta=cap by polynomial coefficients.
                        if v == ((-1, 1, 0) if j == 0 else (-1, -1, 1)):
                            continue
                        h = min(h, cap-t+200)
                    u, w = r+R[j]*e, i+I[j]*e
                    if h >= lo and abs(w) <= 2*rad and -h-rad <= u <= -lo+rad:
                        new.append((u, w, (run+1)*e, h))
            if not new:
                return j+1
            states = new
        return None

    g = 96159173517946807642
    left, right = g*(S//10**20), (g+1)*(S//10**20)
    top = 193*S//200
    delta = (-2, -1, 1)
    zero = (0, 0, 0)
    last = 0
    for v in product(range(-13, 14), repeat=3):
        if v in (delta, zero):
            continue
        n = exclusions(v, 0, top)
        need(n is not None, ("unexcluded translation", v))
        last = max(last, n)
    lower_depth = exclusions(delta, 0, left)
    upper_depth = exclusions(zero, right, right)
    need(None not in (lower_depth, upper_depth), "gamma bracket")
    need(F(25, 26) < F(g, 10**20) < F(g+1, 10**20) < F(26, 27), "denominators")
    need(all(exclusions(zero, p*S//q, p*S//q+1) is not None
             for p, q in ((26, 27), (27, 28))), "forbidden histories")
    print("PASS Q1 gamma", g, g+1, "/10^20  depths (other,delta,upper)", last, lower_depth, upper_depth)

    def prefix(p, q, v):
        x, y, z = (p+v[0]*q, v[1]*q, v[2]*q)
        bits, points = "", []
        for _ in range(8):
            x, y, z = z, x+z, y+z
            val = (x-q)*S+y*b+z*(b*b//S)
            need(abs(val) > abs(y)+5*abs(z), "endpoint branch")
            bits += str(int(val > 0))
            x -= q*(val > 0)
            points.append((x, y, z))
        return bits, points
    for p, q in ((g, 10**20), (193, 200)):
        a, x = prefix(p, q, zero)
        c, y = prefix(p, q, delta)
        need((a, c) == ("11010101", "01101000") and x[7] == y[7] and x[6] != y[6], "merge")
    w = (1, 0, 0)
    for _ in range(7):
        x, y, z = w
        w = (z, x+z, y+z)
        need(gcd(w[0]-1, w[1], w[2]) <= 26, "short order impossible")

    # Independent replay of the actual greedy map, compared at the first
    # modular order. The fourth coordinate is a dummy when k=3.
    for k, bound, expected in ((3, 28, [(26, 27, 117, 73), (27, 28, 48, 28)]),
                               (4, 31, [(30, 31, 61568, 34991)])):
        scale = 10**25
        u = floor_root(k, scale)
        u2, u3 = u*u//scale, u**3//scale**2
        exceptions = []
        for q in range(2, bound+1):
            unit = (1,)+(0,)*(k-1)
            w, order = unit, 0
            while True:
                w = (w[-1],)+tuple((i+w[-1]) % q for i in w[:-1])
                order += 1
                if w == unit:
                    break
            for p in range(1, q):
                if gcd(p, q) != 1:
                    continue
                x, y, z, t = p, 0, 0, 0
                old = []
                ends = 0
                for j in range(2*order):
                    if k == 3:
                        x, y, z = z, x+z, y+z
                    else:
                        x, y, z, t = t, x+t, y+t, z+t
                    val = (x-q)*scale+y*u+z*u2+t*u3
                    if abs(val) <= abs(y)+5*abs(z)+13*abs(t):
                        raise ArithmeticError("clock branch too close")
                    x -= q*(val > 0)
                    ends += val < 0
                    if j < 13:
                        old.append(((x, y, z, t), ends, val < 0))
                    if j+1 == order:
                        if (x, y, z, t) == (p, 0, 0, 0):
                            need(val < 0, "period must end a letter")
                            break
                        need((x, y, z, t) == (p-2*q, -q, q, 0), "exception translation")
                        merge = 8 if k == 3 else 12
                        pre = {(3, 27): 9, (3, 28): 10, (4, 31): 13}[(k, q)]
                    if j+1 > order:
                        h = j+1-order
                        if h <= pre:
                            need(((x, y, z, t) == old[h-1][0]) == (h >= merge), "minimal transient")
                            if merge <= h <= pre:
                                need(old[h-1][2] == (h == pre), "first shared boundary")
                        if h == pre:
                            need(old[h-1][1] == (4 if k == 3 else 6), "transient letters")
                            exceptions.append((p, q, order, ends-old[h-1][1]))
                            break
        need(exceptions == expected, exceptions)
        print("PASS Q1 k", k, "q <=", bound, "exceptions (p,q,years,letters)", exceptions)

    for k in range(2, 17):
        scale = 10**45
        u = floor_root(k, scale)
        bs = [scale]+[u**j//scale**(j-1) for j in range(1, k)]
        start = (1,)+(0,)*(k-1)
        w = start
        bits = ""
        while True:
            w = (w[-1],)+tuple(x+w[-1] for x in w[:-1])
            val = sum(i*j for i, j in zip(w, bs))-2*scale
            need(abs(val) > k*2**k*sum(map(abs, w)), "noon branch")
            w = (w[0]-2*(val > 0),)+w[1:]
            bits += str(int(val > 0))
            if w == start:
                break
            need(len(bits) <= k, "noon")
        need(bits == "0"+"1"*(k-1)+"0", "noon word")
    print("PASS Q1 noon words k=2..16")

    def quadratic_sign(a, c, m):
        # sign of a+c*beta when beta^2=m*beta+1
        u = 2*a+m*c
        if u*c >= 0:
            return (u+c > 0)-(u+c < 0)
        return ((u > 0)-(u < 0)) * (1 if u*u > (m*m+4)*c*c else -1)

    def orbit(p, q, m):
        a, c = p, 0
        digits = []
        while True:
            a, c = c, a+m*c
            d = 0
            while quadratic_sign(a-q, c, m) >= 0:
                a -= q
                d += 1
            digits.append(d)
            need(d <= m and len(digits) <= q*q, "quadratic orbit")
            if (a, c) == (p, 0):
                return digits

    for m in range(1, 7):
        U = [0, 1]
        for _ in range(256):
            U.append(U[-2]+m*U[-1])
        for n in range(1, 257):
            r = n//2
            pred = (1 + (m % 2 == 1 and n % 3 == 0) if n % 2 else
                    U[r-1]+U[r+1] if r % 2 else U[r]*gcd(2, m))
            need(gcd(U[n], U[n-1]-1) == pred, "grid factorization")
        for q in range(2, 31):
            a, c, order = 1, 0, 0
            while True:
                a, c = c, (a+m*c) % q
                order += 1
                if (a, c) == (1, 0):
                    break
            for p in range(1, q):
                if gcd(p, q) == 1:
                    ds = orbit(p, q, m)
                    need(len(ds) == order and ds[-1] < m, "quadratic Pisano")
        # Norm +1 control. beta^2=M beta-1 has a conjugate in (0,1).
        M = m+2
        for q in range(2, 11):
            for p in range(1, q):
                a, c = p, 0
                seen = set()
                while (a, c) not in seen:
                    seen.add((a, c))
                    a, c = -c, a+M*c
                    # sign(a-q+c*beta) with sqrt(M^2-4)
                    while True:
                        u = 2*(a-q)+M*c
                        positive = (u+c >= 0 if u*c >= 0 else
                                    (u > 0) == (u*u > (M*M-4)*c*c))
                        if not positive:
                            break
                        a -= q
                need((a, c) != (p, 0), "norm+ control")

    raw = (Path(__file__).resolve().parent.parent / "eim1_portal_raw.md").read_text(encoding="utf-8").splitlines()
    for line, p, q, years in ((3605, 13, 16, 44), (2233, 137, 144, 32)):
        w = re.search("[早晚]{15,}", raw[line-1])[0]
        ds = orbit(p, q, 1)
        need(len(ds) == 24 and ds.count(0) == 16, "two letters")
        bits = "".join("0" if c == "早" else "10" for c in w)
        need(len(bits) == years and list(map(int, bits)) == (ds*2)[:years], "raw prefix")
    # 55.0881 us rounded to 4 decimals via exact Lucas-ring arithmetic.
    a, c = 1, 0
    for _ in range(44):
        a, c = c-a, a
    need(quadratic_sign(86400*10**11*a-5508805, 86400*10**11*c, 1) > 0
         and quadratic_sign(86400*10**11*a-5508815, 86400*10**11*c, 1) < 0, "duration")
    print("PASS Q2 m=1..6 q<=30 grids n<=256 norm+ controls and raw letters")

    # Exhaustive packing of width-w arcs on a quotient circle of circumference 1/h.
    for h in (1, 2, 3, 5):
        for n in range(1, 10):
            for width in range(1, n+1):
                best = 0
                for mask in range(1 << n):
                    points = [F(i, h*n) for i in range(n) if mask >> i & 1]
                    if all((a-b) % F(1, h) >= F(width, h*n) for a in points for b in points if a != b):
                        best = max(best, len(points))
                need(best == n//width, "arc packing")
    # All prefix-free subsets of the deadline-four golden tree.
    tree = [""]
    for s in tree:
        tree.extend(s+d for d in "12" if sum(map(int, s+d)) <= 4)
    for n in range(5):
        vs = [w for w in tree if sum(map(int, w)) <= n]
        best = 0
        for m in range(1 << len(vs)):
            ws = [s for j, s in enumerate(vs) if m >> j & 1]
            if not any(s.startswith(t) for s in ws for t in ws if s != t):
                best = max(best, len(ws))
        need(best == (1, 1, 2, 3, 5)[n], "prefix packing")
    print("PASS Q6 quotient arc packing h=1,2,3,5 and exhaustive golden deadlines 0..4")
    # Same scale, different parser. Compare actual visits to period phase zero
    # against membership of the analytic alternating bands.
    for q in range(1, 65):
        for p in range(q):
            if gcd(p, q) != 1:
                continue
            w = "".join(map(str, orbit(p, q, 1))).replace("10", "L").replace("0", "E")
            need("1" not in w and "E" in w, "golden parser")
            j = 0
            seen = set()
            while j not in seen:
                seen.add(j)
                j = (j+1+(w[j] == "L")) % len(w)
            # Undo the conjugate late-branch contraction until below phi^-2.
            a, c, k = p, 0, 0
            while quadratic_sign(a-2*q, c+q, 1) > 0:
                a, c = a+c, a+2*c-q
                k += 1
            need((j == 0) == (k % 2 == 0), "same-root refinement")
            if (p, q) == (1, 2):
                need(j != 0 and k == 1, "first refinement failure")
    print("PASS Q1 same-root duration set 1,3,4 alternating bands q<=64")
