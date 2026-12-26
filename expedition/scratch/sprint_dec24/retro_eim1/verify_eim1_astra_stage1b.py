"""LPI-344. Isolated standard-library checks, integer and rational arithmetic.
Run CUDA_VISIBLE_DEVICES="" python3 -I -B verify_eim1_astra_stage1b.py
No study code imported. Failure raises even with optimization enabled.
"""
import ast
import base64
import json
import os
import random
import re
import struct
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product, permutations
from math import comb, gcd, isqrt, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
SPRINT = HERE.parent
PORTAL = (SPRINT / 'eim1_portal_raw.md').read_text(encoding='utf8').splitlines()


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def xor_rank(cols):
    pivots = {}
    for x in cols:
        while x:
            i = x.bit_length()
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def check_vow():
    # Direct systematic encoding by exhaustive search, including the printed symbols.
    rows = [sum(1 << (j-1) for j in r) for r in ((1,3,4,5),(2,4,5,6),(3,5,6,7))]
    code = [x for x in range(128) if all((x&r).bit_count()%2 == 0 for r in rows)]
    flips = [1 << i for i in range(7)]
    labels = {x^b:(x,i) for x in code for i,b in enumerate(flips)}
    require(len(labels)==112 and len(set(code)|set(labels))==128, 'perfect tiling')
    for y,(x,i) in labels.items():
        dest = [labels[y^b] for b in flips if y^b in labels]
        require(sorted(j for z,j in dest if z!=x)==[j for j in range(7) if j!=i], 'six alternatives')
    raw = [re.findall(r"[\w’]+",s) for s in PORTAL[2416:2437] if s.strip()]
    require(list(map(len,raw))==[7]*11, 'vow rows')
    posted = [sum((word[0].upper()=='Y') << i for i,word in enumerate(line)) for line in raw]
    book = {sum((bit=='Y') << j for j,bit in enumerate(bits)):ch
            for ch,bits in re.findall(r'([A-Z]) ([EY]{4})',' '.join(PORTAL[2340:2364]))}
    require(''.join(book[labels[y][0]%16] for y in posted)=='IDOOURSLEAR', 'data word')
    dig = [labels[y][1] for y in posted]
    N = 28**6
    val = sum(v*7**i for i,v in enumerate(reversed(dig)))
    require(val==422106915 and ''.join('ABCDEFGHIJKLMNOPQRSTUVWXYZ .'[val//28**i%28]
                for i in reversed(range(6)))=='YOURS.', 'radix')
    local = outer = 0
    for i in range(11):
        for b in flips:
            z=posted[i]^b
            if z not in labels:
                local+=1
            elif val+(labels[z][1]-dig[i])*7**(10-i)>=N:
                outer+=1
    require((local,outer)==(11,7),'posted outer check')
    # Count by changing from digit a to b>a in the single incomplete block.
    def leakage(n,l,q):
        out=[]
        for i in range(l):
            f=q**i
            r=n%(f*q)
            lost=0
            for a,b in combinations(range(q),2):
                lost+=max(0,min(f,r-a*f)-max(0,r-b*f))
            out.append(lost)
        return out
    lost=leakage(N,11,7)
    require(F(sum(lost)+11*N,77*N)==F(2185,9856), 'uniform outer check')
    def bound(q,l,m):
        t,r=divmod(m,q**(l-1))
        return l*(q**(l-1)*comb(t,2)+r*t)
    require(1-F(2*bound(7,11,N),77*N)==F(12641,14336),'balanced outer check')
    rng=random.Random(344)
    for q,l in [(2,3),(3,2),(4,2),(7,2),(3,3)]:
        pts=list(product(range(q),repeat=l))
        def edges(P):
            return sum(sum(a!=b for a,b in zip(x,y))==1 for x,y in combinations(P,2))
        order=sorted(pts,key=lambda v:sum(v)%q)
        for m in range(1,len(pts)+1):
            lo=bound(q,l,m)
            require(edges(order[:m])==lo<=edges(rng.sample(pts,m)), 'balanced and matched subset')
            require(sum(leakage(m,l,q))==m*l*(q-1)-2*edges(pts[:m]), 'range boundary')
            if len(pts)<=9:
                require(min(map(edges,combinations(pts,m)))==lo,'exhaustive outer optimum')
    # Arbitrary common masks, tested on nonperfect shortened examples.
    for C,n in [([0,7,25,30],5),([0,7],4),([0,15],4),(code,7)]:
        X=range(n)
        for m in range(1,n+1):
            for S in combinations(X,m):
                words={x^(1<<i) for i in S for x in C}
                arcs=sum((y^(1<<i)) in words for y in words for i in X)
                predicted=sum(2*comb(sum(t>>i&1 for i in S),2)
                              for x,z in combinations(C,2) if (t:=x^z).bit_count()==3)
                require(len(words)==m*len(C) and arcs==2*predicted,'distance-three graph')
    # Exact optimum on truncated small balls by independent induced-edge DP.
    for n,t in [(4,2),(4,3),(3,3)]:
        ball=[x for x in range(1,2**n) if x.bit_count()<=t]
        adj=[sum(1<<j for j,y in enumerate(ball) if (x^y).bit_count()==1) for x in ball]
        edge=[0]*(1<<len(ball))
        best=[10**6]*(1+len(ball))
        for m in range(len(edge)):
            if m:
                v=m&-m
                edge[m]=edge[m-v]+(m&adj[v.bit_length()-1]).bit_count()
            k=m.bit_count()
            best[k]=min(best[k],edge[m])
        if t==3:
            require(all(v==n*max(0,k-n-comb(n,3)) for k,v in enumerate(best)), 'Lear ball tradeoff')
    require(sum(comb(64,k) for k in (1,2,3))==43744 and 64+comb(64,3)==41728, 'mask counts')
    print('vow local=11/77 posted=18/77 lex=2185/9856 optimum=12641/14336 leakage=',lost)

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

def check_plays():
    from collections import Counter, defaultdict
    from fractions import Fraction
    from itertools import combinations, permutations, product
    from math import comb, prod
    from random import Random

    def test(ok, msg):
        if not ok:
            raise ArithmeticError('plays: ' + msg)

    # Q3. Exact source fibers by direct evaluation of every point.
    maps = fibers = 0
    for flat in product((None, -1, 0, 1), repeat=4):
        rows = (flat[:2], flat[2:])
        if any(r == (None, None) for r in rows):
            continue
        maps += 1
        actual = Counter(tuple(max(t + a for t, a in zip(x, row) if a is not None)
                               for row in rows) for x in product(range(3), repeat=2))
        for y in product(range(-1, 4), repeat=2):
            col = [min((y[j] - rows[j][i] for j in range(2) if rows[j][i] is not None),
                       default=99) for i in range(2)]
            tight = [{j for j in range(2) if rows[j][i] is not None
                      and col[i] + rows[j][i] == y[j]} for i in range(2)]
            sizes = [sum(t <= u for t in range(3)) for u in col]
            count = sum((-1)**len(J) * prod(sizes[i] - int(col[i] in range(3)
                        and not tight[i].isdisjoint(J)) for i in range(2))
                        for r in range(3) for J in combinations(range(2), r))
            test(count == actual[y], 'residual inclusion-exclusion')
            usable = {i for i in range(2) if col[i] in range(3)}
            covered = [set(i for i in usable if j in tight[i]) for j in range(2)]
            unique = (min(sizes) > 0 and all(covered) and
                      all(sizes[i] == 1 or {i} in covered for i in range(2)))
            test(unique == (actual[y] == 1), 'private cap uniqueness')
            fibers += 1
        private = all(any(r[i] is not None and (r[1-i] is None or
                      r[i] + 1 > r[1-i] + 2) for r in rows) for i in range(2))
        test(private == (len(actual) == 9), 'box injectivity')
    test(0 + 0 > -1 - 1 and {(max(0, z-1), max(-1, z)) for z in (-3, -2)}
         == {(0, -1)}, 'tropical rank witness')

    # Rooted tie policies on tight networks, allowing cycles. Independent
    # explicit parent maps versus an integer determinant and viable edges.
    candidates = [(i, j) for j in range(1, 4) for i in range(4) if i != j]
    graphs = 0
    for bit in product((0, 1), repeat=len(candidates)):
        edges = [e for e, keep in zip(candidates, bit) if keep]
        def reach(avoid):
            hit = {0}
            for _ in range(3):
                hit |= {j for i,j in edges if i in hit and j != avoid}
            return hit
        if len(reach(None)) < 4:
            continue
        graphs += 1
        incoming = [[i for i, j in edges if j == v] for v in range(1, 4)]
        rooted = []
        for picked in product(*incoming):
            parent = (0, *picked)
            if all(parent[parent[parent[v]]] == 0 for v in (1, 2, 3)):
                rooted.append(picked)
        L = [[len(q) if i == j else -int(j+1 in q) for j in range(3)]
             for i, q in enumerate(incoming)]
        det = sum((-1)**sum(pi[i] > pi[j] for i, j in combinations(range(3), 2))
                  * prod(L[i][pi[i]] for i in range(3)) for pi in permutations(range(3)))
        viable = [(i, j) for i, j in edges if i in reach(j)]
        test(len(rooted) == det and (det == 1) == (len(viable) == 3)
             and set(viable) == {(i, j) for p in rooted for j, i in enumerate(p, 1)},
             'rooted tight policies')

    # Hidden gates p=max(x,y+1), q=max(p,z). All winner sets, selected
    # witnesses and unsigned beat masks, with sources in [0,2].
    policies = defaultdict(set)
    data = defaultdict(set)
    for x, y, z in product(range(3), repeat=3):
        p = max(x, y+1)
        q = max(p, z)
        times = (x, y, z, p, q)
        opts = [tuple(i for i, a in enumerate(pair) if max(pair) == a)
                for pair in ((x, y+1), (p, z))]
        policies[times].update(product(*opts))
        for b in (None, abs(x-y-1)):
            for c in (None, abs(p-z)):
                data[q,b,c].add(tuple(sum(1 << i for i in S) for S in opts))
    for (x, y, z, p, q), hist in policies.items():
        test(len(hist) == (1 + int(x == y+1)) * (1 + int(p == z)), 'winner log')

    def possible(q, b, c, branch):
        # Integral lower difference inequalities. Vertex 5 is the origin.
        edges = [(5, 4, q), (4, 5, -q)]
        for i in range(3):
            edges.extend(((5, i, 0), (i, 5, -2)))
        for v, parents, beat, typ in ((3, ((0, 0), (1, 1)), b, branch[0]),
                                       (4, ((3, 0), (2, 0)), c, branch[1])):
            if beat is not None and (beat == 0) != (typ == 3):
                return False
            for i, (u, w) in enumerate(parents):
                if typ & (1 << i):
                    edges.extend(((u, v, w), (v, u, -w)))
                elif beat is None:
                    edges.append((u, v, w+1))
                else:
                    edges.extend(((u, v, w+beat), (v, u, -w-beat)))
        d = [0]*6
        for _ in range(6):
            old = d[:]
            for u, v, w in edges:
                d[v] = max(d[v], d[u] + w)
            if d == old:
                return True
        return False

    for key in product(range(4), (None, 0, 1, 2, 3), (None, 0, 1, 2, 3)):
        test({s for s in product((1, 2, 3), repeat=2) if possible(*key, s)} == data[key],
             'partial graph cycle condition')

    # Shared sources at binary meetings. Enumerate signs independently of
    # the pinned-component count. Times here may be any integers.
    def sign_count(meetings):
        d = defaultdict(list)
        adj = defaultdict(list)
        for i, (a, b) in enumerate(meetings):
            for k, (j, pair) in enumerate((a, b)):
                d[j].append((i, k, pair))
        pins = defaultdict(set)
        for records in d.values():
            for (i, k, v), (j, l, w) in combinations(records, 2):
                if v == w and v[0] != v[1]:
                    adj[i].append((j, k ^ l))
                    adj[j].append((i, k ^ l))
                else:
                    common = set(v) & set(w)
                    if not common:
                        return 0
                    t = min(common)
                    for h, side, pair in ((i, k, v), (j, l, w)):
                        if pair[0] != pair[1]:
                            pins[h].add(side ^ pair.index(t))
        ans = 1
        seen = {}
        for i, (a, b) in enumerate(meetings):
            if a[1][0] == a[1][1] or i in seen:
                continue
            stack = [i]
            seen[i] = 0
            vals = set()
            while stack:
                u = stack.pop()
                vals.update(v ^ seen[u] for v in pins[u])
                for j, bit in adj[u]:
                    if j not in seen:
                        seen[j] = seen[u] ^ bit
                        stack.append(j)
                    elif seen[j] != (seen[u] ^ bit):
                        return 0
            ans *= 2 - len(vals)
        return ans

    counts = Counter()
    for pairs in (((0, 1), (1, 2), (2, 0)), ((0, 1), (1, 2), (2, 3), (3, 0)),
                  ((0, 1), (2, 3))):
        for spec in product(((1, 1), (1, 0), (2, 1), (2, 2)), repeat=len(pairs)):
            for shifted in (0, 1):
                meetings = [((i, (m-b, m)), (j, (m-b-shifted, m-shifted)))
                            for (i, j), (m, b) in zip(pairs, spec)]
                good = 0
                for signs in product(*(range(1 + int(b > 0)) for _, b in spec)):
                    events = [(j, pair[s ^ k]) for e, s in zip(meetings, signs)
                              for k, (j, pair) in enumerate(e)]
                    good += len(set(events)) == len({j for j, _ in events})
                test(sign_count(meetings) == good, 'beat component count')
                counts[good] += 1
    test(set(counts) == {0, 1, 2, 4}, 'beat witnesses')
    print('PASS Q3', graphs, 'rooted graphs', maps, 'maps', fibers, 'outputs', len(data),
          'partial logs', sum(counts.values()), 'shared beat graphs')

    # Q4. Brute force displaced schedules, not a relaxation algorithm.
    tested = 0
    for costs in product((None, 0, 1, 2), repeat=3):
        graph = [(i, j, s) for (i, j), s in zip(((0, 1), (0, 2), (1, 2)), costs)
                 if s is not None]
        tight = [(j, i, 0) for i, j, s in graph if s == 0]
        for mask in product((0, 1), repeat=len(tight)):
            arcs = graph + [e for e, f in zip(tight, mask) if f]
            for desc in (False, True):
                directed = [(j, i, s) if desc else (i, j, s) for i, j, s in arcs]
                dist = [[0 if i == j else 99 for j in range(3)] for i in range(3)]
                for i, j, s in directed:
                    dist[i][j] = s
                for k, i, j in product(range(3), repeat=3):
                    dist[i][j] = min(dist[i][j], dist[i][k]+dist[k][j])
                for h in range(1, 5):
                    feasible = [z for z in product(range(h+1), repeat=3)
                                if all(z[j] >= z[i]-s for i, j, s in directed)]
                    for src in range(3):
                        want = tuple(max(0, h-d) for d in dist[src])
                        best = tuple(map(min, zip(*(z for z in feasible if z[src] == h))))
                        test(want in feasible and want == best, 'slack distances')
                        for i, j, s in directed:
                            test((want[i]-want[j] == s) ==
                                 ((s == 0 and h <= dist[src][j]) or
                                  (dist[src][j] == dist[src][i] + s and h >= dist[src][j])),
                                 'active sets')
                        tested += 1
    # A trajectory through simultaneous contacts omits individual faces.
    visit = set()
    faces = set()
    for h in range(4):
        feasible = [(a, b) for a, b in product(range(5), repeat=2)
                    if min(a, b) >= h-1]
        visit.add(tuple(v == h-1 for v in min(feasible)))
        faces.update(tuple(v == h-1 for v in pair) for pair in feasible)
    test(len(visit) == 2 and len(faces) == 4 and (True, False) in faces - visit,
         'two leaves')
    print('PASS Q4', tested, 'signed lifts, least schedules and active edges')

    # Q9. Direct schedules from the score, no fit via a threshold equation.
    def start(tab, h):
        x, y, z, u, v, w = tab
        b1 = max(1, 2+h)
        b2 = max(4, b1+1)
        b3 = max(4+x, b2+y)
        c1 = max(w, b1+1)
        c2 = max(c1+u, b2+y)
        c3 = max(c2+v, b3+z)
        return b1, b2, b3, c1, c2, c3

    small = set()
    broad = 0
    for costs in product(range(1, 7), repeat=5):
        x, y, z, u, v = costs
        for w in range(9):
            tab = (*costs, w)
            m = [start(tab, i) for i in range(6)]
            ok = (m[1][1:] == m[0][1:] and m[2][1] > m[0][1] and
                  m[2][4] == m[0][4] < m[3][4] and m[4][5] == m[0][5] < m[5][5])
            test(ok == (w+u == 5+max(u,y) and x+z == 3+max(y+z, max(u,y)+v)),
                 'unrestricted score characterization')
            broad += ok
            if ok and max(costs) <= 4:
                small.add(tab)
    test(broad == 306, 'wider score census')
    test(small == {(4, 1, z, u, v, 5) for z, u, v in product(range(1, 5), repeat=3)
                   if u+v <= z+1}, 'bounded simplex')
    wide = (5, 2, 1, 1, 1, 6)
    test(start(wide, 3)[3] == start(wide, 3)[0]+1 and
         start(wide, 2)[3] > start(wide, 2)[0]+1, 'extra bell')

    def rank(rows):
        a = [list(map(Fraction, r)) for r in rows]
        i = 0
        for j in range(6):
            pivot = next((p for p in range(i, len(a)) if a[p][j]), None)
            if pivot is not None:
                a[i], a[pivot] = a[pivot], a[i]
                for p in range(i+1, len(a)):
                    ratio = a[p][j]/a[i][j]
                    a[p] = [s-ratio*t for s, t in zip(a[p], a[i])]
                i += 1
        return i

    literal = set()
    strong = set()
    signatures = set()
    for tab in sorted(small):
        x, y, z, u, v, w = tab
        a = start(tab, 2)
        b = start(tab, 4)
        if a[1]+y == a[3]+u:
            literal.add(tab)
            if b[2]+z == b[4]+v:
                strong.add(tab)
        base = start(tab, 0)
        arms = [(0, 1, 0), (1, 2, 1), (2, 3, 3), (4, 5, 0), (5, 6, 1),
                (6, 7, y), (8, 9, 0), (9, 10, u), (10, 11, v),
                (1, 5, 1), (2, 6, 3), (3, 7, x), (5, 9, 1), (6, 10, y), (7, 11, z)]
        rest = (0, 0, 1, 4, 2, *base[:3], w, *base[3:])
        equality = [(j, i, -c) for i, j, c in arms if rest[j] == rest[i]+c]
        sig = []
        for h in range(-2, 7):
            act = start(tab, h)
            free = (0, 0, 1, 4, 2+h, *act[:3], w, *act[3:])
            test(tuple(a-b for a, b in zip(act, base)) ==
                 (max(-1,h), max(0,h-1), max(0,h-4), max(0,h-2), max(0,h-2), max(0,h-4)),
                 'all free moves')
            now = list(rest)
            now[4] += h
            for _ in range(12):
                for i, j, c in arms+equality:
                    if h >= 0:
                        now[j] = max(now[j], now[i]+c)
                    else:
                        now[i] = min(now[i], now[j]-c)
            f = (max(h-1, 0) if h >= 0 else min(0, h+1))
            frozen = tuple(a-b for a, b in zip(now, rest))
            test(frozen == (f,)*4 + (h, h, f, f) + (max(0,h-2),)*3 + (f,),
                 'frozen moves')
            sig.append((tuple(a-b for a,b in zip(free, rest)), frozen,
                        tuple(tuple(row[j] == row[i]+c for i, j, c in arms)
                              for row in (free, now))))
        if tab in strong:
            signatures.add(tuple(sig))
    for family, n, dim in ((small, 20, 3), (literal, 10, 2), (strong, 4, 1)):
        test(len(family) == n and rank([tuple(x-y for x, y in zip(t, min(family)))
                                        for t in family]) == dim, 'affine dimension')
    test(len(signatures) == 1 and strong == {(4, 1, z, 1, z, 5) for z in range(1, 5)},
         'joint score ambiguity')
    print('PASS Q9', broad, 'of 69984 wide, 20/10/4 tables, ranks 3/4/5, 1 strong signature')

    # Dials. Full prefix languages, directly minimized by right quotients.
    def rhythms(word):
        n = len(word)
        for mask in range(1 << (n-1)):
            ends = [0] + [i for i in range(1,n) if mask & (1 << (i-1))] + [n]
            if all(len(set(word[a:b])) == b-a for a, b in zip(ends, ends[1:])):
                yield tuple(ends[1:])

    def check_word(word):
        n = len(word)
        b = len(set(word))
        cuts = list(rhythms(word))
        hist = Counter(map(len, cuts))
        right = defaultdict(set)
        for r in cuts:
            s = 't'.join('o'*(j-i) for i, j in zip((0,)+r, r))
            for i in range(len(s)+1):
                right[s[:i]].add(s[i:])
        size = len(set(map(frozenset, right.values())))
        predicted = 2*n + sum(j-i-1 for i, j in combinations(range(n), 2)
                  if word[i] == word[j] and len(set(word[i:j])) == j-i)
        test(size == predicted, 'minimal partial DFA')
        test((size == 2*n + (b-1)*(n-b)) == all(word[i] == word[i%b] for i in range(n)),
             'DFA equality')
        test(size <= 2*n + (b-1)*(n-b), 'DFA bound')
        seq = [1]
        for _ in range(n):
            seq.append(sum(seq[-b:]))
        test((len(cuts) == seq[-1]) == (size == 2*n + (b-1)*(n-b)),
             'round robin maximum rhythms')
        def greedy(w):
            r = []
            used = set()
            for i, ch in enumerate(w):
                if ch in used:
                    r.append(i)
                    used = set()
                used.add(ch)
            return tuple(r+[len(w)])
        L = greedy(word)
        R = tuple(n-i for i in reversed(greedy(word[::-1])[:-1]))+(n,)
        test(len(L) == len(R) == min(hist) and (L == R) == (hist[min(hist)] == 1)
             and all(all(a <= v <= b for a,v,b in zip(R, r, L))
                     for r in cuts if len(r) == len(L)), 'extremal cuts')
        return hist, size

    for n in range(1, 7):
        for w in product(range(3), repeat=n):
            check_word(w)
    for n in range(1, 13):
        for b in range(1, n+2):
            hist = Counter(map(len, rhythms(tuple(i % b for i in range(n)))))
            for k in range(1,n+1):
                test(hist[k] == sum((-1)**j * comb(k,j) * comb(n-b*j-1,k-1)
                                    for j in range((n-k)//b+1)), 'bivariate GF')
            k = (n+b-1)//b
            r = b*k-n
            test(min(hist) == k and hist[k] == comb(k+r-1,r)
                 and (hist[k] == 1) == (n < b or r == 0), 'fastest GF')
            if b > 1:
                lock = Counter(map(len, rhythms(tuple(i//2 % b for i in range(n)))))
                m = (n-1)//2
                test(lock == Counter({n-j: comb(m,j) for j in range(m+1)}), 'paired cuts')
    programs = ('AAAAAAAA','AABBAABB','AABBCCDD','ABABABAB','ABCDABCD')
    totals, states, pages = [], [], []
    for w in programs:
        hist, cnt = check_word(w)
        totals.append(sum(hist.values()))
        states.append(cnt)
        pages.append(1 + 2*sum(sum(1 for _ in rhythms(w[:i])) for i in range(1, 9)))
    test((totals, states, pages) == ([1,8,8,34,108], [16,16,16,22,28], [17,61,61,175,447])
         and sum(pages)+sum(totals)+6 == 926, 'archive census')
    # Uniform multiset permutations, exact population plus fixed-seed replay.
    rng = Random(34491)
    for w, high, size, nperm, lo, hi in (('AABBAABB',34,22,70,8,2),('AABBCCDD',108,28,2520,24,24)):
        population = {}
        for t in sorted(set(permutations(w))):
            ways = [1]
            for j in range(1,9):
                ways.append(sum(ways[i] for i in range(j) if len(set(t[i:j])) == j-i))
            population[t] = ways[-1]
        test(len(population) == nperm and sum(v == 8 for v in population.values()) == lo
             and max(population.values()) == high and sum(v == high for v in population.values()) == hi,
             'matched buffer permutation')
        for _ in range(32):
            t = tuple(rng.sample(w,len(w)))
            hist, cnt = check_word(t)
            test(sum(hist.values()) == population[t] and (cnt == size) == (population[t] == high),
                 'matched shuffled schedules')
    print('PASS dials 1092 ternary words, n<=12 all beat layers, 159/926, permutations 70+2520 and 64 draws')


def check_cube():
    from functools import reduce
    from operator import xor
    def syn(S):
        return reduce(xor,(H[i] for i in S),0)
    pts=list(product(range(4),repeat=3))
    H=[(1<<(4*i+j))|(1<<(16+4*i+k))|(1<<(32+4*j+k)) for i,j,k in pts]
    require(xor_rank(H)==37,'line check rank')
    boxes=[tuple(16*i+4*j+k for i,j,k in product(*ij)) for ij in product(combinations(range(4),2),repeat=3)]
    require(len(boxes)==216 and all(syn(b)==0 for b in boxes),'corner words')
    require(xor_rank([sum(1<<j for j in b) for b in boxes])==27,'tensor dimension')
    overlap=Counter(p for b in boxes for p in combinations(b,2))
    require(all(overlap[i,j]==3**sum(a==b for a,b in zip(pts[i],pts[j]))
                for i,j in combinations(range(64),2)), 'adjacency recovery')
    # Isometries determined by the image of an origin and its three neighbor cliques.
    maps=[]
    for p in permutations(range(4)):
        maps.extend((tuple(16*p[i]+4*j+k for i,j,k in pts),
                     tuple(16*i+4*p[j]+k for i,j,k in pts),
                     tuple(16*i+4*j+p[k] for i,j,k in pts)))
    maps.extend(tuple(16*v[a]+4*v[b]+v[c] for v in pts) for a,b,c in permutations(range(3)))
    require(all(syn(m[t] for t in b)==0 for m in maps for b in boxes) and 64*6*6**3==82944,'automorphisms')
    # Filter row/column parity directly, then split 4 slices into two unordered pairs of ordered slices.
    planes=[x for x in range(65536) if all((x & (15<<(4*i))).bit_count()%2==0 and
                  (x & (0x1111<<i)).bit_count()%2==0 for i in range(4))]
    require(len(planes)==512,'slice size')
    def conv(A,B):
        R=Counter()
        for i,a in A.items():
            for j,b in B.items():
                R[i+j]+=a*b
        return R
    weights=Counter()
    for z in planes:
        h=Counter(x.bit_count()+(x^z).bit_count() for x in planes)
        weights.update(conv(h,h))
    # Independent evaluation via Walsh transform over the nine inner bits.
    inner=lambda x: sum(((x>>(4*i+j))&1)<<(3*i+j) for i,j in product(range(3),repeat=2))
    z=1<<28
    T=[0]*512
    for x in planes:
        T[inner(x)]=z**x.bit_count()
    for r in range(9):
        d=1<<r
        for i in range(512):
            if not i&d:
                T[i],T[i+d]=T[i]+T[i+d],T[i]-T[i+d]
    require(sum(t**4 for t in T)==512*sum(v*z**k for k,v in weights.items()),'Walsh enumerator')
    require(weights[0]==1 and sum(weights.values())==2**27 and min(i for i in weights if i)==8 and weights[8]==216,'distance')
    def mac(W,k):
        out={}
        for j in range(65):
            w=sum(a*sum((-1)**t*comb(i,t)*comb(64-i,j-t) for t in range(j+1)) for i,a in W.items())
            require(w>=0 and w%(1<<k)==0,'dual integer')
            if w:out[j]=w>>k
        return out
    dual=mac(weights,27)
    require(mac(dual,37)==dict(weights) and min(i for i in dual if i)==4 and dual[4]==48,'dual')
    S={syn(t) for j in range(4) for t in combinations(range(64),j)}
    require(len(S)==43745,'bounded distance')
    layer=Counter(syn(t) for t in combinations(range(64),4))
    hist=Counter(layer.values())
    require(hist=={4:108,2:6912,1:comb(64,4)-2*6912-4*108} and S.isdisjoint(layer),'four-flip multiplicities')
    # Coset enumerator by direct bit subsets vs syndrome DP on a 3x2x2 toy cube.
    small=[(1<<(3*i+j))|(1<<(6+3*i+k))|(1<<(12+2*j+k)) for i,j,k in product(range(3),range(2),range(2))]
    group=Counter()
    for m in range(4096):
        s=reduce(xor,(x for i,x in enumerate(small) if m>>i&1),0)
        group[s]+=13**m.bit_count()
    # Independent syndrome recurrence, all 2^10 fibers, using packed coefficients.
    polys={0:1}
    for h in small:
        d=Counter(polys)
        for a,v in polys.items():d[a^h]+=13*v
        polys=d
    require(group==polys and len(group)==1024,'syndrome recurrence')
    def burst_ok(order,b,two):
        slices=[set(order[i:i+b]) for i in range(65-b)]
        return all(xor_rank([H[j] for j in s])==len(s) for s in
                   ((a|b for a,b in combinations(slices,2)) if two else slices))
    require(burst_ok(range(64),21,False) and not burst_ok(range(64),22,False)
            and burst_ok(range(64),5,True) and not burst_ok(range(64),6,True),'burst cutoffs')
    rng=random.Random(1344)
    null=Counter()
    for _ in range(32):
        p=rng.sample(range(64),64)
        null[burst_ok(p,22,False),burst_ok(p,6,True)]+=1
    require(sum(null.values())==32,'permutation null')
    print('Lear A=',sorted(weights.items()))
    print('Lear dual=',sorted(dual.items()))
    print('Lear aut=82944 layer4=',sorted(hist.items()),'permuted(22,6)=',sorted(null.items()))

def check_daughter():
    df=SPRINT/'daughter_forensics'
    def source(name):
        return (df/name).read_text(encoding='utf8')
    for row in source('SHA256SUMS').splitlines():
        h,name=row.split()
        require(sha256((df/name).read_bytes()).hexdigest()==h, name)
    page=source('raw_index.html')
    scripts=re.findall(r'<script\b[^>]*>(.*?)</script>',page,re.S)
    require(scripts==[source('script_%d.js'%i) for i in range(4)],'HTML provenance')
    worker,ui=scripts[:2]
    meta=json.loads(re.search(r'const meta = (.*);',ui)[1])
    packed=base64.b64decode(re.search(r"const packed = '([^']+)';",ui)[1],validate=True)
    require(meta==json.loads(source('meta.json')) and len(packed)==4*638976,'size')
    # Read *integer bit patterns*. Interpret dyadics directly, without host FP.
    words=meta['page']
    require(len(set(words))==len(words)==384 and words[:2]=='~＊','vocabulary')
    mats={}
    pos=0
    for name,(r,c) in meta['weights']:
        mats[name]=[struct.unpack_from('<%dI'%c,packed,pos+4*i*c) for i in range(r)]
        pos+=4*r*c
    require(pos==len(packed) and len(mats)==31 and all((x>>23)&255!=255
             for mat in mats.values() for row in mat for x in row),'tensor stream')
    def scaled(v):
        e=(v>>23)&255
        t=(v&8388607) + (8388608 if e else 0)
        return (-t if v>>31 else t)<<max(e-1,0)
    def dy(v):
        return F(scaled(v),1<<149)
    # Full row rank certified by a nonzero minor modulo 101 after common scaling.
    def rank(mat,p):
        a=[[x%p for x in row] for row in mat]
        r=0
        for j in range(len(a[0])):
            if r==len(a):break
            s=next((k for k in range(r,len(a)) if a[k][j]),None)
            if s is None:continue
            a[r],a[s]=a[s],a[r]
            v=pow(a[r][j],-1,p)
            for k in range(r+1,len(a)):
                t=v*a[k][j]%p
                if t:a[k]=[(x-y*t)%p for x,y in zip(a[k],a[r])]
            r+=1
        return r
    D=mats['descriptors']
    I=[[int(scaled(x)>0) for x in row] for row in D[:96]]
    require(rank(I,2)==96 and rank([[scaled(x) for x in row] for row in D],101)==128,'rank certificates')
    tags=list(zip(*I))
    require([i for i,s in enumerate(tags) if not any(s)]==[1] and max(map(sum,tags))==13,'tag supports')
    # Enclose 2/sqrt(k) by consecutive multiples of 10^-14. Compare centred table entrywise.
    L=10**14
    amp=[isqrt(4*L*L//max(1,sum(t))) for t in tags]
    for i,row in enumerate(I):
        total=sum(x*y for x,y in zip(row,amp))
        for j,z in enumerate(row):
            a=384*amp[j]*z-total
            require(abs(384*L*dy(D[i][j])-a)+384 < F(8381,10**11)*384*L,'centered incidence')
    sem,pho=list(zip(*D[:96])),list(zip(*D[96:]))
    def pairs(xs):return sum(comb(k,2) for k in Counter(xs).values())
    def aliases(xs):
        return [tuple(i for i,x in enumerate(xs) if x==k) for k,v in Counter(xs).items() if v>1]
    both=list(zip(sem,pho))
    require([len(set(t)) for t in (sem,pho,both)]==[325,308,378] and
            [''.join(words[i] for i in a) for a in aliases(both)]==['~。\n？！','， ','裏裡'],'descriptor collisions')
    require(len(set(zip(*mats['input.word'])))==len(set(zip(*mats['output.word'])))==384,'residual word tables')
    # Word/POS association is not inferred. Control keeps both partition histograms.
    rng=random.Random(2344)
    def null_hits(fix):
        q=list(range(384))
        u=[i for i in q if i not in fix]
        vals=[]
        for _ in range(999):
            for i,k in zip(u,rng.sample(u,len(u))):q[i]=k
            vals.append(pairs([(sem[j],pho[q[j]]) for j in q]))
        return sum(x>=pairs(both) for x in vals),max(vals)
    fixed={i for i,w in enumerate(words) if w in '！，\n＊。 ？~'}
    require(len(fixed)==8 and pairs(both)==12 and len(set(pho[i] for i in fixed))==1,'control set')
    require((pairs(sem),pairs(pho),pairs([sem[i] for i in fixed]),pairs([pho[i] for i in fixed]))==(101,110,11,28),'partition margins')
    require(not {sem[i] for i in fixed}.intersection(sem[i] for i in range(384) if i not in fixed),'punctuation block')
    # Exact gauge shifts and the rank statement use rational algebra, not float reassociation.
    for side in ('input','output'):
        A,B=mats[side+'.word'],mats[side+'.meaning']
        for r,j in [(1,0),(2,17),(5,90),(16,343)]:
            t=[scaled(x) for x in B[r]]
            w=scaled(A[r][j])<<149
            col=[scaled(row[j]) for row in D]
            perturb=[(-1)**k*(k+1) for k in range(128)]
            lhs=w+sum(x*y for x,y in zip(t,col))
            rhs=w-sum(x*y for x,y in zip(perturb,col))+sum((x+a)*y for x,y,a in zip(t,col,perturb))
            require(lhs==rhs,'gauge')
    print('Daughter ranks=96,128 distinct=325,308,378 pairs=',pairs(sem),pairs(pho),pairs(both),
          'unrestricted/fix-controls >=12,max',null_hits(set()),null_hits(fixed))
    # exp series on [0,6], positive geometric majorant on the omitted terms.
    def exp_bounds(x):
        if x<0:
            a,b=exp_bounds(-x)
            return 1/b,1/a
        require(x<=6,'exp range')
        t=s=F(1)
        for i in range(1,37):
            t=t*x/i
            s+=t
        return s,s+t*x/(37-x)
    require(len(set(mats['bias']))==1,'bias rows')
    b=mats['bias'][0]
    n=57714
    bounds={x:exp_bounds(dy(x)) for x in set(b)}
    counts=[]
    eps=F(1,10**6)
    for x in b:
        l,h=bounds[x]
        lo,hi=l*n*(1-eps)/384,h*n/(384*(1-eps))
        require(lo.numerator//lo.denominator+1==hi.numerator//hi.denominator and hi-lo<1,'count enclosure')
        m=hi.numerator//hi.denominator
        require(l*(1+eps)>F(384*m,n) and h<F(384*m,n)*(1+eps),'bias residual')
        counts.append(m)
    require(sum(counts)==n and counts[:6]==[1690,1865,8730,3568,2696,1559] and
            min(counts)==1 and min(h for l,h in bounds.values())*(n-1)<384*(1-eps),'minimal scale')
    total_lo,total_hi=[sum(bounds[x][j] for x in b) for j in range(2)]
    require(F(384000002,10**6)<total_lo<=total_hi<F(384000004,10**6),'stored sum')
    print('Daughter minimum scale=57714 first six=',counts[:6],'bias partition in (384.000002,384.000004)')
    # Functional tests on exact small parameters and source pinning.
    for token in ['memory.slice(c.period/2)','this.#memory = [];','for (const {word} of earlier) step(word, this.#memory);',
                  'logp[1] = -Infinity','probabilities[memory[i].word] += both[c.vocab + i]','k.set(now ? memory[now - 1][name].next : zeroKey)',
                  'generator((d.seed+i) >>> 0)']:
        require(token in worker,token)
    require(meta['c']['period']==128 and "slice(-256)" in ui and gcd(0x6D2B79F5,2**32)==1,'context')
    def memory(s,h):
        m=[]
        for x in s:
            if len(m)==2*h:m=m[h:]
            m.append(x)
        return m
    for h in (1,2,3,64):
        for n in range(1,8*h+1):
            size=n if n<=h else h+1+(n-h-1)%h
            require(memory(range(n),h)==list(range(n-size,n)),'suffix')
        for p in range(1,h+1):
            a=2*h+1-p
            require(all((memory([1]*(h+p)+[0]*j,h)==memory([2]*(h+p)+[0]*j,h))==(j>=a)
                        for j in (a-1,a,a+1)),'coalescence')
    for h in (1,2,3):
        states=[s for k in range(h+1,2*h+1) for s in product((0,1),repeat=k)]
        for j in range(1,10):
            trace=0
            for start in states:
                for extra in product((0,1),repeat=j):
                    trace+=tuple(memory(start+extra,h))==start
            require(trace==(h*2**j if j%h==0 else 0),'graph trace')
    refs=json.loads(source('node_ref.json'),parse_float=F)
    require([len(o['text']) for o in refs]==[32,145,24] and all(len(o['logps'])==len(o['text'])
            and all(len(x)==384 for x in o['logps']) and '＊' not in o['text'] for o in refs),'node fixture')
    print('Daughter state cycles h=1..3,64; reference lengths=32,145,24 tilde counts=',[x['text'].count('~') for x in refs])

def check_themes():
    def counts(line,tag):
        s=line.split(tag)[-1]
        d=re.findall(r'([A-Za-z ]+)\d+\.\d+%([\d,]+)',s)
        return {k:int(v.replace(',','')) for k,v in d}
    train,roll=[s for s in PORTAL if s.startswith('Main theme0%')]
    P=counts(train,'Passages')
    Q=counts(roll,'Rollouts')
    n,m=sum(P.values()),sum(Q.values())
    require((len(P),len(Q),n,m)==(13,15,1689,2**20) and set(P)<set(Q),'tables')
    keys=sorted(Q)
    p=[P.get(k,0) for k in keys]
    q=[Q[k] for k in keys]
    imbalance=[b*n-a*m for a,b in zip(p,q)]
    v=sum(abs(x) for x in imbalance)//2
    tv=F(v,m*n)
    require(gcd(n,m)==1 and v==250681990 and tv==F(125340995,885522432),'TV numerator')
    require(sum(min(b*n,a*m) for a,b in zip(p,q))==m*n-v,'coupling bound')
    # Integral maximum-coupling witness and lower certificate.
    left=[max(-x,0) for x in imbalance]
    right=[max(x,0) for x in imbalance]
    t=[[0]*15 for _ in keys]
    for i,j in product(range(15),repeat=2):
        d=min(left[i],right[j])
        t[i][j]=d
        left[i]-=d
        right[j]-=d
    for i in range(15):t[i][i]=min(p[i]*m,q[i]*n)
    require([sum(row) for row in t]==[x*m for x in p] and
            [sum(row) for row in zip(*t)]==[x*n for x in q],'coupling witness')
    shared=sum(Q[k] for k in P)
    common=sum(abs(F(P[k],n)-F(Q[k],shared)) for k in P)/2
    require((shared,common)==(977486,F(62022209,550324618)),'shared TV')
    # Max over all cuts by dynamic extension.
    cuts=[0]
    for x in imbalance:cuts+=[a+x for a in cuts]
    require(max(cuts)==v and cuts.count(v)==1,'unique maximizing cut')
    r=2*n*(tv*m/(n+m))**2
    require(r>67 and 2**95 < F(27,10)**67,'tails')
    pool=[a+b for a,b in zip(p,q)]
    margins=[sum(pool[:j]) for j in range(1,16)]
    rng=random.Random(3344)
    mx=hits=0
    for _ in range(999):
        a=Counter(bisect_right(margins,j) for j in rng.sample(range(n+m),n))
        z=sum(max(0,n*x-(n+m)*a[j]) for j,x in enumerate(pool))
        mx=max(mx,z)
        hits+=z>=v
    require((hits,mx)==(0,107912080),'matched table replay')
    print('themes',tv,'shared',common,'unmatched',v,'permutation >=obs',hits,'/999 max numerator',mx)


def check_pairs():
    from functools import cache
    raw=json.loads((SPRINT/'eim1_opus56_analysis/eim1_page_payload_extract.json').read_text())['ring_pairs']
    require(len(set(frozenset(row[:2]) for row in raw))==136 and sum(t[3] for t in raw)==44,'pairs')
    P=[t for t in raw if 'Voice' not in t]
    require(sum(t[3] for t in P)==23,'lead removal')
    rng=random.Random(4344)
    def hyp(S):
        N=len(S)
        K=sum(r>0 for i,j,r,k in S)
        n=sum(k>0 for i,j,r,k in S)
        obs=sum(k*r>0 for i,j,r,k in S)
        num=sum(comb(K,k)*comb(N-K,n-k) for k in range(obs,n+1))
        t=sum(sum(i<K for i in rng.sample(range(N),n))>=obs for _ in range(999))
        return (N,K,n,obs),F(num,comb(N,n)),t
    p0,p1=hyp(raw),hyp(P)
    require(p0[:2]==((136,71,33,26),F(1063045933965141,2989262529030334370))
            and p1[:2]==((120,60,17,15),F(1036585,1901757117)),'edge tails')
    print('pairs hypergeom N,K,n,h,p,MC/999',p0,p1)
    d=Counter(i for x in P if x[3] for i in x[:2])
    names=sorted(d,key=lambda v:(-d[v],v))
    rings={frozenset([i,j]) for i,j,r,k in P if r}
    nr=len(names)
    nonring={(i,j) for i in range(nr) for j in range(i+1,nr) if frozenset([names[i],names[j]]) not in rings}
    def branches(ds):
        for s in combinations([i for i,x in enumerate(ds[1:]) if x],ds[0]):
            t=list(ds[1:])
            for j in s:t[j]-=1
            yield s,tuple(t)
    def canonical(ds):return tuple(sorted(ds,reverse=True))
    @cache
    def ways(ds):
        if not ds:return 1
        return sum(ways(canonical(t)) for s,t in branches(ds))
    @cache
    def tail(ds,b):
        if not ds:return 1
        i=nr-len(ds)
        if sum(ds)<=2*b:return ways(canonical(ds))
        total=0
        for s,t in branches(ds):
            miss=sum((i,i+j+1) in nonring for j in s)
            if miss<=b:total+=tail(t,b-miss)
        return total
    degree=tuple(d[x] for x in names)
    h=tail(degree,2)
    total=ways(degree)
    require(total==111177746400 and h==30624465,'degree matched tail')
    # Independent count using binary stub choices for all labelled 5-vertex graphs.
    small=Counter()
    for mask in range(1024):
        a=[0]*5
        for k,(i,j) in enumerate(combinations(range(5),2)):
            if mask>>k&1:
                a[i]+=1
                a[j]+=1
        small[tuple(a)]+=1
    require(all(ways(canonical(s))==v for s,v in small.items()),'degree recurrence')
    hits=0
    for _ in range(99):
        ds=degree
        r=rng.randrange(total)
        misses=0
        for i in range(nr):
            for s,t in branches(ds):
                wt=ways(canonical(t))
                if r<wt:
                    misses+=sum((i,i+j+1) in nonring for j in s)
                    ds=t
                    break
                r-=wt
        require(not ds and r==0,'graph unranking')
        hits+=misses<=2
    print('pairs fixed degrees',h,total,F(h,total),'MC/99',hits)


def check_poem():
    square=re.findall(r'Line\d([\u4e00-\u9fff]{8})',PORTAL[2099])
    a,b=re.findall(r'[\u4e00-\u9fff]{8}',PORTAL[2107])
    def score(p):
        return sum((s[j]==x)+(s[7-j]==y) for s,x,y,j in zip(square,a,b,p))
    hist=Counter(map(score,permutations(range(8))))
    require(hist[15]==1 and score(range(8))==max(hist)==15 and sum(hist.values())==40320,'transversals')
    ways=Counter({0:1})
    for s,x,y in zip(square,a,b):
        v=Counter()
        for j,k in permutations(range(8),2):
            for z,c in ways.items():v[z+(s[j]==x)+(s[k]==y)]+=c
        ways=v
    rng=random.Random(5344)
    def draw():
        return sum((s[j]==x)+(s[k]==y) for s,x,y in zip(square,a,b)
                   for j,k in [rng.sample(range(8),2)])
    require(sum(ways.values())==56**8 and max(ways)==15 and F(ways[15],56**8)==F(1,1727094849536),'row null')
    print('Darwin max paths',hist[15],'/40320 exact row null',F(ways[15],56**8),
          'MC/999',sum(draw()>=15 for _ in range(999)))
    require('34.5 bits' in ''.join(PORTAL) and '44 in uniform' in ''.join(PORTAL),'game capture')
    require(16**11==8*32*16**9==2**44 and 384**11!=2**44,'rhythm underdetermination')
    # Tight fair independent balance bound under N>=4; two-voice counterexample.
    require(F(1,2)**93>F(1,2**97)>F(6,16)**93 and F(1,2)**(93+4)==F(1,2**97),'voices')

def check_extensions():
    # Arbitrary per-center masks. Compare the graph product with direct bit flips.
    for C,n in [((0,7,25,30),5),((0,7),4)]:
        edges=[(i,j) for i,j in combinations(range(len(C)*n),2)
               if ((C[i//n]^(1<<(i%n)))^(C[j//n]^(1<<(j%n)))).bit_count()==1]
        for m in range(1,n+1):
            for S in product(tuple(combinations(range(n),m)),repeat=len(C)):
                nodes={n*k+j for k,A in enumerate(S) for j in A}
                masks={x^(1<<j) for x,A in zip(C,S) for j in A}
                e=sum(i in nodes and j in nodes for i,j in edges)
                require(sum((x^(1<<j)) in masks for x in masks for j in range(n))==2*e,'variable masks')
    # Checksum coloring on blocks over punctured nonperfect and perfect codes:
    # all one-position changes violate the checksum.
    for n in (4,7):
        for l in (1,2,3):
            A={v for v in product(range(n),repeat=l) if sum(v)%n==0}
            require(len(A)==n**(l-1) and all(sum(a!=b for a,b in zip(x,y))>=2
                    for x,y in combinations(A,2)),'checksum')
    # Device state spectrum: verify det identity via independent elimination.
    def det(mat):
        m=list(map(list,mat))
        prev=1
        for i in range(len(m)-1):
            piv=m[i][i]
            require(piv!=0,'pivot')
            for j in range(i+1,len(m)):
                t=m[j][i]
                for k in range(i+1,len(m)):
                    val=m[j][k]*piv-m[i][k]*t
                    require(val%prev==0,'exact division')
                    m[j][k]=val//prev
            prev=piv
        return m[-1][-1]
    for h in (1,2):
        for q in (1,2):
            st=[s for i in range(h+1,2*h+1) for s in product(range(q),repeat=i)]
            n=len(st)
            for x in range(3,n+4):
                a=[[x*(i==j)-int((s[h:] if len(s)==2*h else s)==t[:-1])
                    for j,t in enumerate(st)] for i,s in enumerate(st)]
                require(det(a)==x**(n-h)*(x**h-q**h),'state graph spectrum')
    for h in (2,3,64):
        for r in range(1,h+1):
            for j in range(3):
                L=h+r+h*j
                length=h+1+(L-1)%h
                require(length==h+r and ((L%h==0)==(length==2*h)), 'phase')
    # Two-bit implementation and conditional mask tradeoff.
    require(2**54==4**27 and 3*6**3==648 and 2*6912+4*108+621120==comb(64,4),'paired symbols')
    for n in (4,5,64):
        odds=n+comb(n,3)
        evens=comb(n,2)
        require(n*evens==n*(n-1)+3*comb(n,3) and odds>=evens, 'incidence degrees')
    # Audit E17-E20 and a matched within-row permutation control on the raw capture.
    raster=[[ord(c)-10240 for c in row[:20]] for row in PORTAL if re.match('[\u2800-\u28ff]{20}',row)]
    row_totals=[sum(c.bit_count() for c in row) for row in raster]
    E=sum(row_totals)
    L=len(raster)+20*sum(x!=0 for x in row_totals)
    N=sum(bool(c) for row in raster for c in row)
    sw=L+sum(3+(comb(8,c.bit_count())-1).bit_length() for row in raster for c in row if c)
    require((len(raster),E,L+8*N,sw,(comb(20640,E)-1).bit_length())==(129,1038,7737,6867,5931),'raster')
    def active(a,k):
        return 1-F(comb(a-8,k),comb(a,k))
    mu=L+160*sum(active(160,k) for k in row_totals)
    mu0=129+2580*(1-F(comb(20640-160,E),comb(20640,E)))+20640*active(20640,E)
    rng=random.Random(6344)
    trials=[L+8*sum(len({j//8 for j in rng.sample(range(160),k)}) for k in row_totals) for _ in range(99)]
    require((int(100*mu),int(100*mu0),min(trials))==(846898,968981,8257) and 7737<mu<mu0,'raster matched rows')
    print('raster S2=7737 SW=6867 exact E[S2] floors at 0.01 (rows,global)',int(100*mu),int(100*mu0),'row MC99 min',min(trials))
    print('PASS variable masks, checksum, two-bit lift, independent spectrum determinant')


def main():
    require(os.environ.get("CUDA_VISIBLE_DEVICES")=="","disable CUDA before starting")
    tree=ast.parse(Path(__file__).read_text(encoding="utf8"))
    require(not any(isinstance(n,ast.Assert) for n in ast.walk(tree)),'bare assertion')
    require(not any(isinstance(n,ast.Constant) and isinstance(n.value,float) for n in ast.walk(tree)),'floating literal')
    for f in (check_clock,check_queue,check_plays,check_vow,check_cube,check_daughter,
              check_themes,check_pairs,check_poem,check_extensions):
        f()
    print("PASS Stage 1B / 10 suites / integer and rational checks / 0 failures")

if __name__=="__main__":
    main()
