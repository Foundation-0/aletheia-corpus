#!/usr/bin/env python3
"""Independent exact checks of finite certificates and integer recurrences.

No external data, no Lean calls. Towers are compared as exponents. This is
an arithmetic cross-check, not a substitute for the general Lean proofs.
"""
import ast
from fractions import Fraction as Q
from itertools import product
from math import factorial, gcd, isqrt
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ValueError(message)


def self_check():
    tree = ast.parse(Path(__file__).read_text(encoding="utf8"))
    for node in ast.walk(tree):
        require(not isinstance(node, ast.Assert), "assert statement")
        if isinstance(node, ast.Constant):
            require(type(node.value).__name__ not in ("float", "complex"), "non-rational literal")
        if isinstance(node, ast.Name):
            require(node.id not in ("float", "complex", "eval", "exec"), "unsafe conversion")


def ceildiv(a, b):
    require(b > 0 and a >= 0, "ceildiv domain")
    return -(-a // b)


def bits_needed(t):
    require(t > 1, "bits domain")
    e = (t-1).bit_length()
    require(1 << (e-1) < t <= 1 << e, "bit bracketing")
    return e


def log2(n):
    require(n > 0, "binary logarithm domain")
    return n.bit_length()-1


def series(x, first, last):
    """Bracket the sum of x^j/j for j >= first by a geometric remainder."""
    require(0 < x < 1, "log series")
    a = sum(x**j/j for j in range(first, last+1))
    return a, a+x**(last+1)/((last+1)*(1-x))


LO, HI = Q(693147180,10**9), Q(693147181,10**9)
RANGE = 101*(32+(1 << 21))
STOCK = 1 << 35
POINTS = {
    0:(6,167,28,68), 1:(10,267,35,77), 3:(17,1064,51,94),
    5:(24,4235,67,110), 11:(46,22478,113,157), 15:(61,18119,143,187),
    41:(157,90170,337,383), 42:(161,62425,345,390),
}
TUNED = (
    (12,981,9,19,75), (11,899,15,22,87), (26,2122,20,27,99),
    (19,1552,26,33,111), (53,4323,31,38,123), (31,2530,37,44,135),
    (24,1959,43,50,147), (50,4079,48,55,158), (34,2774,54,61,170),
    (85,6932,59,66,182), (49,3997,65,72,193), (36,2937,71,78,205),
    (72,5872,76,83,216),
)


def analytic_numbers():
    # sum from 0 to 12 for exp(1), geometric domination of its remaining tail
    lower = sum(Q(1,factorial(j)) for j in range(13))
    upper = lower+Q(14,13*factorial(13))
    require(upper < Q(27183,10000) and 2**184 < lower**128 < upper**128 < 2**185,
            "exp(128) block")
    a,b = series(Q(1,2),1,40)
    require(LO < a < b < HI, "log(2)")
    require(RANGE == 211815584 and 128*RANGE < STOCK < 256*RANGE, "range constant")
    print("exp(128) in (2^184,2^185), log(2) in", LO, HI, "degree", RANGE)


def room_min(d):
    # For each residue class, the difference is affine in A. Its limiting
    # slope and its first value determine the least possible integral u.
    def lhs(a):
        return (48*d+2)*a + 2 + 64*(33*d*a//63+1)
    slope = Q(lhs(575)-lhs(512),63)
    bound = max([slope]+[Q(lhs(a),a) for a in range(512,575)])
    u = ceildiv(bound.numerator,bound.denominator)
    require(all(lhs(a+63)-lhs(a) == slope*63 and lhs(a) <= u*a for a in range(512,575)),
            "room progressions")
    return u


def classical(n):
    l = ceildiv(2874*(n+2),512)-3
    m, q = 1 << l, (n+2)//9
    D, r = 512*(l+3),8192*(l+3)
    require(l >= 9 and D-512 < 2874*(n+2) <= D and r == 16*D, ("#199 depth",n))
    main = 23*n//2+84
    require(l+3 <= 51*(q+1) and 2*(l+q)+66 <= main < 12*n+89, ("#199",n))
    require(64*(r+m+D+2868) <= 1 << (l+18), ("#199 base",n))
    require((1 << 41)*(l+18)*r*(m+4)**2 <= (1 << main), ("#199 threshold",n))
    s16 = min(main-2,91*n//8+84)
    s32 = min(main-2,181*n//16+362)
    factor = 101*RANGE*4000*r*(l+18)
    value = RANGE*25*160*r*(l+18)*(2*m+7)*(m+1)
    for e in (s16,s32):
        require(factor <= 50 << (e-2*l) and value <= 1 << e, ("#201",n,e))
    require(n < 4462 or s32 < s16, "step dominance")
    return main,s16,s32


def check_tuned():
    rooms = [0]+[room_min(d) for d in range(1,97)]
    require(rooms[32] <= 2611 and 2611+8*32+1 == 2868 and 2868+96//16 == 2874,
            "#199 room")
    for n,row in enumerate(TUNED):
        best = 10**6
        found = False
        for d,u in enumerate(rooms[1:],1):
            j = u+8*d+1
            for b in range(1,257):
                # Solve bD(D-jt) >= t(48D+48j+2) by the positive quadratic root.
                t = n+2
                w = t*(b*j+48)
                z = isqrt(w*w+4*b*t*(48*j+2))
                D = max(ceildiv(w+z,2*b),ceildiv(512,b))
                l = max(0,ceildiv(D,16*d)-3)
                def ok(i):
                    a = 16*d*(i+3)
                    return 512 <= b*a and t*(b*a*j+48*(a+j)+2) <= b*a*a
                if not ok(l):
                    l += 1
                require(ok(l) and (l == 0 or not ok(l-1)), ("tuned depth",n,d,b))
                D = 16*d*(l+3)
                r,m = b*D,1 << l
                c = bits_needed(64*(r+m+D+j))
                e = bits_needed(c*(2*m+7)*RANGE*25*160*r*(m+1))
                best = min(best,e)
                found |= b == 1 and (d,u,l,c,e) == row
        require(found and best == row[-1], ("#301 tuned",n,row,best))
    print("#301 tuned minima, 96 by 256 box", [r[-1] for r in TUNED])
    # The two Witt coordinates give an affine monomial count in p.
    slopes = [min(35-i,59-2*i) for i in range(30)]
    require(sum(slopes) == 600 and min(slopes) > 0 and 59-2*30 < 0, "plain count")
    require(sum(range(1,25)) == 300 and len(slopes) == 30, "30-dimensional surplus")
    r = ceildiv(2*(48*35+2),24-2*11)
    c = bits_needed(64*(r+1+35))
    val = c*9*RANGE*25*160*r*2
    require((r,c,val,bits_needed(val)) == (1682,17,436079146240512000,59), "plain")
    print("#301 n=0 only, surplus 30, r, binary bound, product, E",r,c,val,59)


def quadratic_family():
    # Coefficient of p for the unknown count. Compare each initial and
    # trailing sum with a direct sum on the original two-coordinate region.
    candidates=[]
    for d in range(1,400):
        for j in range((d+1)//2):
            total = d*(d+1)//2 + j*(d+1) + max(0,j-1)**2//4
            if total < d*(d+1):
                continue
            direct=sum(min(d+j-i,2*d+j-2*i) for i in range(d+j+1)
                       if 2*i <= 2*d+j)
            require(direct==total and 4*d <= 9*j, "plain index")
            r=ceildiv(2*(48*(d+j)+2),d-2*j)
            b=bits_needed(64*(r+1+d+j))
            e=bits_needed(b*9*RANGE*25*160*r*2)
            require(r>=1248 and b>=17 and e>=59, "plain floor")
            candidates.append((e,d,j,r,b))
    require(min(candidates)==(59,24,11,1682,17), "quadratic minimum")
    require(min(row[1:] for row in candidates)==(15,7,2116,18), "first feasible")
    # The universal Lean argument uses 4d <= 9j, then r >= 1248.
    require(4*Q(4,9)+Q(4,9)**2 < 2 and
            96*(1+Q(4,9))/(1-2*Q(4,9))==1248 and
            64*1248 > 2**16 and 17*9*RANGE*25*160*1248*2 > 2**58,
            "universal floor inequalities")
    print("#301 plain D<400, feasible count",len(candidates),"minimum",min(candidates))


def cutoff_control():
    # Separate #154 height-envelope test at j=10. The bound here is on log2 B_j.
    j = 10
    h = 4*j-j//11-2
    m = 1 << h
    n = m+1
    N = (40*h+177)*40*n*n
    lo = 2*m*(h-1+log2(N+1))
    hi = max(((2*n+2)*N).bit_length()+2*m*(h+1+(N+1).bit_length())+2,
             ((600*j+2)**3*(N+1)+2).bit_length())+1
    def exponent(b,up):
        c = 70*(1800*j+5)
        rad = 2*isqrt((6*c*n).bit_length())+3
        x = 8*b+10+2*up
        amp = x*(22*c*n+40)
        aux = c*(n.bit_length()+1)*n*n*rad**2+80*c*n*x
        aux += up*(2+c*(7+3*n.bit_length()+2*rad.bit_length()+4*(c*n).bit_length()))
        inside = 600*(amp+2*aux)+up*(2000+200*n*n)
        return 2*(8*b+inside*530*(84*n+94+max(n,2000))+amp+16*up)+up
    require(2**178 < exponent(lo,0) <= exponent(hi,1)+1 <= 2**179, "cutoff bracket")
    print("#154 j=10 cutoff envelope 178 < log2 log2 B_j <= 179, excluded from ABC")


def gibbs_constants():
    q,qs = Q(425027,500000), Q(176777,10**6)
    H = sum(Q(1,i) for i in range(1,33))
    h = Q(40584951,10**7)
    require(H >= h and q**64*2**15 >= 1 and qs**2*32 >= 1, "Gibbs constants")
    require(series(q,1,110)[1] < Q(759,400), "three-puncture log")
    L = 3*qs*Q(759,400)*6400/LO
    R = (h-5*HI-Q(1,64))*6400/HI
    require(L < Q(92916,10) and R > Q(53288,10), "Gibbs numeric endpoints")
    require(2*17500+Q(2,1000)+L < 38964+R-1, "Gibbs strict slack")
    require(22964+1500+1+1 == 24466 and Q(2*24466,6400) == Q(12233,1600), "Gibbs slope")
    print("#214 slope",Q(12233,1600),"strict normalized slack >",Q(38964-1-35000)+R-L-Q(2,1000))


def gibbs(n):
    l = ceildiv(24466*(n+2)-16000,6400)
    m,D = 1 << l,6400*l+16000
    e = 2*l+log2((l+23)*(l+3))+69
    require(l >= 6 and D-6400 < 24466*(n+2) <= D, ("Gibbs depth",n))
    require(64*(96*D+m+D+24465) <= 1 << (l+23), "Gibbs base")
    require((l+23)*(2*m+7)*STOCK*25*160*96*D*(m+1) <= 1 << e, "Gibbs range")
    require(e <= min(153*n//20+120,8*n+100), ("Gibbs linear",n))
    return e


def steps(s):
    a = 2*ceildiv(24466*s,6400)+2
    b = 2*ceildiv(24466*(s+2),6400)+2*log2(4*s+30)+71
    require(0 < Q(a,s)-Q(12233,1600) <= Q(4,s), "parametric slope")
    return a,b


def projective_constants():
    # Discrete Gumbel endpoint certificates in #268.
    a,A = Q(923,5000),Q(18461,100000)
    b,B = Q(529,25000),Q(2117,100000)
    u,U = Q(22433,100000),Q(11217,50000)
    z,t = Q(5143,6250),Q(3200,3201)
    r,R,T = Q(917,1000),Q(2181,2000),Q(5453,5000)
    for x,y,p,q in [(a,A,39,16),(u,U,69,32),(b,B,17799,3200)]:
        require(x**q * (1 << p) <= 1 <= y**q * (1 << p), ("dyadic",p,q))
    require(2*r**8 <= 1 and R**8 <= 2 <= T**8 and t**3200 * 2 <= 1, "mesh")
    require(2**9*z**32 >= 1 and 2**18*Q(67711,100000)**32 <= 1 and
            2**27*Q(5572,10000)**32 >= 1, "pole shifts")
    H = sum(Q(1,i) for i in range(1,65))
    require(H-6*HI-Q(1,128) >= Q(577195,10**6), "harmonic 64")
    v1,v2,v3 = Q(1019,4000),Q(185985,100000),Q(28011,100000)
    require(A-Q(63,64)*(1-HI/3200000)*a*a/4+A**3/18 <= v1*LO, "excess")
    require(Q(39,16)+v1 <= v2+Q(577195,10**6)/HI-Q(1,3200), "deficit")
    h1,h2,h3 = Q(90823,100000),Q(1416,3125),Q(5149,20000)
    require(series(z,2,26)[1] <= h1 and series(Q(67711,100000),2,17)[0] >= h2
            and series(Q(5572,10000),2,13)[1] <= h3, "log-tail series")
    S = U*(h1/LO+z*z/(1-z)/3200000)-Q(63,64)*u*u*h2/(4*HI)
    S += U**3*(h3/(18*LO)+z**6/(6*(1-z**3))/3200000)
    def quad(x):
        return x-x*x/2
    require(0 <= S*(1-quad(b*t*t)) <= v3, "pole cost")
    v4,v5,v6 = Q(607,20000),Q(997,100000),Q(1543,100000)
    require(b*t*(1/HI-Q(1,6400000))-B*B/(4*LO) >= v4, "trim")
    require(sum(quad(a*t*t*r**(j+1))*quad(b*t*R**j) for j in range(24)) >= 8*v5, "cross")
    require(sum((1-A*T**(j+1)/2)**2 * quad(b*t*t*r**(j+1)) for j in range(20)) >= 8*v6,
            "minimum saving")
    margin = Q(11799-2*900,3200)+2*v4+v5+v6-v2-3*v3-2*v1
    require(margin == Q(443,400000), "Gumbel margin")
    print("#268 six blocks, surplus/B", margin, "slope", Q(11799,1600))


def witness(n, l, degree, given=None):
    D = 3200*l+6900
    g = D-11799*(n+2)
    require(g > 0 and l >= 6, ("slope",n,l))
    p = 8*D*(n+2)
    r = max(2,ceildiv(p,g)) if given is None else given[0]
    require(r >= 2 and p <= r*g, ("width",n,l))
    m = 1 << l
    u = (20*(r+m)+1)*r
    k = ceildiv(u,D)
    M = 2*D+11799
    require(0 < k and (k-1)*D < u <= k*D, "projective multiplier")
    base = 2*(m+1)*k*M+2
    b = bits_needed(base) if given is None else given[1]
    require(base <= 1 << b, ("binary envelope",n,l))
    cost = degree*25*(15*r+18)*(m+1)*(1+(m+2)*b)
    e = bits_needed(cost) if given is None else given[2]
    require(cost <= 1 << e, ("threshold",n,l))
    if given is None:
        require(r == 2 or (r-1)*g < p, "width minimality")
    return e,l,r,b,cost


def best(n, degree):
    # Different search from Lean. Skip impossible l, and stop via the lower
    # bound cost > degree*25*48*2^(2l) for every admissible b >= 1.
    l = max(6,(11799*(n+2)-6900)//3200+1)
    ans = witness(n,l,degree)
    l += 1
    while 2*l + log2(degree*25*48) < ans[0]:
        ans = min(ans,witness(n,l,degree))
        l += 1
    return ans


def envelope(n):
    q = log2(n+2)+1
    l = 11799*(n+2)//3200
    D = 3200*l+6900
    e = 11799*n//1600+3*(q-1)+74
    witness(n,l,STOCK,(D*(n+2)//400+1,2*l+2*q+16,e))
    witness(n,l,RANGE,(1 << (2*q+6),2*l+3*q+35,e-7))
    linear = (59*n//8+108,37*n//5+92,15*n//2+85)
    require(e <= min(linear), ("#268 linear",n))
    return (e,)+linear


def endpoint_audit():
    # Rational tangents: every increment of 2^q beyond q=14 pays for 4800.
    require(1 << 14 > 4800, "dyadic induction")
    for v,cap in ((1,54400),(41,28800),(201,17600)):
        for q in range(1,15):
            if 4800*q > v*((1 << q)-2)+cap:
                require(v == 201 and q == 5, "tangent exceptions")
                for n in range(30,62):
                    require(11799*n//1600+15+74 <= 15*n//2+85, "rounding exception")
    # 16,32 step recurrences, exact base intervals and increments.
    for s,v,w in ((16,90,182),(32,180,362)):
        require(ceildiv(s*2874,512)==v and 2*v+2==w, ("induction",s))
        require(2*(ceildiv((s+2)*2874,512)-3) >= v*2, "doubling")
    require([Q(steps(s)[0],s) for s in (16,32,64,128)] ==
            [Q(63,8),Q(31,4),Q(123,16),Q(491,64)], "parametric points")
    samples = list(range(513))+[1022,1023,1024,1599,1600,3199,3200,4445,4451,4461,4462,4463,4464,8190]
    picked = {}
    for n in samples:
        vals = list(classical(n))
        g = gibbs(n)
        vals.extend((g,153*n//20+120,8*n+100))
        for s in (1,2,3,16,32,64,128,1024):
            num,offset = steps(s)
            val = num*n//s+offset
            require(val >= g, ("#214 parametric",n,s))
            vals.append(val)
        env = envelope(n)
        vals.extend(env)
        vals.append(TUNED[n][-1] if n < len(TUNED) else vals[0])
        if n in POINTS:
            l,r,b,e = POINTS[n]
            val = witness(n,l,STOCK,(r,b,e))
            require(e == bits_needed(val[-1]), ("point exponent",n))
            vals.append(e)
        if n == 0:
            vals.append(59)
        pub = 59 if n==0 else (POINTS[n][3] if n in POINTS else env[0])
        require(min(vals)==pub, ("published minimum",n))
        opt = best(n,RANGE)
        old_opt = best(n,STOCK)
        require(opt[0]+7 <= old_opt[0] <= opt[0]+8, "exact range effect")
        e = min(opt[0],59) if n == 0 else opt[0]
        require(n+27 <= e < vals[0] and (n==0 or e+7<=pub), ("dominance",n))
        top = 32768*(n+2)
        require(top <= 1 << e and e+1 <= top and 128 < 185 < 256, "height comparison")
        if n in POINTS or n in (2,4,6,7,8,9,10,12,13,14,16,100,4462):
            picked[n] = e
            print("index",n,"published",pub,"stock-opt",old_opt[0],"sharp",e,
                  "projective (E,l,r,b)",opt[:4])
    require([picked[i] for i in range(17)] ==
            [59,70,78,86,95,103,110,118,126,134,142,150,157,165,172,180,188], "small table")
    require(classical(4461)[1] <= classical(4461)[2] and classical(4451)[2] < classical(4451)[1],
            "switch")
    require(Q(72,1)/Q(63,2)==Q(16,7), "tariff")
    c = best(4,RANGE)[-1]
    require((1 << 94)<c<=1 << 95 and (1 << 92)<Q(7,16)*c<=1 << 93, "no transfer")
    print("n=4 cost",c,"inverse tariff cost",Q(7,16)*c,"would fail at E=93")
    print("full endpoint cross-check indices",len(samples),"including 4461/4462 and 8190")


def radical(n):
    require(n>0,"radical domain")
    p,ans = 2,1
    while p*p <= n:
        if n%p == 0:
            ans *= p
            while n%p == 0:
                n //= p
        p += 1
    return ans*n


def hall_check():
    # Choose the least powered multiplier for each *individual* reduced
    # triple. Exercise the inequalities without the huge uniform tower.
    require(radical(8*9)==6, "1+8=9")
    left=right=scaled=0
    for x,y in product(range(1,37),range(1,101)):
        a,c = sorted((x**3,y*y))
        d = c-a
        if not d:
            continue
        left += x**3 < y*y
        right += x**3 > y*y
        g = gcd(a,d)
        scaled += g>1
        u,v,w = a//g,d//g,c//g
        R = radical(u*v*w)
        require(u+v==w and gcd(u,v)==1 and x*y*v%R==0, "radical support")
        require((x*y)**6<c**5, "strict moment")
        for k in (0,1,2,7,38):
            m=k+5
            A=ceildiv(w**m,R**(m+1))
            require(c**m*g <= A*(x*y*d)**(m+1), "gcd cancellation")
            require(c**k*g**6 <= A**6*d**(6*(m+1)), "Hall both")
            require(x**k <= A**2*d**(2*(m+1)), "cube root")
            if k>0 and A**2 < x:
                require(x**(k-1)<d**(2*(m+1)), "threshold")
            require(6*m-5*(m+1)==k and Q(k-1,2*(m+1))==Q(1,2)-Q(7,2*(k+6)), "exponents")
    require(min(left,right,scaled)>0, "Hall coverage")
    print("Hall counts cube below, square below, noncoprime",left,right,scaled)


def cone_check():
    rays = [(0,Q(0))]+list(product(range(3),(Q(1,3),Q(1,2),Q(1),Q(2))))
    def inner(x,y):
        return x[1]*y[1]*(1 if x[0]==y[0] else -1)
    def E(x):
        return x[1]**2
    def d2(x,y):
        return E(x)+E(y)-2*inner(x,y)
    def join(x,y):
        if x[0]==y[0]:
            return x[0],x[1]+y[1]
        return (x[0] if x[1]>=y[1] else y[0]),abs(x[1]-y[1])
    def proj(x):
        return x if x[0]==0 else rays[0]
    units = [(i,Q(1)) for i in range(3)]
    require(sum(inner(x,y) for x,y in product(units,repeat=2))==-3,"tripod Gram")
    require({E(proj(x)) for x in units}=={0,1},"sharp endpoints")
    for x,y in product(rays,repeat=2):
        require(d2(proj(x),proj(y))<=d2(x,y),"projection distance")
        require(E(x)==E(proj(x))+d2(x,proj(x)),"projection loss")
        if y[0]==0:
            require(d2(x,proj(x))<=d2(x,y),"nearest")
        for z in rays:
            t=join(y,z)
            delta=inner(x,t)-inner(x,y)-inner(x,z)
            require(delta>=0 and d2(x,t)+2*delta==d2(x,y)+E(z)-2*(inner(x,z)-inner(y,z)),
                    "signed defect")
    # Conditional expectations of a centered bit under all binary observations.
    out=[]
    for obs in product(range(2),repeat=2):
        vals=(-1,1)
        projection=[Q(sum(v for i,v in zip(obs,vals) if i==j),obs.count(j)) for j in obs]
        out.append(sum(x*x for x in projection)/2)
    require(out==[0,1,1,0], "binary profile")
    # Normalized band of low 1 1, integral of mu^2 dmu/mu.
    require((Q(3,2)**2-Q(1,2)**2)/2 == 1,"one digit")
    print("tripod triples",len(rays)**3,"Gram -3, one-digit energies",*[str(z) for z in out])


if __name__=="__main__":
    self_check()
    analytic_numbers()
    check_tuned()
    quadratic_family()
    cutoff_control()
    gibbs_constants()
    projective_constants()
    endpoint_audit()
    hall_check()
    cone_check()
    print("PASS exact rational and integer checks")
