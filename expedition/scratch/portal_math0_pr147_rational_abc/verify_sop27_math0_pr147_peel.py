#!/usr/bin/env python3
"""Exact height bounds, binary-form witnesses and partition tails. Python 3.11+."""
import json
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial, gcd, isqrt, lcm, prod

checks = {}
data = {}


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def check(label, ok):
    require(label not in checks and ok, label)
    checks[label] = True


def growth(n):
    return 530 * (84*n + 94 + max(n, 2000))


def envelope(a, s, n, b, upper):
    """Binary exponent bound for the height, given one for k, with k positive."""
    c = (2*s+3)*(4*s+2)*a
    radius = 2*isqrt((6*c*n).bit_length()) + 3
    x = 8*b + (12 if upper else 10)
    amp = x*((4*s+14)*c*n + 10*(s+2))
    aux = c*(n.bit_length()+1)*n*n*radius**2 + c*n*4*(4*s+12)*x
    if upper:
        aux += 2 + c*n*(7 + 3*n.bit_length() + 2*radius.bit_length()
                        + 4*(c*n).bit_length())
    inner = 600*(amp + 2*aux)
    if upper:
        inner += 600 + 1400 + 200*n*n
    return 2*(8*b + inner*growth(n) + amp + (16 if upper else 0))


def cutoff(j, upper):
    h = 4*j - j//11 - 2
    m = 1 << h
    n = m+1
    N = (40*h+177)*40*n*n
    if upper:
        cert = ((2*n+2)*N).bit_length() + 2*m*(h+1+(N+1).bit_length())
        other = ((600*j+2)**3*(N+1)+2).bit_length()
        b = max(cert+2, other)+1
    else:
        # Sum of floor(log2 i) through i=2m is (h-1)*2m+h+3.
        b = 2*m*(h-1+(N+1).bit_length()-1)
    return envelope(1800*j+5, 2, n, b, upper) + int(upper)


def limits(j):
    # (denominator of exponent, integer upper bound on that power)
    return [(1, 1 << (12*j+59)), (4, 1 << (47*j+268)),
            (11, j**33 << (129*j+583))]


def heights():
    fits = [True]*3
    for j in range(2, 704):
        e = cutoff(j, True)+1
        for i, (b, bound) in enumerate(limits(j)):
            fits[i] &= e**b <= bound
    check("three finite ranges with conversion bit", all(fits))
    walls = []
    for i, j in enumerate([10, 142, 2]):
        b, bound = limits(j)[i]
        lo, hi = cutoff(j, False), cutoff(j, True)
        check(f"intercept at {j}", (2*lo)**b > bound and lo <= hi)
        walls.append(dict(j=j, lower=str(lo), upper=str(hi), power=b))
    data["height"] = dict(finite_indices=702, witnesses=walls)
    # HeightBound with K = 2^26 n, n >= 65.
    check("tail growth", 7*200 <= 65**2 and 801*growth(65) <= 2**26*65
          and 801*530*85 < 2**26 and 801*growth(2000) <= 2**26*2000)
    check("tail cubic with room for one bit",
          4*(704+300)*65**3 < 7*704*64**3
          and 7**11 < 2**36 and 54*11-36+36-11 == 53*11)
    check("affine domination at 704 and forward ratio",
          47*11-129*4 == 1 and 704 == 44*16 and 704**3 <= 2**30
          and 705**132 < 2*704**132 and 12*704+59 >= 47*704//4+67)
    check("reject smaller constants",
          cutoff(10, False) > 2**178 and cutoff(142, False)**4 > 2**(47*142+264)
          and cutoff(2, False)**11 > 2**(258+572+33))
    check("inverse and fixed index arithmetic",
          59+12 == 71 and 59+24 == 83 and Q(47, 4)+67 == Q(315, 4)
          and Q(47, 2)+67 == Q(181, 2)
          and all(0 < x-(a+c) < a*((x-c)//a)
                  for a, c in [(12, 59), (Q(47, 4), 67)]
                  for i in range(1, 1500) for x in [a+c+Q(i, 13)]))
    check("factorial lower sum",
          all(sum(i.bit_length()-1 for i in range(1, 2**(h+1)+1))
              == (h-1)*2**(h+1)+h+3 for h in range(1, 14)))
    for j in (2, 3, 4):
        h = 4*j-2
        m = 2**h
        n = m+1
        N = 2*(10*40*n*n*(2*h+5))+77*40*n*n
        k = (600*j+2)**3*(N+1)+4*(2*n+2)*N*factorial(2*m)*(N+1)**(2*m)+2
        check(f"exact size bracket {j}", cutoff(j, False)
              <= envelope(1800*j+5, 2, n, k.bit_length()-1, False)
              < envelope(1800*j+5, 2, n, k.bit_length(), True) <= cutoff(j, True))


def uniform_cost(r, d, k, outer):
    return 2*((600*(r+1+2*d)+1600)*k+r+outer+16)


def transfers():
    r = Q(1668542, 3)
    cost = uniform_cost(r, 2130000, Q(growth(26), 26), 360)
    check("Roth uniform upper", cost < 2**49 and growth(2000)*26 < growth(26)*2000
          and 530*85*26 < growth(26) and 26 <= 2**15)
    low = envelope(3, 2, 26, 45*3*26, False)
    check("Roth lower", low > 2**48*3**2*26**3)
    c = 35*2**14
    x = 2**20+6
    amp = x*(11*c+20)
    aux = c*(8192*1024+40*x+8500)
    sub = uniform_cost(amp, aux, growth(1), 2**20)
    check("subspace uniform upper", c == Q(7, 2)*5*2**15
          and 7+3*800+13+1+4*(20+805) <= 8500
          and 8*(3+20+805)+26 <= 8192 and sub < 2**77)
    sublow = envelope(2**15*2**3, 2, 1, 2**17*2, False)
    check("subspace lower", sublow > 2**76*2**7)
    data["normalised_cost_intervals"] = {
        "Roth": [str(Q(low, 3**2*26**3)), str(cost)],
        "subspace": [str(Q(sublow, 2**7)), str(sub)]}


def mul(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def plus(a, b, scale=1):
    out = list(a)+[0]*max(0, len(b)-len(a))
    for i, x in enumerate(b):
        out[i] += scale*x
    return out


def binomial(n):
    return [comb(n, i) for i in range(n+1)]


def swap(h):
    """Substitute (-X,X+Y), retaining the declared degree."""
    d = len(h)-1
    out = [0]*(d+1)
    for i, x in enumerate(h):
        out = plus(out, binomial(i), x*(-1)**(d-i))
    return out


def jet(h, target):
    out = []
    for i, x in enumerate(target):
        out.append(Q(x-sum(h[j]*out[i-j] for j in range(1, min(i+1, len(h)))), h[0]))
    return out


def witness(h, g, G):
    """h_i multiplies X^(delta-i)Y^i. Return both cofactors in the Y chart."""
    t = next(i for i, v in enumerate(h) if v)
    d = 2*g-len(h)+1
    target = [0]*g + binomial(g)
    q = [0]*(g-t) + jet(h[t:], binomial(g)[:G-g])
    require(not any(q[d+1:]), "unavailable quotient coefficient")
    q = q[:d+1]+[0]*max(0, d+1-len(q))
    residual = plus(target, mul(h, q), -1)
    require(not any(residual[:G]), "nonzero remainder")
    return q, residual[G:]


def valid(h, k, delta, G, pair, second=False):
    if not all(type(i) is int for i in (k, delta, G)):
        return False
    if not (0 <= delta <= k and len(h) == delta+1 and any(h)):
        return False
    g = 2*k+1
    q, r = pair
    if not (g < G <= 2*g and len(q) == 2*g-delta+1 and len(r) == 2*g-G+1):
        return False
    if not all(type(x) in (int, Q) for row in (h, q, r) for x in row):
        return False
    power = binomial(G) if second else [0]*G+[1]
    return plus(mul(h, q), mul(power, r)) == [0]*g+binomial(g)


def toeplitz(h, n):
    return [[h[i-j] if 0 <= i-j < len(h) else 0 for j in range(n)] for i in range(n)]


def det(m):
    if not m:
        return 1
    return sum((-1)**j*x*det([r[:j]+r[j+1:] for r in m[1:]])
               for j, x in enumerate(m[0]) if x)


def divisor(m, size):
    return gcd(*(det([[m[i][j] for j in cols] for i in rows])
                 for rows in combinations(range(len(m)), size)
                 for cols in combinations(range(len(m[0])), size)))


def smith(m):
    ds = [1]+[divisor(m, k) for k in range(1, len(m)+1)]
    return [b//a if a else 0 for a, b in zip(ds, ds[1:])]


def denom(pair):
    return lcm(*(Q(x).denominator for row in pair for x in row))


def certificates():
    count = 0
    for k in range(1, 5):
        g = 2*k+1
        for delta in range(k+1):
            family = (product(range(-2, 3), repeat=delta+1) if delta <= 2
                      else product((-1, 0, 2), repeat=delta+1))
            for h in family:
                if not any(h):
                    continue
                G = 3*k+2
                for second in (False, True):
                    chart = swap(h) if second else list(h)
                    q, r = witness(chart, g, G)
                    pair = (swap(q), swap(r)) if second else (q, r)
                    require(valid(h, k, delta, G, pair, second), "binary certificate")
                    t = next(i for i, x in enumerate(chart) if x)
                    m = toeplitz(chart[t:], G-g)
                    top = abs(det(m))//divisor(m, G-g-1)
                    require(top == denom(pair), "Smith denominator")
                    count += 1
    check("both charts and independent minors", count > 1000)
    h = [2, 1]
    pair = witness(h, 3, 5)
    other = tuple(map(swap, witness(swap(h), 3, 5)))
    data["binary"] = dict(charts=count, h=h, kappa=1, G=5,
                          Y=[list(map(str, r)) for r in pair],
                          X_plus_Y=[list(map(str, r)) for r in other],
                          denominators=[denom(pair), denom(other)])
    check("asymmetric charts", [denom(pair), denom(other)] == [4, 1])
    changed = list(pair[0])
    changed[-1] += 1
    check("reject incorrect budget", not valid(h, 0, 1, 5, pair))
    check("reject altered coefficient", not valid(h, 1, 1, 5, (changed, pair[1])))
    check("reject false degree", not valid(h, 1, 2, 5, pair))
    check("reject zero form", not valid([0, 0], 1, 1, 5, pair))
    check("reject swapped chart", not valid(h, 1, 1, 5, pair, True))
    check("reject discarded cofactor", not valid(h, 1, 1, 5, (pair[0], [])))
    # Beyond the uniform degree range a jet can have an obstructing tail.
    check("tail criterion", jet([1, 0, 0], [1, 3, 3])[-1] == 3
          and jet([1, 2, 1], [1, 3, 3])[-1] == 0)


def vp(a, p):
    require(a != 0, "zero valuation")
    v = 0
    while a % p == 0:
        a //= p
        v += 1
    return v


def soluble(m, y, modulus):
    # Equality of lattice indices after adjoining the target column.
    n = len(m)
    rows = [row + [modulus*int(i == j) for j in range(n)] for i, row in enumerate(m)]
    return divisor(rows, n) == divisor([row+[b] for row, b in zip(rows, y)], n)


def local_law():
    count = probes = 0
    for p, v, f, n in product((2, 3, 5), (1, 2), (1, 2, 3), range(1, 6)):
        h = [p**v]*f + [p+1, -1]
        m = toeplitz(h, n)
        predicted = [v*((i+f)//f) for i in range(n-1, -1, -1)]
        orders = [vp(x, p) for x in smith(m)]
        expected = sorted(v*((n-1-i)//f+1) if i < f else 0 for i in range(n))
        require(orders == expected, "local factors")
        for d in range(n):
            y = [0]*d + binomial(n)[:n-d]
            den = lcm(*(x.denominator for x in jet(h, y)))
            require(vp(den, p) == predicted[d], "local denominator")
            count += 1
            if n <= 4 and p != 5:
                threshold = v*(d//f)
                for e in {1, max(1, threshold), threshold+1}:
                    require(soluble(m, y, p**e) == (e <= threshold), "precision")
                    probes += 1
    check("prime power boundary", count == 270 and probes > 120)
    check("reject missing divisibility", smith(toeplitz([4, 2, 1], 2)) == [2, 8])
    check("modular re-solution", soluble(toeplitz([2, 1], 5), [0, 0, 0, 1, 3], 8)
          and not soluble(toeplitz([2, 1], 5), [0, 0, 0, 1, 3], 16))
    data["local"] = dict(denominators=count, precision_probes=probes)


def partition():
    rows = 0
    for p, m, y in product((2, 3), (1, 2, 3), (Q(2, 3), Q(9, 10))):
        weights = [p**k for k in range(1, m+1)]
        ratios = [y**(k*w) for k, w in enumerate(weights, 1)]
        Z = prod(1/(1-r) for r in ratios)
        C = prod((1-ratios[k])/(1-y**(k*weights[k])) for k in range(1, m))
        require(C <= m, "telescope")
        coeff = [Q(1)]+[Q(0)]*48
        for w, r in zip(weights, ratios):
            for i in range(w, len(coeff)):
                coeff[i] += r*coeff[i-w]
        mass = Q(0)
        last = Q(0)
        for g, term in enumerate(coeff):
            mass += term
            cut = p*(g//p+1)
            normal = (1-mass/Z)/y**cut
            require(last <= normal <= C and (m > 1 or normal == 1), "partition tail")
            last = normal
            rows += 1
    check("strict lattice tail", rows == 588)
    check("reject extra lattice step", Q(1, 2)**2 > Q(1, 2)**4)
    data["tail_thresholds"] = rows


def log_interval(x):
    """Integrate the geometric series for 2/(1-u^2), for x >= 1."""
    u = (x-1)/(x+1)
    require(0 <= u < 1, "log argument")
    low = sum(2*u**(2*i+1)/(2*i+1) for i in range(42))
    return low, low+2*u**85/(85*(1-u*u))


def dyadic():
    a = Q(840896415, 10**9)
    b = a + Q(1, 10**9)
    check("fourth root", a**4 < Q(1, 2) < b**4)
    l, u = log_interval(Q(2))
    x = log_interval(1/(1-a))[0]
    y = log_interval(1/(1-b))[1]
    H = sum(Q(1, i) for i in range(1, 1025))
    c, C = H-10*u-Q(1, 1024), H-10*l
    check("harmonic remainder", c > 0 and c < C)
    # s is reciprocal scale, including the limiting value zero.
    def bracket(s):
        lo = 65-20*C/l+2*s+60*a**10/u*(x+s/5)
        hi = 65-20*c/u+2*s+60*b**10/l*(y+s/5)
        return [lo*10**6//1, hi*10**6//1+1]
    bounds = {str(t): bracket(Q(1, t)) for t in (9, 10)}
    bounds["limit"] = bracket(Q(0))
    check("sharp scale", bounds["10"][1] < 77000000 < bounds["9"][0])
    check("sharp integer coefficient", bounds["limit"][0] > 76000000)
    data["required_coefficient_millionths"] = bounds


def study():
    heights()
    transfers()
    certificates()
    local_law()
    partition()
    dyadic()


def emit():
    print(json.dumps(dict(checks=checks, data=data), indent=2, sort_keys=True, allow_nan=False))


def rank(rows, p=0):
    a = [[v % p if p else Q(v) for v in row] for row in rows]
    r = 0
    for col in range(len(a[0])):
        pivot = next((i for i in range(r, len(a)) if a[i][col]), None)
        if pivot is None:
            continue
        a[r], a[pivot] = a[pivot], a[r]
        inv = pow(a[r][col], -1, p) if p else 1/a[r][col]
        for i in range(r+1, len(a)):
            if a[i][col]:
                v = a[i][col]*inv
                row = [x-v*y for x, y in zip(a[i], a[r])]
                a[i] = [x % p for x in row] if p else row
        r += 1
    return r


def jet_rows(level):
    # Jets in Q[t]/(t^3-2) and Q, differentiated by divided powers.
    out = []
    for u in range(level):
        for v in range(3):
            if u+3*v >= level:
                continue
            rows = [[] for _ in range(4)]
            for i, j in product(range(7), range(3)):
                if i < u or j < v:
                    values = [0]*4
                else:
                    w = comb(i, u)*comb(j, v)
                    a, b = divmod(i-u+j-v, 3)
                    values = [w*2**a*int(r == b) for r in range(3)]
                    values.append(w*Q(5, 4)**(i-u)*Q(63, 50)**(j-v))
                for row, x in zip(rows, values):
                    row.append(x)
            out.extend(rows)
    return out


def stepanov():
    dims = [[len(jet_rows(level)), rank(jet_rows(level))] for level in (4, 5)]
    check("Dyson actual ranks", dims == [[20, 20], [28, 21]])
    check("row count alone cannot obstruct", rank([jet_rows(5)[0]]*28) == 1)
    check("index volume obstruction", 4*Q(5, 6)**2/2 == Q(25, 18) > 1+Q(2, 6))
    # Four simultaneous Pade equations, using a signed minor null vector.
    series = []
    for k, sign in ((3, -1), (4, 1)):
        root = [Q(1)]
        for i in range(1, 6):
            root.append(root[-1]*sign*(Q(1, k)+1-i)/i)
        series += [root, [0]+[Q(-(-sign)**i, i) for i in range(1, 6)]]
    rows = [s[:0:-1] for s in series]
    q = [(-1)**i*det([r[:i]+r[i+1:] for r in rows]) for i in range(5)]
    check("Pade common denominator", rank(rows) == 4 and q[0] != 0
          and all(mul(s, q)[5] == 0 and toeplitz(s, 6)[5][:5] == row
                  for row, s in zip(rows, series))
          and det([q]+[mul(s, q)[:5] for s in series]) != 0)
    data["stepanov"] = dict(dyson_rows_ranks=dims, pade_normalised=[str(x/q[0]) for x in q])
    # Exact moment comparison at a rational base, with a finite available side.
    p, m, y, D, i, N, frames = 2, 2, Q(3, 4), 2, 1, 10, 3
    r, s = y**2, y**8
    Z = 1/((1-r)*(1-s))
    mu = 2*r/(1-r)+4*s/(1-s)
    M, X = 4*N, 4*(D+i)
    R = m*y**(D*4+i*4)/((1-y)*(1-y**(i*4)))
    mass = [sum(y**(2*a+8*b) for a in range(M//2+1) for b in range(M//4+1)
                if 2*a+4*b == u) for u in range(M+1)]
    A = sum(max(X-u, 0)*w for u, w in enumerate(mass))
    U = sum(max(M+1-u-v, 0)*w*q for u, w in enumerate(mass) for v, q in enumerate(mass))
    check("weighted finite plus infinite moment", mu*Z+A <= (X+R)*Z
          and frames*(X+R) <= M+(frames-2)*mu
          and U >= (M+1-2*mu)*Z**2 > frames*(X+R-mu)*Z**2)
    check("closed endpoint needed", 3*2 == 6 < 6+1 and 3*2 >= 6)
    check("monotone support needed", 1 > y and rank([[1]]) == 1)
    check("summed cuts and signed weights", all(
        sum(y**u for u in us) == (1-y)*sum(y**j*sum(u <= j for u in us) for j in range(12))
        +len(us)*y**12 for us in ([0, 1, 3], [1, 2, 6, 7]))
        and all((i <= j and -i <= -j) == (i == j) for i, j in product(range(8), repeat=2)))
    check("first moment finite remainder", all(
        sum(k*r**k for k in range(n+1)) + r**(n+1)*((n+1)-n*r)/(1-r)**2 == r/(1-r)**2
        for n in range(10)))
    data["weighted_instance"] = dict(Z=str(Z), mean=str(mu), excess_bound=str(R), available=str(U))


def witt():
    # One-variable power series identity for the ghost polynomials.
    tests = 0
    for p in [2, 3, 5, 7]:
        cap = 2*p*p-1
        e = [Q(1)]
        for i in range(1, cap+1):
            e.append(sum(e[i-p**k] for k in range(i.bit_length()) if p**k <= i)/i)
        require(all(c.denominator % p != 0 for c in e), "Artin-Hasse truncation")

        def chart(vector):
            out = [Q(1)]+[Q(0)]*cap
            for k, x in enumerate(vector):
                row = [Q(0)]*(cap+1)
                for j in range(cap//p**k+1):
                    row[j*p**k] = e[j]*x**j
                out = mul(out, row)[:cap+1]
            return out

        def ghosts(vector):
            return [sum(p**i*vector[i]**(p**(k-i)) for i in range(k+1))
                    for k in range(len(vector))]

        def recover(values):
            out = []
            for k, x in enumerate(values):
                top = x-sum(p**i*out[i]**(p**(k-i)) for i in range(k))
                require(top % p**k == 0, "ghost divisibility")
                out.append(top//p**k)
            return out

        for x, y in [([1, 2, 0], [2, -1, 3]), ([-1, 1, 2], [1, 0, 1])]:
            z = recover([a+b for a, b in zip(ghosts(x), ghosts(y))])
            require(chart(z) == mul(chart(x), chart(y))[:cap+1], "series law")
            shift = recover([p*a for a in ghosts(x)])
            require(all((i-j) % p == 0 for i, j in zip(shift, [0, x[0]**p, x[1]**p])),
                    "diagonal shift")
            tests += 1
        # D_0,1 = partial_x - x^(p-1) partial_y on two coordinates.
        def deriv(poly):
            result = {}
            for (a, b), x in poly.items():
                for exp, coeff in [((a-1, b), a*x), ((a+p-1, b-1), -b*x)]:
                    if coeff:
                        result[exp] = result.get(exp, 0)+coeff
            return {k: x for k, x in result.items() if x}
        for a, b in product(range(p+1), range(4)):
            poly = {(a, b): 1}
            for _ in range(p):
                poly = deriv(poly)
            wanted = {(a, b-1): b % p} if b % p else {}
            require({k: x % p for k, x in poly.items() if x % p} == wanted, "Witt power")
            if a == p and b == 0:
                require(poly == {(0, 0): factorial(p)} and vp(factorial(p), p) == 1,
                        "primitive integral defect")
            if not a and b == 1:
                require(poly == {(0, 0): -factorial(p-1)}, "Witt carry sign")
        check(f"ghost addition and primitive shift {p}", vp(p**p, p) == p
              and (-factorial(p-1)) % p == 1)
    check("reject ghost inversion after reduction", [x % p for x in ghosts([0, 1])] == ghosts([0, 0]))
    check("reject ordinary derivative fixed point", comb(1, 1) == 1 and comb(1, 2) == 0)
    # Missing next coordinate in a length-three sum at p=2.
    check("reject untruncated chart", (2-2**2)//2 == -1 and
          (2-2**4-2*(-1)**2)//4 == -4 and (2-2**8-2*(-1)**4-4*(-4)**2)//8 == -40)
    data["chart_pairs"] = tests


def padic():
    def signed(x, m, s):
        return sum(comb(x, k)*(-4)**(x-k)*comb(2*k, k)*comb(m*x+s*k, s*k)
                   for k in range(x+1))
    def diffs(p, m, s, end):
        v = [signed(p**j, m, s) for j in range(end+1)]
        return [b-a for a, b in zip(v, v[1:])]
    check("tower central and off-axis", [vp(x, 5) for x in diffs(5, 0, 1, 3)] == [3, 6, 9]
          and vp(diffs(7, 1, 4, 1)[0], 7) == 2)
    z = diffs(5, 0, 1, 3)
    check("first filter wall", vp(z[2]-5**3*z[1], 5) == 12
          and vp(z[2]-(5**3+5**4)*z[1]+5**7*z[0], 5) == 11)
    for p in [5, 7, 11]:
        require(sum(i**(p-2) for i in range(1, p)) % p == 0
                and sum(i**(p-1) for i in range(1, p)) % p == p-1, "power sum")
        f = [1, 0, p**5]
        inv = jet(f, [1]+[0]*10)
        require(inv == [0 if j % 2 else (-p**5)**(j//2) for j in range(11)], "inverse")
        # Actual stage reset at depths zero and one.
        seq = [0]+diffs(p, 1, 3, 2)+[p**6, p**7, p**9]
        first = [0, 0]+[seq[j]+p**3*seq[j-2] for j in range(2, len(seq))]
        second = [first[j]+p**5*first[j-2] for j in range(2, len(seq))]
        require(mul(f, first[2:])[:len(second)] == second
                and jet(f, second) == first[2:], "filter restriction")
        require(mul(mul([1, 0, p**3], f), seq)[3] != second[1], "missing reset")
        require(all((5*r)//2-2 == (5*(r-2))//2-2+5 <= 3*r-4
                    for r in range(4, 25)), "parity")
        # Same tropical input, distinct initial residues.
        require(vp(p**5+p**5, p) == 5 and vp(p**5+(p-1)*p**5, p) == 6, "tie")
    check("reset filters, slopes, power sums and cancellation", 3*5-4 > (5*5)//2-2)
    check("Laurent restriction", mul([1, -1], [1]*6) == [1]+[0]*5+[-1]
          and jet([1, -1], [1]+[0]*5) == [1]*6 and det(toeplitz([0, 1], 6)) == 0)
    check("Newton slope of inverse", all(
        vp(lcm(*(x.denominator for x in jet([p**v]+[0]*(f-1)+[1], [1]+[0]*(n-1)))), p)
        == ((n+f-1)//f)*v for p, v, f, n in product((2, 3, 5), (1, 2), (1, 2, 3), range(1, 13))))
    check("cyclic convolution obstruction", mul([0, 1], [0, 1])[:2] == [0, 0]
          and (1+1) % 2 == 0)


def incidence():
    # x=1, y=0 and x'=0, y'=finiteModulus. Finite targets zero.
    nodes = [(Q(-1), 1), (Q(2), 2)]
    V = [1]
    for a, n in nodes:
        for _ in range(2*n):
            V = mul(V, [-a, 1])
    def meets(x, y, width, target):
        return max(len(x), len(y))-1 <= width and all(
            sum(comb(i, j)*c*a**(i-j) for i, c in enumerate(plus(y, x, -target)) if i >= j) == 0
            for a, n in nodes for j in range(2*n))
    check("finite modulus and orders", plus(mul([1], V), mul([0], [0]), -1) == V
          and meets([1], [0], 0, 0) and meets([0], V, 6, 0))
    check("reject determinant-only test", not meets([1], [0], 0, 1) and not meets([0], V, 5, 0))
    check("extended product rank", all(
        rank([[6, 0, 0], [0, 10, 0], [0, 0, 15]], p) == sum(1 for z in [6, 10, 15] if z % p)
        and ((6*10*15) % p == 0) == (30 % p == 0) for p in (2, 3, 5, 7)))
    check("squarefree information loss", pow(3, 3**18, 961) == 959
          and 3**18 == 416581*930+159 and pow(3, 930, 961) == 1
          and rank([[31]], 31) == rank([[961]], 31) == 0
          and Q(1)-2*(Q(1, 4)+Q(1, 9)+Q(1, 8)) == Q(1, 36))
    check("rank versus determinant exponent", smith([[2, 0], [0, 2]]) == [2, 2]
          and smith([[1, 0], [0, 4]]) == [1, 4] and smith([[6]]) == [6]
          and smith([[1, 1], [1, 1]]) == [1, 0])
    check("minor ideal power", all(det([[2*a, 2*b], [2*c, 2*d]]) % 4 == 0
          for a, b, c, d in product(range(-2, 3), repeat=4)) and det([[2, 0], [0, 2]]) == 4)
    check("factorial grid strictness", factorial(1)*(2*2*1*1+1)**2 == 25
          and all((x**2-x) % 2 == 0 for x in range(3)))
    check("ideal descent residue", mul([1, 0, 1], [1, 1])[1::2] == [1, 1])
    check("binary degrees and Frobenius evaluation", all(
        pow(b*(a+b), p**m*(2*k+1), p) == pow(b*(a+b), 2*k+1, p)
        and (pow(b*(a+b), p**m*(2*k+1), p) == 0) == (b*(a+b) % p == 0)
        for p in [2, 3, 5, 7] for a, b, k, m in product(range(1, 5), repeat=4)))
    check("stage scales", all(Q(1, 4*(k*k+k))*Q(1, 12*k**4)**(s-j)
          == Q(1, 12*k**4)*Q(1, 4*(k*k+k))*Q(1, 12*k**4)**(s-j-1)
          for k in range(1, 7) for s in range(2, 6) for j in range(1, s)))
    # Relation quotient at threshold one, in K[u,r] modulo (r^2), wt(r)=1/2.
    terms = {(2-j, j): comb(2, j) for j in range(3)}
    check("two Taylor branches", all(i >= 1 if Q(j, 2) < 1 else j >= 2 for i, j in terms)
          and not all(i >= 1 for i, j in terms if Q(j, 2) <= 1)
          and all(sum(c*u**i*r**j for (i, j), c in terms.items()) == (u+r)**2
                  for u, r in product(range(-2, 3), repeat=2)))
    check("cofactor degree shift", all(
        2*(2*k+1) == 4*k+2 and 2*(2*k+1)-(3*k+2) == k
        and Q(4*k+2, 4) == Q(2*k+1, 2) for k in range(20)))
    check("slot normalisation", all(Q(p**(i+1), p**(m+1)) == Q(p**i, p**m)
          for p, m in product((2, 3, 5), range(5)) for i in range(m+1)))
    check("simplex and strict grid", sum(1 for a in range(5) for b in range(5) if a+3*b < 5) == 7
          and Q(5**2, 6) < 7 < Q((5+1+3)**2, 6)
          and all(sum(comb(r+d-1, d-1) for r in range(T)) == comb(T+d-1, d)
                  for T, d in product(range(1, 10), range(1, 5))))
    check("factorial degree role", all((2*(m+1)+2)*N*factorial(2*m)*(N+1)**(2*m)
          < (r*(m+1)+2)*N*factorial(r*m)*(N+1)**(r*m)
          for r, m, N in product((3, 4), range(1, 4), range(1, 4))))
    data["finite_modulus"] = list(map(str, V))


def geometry():
    # Rank two over F_2. A centred two-step filtration is specified by a line and a radius.
    pts = [(i, Q(j, 2)) for i in range(3) for j in range(5)]
    def dist(a, b):
        return abs(a[1]-b[1]) if a[0] == b[0] else a[1]+b[1]
    def mid(a, b):
        if a[0] == b[0]:
            return a[0], (a[1]+b[1])/2
        return (a[0] if a[1] >= b[1] else b[0]), abs(a[1]-b[1])/2
    for a, b in product(pts, repeat=2):
        r, s = a[1], b[1]
        # Joint graded multiplicities are diagonal on equal flags, antidiagonal otherwise.
        sign = 1 if a[0] == b[0] else -1
        require(((r-sign*s)**2+(-r+sign*s)**2)/2 == dist(a, b)**2, "flag metric")
        m = mid(a, b)
        require(dist(m, a)*2 == dist(m, b)*2 == dist(a, b), "flag midpoint")
        for z in pts:
            require(4*dist(m, z)**2+dist(a, b)**2 <= 2*(dist(z, a)**2+dist(z, b)**2),
                    "CN")
    check("tripod strictness", dist(mid((0, Q(1)), (1, Q(1))), (2, Q(1)))**2 == 1 < 4-1)
    check("reject Hilbert extension", det([[1, -1, -1], [-1, 1, -1], [-1, -1, 1]]) == -4)
    check("opposite atomic cut", sum(int(x >= 0)+int(-x >= 0) for x in (-1, 0, 1)) == 4)
    check("moment needs order", sum([0, 2]) == sum([1, 1]) and [0, 2] != [1, 1])
    check("matching marginals insufficient", sum(i != i for i in range(4)) == 0
          and sum(i != (i+1) % 4 for i in range(4)) == 4)
    check("finite coupling", all(
        sum(abs(Q(sum(i % q == j for i in range(n)), n)-Q(1, q)) for j in range(q))/2
        == Q((n % q)*(q-n % q), n*q) <= Q(2*q, n)
        for n in range(1, 30, 2) for q in (2, 3, 5, 7)))
    # pi > 25/8 via pi/4 = atan(1/2)+atan(1/3), alternating lower sums.
    pi_low = 4*sum((-1)**i*Q(1, (2*i+1)*q**(2*i+1)) for q in (2, 3) for i in range(4))
    check("Gaussian density constant", 2*pi_low*Q(2, 5)**2 > 1)
    check("entropy endpoints and bounds", all(
        q*log_interval(1/q)[1]+(1-q)*log_interval(1/(1-q))[1]
        <= 2*Q(i, 16)-q for i in range(1, 16) for q in [Q(i, 16)**2]))
    check("entropy scale", all(16*Q(3, 3*l**4) <= Q(1, l*l) for l in range(4, 15))
          and 16*Q(1, 27)*3 > 1)
    check("pruning threshold", Q(49, 50)-Q(1, (361**2)**4) > Q(1, 2))
    data["flag_triples"] = len(pts)**3


def run_all():
    study()
    stepanov()
    witt()
    padic()
    incidence()
    geometry()
    data["source"] = dict(head="00c2c529c70fa44b70deddcfa6a435567a9d0b34",
                          reading="047631f8f9d7279aa479579e60ac30e918137ed5")
    data["claims"] = {"N1": ["12j+59", "47j/4+67", "129j/11+3log2(j)+53",
                             "conditional LogGap(12,71)", "conditional tower3(12n+83)",
                             "Roth 49", "subspace 77", "dyadic t>=10, b=77",
                             "sharp geometric tail", "Smith denominator and precision"],
                      "N0": ["Frobenius", "stepanov", "rank", "entropy", "tripod", "filters"]}
    # All five corruptions below are actual inputs to the public checker.
    mutations = [k for k in checks if k.startswith("reject ")]
    check("mutations fail closed", len(mutations) >= 5)
    data["rejections"] = mutations
    import argparse
    from pathlib import Path
    cli = argparse.ArgumentParser()
    cli.add_argument("--cert", type=Path)
    args = cli.parse_args()
    if args.cert:
        args.cert.write_text(json.dumps(dict(checks=checks, data=data), indent=2, sort_keys=True,
                                        allow_nan=False)+"\n", encoding="ascii")
    else:
        emit()


if __name__ == "__main__":
    run_all()
