"""Exact, standalone audit. The certificate is an output comparison, never an input
to any mathematical calculation. Standard output is the deterministic record.
"""
from fractions import Fraction
from math import comb, factorial, gcd, prod
from hashlib import sha256
import json

ROOT = "[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/conjectures_hagihara_blinded_r1/"
MANIFEST = "88a3f7cd97bc6f37907024872b746cf3b20470ce7f33eac4c908a07f6ce668ad"
record = {}


def check(ok, context):
    if not ok:
        raise ArithmeticError(context)


def read_bytes(name):
    with open(ROOT + name, "rb") as stream:
        return stream.read()


def digest(data):
    return sha256(data).hexdigest()


def integrity():
    data = read_bytes("SHA256SUMS")
    check(digest(data) == MANIFEST, "unexpected manifest")
    entries = {}
    for row in data.decode("ascii").splitlines():
        value, name = row.split("  ")
        check(name not in entries and digest(read_bytes(name)) == value, name)
        entries[name] = value
    check(len(entries) == 18, "manifest length")
    record["snapshot"] = dict(files=entries, manifest=MANIFEST)


def divide(x, y):
    result, residual = divmod(x, y)
    check(residual == 0, "inexact scalar division")
    return result


# Kronecker substitution, one byte per indeterminate, larger bytes dominate.
# The seven-bit invariant on each input prevents carries even before checking
# the product. No candidate routines or coefficient arrays enter this ring.
T, N, Y, Z, U, K = (256**j for j in range(6))
HIGH = 128 * sum((T, N, Y, Z, U, K))


class Ring:
    def __init__(self, value):
        if type(value) is int:
            self.c = {0: value} if value else {}
        else:
            self.c = {b: a for b, a in value.items() if a}
            check(all(0 <= b < 256**6 and not b & HIGH and type(a) is int
                      for b, a in self.c.items()), "packed power overflow or non-integer")

    def __bool__(self):
        return bool(self.c)

    def __eq__(self, other):
        return self.c == ring(other).c

    def __add__(self, other):
        d = self.c.copy()
        for b, a in ring(other).c.items():
            d[b] = d.get(b, 0) + a
        return Ring(d)

    __radd__ = __add__

    def __neg__(self):
        return Ring({b: -a for b, a in self.c.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        right = ring(other).c
        d = {}
        for b, a in self.c.items():
            for e, f in right.items():
                d[b+e] = d.get(b+e, 0) + a*f
        return Ring(d)

    __rmul__ = __mul__

    def __pow__(self, m):
        check(type(m) is int and m >= 0, "power")
        if m == 0:
            return Ring(1)
        half = self ** (m >> 1)
        square = half * half
        return square * self if m & 1 else square

    def coeff(self, v, i):
        return Ring({b-v*i: a for b, a in self.c.items() if (b//v & 255) == i})

    def deg(self, v):
        return max((b//v & 255 for b in self.c), default=-1)

    def derivative(self, v):
        return Ring({b-v: a*(b//v & 255) for b, a in self.c.items() if b//v & 255})

    def at(self, v, x):
        acc = Ring(0)
        for i in reversed(range(1+self.deg(v))):
            acc = x*acc + self.coeff(v, i)
        return acc

    def scalar(self):
        check(all(b == 0 for b in self.c), "unassigned variable")
        return self.c.get(0, 0)

    def exact(self, divisor):
        d = ring(divisor)
        lead = max(d.c)
        rem, result = self, Ring(0)
        while rem:
            b = max(rem.c)
            check(b >= lead and not (b-lead) & HIGH, "nondivisible monomial")
            term = Ring({b-lead: divide(rem.c[b], d.c[lead])})
            result += term
            rem -= term*d
            check(not rem or max(rem.c) < b, "division progress")
        check(result*d == self, "quotient")
        return result

    def mod_monic(self, v, d):
        m = d.deg(v)
        check(d.coeff(v, m) == 1, "nonmonic")
        r = self
        while r.deg(v) >= m:
            i = r.deg(v)
            r -= d*r.coeff(v, i)*Ring({v*(i-m): 1})
        return r


def ring(x):
    return x if type(x) is Ring else Ring(x)


t, n, y, z, u, k = (Ring({v: 1}) for v in (T, N, Y, Z, U, K))
phi = (1+y)*(1+y+t*y**2)
g = y*phi.derivative(Y) - phi
p = (t-24)*t**2 + 3*t + 1
P = z*phi-y
# Clear denominators in the three limits on page 7 of Hagihara v2.
chi = (4*t*u**3 + (t*t-22*t+1)*u**2
       - 2*(11*t*t-11*t+2)*u - (4*t-1)*t*t)
linear = 1+t+3*t*y
other = 1+t-6*t*y


def resultant(a, b, v):
    """Determinant in the integer polynomial ring by column subset expansion."""
    m, d = a.deg(v), b.deg(v)
    states = {0: Ring(1)}
    for h, length, copies in ((a, m, d), (b, d, m)):
        row = [h.coeff(v, j) for j in range(length, -1, -1)]
        for shift in range(copies):
            new = {}
            for mask, total in states.items():
                for j, entry in enumerate(row, shift):
                    if not entry or (mask >> j) & 1:
                        continue
                    target = mask | (1 << j)
                    inversions = (mask >> j).bit_count()
                    term = total*entry
                    new[target] = new.get(target, 0) + (-term if inversions & 1 else term)
            states = new
    return states.get((1 << (m+d))-1, Ring(0))


def disc(a, v):
    d = a.deg(v)
    return ((-1)**comb(d, 2)*resultant(a, a.derivative(v), v)).exact(a.coeff(v, d))


def algebra():
    check(phi.coeff(Y, 0) == 1 and g == 2*t*y**3+(1+t)*y**2-1, "g")
    expanded = (1+t)**3 - 27*t**2*(1+t)*y**2 - 54*t**3*y**3
    check(p-27*t**2*g == expanded == linear**2*other, "L3")
    check(all(a < 0 for a in g.at(T, -1-t).c.values()), "negative cone at t<=-1")
    check(g.at(Y, 0) == -1 and other == (1+t)+6*(-t)*y, "boundary")
    check(disc(phi, Y) == t**2*(1-4*t), "simple roots of phi")
    check(disc(g, Y) == 4*p, "saddle discriminant")
    check(disc(chi, U) == 16*p**3, "characteristic discriminant")
    check(disc(P, Y) == sum(chi.coeff(U, i)*z**(4-i) for i in range(4)), "inverse discriminant")
    check(disc(phi-u*y, Y) == chi, "elimination of the level")
    check(resultant(g, phi-u*y, Y) == -t*chi, "critical values")
    check(P.coeff(Y, 3) == t*z and P.coeff(Y, 0) == z, "finite exceptions")
    homogeneous = sum(chi.coeff(U, j)*phi**j*y**(3-j) for j in range(4))
    cofactor = homogeneous.exact(g)
    check(cofactor.deg(Y) == 6, "critical value quotient")
    check(chi.coeff(U, 0).at(T, -t) == t*t*(1+4*t) and
          chi.coeff(U, 3).at(T, -t) == -4*t, "signs for t<0")
    # For t=-s, compare the real root to d=(s(4s+1)/4)^(1/3).
    B, C = chi.at(T, -t).coeff(U, 2), -chi.at(T, -t).coeff(U, 1)
    D4 = t*(4*t+1)
    test = B**3*D4 - 4*C**3
    check(test.at(T, 1000).scalar() > 0 and test.at(T, 1).scalar() < 0, "dominance crossover")
    check(3*C-4*B == 62*t*t-22*t+8 and 4*62*8 > 22**2 and 27*5 < 4*64,
          "dominance on the paper interval")
    record["algebra"] = dict(L3=True, discriminants=["phi", "g", "chi", "P", "phi-lam*y"],
                             resultant=True, cofactor_terms=len(cofactor.c), chi_signs=True,
                             dominance_difference_at_s1000=test.at(T, 1000).scalar())
    return cofactor


def eval_univariate(poly, x):
    return sum(a*x**j for j, a in enumerate(poly))


def sturm():
    # Positive pseudo-division and primitive parts avoid rational remainders.
    chain = [[p.coeff(T, j).scalar() for j in range(4)]]
    chain.append([j*chain[0][j] for j in range(1, 4)])
    while len(chain[-1]) > 1:
        b, r = chain[-1], chain[-2].copy()
        while len(r) >= len(b):
            c = r[-1] * (1 if b[-1] > 0 else -1)
            r = [abs(b[-1])*a-c*d for a, d in zip(r, [0]*(len(r)-len(b))+b)]
            while r and r[-1] == 0:
                r.pop()
        check(r, "multiple root")
        chain.append([divide(-a, gcd(*r)) for a in r])

    def variation(x):
        values = ([a[-1]*(-1)**(len(a)-1) for a in chain] if x is None else
                  [eval_univariate(a, x) for a in chain])
        signs = [v > 0 for v in values if v]
        return sum(b != c for b, c in zip(signs, signs[1:]))

    def value(x):
        return eval_univariate(chain[0], x)

    check(chain[0][0] == chain[0][-1] == 1 and value(1)*value(-1) != 0, "irreducible cubic")
    check(value(-1) == -27 and value(0) == 1 and
          all(a > 0 for a in p.derivative(T).at(T, -t).c.values()), "monotonicity")
    lo, hi = Fraction(-1), Fraction(0)
    for step in range(64):
        mid = (lo+hi)*Fraction(1, 2)
        if value(mid) < 0:
            lo = mid
        else:
            hi = mid
    check((lo, hi) == (Fraction(-694723988058456011, 2**62),
                       Fraction(-2778895952233824043, 2**64)), "requested bracket")
    beta, quote = Fraction(-200065405507, 2**40), Fraction(-150645, 10**6)
    check(-1 < beta < lo < hi < 0 and value(lo) < 0 < value(hi), "sign bracket and beta")
    check(hi-lo == Fraction(1, 2**64) and 0 < lo-quote < hi-quote < Fraction(1, 10**6),
          "issue approximation")
    counts = [variation(x) for x in (None, -1, beta, lo, hi, 0)]
    check(counts[:4] == [counts[0]]*4 and counts[4:] == [counts[0]-1]*2, "Sturm count")
    record["isolation"] = dict(chain_low_first=chain, variations=counts,
                               points=["-infinity", "-1", str(beta), str(lo), str(hi), "0"],
                               irreducible=True, width=str(hi-lo), quote=str(quote))
    return lo, hi, beta, quote


def series():
    # Direct Lagrange inversion for w_m. Check the implicit equation separately.
    rows, power, w = [], Ring(1), Ring(0)
    for m in range(42):
        if m:
            w += power.coeff(Y, m-1).exact(m)*z**m
        if m <= 40:
            direct = Ring({j: comb(m, j)*comb(2*m-j, m+j) for j in range(m+1)})
            check(direct == power.coeff(Y, m) and direct.deg(T) == m//2, "L1")
            rows.append(direct)
        if m < 41:
            power *= phi
    check(rows[:2] == [1, 2], "initial values")
    F = sum(a*z**m for m, a in enumerate(rows))

    def trunc(poly):
        return Ring({b: a for b, a in poly.c.items() if (b//Z & 255) <= 40})

    def substitute(poly):
        acc = Ring(0)
        for j in reversed(range(1+poly.deg(Y))):
            acc = trunc(acc*w) + poly.coeff(Y, j)
        return acc

    a = substitute(phi)
    check(w == z*a and w.coeff(Z, 1) == 1, "inverse series to 41")
    check(trunc(F*(1-z*substitute(phi.derivative(Y)))) == 1, "L2 Jacobian")
    check(trunc(F*(-substitute(g))) == a, "L2 quotient")
    check(trunc(F*a) == w.derivative(Z), "L2 logarithmic derivative")
    record["series"] = dict(L1_count=41, L2_count=41, w_through=41, quotient_checks=3)
    return rows


def side_claims(bounds):
    lo, hi = bounds[:2]
    def tau(v):
        return Fraction(-1-v, 3*v)

    check(1879385 < 10**6*tau(lo) < 10**6*tau(hi) < 1879386, "endpoint saddle")
    check(15064425142615 < -hi*10**14 < -lo*10**14 < 15064425142616, "alpha digits")
    check(181958 < -bounds[2]*10**6 < 181959, "beta digits")
    # A forward solve can fail even in the paper interval.
    cubic = 4*t**3-75*t**2+6*t+4
    def val(h, x):
        return eval_univariate([h.coeff(T, j).scalar() for j in range(1+h.deg(T))], x)

    check(val(cubic, Fraction(-1, 5)) < 0 < val(cubic, Fraction(-17, 100)) and
          Fraction(-17, 100) < lo, "leading coefficient zero")
    for s in (Fraction(1, 2), Fraction(151, 1000)):
        level = [val(chi.coeff(U, j), -s) for j in range(4)]
        a, b = Fraction(0), Fraction(1)
        check(eval_univariate(level, b) < 0, "positive real root upper bound")
        for _ in range(120):
            mid = (a+b)*Fraction(1, 2)
            if eval_univariate(level, mid) > 0:
                a = mid
            else:
                b = mid
        D = s*(4*s+1)*Fraction(1, 4)
        if s == Fraction(1, 2):
            check(26725*b < 1000 < 26735*a and
                  315875**2*D < a*10**12 < b*10**12 < 315885**2*D, "radius decimals")
        else:
            total = Fraction(level[2], 4*s)
            check(total > b, "angle quadrant")
            # tan^2(theta) from Vieta, using intervals for lambda_0.
            lower = Fraction(4*D, b*(total-a)**2)-1
            upper = Fraction(4*D, a*(total-b)**2)-1
            check(26283755**2 < lower*10**24 < upper*10**24 < 26283756**2, "tangent")
            # atan(x) is between x-x^3/3 and x. Bound pi by Machin's identity.
            def partial(q, count):
                return sum(Fraction((-1)**i, (2*i+1)*q**(2*i+1)) for i in range(count))
            pi_min = 16*partial(5, 8)-4*partial(239, 9)
            pi_max = 16*partial(5, 9)-4*partial(239, 8)
            l, h = Fraction(26283755, 10**12), Fraction(26283756, 10**12)
            check(8365*pi_max < 10**9*(l-l**3*Fraction(1, 3)) and
                  10**9*h < 8375*pi_min, "argument size")
    record["side_claims"] = dict(tau_micro_units=[1879385, 1879386],
                                 a3_zero_at_n0_between=["-1/5", "-17/100"],
                                 radius_and_angle_rounding=True, alpha_and_beta_digits=True)


def solve(matrix):
    """Fraction-free elimination on an augmented integer matrix."""
    d = len(matrix)
    old = 1
    for i in range(d):
        h = next(j for j in range(i, d) if matrix[j][i])
        matrix[i], matrix[h] = matrix[h], matrix[i]
        row = matrix[i]
        for j in range(i+1, d):
            v = matrix[j]
            for q in range(i+1, d+1):
                v[q] = divide(row[i]*v[q]-v[i]*row[q], old)
        old = row[i]
    answers = [0]*d
    for j in reversed(range(d)):
        r = matrix[j]
        answers[j] = divide(r[d]-sum(r[i]*answers[i] for i in range(j+1, d)), r[j])
    return answers


def guess(rows):
    """Find the normalized recurrence by interpolation. No reliance on guessing
    for correctness. Both certificates below are global polynomial identities.
    """
    lead = [2*p*chi.coeff(U, j) for j in range(4)]
    samples = []
    for s in range(1, 10):
        vals = [a.at(T, s).scalar() for a in rows[:15]]
        top = [a.at(T, s).scalar() for a in lead]
        mat = []
        for m in range(12):
            target = -m**3*sum(vals[m+j]*top[j] for j in range(4))
            mat.append([vals[m+j]*m**i for j in range(4) for i in range(3)] + [target])
        samples.append(solve(mat))
    coeffs = []
    for data in zip(*samples):
        result, basis = Ring(0), Ring(1)
        for i in range(len(data)):
            result += basis*divide(data[0], factorial(i))
            basis *= t-(i+1)
            data = [b-a for a, b in zip(data, data[1:])]
        coeffs.append(result)
    A = [a*n**3 + sum(n**i*coeffs[3*j+i] for i in range(3)) for j, a in enumerate(lead)]
    for m in range(len(rows)-3):
        check(sum(a.at(N, m)*rows[m+j] for j, a in enumerate(A)) == 0, "shift sanity")
    check(all(a.coeff(N, 3) == lead[j] for j, a in enumerate(A)), "normalization")
    check(A[0] == -t**2*(n+1)*(n+2)*(4*t-1)*(2*n*p+6*t**3-123*t**2+12*t+6), "a0")
    check(A[3] == 2*t*(n+3)*(2*n+5)*(2*n*p+4*t**3-75*t**2+6*t+4), "a3")
    # Check the full normalized recurrence at alpha against the external PDF, Appendix B.
    den = (n+3)*(2*n+5)
    page23 = [
        (t*(4*t-1)*(n+1)*(n+2), 2*den),
        ((2*t**2-59*t+17)*(-543*n+26*t**2-632*t-911)*(n+2), 543*den),
        ((t**2-25*t+25)*(333*n**2-(24*t**2-384*t-1557)*n-52*t**2+832*t+1838), 666*den)]
    for j, (a, b) in enumerate(page23):
        check((a*A[3]+b*A[j]).mod_monic(T, p) == 0, "Appendix B")
    check(all(a.mod_monic(T, p).deg(N) == 2 for a in A), "degree at alpha")
    for j in range(3):
        check((A[j].coeff(N, 2)*4*t-A[3].coeff(N, 2)*chi.coeff(U, j)).mod_monic(T, p) == 0,
              "specialized limits")
    return A


def differential(A):
    target = sum(a*phi**j*y**(3-j) for j, a in enumerate(A))

    def operator(q):
        return y*(phi*q.derivative(Y)+(n+1)*phi.derivative(Y)*q)-(n+3)*phi*q

    q = Ring(0)
    for i in range(7):
        q += y**i*(target-operator(q)).coeff(Y, i).exact(i-n-3)
    check(target == operator(q), "Laurent telescoper")
    return [q.coeff(Y, i) for i in range(7)]


def rise(a, length):
    return prod(a+i for i in range(length))


def discrete(A):
    # T(n+j,k) divided by a single common factorial term B(n,k).
    starts = [n+1-k, n+1+k, n+1-2*k]
    H = Ring(0)
    for j, a in enumerate(A):
        H += a*rise(n+1, j)*rise(2*n-k+1, 2*j)*prod(rise(s+j, 3-j) for s in starts)
    forward = t*(n+3-k)*(n+3-2*k)*(n+2-2*k)
    back = k*(2*n-k+1)*(n+3+k)

    def delta(x):
        return forward*x.at(K, k+1)-back*x

    x = Ring(0)
    for j in reversed(range(H.deg(K)-2)):
        x += k**j*(H-delta(x)).coeff(K, j+3).exact(1-4*t)
    check(delta(x) == H, "finite difference telescoper")
    D = prod(rise(s, 3) for s in starts)
    # Write n=2k+r. All coefficients nonnegative with a positive constant.
    cone = D.at(N, 2*k+n)
    check(cone.c[0] > 0 and min(cone.c.values()) > 0, "interior denominator")
    check(back.at(K, 0) == 0, "lower boundary")
    for parity in (0, 1):
        check(forward.at(N, 2*n+parity).at(K, n+1+parity) == 0, "extended upper boundary")
        check(D.at(N, 2*n+parity).at(K, n+1) == 0, "moving endpoint requires extension")
    # Check the factorial continuation directly, also at n=0, where B(0,1)
    # itself has a negative numerator factorial. G is defined by the cancelled form.
    events = 0
    for m in range(41):
        last = (m+3)//2
        prev = Ring(0)
        specialized = x.at(N, m)
        for i in range(last+1):
            h = i+1
            if i == last:
                nxt = Ring(0)
            else:
                num = factorial(m)*factorial(2*m-h+1)
                den = factorial(h-1)*factorial(m+3-h)*factorial(m+2+h)*factorial(m+3-2*h)
                nxt = (num*t**h*specialized.at(K, h)).exact(den)
            lhs = sum(a.at(N, m)*t**i*comb(m+j, i)*comb(2*(m+j)-i, m+j+i)
                      for j, a in enumerate(A) if m+j >= 2*i)
            check(lhs == nxt-prev, "extended summand")
            prev = nxt
            events += 1
    return dict(X_degree=x.deg(K), X_terms=len(x.c), exact_polynomial_identity=True,
                interior_positive=True, both_parities=True, extended_summands=events)


def direct_scaled(m, r, b):
    """Binary splitting of the terminating sum, scaled by b^floor(m/2).
    Return product numerator, denominator and sum numerator with each block.
    The last ratio is a sentinel, excluded from every partial product.
    """
    stop = m//2

    def block(i, j):
        if j == i+1:
            if i == stop:
                return 0, 1, 1
            v = m-2*i
            d = b*(2*m-i)*(m+1+i)*(i+1)
            return r*(m-i)*v*(v-1), d, d
        c = (i+j)//2
        a, d, h = block(i, c)
        e, f, l = block(c, j)
        return a*e, d*f, h*f+a*l

    _, d, h = block(0, stop+1)
    return divide(comb(2*m, m)*h*b**stop, d)


def first_below(A, s, index):
    # E_m=b^floor(m/2) f(m,r/b). Step cubic coefficients with forward differences.
    r, b = s.numerator, s.denominator
    vectors = []
    for a in A:
        vals = [sum(v*r**(e % 256)*b**(6-e % 256)*m**(e//256)
                    for e, v in a.c.items()) for m in range(4)]
        table = []
        while vals:
            table.append(vals[0])
            vals = [h-l for l, h in zip(vals, vals[1:])]
        vectors.append(table)
    x, y0, z0 = (direct_scaled(i, r, b) for i in range(3))
    check(min(x, y0, z0) > 0, "initial positivity")
    for m in range(index-2):
        a, c, d, e = (v[0] for v in vectors)
        check(e != 0, "singular shift")
        v0 = -(x*(a*b**(1+(m & 1)))+y0*(c*b)+z0*(d*b**(m & 1)))
        x, y0, z0 = y0, z0, divide(v0, e)
        if z0 <= 0:
            check(m+3 == index and z0 < 0, "earlier nonpositive term")
        for v in vectors:
            v[0] += v[1]
            v[1] += v[2]
            v[2] += v[3]
    check(z0 < 0 and z0 == direct_scaled(index, r, b), "negative terminal value")
    return Fraction(z0, b**(index//2))


def decimal_integer(a):
    # Independent of interpreter decimal-string limits.
    chunks = []
    while a >= 10**600:
        a, rem = divmod(a, 10**600)
        chunks.append(str(rem).zfill(600))
    return str(a) + "".join(reversed(chunks))


def ratio_string(a):
    return ("-" if a < 0 else "")+decimal_integer(abs(a.numerator))+"/"+decimal_integer(a.denominator)


def witnesses(A, lo, beta):
    # Test points specified in the report and issue. No values from the certificate.
    core = [(-1, 2, 8), (-4, 25, 682), (-17, 100, 237), (-33, 200, 365),
            (-31, 200, 2114), (-153, 1000, 5290)]
    extra = [(-1, 4, 27), (-1, 5, 65), (-1, 6, 311), (-19, 125, 12103), (-151, 1000, 90115)]
    results, certificate = [], []
    check([direct_scaled(i, -1, 2) for i in range(9)] ==
          [1, 2, 10, 25, 118, 248, 802, 275, -10954], "issue integers")
    for r, b, m in core+extra:
        s = Fraction(r, b)
        check(-1 < s < lo, "witness interval")
        value = first_below(A, s, m)
        if m == 8:
            check(value == Fraction(-5477, 8), "first issue value")
        text = ratio_string(value)
        scaled = value*b**(m//2)
        check(scaled.denominator == 1, "scaled value")
        signed = "-"+decimal_integer(-scaled.numerator)
        davis = {311: (287, "42de60d210170a48"), 682: (849, "bdbc6455607ff395"),
                 12103: (19400, "4541351882f3b879"), 90115: (185234, "8dbd9d804530fb14")}
        if m in davis:
            check((len(signed)-1, digest(signed.encode("ascii"))[:16]) == davis[m], "Davis value")
        in_cert = (r, b, m) in core
        if in_cert:
            certificate.append(dict(t=str(s), n_first_negative=m, f_value=text))
        results.append(dict(t=str(s), first_negative=m, positive_prefix_count=m,
                            scaled_sha256=digest(signed.encode("ascii")), scaled_digits=len(signed)-1,
                            gap=beta < s, certificate=in_cert, negative=True,
                            direct_matches_recurrence=True, rational_sha256=digest(text.encode("ascii")),
                            numerator_bits=value.numerator.bit_length(), denominator_bits=value.denominator.bit_length()))
    record["witnesses"] = results
    record["positive_prefix_total"] = sum(w["first_negative"] for w in results)
    return certificate


def wire(a, *axis):
    # Serialization only, after the mathematical checks are complete.
    columns = [v for _, v in axis]
    terms = []
    for b, v in a.c.items():
        powers = [b//i & 255 for i in columns]
        check(sum(e*i for e, i in zip(powers, columns)) == b, "serialization variables")
        terms.append([powers, str(v)])
    return dict(vars=[name for name, _ in axis], terms=sorted(terms))


def compare(A, Q, cofactor, bounds, wits):
    lo, hi, beta, quote = bounds
    yt, tt, nt, wt = ("y", Y), ("t", T), ("n", N), ("w", Y)
    generated = dict(schema="hagihara-ex37-pringsheim-v1", sanity_N=36,
                     phi=wire(phi, yt, tt), g=wire(g, yt, tt), p=wire(p, tt),
                     L=wire(linear, wt, tt), M=wire(other, wt, tt),
                     Pw=wire(P, ("z", Z), wt, tt), chi=wire(chi, ("lam", U), tt),
                     resultant_cofactor=wire(cofactor, yt, tt),
                     recurrence=[wire(a, nt, tt) for a in A],
                     telescoper_Q=[wire(q, nt, tt) for q in Q],
                     alpha_bracket=[str(lo), str(hi)], beta_issue=str(beta),
                     hagihara_alpha_decimal_6=str(quote), witnesses=wits)
    expected = (json.dumps(generated, sort_keys=True, separators=(",", ":"))+"\n").encode("ascii")
    check(expected == read_bytes("cert/hagihara_certificate.json"), "certificate byte comparison")
    record["regeneration"] = dict(bytes=len(expected), sha256=digest(expected), equal=True,
                                  polynomial_count=8+len(A)+len(Q), witness_count=len(wits))


def main():
    integrity()
    cofactor = algebra()
    bounds = sturm()
    side_claims(bounds)
    rows = series()
    A = guess(rows)
    Q = differential(A)
    record["recurrence"] = dict(sample_systems=9, global_residue_identity=True, appendix_B=True,
                                recurrences_in_Zt=38, differential_degree=len(Q)-1,
                                coefficient_terms=[len(a.c) for a in A], discrete=discrete(A))
    wits = witnesses(A, bounds[0], bounds[2])
    compare(A, Q, cofactor, bounds, wits)
    record["status"] = "PASS"
    print(json.dumps(record, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
