"""Exact certificates for diagonal damping, shear thresholds and dwell windows."""

from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial


class Checks:
    def __init__(self):
        self.total = 0
        self.nulls = 0

    def __call__(self, condition, label, *, null=False):
        if condition is not True:
            raise ArithmeticError(label)
        self.total += 1
        self.nulls += int(null)


check = Checks()


def transpose(a):
    return list(zip(*a))


def mul(a, b):
    return [[sum(x * y for x, y in zip(row, col)) for col in transpose(b)] for row in a]


def diag(*d):
    return [[v if i == j else 0 for j in range(len(d))] for i, v in enumerate(d)]


def defect(m, bound=1):
    g = mul(transpose(m), m)
    return [[(bound if i == j else 0) - v for j, v in enumerate(row)] for i, row in enumerate(g)]


def det(a):
    if len(a) == 1:
        return a[0][0]
    if len(a) == 2:
        return a[0][0] * a[1][1] - a[1][0] * a[0][1]
    x, y, z = a
    return sum(x[i] * (y[j] * z[k] - y[k] * z[j])
               for i, j, k in ((0, 1, 2), (1, 2, 0), (2, 0, 1)))


def psd(a):
    return all(det([[a[i][j] for j in idx] for i in idx]) >= 0
               for n in range(1, len(a) + 1) for idx in combinations(range(len(a)), n))


def shear(r, t, s):
    return [[r, s * (r - t)], [0, t]]


def corners():
    # Build the product independently of the trace and slack formulas.
    grid = (F(0), F(1, 3), F(1, 2), F(1))
    for a, b, c, d in product(range(-2, 3), repeat=4):
        delta = a * d - b * c
        if not delta:
            continue
        u = [[a, b], [c, d]]
        inv = [[F(d, delta), F(-b, delta)], [F(-c, delta), F(a, delta)]]
        h = F(a * d, delta)
        c1 = F(a*a * (c*c + d*d), delta**2)
        c2 = F(d*d * (a*a + b*b), delta**2)
        k, radius = max(1, c1, c2), max(1, abs(h))
        for r, t in product(grid, repeat=2):
            damping = diag(r, t)
            m = mul(mul(inv, mul(damping, u)), damping)
            g = defect(m, k)
            rt = r*t
            tr = m[0][0] + m[1][1]
            check(det(m) == rt**2 and tr == 2*rt + h*(r-t)**2, "trace and determinant")
            slack = (k-c1)*r*r + 2*(k-h)*rt + (k-c2)*t*t
            lower = (k-rt**2)**2 - k*k*(r*r-t*t)**2
            check(lower >= 0 and slack >= 0 and det(g) == lower + k*(r-t)**2*slack,
                  "norm factorization")
            check(psd(g), "scaled Gram bound")
            check(radius * abs(tr) <= radius**2 + rt**2, "scaled spectral bound")
            if r == t:
                check(m == diag(rt, rt), "isotropic damping", null=True)
            elif {r, t} == {0, 1}:
                value = c1 if r else c2
                check(det(g) == k*(k-value) and tr == h, "corner values")
    for h, t in ((F(2), F(1, 2)), (F(-2), F(1, 10))):
        check(abs(2*t + h*(1-t)**2) > 1 + t*t, "both spectral violations", null=True)
    m = mul(shear(1, F(1, 2), 1), diag(1, F(1, 2)))
    check(det(defect(m)) < 0 and det(m) == F(1, 4), "spectral safety misses gain", null=True)


# Truncated Taylor series in nu, in ascending powers.
def times(*series):
    n = len(series[0])
    out = [F(1)] + [F(0)]*(n-1)
    for v in series:
        out = [sum(out[i] * v[j-i] for i in range(j+1)) for j in range(n)]
    return out


def wick():
    r, t, s = F(3, 5), F(5, 13), F(24, 7)
    one = (1-r*r)*(1-t*t)/(r-t)**2
    two = (1-r**4)*(1-t**4)/(t*(r-t))**2
    check(one == s*s and two == F(3799296, 30625), "absolute shear thresholds")
    check(two == one*(1+r*r)*(1+t*t)/t**2, "second pass multiplier")
    g = defect(shear(r, t, s))
    check(det(g) == 0 and psd(g), "exact boundary")
    check(det(defect(shear(r, t, 2*s))) == F(-6912, 4225), "wrong prefactor", null=True)
    check(shear(r, r, 2*s) == diag(r, r), "identical rates", null=True)
    phases = ((r, F(4, 5)), (t, F(12, 13)))
    check(all(x*x+y*y == 1 for x, y in phases), "unit phases")
    for phase in phases:
        gap = sum((x-y)**2 for x, y in zip(phases[0], phase))
        check((1+s*s*gap > 1) == (phase != phases[0]), "phase gain", null=(gap == 0))
    n = 14
    bern = [F(1)]
    for j in range(1, n+1):
        bern.append(-sum(comb(j+1, i)*bern[i] for i in range(j))/(j+1))

    def exp(a):
        return [F(a**i, factorial(i)) for i in range(n+1)]

    def sinhc(a):
        return [F(a**i, factorial(i+1)) if i % 2 == 0 else F(0) for i in range(n+1)]

    def kernel(a):
        return [F((1-i)*bern[i]*(2*a)**i, factorial(i)) if i % 2 == 0 else F(0)
                for i in range(n+1)]

    check(times(kernel(1), sinhc(1), sinhc(1)) == [1]+[0]*n, "Bernoulli inversion")
    for a, b in ((1, 2), (2, 5), (9, 1), (1, 9), (F(3, 2), F(2, 3))):
        d = b-a
        c = F(d, 2)
        diff = [u-v for u, v in zip(exp(-a), exp(-b))]
        for j in (1, 2):
            shift = (j-1)*d
            scale = F(4*j*j*a*b, d*d)
            even = times(sinhc(j*a), sinhc(j*b), kernel(c))
            series = times(even, exp(shift))
            # Check the absolute scale against the unnormalized determinant.
            left = times(diff, diff, exp(-2*(j-1)*b), series)
            factors = [[int(i == 0)-v for i, v in enumerate(exp(-2*j*x))] for x in (a, b)]
            right = times(*factors)
            check([scale*v for v in left] == right, "absolute determinant series")
            e2 = F(j*j*(a*a+b*b), 6) - F(d*d, 12)
            check(series[1] == shift and series[2] == e2 + F(shift**2, 2)
                  and series[3] == shift*e2 + F(shift**3, 6), "linear to cubic terms")
            if j == 1:
                check(not any(series[1::2]), "single pass parity", null=True)
                check(series[4] == F(-a**4+8*a**3*b+18*a*a*b*b+8*a*b**3-b**4, 720),
                      "normalized quartic")
            else:
                check(series[1] != 0 and times(series, exp(-shift)) == even, "odd correction")
                check(times(series, exp(-2*d)) == [(-1)**i*v for i, v in enumerate(series)],
                      "rate reversal")


def dwell():
    v, s = F(99, 100), F(4, 3)
    q, p = s*s, F(1, 2)
    for k in range(1, 31):
        r, t = v**(9*k), v**k
        z, w = r/t, t**4
        m = mul(shear(r, t, s), diag(r, t))
        margin = (1-r**4)*(1-t**4)-q*t*t*(r-t)**2
        check(det(defect(m)) == margin and z == w*w, "dwell margin")
        check(margin < 0 if 4 <= k <= 17 else margin > 0, "integer band")
        rev = mul(shear(t, r, s), diag(t, r))
        check(det(defect(rev)) > 0, "opposite ordering", null=True)
        # H = w(1+w)^2 / sum(w^i for i=0..8), where w=sqrt(z).
        den = sum(w**i for i in range(9))
        slope = (1+3*w)*den - (1+w)*sum(i*w**i for i in range(9))
        check(slope > 0 if k >= 10 else slope < 0, "score maximum bracket")
        big_w = (1+z)*(1+z*z)+q
        c = ((1+z)**2+q)*((1+z*z)**2+q*(1-z)**2)
        tr = 1+z**4+q*(1-z)**2
        check(tr*tr-4*z**4 == (1-z)**2*c and
              z*(4*z**3-2*q*(1-z))-2*tr == -2*(1-z)*big_w, "norm derivative")
        sextic = (p+2)**2*c - 4*big_w**2
        if k in (11, 12):
            check(sextic < 0 if k == 11 else sextic > 0, "norm peak bracket")
    for z in (F(11, 20), F(4, 7)):
        value = 1-z*z-2*z**3-3*z**4
        check(value > 0 if z == F(11, 20) else value < 0, "p=1 quartic bracket")
    r, t = v**180, v**20
    check(det(defect(mul(shear(r, t, s), diag(r, t)))) > 0, "coarse dwell", null=True)
    # Tune the squared shear to put a contact at the end of a safe prefix.
    def score(k):
        r, t = v**(9*k), v**k
        return t*t*(r-t)**2 / ((1-r**4)*(1-t**4))

    contact = 1/score(2)
    check(contact*score(1) < 1 == contact*score(2) < contact*score(3),
          "a safe prefix need not be strict", null=True)


def retrace3(d, u, v, w):
    upper = [[1, u, w], [0, 1, v], [0, 0, 1]]
    inv = [[1, -u, u*v-w], [0, 1, -v], [0, 0, 1]]
    return mul(inv, mul(diag(*d), upper))


def three(d, u, v, w):
    return mul(retrace3(d, u, v, w), diag(*d))


def box3():
    # Bits 4, 2, 1 represent the first, middle, last coordinate.
    masks = {i: tuple(int(bool(i & bit)) for bit in (4, 2, 1)) for i in range(8)}
    for s in (F(0), F(-1), F(1, 4), F(7, 3), F(5)):
        q = s*s
        r = [retrace3(masks[i], s, s, q/2) for i in range(8)]
        m = mul(r[5], diag(*masks[5]))
        gram = mul(transpose(m), m)
        check(gram == [[1, 0, q], [0, 0, 0], [q, 0, 1+q+q*q]], "extreme mask")
        for i in (0, 1, 3, 4, 6, 7):
            check(psd(defect(r[i], 1+q+q*q/4)), "ordinary mask")
        pairs = {(7, 2): 1+q/2+q*q/4, (3, 2): (1+q)*(1+q/4),
                 (6, 2): 1+q/4, (5, 4): 1+q*q/16, (5, 1): 1+q+9*q*q/16}
        for i, j in product(range(8), repeat=2):
            if i & j != j or j == 0 or (i not in (2, 5) and j not in (2, 5)):
                continue
            a = mul(r[i], diag(*masks[j]))
            b = mul(r[j], diag(*masks[i]))
            block = [[F(x+y, 2) for x, y in zip(row, col)] for row, col in zip(a, b)]
            if (i, j) == (7, 5):
                check(block == [[1, s/2, q/2], [0, 0, -s/2], [0, 0, 1]], "mixed block")
            elif i == j == 5:
                check(block == m, "extremizing block")
            else:
                expected = 1+q if i == j == 2 else pairs[i, j]
                check(sum(x*x for row in block for x in row) == expected, "mixed Frobenius norm")
    for d in masks.values():
        g = defect(three(d, 1, F(1, 2), 0), 2)
        check(psd(g) and (d != (0, 1, 1) or det(g) == 0), "all triangular vertices")
    m = three((F(1, 100), 1, F(1, 2)), 1, F(1, 2), 0)
    image = mul(m, [[0], [8], [1]])
    check(sum(x*x for x, in image)-130 == F(16003, 20000), "vertex rule fails", null=True)


def cascade():
    for d in ((F(1, 4), F(1, 2), F(47, 64)), (F(1, 3), F(1, 2), F(2, 3)),
              (F(3, 5), F(3, 5), F(3, 5)), (F(2, 3), F(3, 5), F(1, 4))):
        x, y, z = d
        h, k, last = (1-v**4 for v in d)
        for u, v, w in ((1, 1, F(1, 2)), (4, 5, 7), (0, 0, 0), (-1, 2, F(-3, 4))):
            a, b, c = u*y*(x-y), v*z*(y-z), z*(w*(x-z)-u*v*(y-z))
            j = k*c + y*y*a*b
            if z == F(47, 64) and u == v == 1:
                check(j == 0 and a*b != 0, "sharp cancellation", null=True)
            for s in (F(0), F(-1), F(1, 3), F(7, 3), F(5)):
                q = s*s
                m = three(d, s*u, s*v, q*w)
                check(m == [[x*x, s*a, q*c], [0, y*y, s*b], [0, 0, z*z]], "cascade entries")
                g = defect(m)
                left, right = h*k-q*a*a, k*last-q*b*b
                gap = left*right - q*q*j*j
                check(k*det(g) == gap and psd(g) == (min(left, right, gap) >= 0),
                      "two by two Schur test", null=(x == y == z))
    # Symmetric square, storing the base off-diagonal times sqrt(2).
    for u, v, s in product((F(1, 5), F(2, 3), F(1)), repeat=3):
        a, b, c = u*u, s*(u-v)*v, v*v
        m = three((a, u*v, c), s, s, s*s/2)
        check(m == [[a*a, a*b, b*b/2], [0, a*c, b*c], [0, 0, c*c]],
              "symmetric square", null=(u == v))
    a, b, c = 64, 81, 98
    s2, s3 = F(288, 17), F(224, 17)
    check(s2*s2 == F(16*a*b, (b-a)**2) and s3*s3 == F(32*a*c, (c-a)**2)
          and s3/s2 == F(7, 9), "continuous threshold ratio")
    x2, z = F(9, 22), F(2, 3)
    ratio_sq = 2*z*z*(1-x2)/((1-x2*z*z)*(1+z*z))
    check(0 < x2 < z*z < 1 and ratio_sq == F(2, 3)**2, "descending threshold ratio")
    check(4*z**4 < 1 and z*z*F(3, 2)**2 == 1
          and 4*z*z/((1+x2)*(1+z*z)) == F(352, 403) < 1, "first dwell dominates")
    r, t = F(7, 176), F(5, 11)
    q2 = (1-r**4)*(1-t**4)/(t*(r-t))**2
    q3 = F(1037, 121)
    check(q2 == F(1577277, 58564) == q3*(1+q3/4) and q3/q2 == F(22, 39)**2
          and (1-t**8)**2/t**8 > q2, "integer dwell threshold ratio")


def interpolate(values):
    """Power coefficients from values at 0, 1, ..., n via forward differences."""
    out = [F(0)]*len(values)
    basis = [F(1)]
    for j in range(len(values)):
        for i, coeff in enumerate(basis):
            out[i] += values[0]*coeff
        values = [b-a for a, b in zip(values, values[1:])]
        basis = [(b-j*a)/(j+1) for a, b in zip(basis+[0], [0]+basis)]
    return out


def sign(v):
    return "+" if v > 0 else "-" if v < 0 else "0"


def bands():
    # A bound on the degree comes from minors of the two diagonal factors.
    cases = [
        ((11, 4, 1), (F(7, 3), F(7, 3), F(49, 18)), F(32, 33),
         "+"*41 + "-"*9 + "+"*8 + "-"*3 + "+" + "000", 8, 13),
        ((5, 2, 1), (4, 5, 7), F(24, 25),
         "+"*13 + "-"*11 + "+"*3 + "-"*2 + "+" + "000", 5, 21),
    ]
    for rates, params, base, pattern, start, end in cases:
        def g(z):
            return defect(three(tuple(z**a for a in rates), *params))

        n = 4*sum(rates)
        p = interpolate([det(g(z)) for z in range(n+1)])
        check(p[0] == 1 and p[n] == -1, "determinant endpoints in coefficient list")
        # Clear the denominator after z = h/(1+h).
        coeffs = [sum(p[i]*comb(n-i, j-i) for i in range(j+1)) for j in range(n+1)]
        signs = "".join(map(sign, coeffs))
        check(signs == pattern, f"transformed signs for {rates}: {signs}")
        nz = signs.replace("0", "")
        check(sum(x != y for x, y in zip(nz, nz[1:])) == 4, "four variations")
        for k in range(1, end+3):
            z = base**k
            matrix = g(z)
            value = F(0)
            for coeff in reversed(p):
                value = value*z + coeff
            check(value == det(matrix), "polynomial replay")
            minor = det([row[:2] for row in matrix[:2]])
            if k in (1, 2, 3, start-1, start, end, end+1):
                check(minor < 0 if k == 2 and start == 5 else minor > 0, "second minor signs")
            if k == 2 or start <= k <= end:
                check(value < 0, "strict gain in separated bands")
            else:
                check(matrix[0][0] > 0 and minor > 0 and value > 0, "strict gaps and tail", null=True)


def alternating():
    r, t, s = F(13, 15), F(5, 12), F(4, 3)
    m = shear(r, t, s)
    g = mul(transpose(m), m)
    check(mul(g, [[16], [13]]) == [[F(169, 9)], [F(2197, 144)]]
          and det(g) == F(169, 1296), "alternating retraces")
    loss = (1-r**4)*(1-t**4)
    paired = loss/(r*t*(r-t)**2)
    ordered = loss/(t*t*(r-t)**2)
    reversed_order = loss/(r*r*(r-t)**2)
    check(paired**2 == ordered*reversed_order and ordered > paired > reversed_order,
          "alternating threshold removes the odd factor")
    for d in ((F(1),)*3, (F(4, 9), F(9, 16), F(1, 4))):
        u = [[1, s, s*s/2], [0, 1, s], [0, 0, 1]]
        inv = [[1, -s, s*s/2], [0, 1, -s], [0, 0, 1]]
        damping = diag(*d)
        root = diag(1, 1, 1) if d[0] == 1 else diag(F(2, 3), F(3, 4), F(1, 2))
        a = mul(inv, mul(damping, u))
        b = mul(transpose(u), mul(damping, transpose(inv)))
        check(b == [list(row) for row in transpose(a)], "transpose identity")
        pair = mul(mul(b, damping), mul(a, damping))
        mid = mul(root, mul(a, root))
        check(mul(root, pair) == mul(mul(transpose(mid), mid), root), "two-pass pair")
        if d[0] == 1:
            check(pair == diag(1, 1, 1), "zero damping", null=True)


def main():
    for group in (corners, wick, dwell, box3, cascade, bands, alternating):
        before = check.total
        group()
        print(f"PASS {group.__name__} checks={check.total-before}")
    print(f"TOTAL_CHECKS={check.total} MATCHED_NULLS={check.nulls} FAILURES=0")


if __name__ == "__main__":
    main()
