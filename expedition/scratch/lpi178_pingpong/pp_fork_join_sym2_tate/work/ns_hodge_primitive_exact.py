"""Exact checks for graph lattices, primitive projections and local traces."""
from fractions import Fraction as Q
from math import comb, gcd, isqrt
from itertools import product


def check(ok, *context):
    if not ok:
        raise ArithmeticError(context)


def det(rows):
    if not rows:
        return 1
    return sum((-1)**j * a * det([r[:j] + r[j+1:] for r in rows[1:]])
               for j, a in enumerate(rows[0]) if a)


def dot(g, x, y):
    return sum(x[i]*g[i][j]*y[j] for i in range(len(g)) for j in range(len(g)))


def gram(g, cols):
    return [[dot(g, x, y) for y in cols] for x in cols]


def add(x, y, k=1):
    return tuple(a+k*b for a, b in zip(x, y, strict=True))


def primitive(g, h, x):
    return add(x, h, -Q(dot(g, h, x), dot(g, h, h)))


G3 = [[0, 1, 1], [1, 0, 1], [1, 1, 0]]
H = [(1, 1, 0), (1, 1, 1)]


def graph_gram(d, t):
    pair = [1, d, 1+d-t]
    return [row+[m] for row, m in zip(G3, pair)] + [pair+[0]]


def test_kernel(g, h, cols, target, index):
    check(all(dot(g, h, x) == 0 for x in cols), "orthogonality", g, h)
    check(abs(det([h]+cols)) == index, "index", g, h)
    ng = [[-x for x in row] for row in gram(g, cols)]
    check(ng == target, "primitive Gram", ng, target)
    check(all(det([row[:i] for row in ng[:i]]) > 0 for i in range(1, len(g))),
          "leading minors", ng)
    check(dot(g, h, h)*det(ng) == index**2*abs(det(g)), "discriminant")
    # Exhaust a box in the original coordinates, including nonprimitive inputs.
    for v in product(range(-2, 3), repeat=len(g)):
        if dot(g, h, v):
            continue
        n = -dot(g, v, v)
        check(n >= 2 if any(v) else n == 0, "positivity", v)
        for k in (-3, 0, 2):
            kv = tuple(k*x for x in v)
            check(-dot(g, kv, kv) == k*k*n and (any(kv) == bool(k and any(v))),
                  "scaling", v, k)
        a, b, z = v[0]+v[2], v[1]+v[2], v[2]
        t = d = w = 0
        if len(g) == 4:
            w, d = v[3], g[1][3]
            t = 1+d-g[2][3]
            a, b = a+d*w, b+w
        D = 4*d-t*t
        check(2*n == -4*a*b+(2*z+t*w)**2+D*w*w, "completion", v)
        coords = [a, z] if h[2] == 0 else [a, b]
        if len(g) == 4:
            step = cols[-1][-1]
            check(w % step == 0, "saturation", v)
            coords.append(w//step)
        rec = (0,)*len(g)
        for c, col in zip(coords, cols, strict=True):
            rec = add(rec, col, c)
        check(rec == v, "basis", v, h)


def lattices():
    check(det(G3) == 2, "base")
    A = (1, -1, 0)
    U = (-1, -1, 1)
    B = (0, -1, 1)
    C = (-1, 0, 1)
    test_kernel(G3, H[0], [A, U], [[2, 0], [0, 2]], 2)
    test_kernel(G3, H[1], [B, C], [[2, 1], [1, 2]], 3)
    count = 0
    for d in range(26):
        for t in range(-isqrt(4*d), isqrt(4*d)+1):
            g = graph_gram(d, t)
            D = 4*d-t*t
            check(det(g) == -D, "graph determinant", d, t)
            e = (0, 0, 0, 1)
            u = U+(0,)
            W = (-d, -1, 0, 1)
            R = add(W, u, -Q(t, 2))
            check(all(dot(g, R, x) == 0 for x in [(1, 0, 0, 0), (0, 1, 0, 0), u])
                  and -dot(g, R, R) == Q(D, 2), "new line", d, t)
            for i, h3 in enumerate(H):
                h = h3+(0,)
                p = primitive(g, h, e)
                old = primitive(g, h, add(e, R, -1))
                m = (1+d, 2+2*d-t)[i]
                check(p == add(old, R) and dot(g, old, R) == dot(g, p, h) == 0
                      and -dot(g, p, p) == Q(m*m, (2, 6)[i])
                      and -dot(g, p, p) == -dot(g, old, old)+Q(D, 2), "projection")
            if D == 0:
                r = t//2
                check(2*r == t and r*r == d and all(dot(g, R, x) == 0
                      for x in product(range(2), repeat=4)), "scalar", r)
                continue
            count += 1
            l = 2//gcd(2, t)
            L = tuple(int(l*x) for x in R)
            check(all(l*x == y for x, y in zip(R, L)), "integrality")
            test_kernel(g, H[0]+(0,), [A+(0,), u, W],
                        [[2, 0, 0], [0, 2, t], [0, t, 2*d]], 2)
            test_kernel(g, H[1]+(0,), [B+(0,), C+(0,), L],
                        [[2, 1, 0], [1, 2, 0], [0, 0, l*l*D//2]], 3*l)
    print("lattices: base and", count, "positive-discriminant pairs; scalar boundary checked")


def costs_and_spectra():
    for h, u, k, z, v in product((Q(1, 3), Q(2)), (Q(2, 5), Q(3)),
                                  (1, 4), range(-3, 4), range(-3, 4)):
        for y in (z, -h*u*k*v/(1+h*u)):
            cost = (1+h*u)*(y*y/u+h*(y+k*v)**2)
            gap = cost-h*k*k*v*v
            check(gap == ((1+h*u)*y+h*u*k*v)**2/u and gap >= 0, "cost")
            check((gap == 0) == (y == -h*u*k*v/(1+h*u)), "minimizer")
    for n in (2, 3):
        for k in range(1, n+1):
            s = n-k
            for c in (Q(1), Q(1, 4)):
                opt = c*(n+2)/(s+2)
                for vals in product((0, c, opt, 2*c), repeat=s):
                    x = [v-c for v in vals]
                    a = sum(x)-k*c
                    f = a*a+2*(sum(y*y for y in x)+k*c*c)
                    b = 2*k*c*c*(n+2)/(s+2)
                    sos = sum((2*y+a)**2 for y in x)+sum((y-z)**2 for y in x for z in x)
                    check((s+2)*(f-b) == sos and (f == b) == all(v == opt for v in vals),
                          "spectral", vals)
    print("cost and sharp spectral identities: pass")


def moments():
    for cm, target in [(False, [1, 0, 1, 1, 3]), (True, [1, 0, 2, 3, 10])]:
        vals = []
        for r in range(5):
            m = sum((-1)**(r-j)*comb(r, j)*Q(comb(2*j, j), 1 if cm else j+1)
                    for j in range(r+1))
            vals.append((m+(-1)**r)/2 if cm else m)
        check(vals == target, "moments", cm, vals)
        print("model moments 0..4", "CM" if cm else "non-CM", *vals)


# Coefficients a1,a2,a3,a4,a6, curve discriminant, CM order discriminant or 0.
MODELS = {
    "11a": ((0, -1, 1, -10, -20), -11**5, 0),
    "14a": ((1, 0, 1, 4, -6), -21952, 0),
    "37a": ((0, 0, 1, -1, 0), 37, 0),
    "389a": ((0, 1, 1, -2, 0), 389, 0),
    "27a": ((0, 0, 1, 0, -7), -3**9, -3),
    "32a": ((0, 0, 0, -1, 0), 64, -4),
    "49a": ((1, -1, 0, -2, -1), -343, -7),
}


def disc(coeffs):
    a, b, c, d, e = coeffs
    u, v, w = a*a+4*b, 2*d+a*c, c*c+4*e
    z = a*a*e+4*b*e-a*c*d+b*c*c-d*d
    return -u*u*z-8*v**3-27*w*w+9*u*v*w


def trace(p, coeffs):
    a, b, c, d, e = coeffs
    if p == 2:
        return p-sum((y*y+a*x*y+c*y-x**3-b*x*x-d*x-e) % p == 0
                     for x, y in product(range(p), repeat=2))
    roots = [0]*p
    for y in range(p):
        roots[y*y % p] += 1
    return p-sum(roots[((a*x+c)**2+4*(x**3+b*x*x+d*x+e)) % p] for x in range(p))


def local():
    primes = [p for p in range(2, 501) if all(p % i for i in range(2, isqrt(p)+1))]
    for name, (coeffs, delta, cm) in MODELS.items():
        check(disc(coeffs) == delta, "model", name)
        xs = []
        records = []
        for p in primes:
            if delta % p == 0:
                continue
            a = trace(p, coeffs)
            if name == "27a" and p > 3:
                check(a == trace(p, (0, 0, 0, 0, -432)), "change of model")
            if p == 19 and name in ("32a", "37a"):
                check(a == 0, "local collision")
            if cm and p > 2 and pow(cm, (p-1)//2, p) == p-1:
                check(a == 0, "inert", name, p)
            b = a*a-p
            x = Q(b, p)
            D = 4*p-a*a
            check(D > 0 and -1 <= x < 3 and D == p*(3-x), "Weil", name, p)
            check(det(graph_gram(p, a)) == -D, "Frobenius Gram")
            # Symmetric square of the companion matrix in the monomial basis.
            m = [[0, 0, p*p], [0, -p, -2*p*a], [1, a, a*a]]
            for z in (-2, 0, 1, 3):
                matrix = [[p*int(i == j)-z*m[i][j] for j in range(3)] for i in range(3)]
                check(det(matrix) == p**3*(1-z)*(1-(x-1)*z+z*z), "local factor")
            records.append(f"{p},{a},{b}")
            xs.append(x)
        ms = [sum(x**r for x in xs)/len(xs) for r in range(1, 5)]
        print(name, len(xs), "good primes, a=0 count", xs.count(-1),
              "floor(1000*m1..4)", *(1000*m//1 for m in ms))
        print(name, "p,a,b", *records)
        print(name, "sample m1..4", *ms)


if __name__ == "__main__":
    lattices()
    costs_and_spectra()
    moments()
    local()
    print("PASS")
