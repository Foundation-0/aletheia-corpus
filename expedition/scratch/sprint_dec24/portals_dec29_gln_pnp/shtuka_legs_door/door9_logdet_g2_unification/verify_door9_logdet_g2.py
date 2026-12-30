#!/usr/bin/env python3
"""Door 9. Deterministic exact rational checks. No numerical logarithms."""

from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, permutations, product
from math import prod


def check(condition, context):
    if not condition:
        raise ArithmeticError(context)


def transpose(a):
    return tuple(zip(*a, strict=True))


def diagonal(d):
    return tuple(tuple(x if i == j else 0 for j in range(len(d))) for i, x in enumerate(d))


def eye(n):
    return diagonal((1,) * n)


def mul(a, b):
    cols = transpose(b)
    return tuple(tuple(sum(x*y for x, y in zip(row, col, strict=True)) for col in cols)
                 for row in a)


def scale(c, a):
    return tuple(tuple(c*x for x in row) for row in a)


def add(a, b):
    return tuple(tuple(x+y for x, y in zip(r, s, strict=True))
                 for r, s in zip(a, b, strict=True))


def tr(a):
    return sum(r[i] for i, r in enumerate(a))


def congruence(a, p):
    return mul(mul(transpose(p), a), p)


def det_int(a):
    """Fraction-free elimination with checked exact divisions."""
    b = [list(row) for row in a]
    n = len(b)
    check(all(type(x) is int for r in b for x in r), "integer determinant input")
    prev = sign = 1
    for i in range(n-1):
        pivot = next((j for j in range(i, n) if b[j][i]), None)
        if pivot is None:
            return 0
        if pivot != i:
            b[i], b[pivot] = b[pivot], b[i]
            sign = -sign
        p = b[i][i]
        for j in range(i+1, n):
            for k in range(i+1, n):
                b[j][k], rem = divmod(p*b[j][k]-b[j][i]*b[i][k], prev)
                check(rem == 0, "Bareiss division")
            b[j][i] = 0
        prev = p
    return sign*b[-1][-1]


def det(a):
    b = [list(map(Q, r)) for r in a]
    d = Q(1)
    for i in range(len(b)):
        pivot = next((j for j in range(i, len(b)) if b[j][i]), None)
        if pivot is None:
            return Q(0)
        if pivot != i:
            b[i], b[pivot] = b[pivot], b[i]
            d = -d
        p = b[i][i]
        d *= p
        for j in range(i+1, len(b)):
            t = b[j][i]/p
            b[j] = [x-t*y for x, y in zip(b[j], b[i], strict=True)]
    return d


def inverse(a):
    n = len(a)
    z = eye(n)
    b = [list(map(Q, tuple(r)+z[i])) for i, r in enumerate(a)]
    for i in range(n):
        k = next((j for j in range(i, n) if b[j][i]), None)
        check(k is not None, "singular inverse")
        b[i], b[k] = b[k], b[i]
        b[i] = [x/b[i][i] for x in b[i]]
        for j in range(n):
            if i != j:
                b[j] = [x-b[j][i]*y for x, y in zip(b[j], b[i], strict=True)]
    result = tuple(tuple(r[n:]) for r in b)
    check(mul(a, result) == mul(result, a) == z, "two-sided inverse")
    return result


def spd(a):
    """Exact positive-pivot test by Schur complements."""
    if a != transpose(a):
        return False
    while a:
        p = a[0][0]
        if p <= 0:
            return False
        a = tuple(tuple(x-Q(y)*row[0]/p for x, y in zip(row[1:], a[0][1:], strict=True))
                  for row in a[1:])
    return True


I = range(7)
ID = eye(7)
TRIPLES = tuple(combinations(I, 3))
PHI = {(0, 1, 2): 1, (0, 3, 4): 1, (0, 5, 6): 1, (1, 3, 5): 1,
       (1, 4, 6): -1, (2, 3, 6): -1, (2, 4, 5): -1}


def parity(t):
    return (-1)**sum(x > y for i, x in enumerate(t) for y in t[i+1:])


def minor3(p, rows, cols):
    i, j, k = rows
    a, b, c = cols
    x, y, z = p[i], p[j], p[k]
    return (x[a]*(y[b]*z[c]-y[c]*z[b]) + x[b]*(y[c]*z[a]-y[a]*z[c])
            + x[c]*(y[a]*z[b]-y[b]*z[a]))


def pull(p, f=PHI):
    result = {}
    for cols in TRIPLES:
        x = sum(c*minor3(p, rows, cols) for rows, c in f.items())
        if x:
            result[cols] = x
    return result


def contract(f, i):
    return {tuple(j for j in t if i != j): (-1)**t.index(i)*c
            for t, c in f.items() if i in t}


def hitchin(f):
    """Only the alternating tensor coefficients enter this reconstruction."""
    slots = [contract(f, i) for i in I]

    def entry(a, b):
        acc = 0
        for u, x in a.items():
            for v, y in b.items():
                if set(u).isdisjoint(v):
                    w = tuple(i for i in I if i not in u+v)
                    acc += parity(u+v+w)*x*y*f.get(w, 0)
        return Q(acc)/6

    return tuple(tuple(entry(a, b) for b in slots) for a in slots)


def shear(n, i, j, c):
    check(i != j and c != 0, "nontrivial shear")
    p = [list(r) for r in eye(n)]
    p[i][j] = c
    return tuple(map(tuple, p))


def scrambles():
    seen = set()
    digest = sha256()
    b0 = hitchin(PHI)
    for k in range(20):
        p = ID
        for j in range(24):
            i = (j*3+k) % 7
            col = (i+1+(j*j+3*k+j*k) % 6) % 7
            coeff = (1, -1, 2, -2)[(j+j*j+k+j*k) % 4]
            p = mul(shear(7, i, col, coeff), p)
        check(det_int(p) == 1 and p not in seen, ("unimodular", k))
        seen.add(p)
        f = pull(p)
        check(f != PHI, ("scramble fixes tensor", k))
        b = hitchin(f)
        check(spd(b) and det(b) == 1, ("recovered cone", k))
        h = inverse(b)
        pinv = inverse(p)
        check(b == congruence(b0, p), ("Gram residual", k))
        check(h == congruence(inverse(b0), transpose(pinv)), ("dual residual", k))
        check(spd(h) and tr(mul(b, h)) == 7 < tr(b), ("strict competitor", k))
        digest.update(repr((p, sorted(f.items()), b, h)).encode("ascii"))
    print("SL7(Z) distinct shear products 20/20 | Gram and inverse errors 0 | strict vs I 20/20")
    print("scramble certificate SHA-256", digest.hexdigest())


def signed_automorphisms():
    # Column i equals sign[i] e_perm[i]. Invertibility turns the support test
    # into equality of supports, including all 28 zero coefficients.
    all_signed = set()
    perm_count = 0
    for perm in permutations(I):
        images = [tuple(perm[i] for i in line) for line in PHI]
        if any(tuple(sorted(t)) not in PHI for t in images):
            continue
        perm_count += 1
        values = [parity(t)*PHI[tuple(sorted(t))] for t in images]
        lifts = 0
        for signs in product((-1, 1), repeat=7):
            if any(val*prod(signs[i] for i in line) != c
                   for val, (line, c) in zip(values, PHI.items(), strict=True)):
                continue
            p = tuple(tuple(signs[j] if i == perm[j] else 0 for j in I) for i in I)
            check(pull(p) == PHI, "signed lift")
            check(det_int(p) == 1 and congruence(ID, p) == ID, "signed SO")
            all_signed.add(p)
            lifts += 1
        check(lifts == 8, "eight lifts per support symmetry")
    check(perm_count == 168 and len(all_signed) == 1344, "signed group count")
    print("signed Fano subgroup 168 permutations x 8 lifts = 1344 | pullback, det, Gram PASS")


def cayley(t):
    """Complex pair for a rational plane rotation."""
    t = Q(t)
    return (1-t*t)/(1+t*t), 2*t/(1+t*t)


def torus(u, v):
    # e1 is fixed. The complex phases in planes 23, 45, 67 have product 1.
    a, b = cayley(u)
    c, d = cayley(v)
    p = [list(r) for r in ID]
    for i, (x, y) in zip((1, 3, 5), ((a, b), (c, d), (a*c-b*d, -a*d-b*c)), strict=True):
        p[i][i] = p[i+1][i+1] = x
        p[i][i+1], p[i+1][i] = -y, y
    return tuple(map(tuple, p))


def rotations():
    seen = set()
    for k in range(1, 9):
        p = torus(Q(k, k+1), Q(-2, k+3))
        check(p not in seen and any(Q(x).denominator > 1 for r in p for x in r),
              "nonmonomial rotations")
        check(pull(p) == PHI and det(p) == 1 and congruence(ID, p) == ID, "torus SO")
        seen.add(p)
    print("rational two-parameter rotations 8/8 | pullback, det, Gram PASS")


def line_products(d):
    return tuple(prod(d[i] for i in t) for t in PHI)


def leg_tests():
    inc = tuple(tuple(int(i in t) for i in I) for t in PHI)
    gram = mul(transpose(inc), inc)
    ones = ((1,)*7,)*7
    check(gram == add(scale(2, ID), ones) and abs(det_int(inc)) == 24, "incidence")
    # An integer left inverse up to 6 certifies the full Z kernel, without sampling.
    dual = add(scale(3, transpose(inc)), scale(-1, ones))
    check(mul(dual, inc) == scale(6, ID), "integer left inverse")
    check(all(sum(row) == 2 for row in dual), "projective exponent line")
    patterns = {(a, b, a*b, t, a*t, b*t, a*b*t)
                for a, b, t in product((-1, 1), repeat=3)}
    found = {d for d in product((-1, 1), repeat=7) if line_products(d) == (1,)*7}
    check(found == patterns and len(patterns) == 8, "sign kernel")
    for signs in sorted(found):
        for lam in (Q(2), Q(-2, 3), Q(1)):
            d = tuple(lam*x for x in signs)
            check(line_products(d) == (lam**3,)*7, "scaled signs")
            check(pull(diagonal(d)) == {t: lam**3*c for t, c in PHI.items()}, "leg tensor")
    bad = diagonal((2, 1, 1, 1, 1, 1, 1))
    check(len({pull(bad)[t]*c for t, c in PHI.items()}) > 1, "one-leg obstruction")
    print("incidence |det| 24 | strict Z-kernel rank 0, basis [] | projective basis [(1,1,1,1,1,1,1)]")
    print("strict diagonal signs 8/128 | (2,1,1,1,1,1,1) breaks even projective preservation")
    for r in (Q(2), Q(-2), Q(3, 5), Q(-1), Q(1)):
        f = pull(scale(r, ID))
        b = hitchin(f)
        check(f == {t: r**3*c for t, c in PHI.items()}, "scalar cubic")
        check(b == scale(r**9, ID) and det(b) == (r**7)**9, "scalar ninth")
        check(scale(1/r**7, b) == scale(r*r, ID), "signed normalized scaling")
        check((f == PHI) == (r == 1), "exact scalar gate")
    print("scalar pull weights 3,9,2 | form line and metric ray PASS | strict scalar gate only r=1")
    so = diagonal((-1, -1, 1, 1, 1, 1, 1))
    check(det_int(so) == 1 and pull(so) != PHI and hitchin(pull(so)) == ID, "SO outside G2")
    print("diag(-1,-1,1,1,1,1,1) in SO outside G2 | equal metric and equal optimum")


def naturality():
    for d in (Q(2), Q(-3, 2), Q(0)):
        p = mul(shear(7, 5, 2, 3), diagonal((d, 1, 1, 1, 1, 1, 1)))
        p = mul(p, shear(7, 0, 1, -2))
        check(det(p) == d, "test determinant")
        check(hitchin(pull(p)) == scale(d, congruence(ID, p)), ("naturality", d))
    print("pullback weight det(P) checked at 2, -3/2 and 0")


def cone_tests():
    count = 0
    for n in (2, 3):
        z = eye(n)
        u = shear(n, 0, 1, Q(2, 3))
        if n == 3:
            u = mul(u, shear(n, 1, 2, Q(-3, 5)))
        a = congruence(diagonal(tuple(Q(i+2, i+1) for i in range(n))), u)
        x = add(a, scale(-1, z))
        star = inverse(a)
        p = mul(mul(inverse(u), diagonal((-1,)+(1,)*(n-1))), u)
        check(spd(a) and spd(star), "SPD data")
        check(congruence(a, p) == a and congruence(star, transpose(p)) == star,
              "contravariant optimizer")
        check(congruence(z, p) != z, "test genuinely nonorthogonal isometry")
        for t in (Q(0), Q(1, 10), Q(1, 4), Q(1, 2)):
            # Transport a trace-slice diagonal perturbation into the input chart.
            y = (1+t, 1-t)+(1,)*(n-2)
            h = congruence(diagonal(tuple(y[i]*Q(i+1, i+2) for i in range(n))),
                           transpose(inverse(u)))
            check(spd(h), "perturbed inverse")
            ah = mul(a, h)
            check(tr(ah) == n and det(ah) == 1-t*t, "trace slice certificate")
            check((det(ah) == 1) == (h == star), "unique slice optimizer")
            w = shear(n, 0, 1, t) if t else z
            k = congruence(star, w)
            check(spd(k) and det(mul(a, k)) == 1, "det slice")
            check((k == star and tr(mul(a, k)) == n) or tr(mul(a, k)) > n, "strict det slice")
            for trial in (h, k, scale(2, h)):
                # A pair (q, d) denotes q + log(d). Negation inverts d.
                d = det(trial)
                check(d > 0, "log domain")
                action = (tr(add(add(z, scale(-1, trial)), scale(-1, mul(trial, x)))), d)
                barrier = (tr(mul(a, trial)), 1/d)
                check(action == (n-barrier[0], 1/barrier[1]), "repaired L_aux")
                if trial == star:
                    check(action == (0, 1/det(a)), "on-shell action")
                check(barrier[0]**n >= n**n*det(a)*d, "AM-GM")
                count += 1
    print("SPD 2x2,3x3 | formal q+log(d) action identities", count,
          "| dual inverse, two slices, equivariance PASS")
    for sign in (-1, 1):
        a = diagonal((sign, -1))
        check(det_int(a) == -sign and not spd(a), "bad determinant")
        for bound in (Q(0), Q(-1), Q(-9, 2), Q(-10**20)):
            t = bound*bound+2
            h = diagonal((1/t, t))
            check(spd(h) and det(h) == 1, "Lorentzian path")
            check(tr(mul(a, h)) == sign/t-t < bound, "unbounded witness")
    print("-I2 and diag(1,-1) | 8 determinant-one unboundedness witnesses PASS")


def main():
    check(hitchin(PHI) == ID and spd(hitchin(PHI)), "Fano orientation")
    print("Fano +123 +145 +167 +246 -257 -347 -356 | B=I7, c=1")
    scrambles()
    naturality()
    signed_automorphisms()
    rotations()
    leg_tests()
    cone_tests()
    print("PASS exact Q | rank-two diagonal and invariant normalized-scale claims falsified")


if __name__ == "__main__":
    main()

