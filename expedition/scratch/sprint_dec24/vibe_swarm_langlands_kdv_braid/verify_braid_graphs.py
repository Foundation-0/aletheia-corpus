"""Independent finite checks of the graph, trace and intertwiner theorems."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, gcd

checks = Counter()


def check(section, truth, case):
    if not truth:
        raise ArithmeticError((section, case))
    checks[section] += 1


def intertwining():
    # Exhaust arbitrary 3-by-2 maps, tabulated by the m values that work.
    # The two columns are x,y and N is the upper shift on three jets.
    total = 0
    for q in (4, 9):
        pairs = list(product(range(q), repeat=2))
        actual = [set() for _ in range(q)]
        for x0, x1, x2, y0, y1, y2 in product(range(q), repeat=6):
            total += 1
            if (x1, x2) != (0, 0):
                continue
            for m in range(q):
                if (y1, y2, 0) == (m*x0 % q, m*x1 % q, m*x2 % q):
                    actual[m].add(((x0, x1, x2), (y0, y1, y2)))
        for m in range(q):
            predicted = {((a, 0, 0), (b, m*a % q, 0)) for a, b in pairs}
            check("maps", actual[m] == predicted, (q, m))
            kernels = []
            for x, y in sorted(actual[m]):
                ker = sum(all((u*a+v*b) % q == 0 for a, b in zip(x, y))
                          for u, v in pairs)
                kernels.append(ker)
                check("maps", ker >= gcd(m, q), (q, m, x, y))
            check("maps", min(kernels) == gcd(m, q), (q, m, "minimum"))
    print("3x2 matrices", total, "over Z/4 and Z/9, every residue m")


def projective():
    # Enumerate the whole projective line, including the second chart.
    # Given generator v of a residual invariant line, choose w complementary.
    # For Mv = a v + p c w, Mw = b v + d w, solve c+(d-a)t=0.
    for p in (2, 3):
        q = p*p
        counts = Counter()
        matrices = 0
        for a, b, c, d in product(range(q), repeat=4):
            if (a*d-b*c) % p == 0:
                continue
            matrices += 1

            def wedge(x, y):
                return x*(c*x+d*y)-y*(a*x+b*y)

            for i in range(p+1):
                x, y, u, v = (1, i, 0, 1) if i < p else (0, 1, 1, 0)
                if wedge(x, y) % p:
                    continue
                det = x*v-y*u
                top = ((a*x+b*y)*v-(c*x+d*y)*u)*det
                bottom = (x*(c*u+d*v)-y*(a*u+b*v))*det
                j = (bottom-top) % p
                err = (wedge(x, y)//p)*det % p
                actual = {t for t in range(p) if wedge(x+p*t*u, y+p*t*v) % q == 0}
                predicted = {t for t in range(p) if (err+j*t) % p == 0}
                case = (p, a, b, c, d, i)
                check("lines", actual == predicted, case)
                check("lines", bool(actual) == all(e*err % p == 0 for e in range(p)
                                                    if e*j % p == 0), case)
                counts[len(actual)] += 1
        check("lines", matrices == p**4*(p*p-1)*(p*p-p), p)
        many = (p*p-1)*p**4
        check("lines", counts == Counter({0: (p-1)*many, 1: p*(p-2)*many, p: many}),
              ("histogram", p))
        print("GL2 mod", q, matrices, "fixed residual lines by lift count", sorted(counts.items()))


def trace_tests():
    def pairing(x, y):
        return (x[0]*y[0]+x[1]*y[1]) % 9

    ring = list(product(range(9), repeat=2))
    levels = [{x for x in ring if all(a % (3**i) == 0 for a in x)} for i in range(3)]
    for i, level in enumerate(levels):
        for x in ring:
            check("trace", (x in level) == all(pairing(x, y) % (3**i) == 0 for y in ring),
                  (i, x, "bounded"))
            check("trace", (x in levels[2-i]) == all(pairing(x, y) == 0 for y in level),
                  (i, x, "dual"))
    for a, b in product(range(3), repeat=2):
        check("trace", Fraction(pairing((3*a, 3*b), (1, 1)), 9) == Fraction((a+b) % 3, 3),
              (a, b))
    # All functions Z/4 -> Z/3, and all additive F3 functionals on F3^2.
    additive = [f for f in product(range(3), repeat=4)
                if all((f[(i+j) % 4]-f[i]-f[j]) % 3 == 0
                       for i, j in product(range(4), repeat=2))]
    check("trace", additive == [(0,)*4], "coprime")
    vectors = list(product(range(3), repeat=2))
    invariant = [x for x in vectors if all(2*(x[0]*y[0]+x[1]*y[1]) % 3 == 0 for y in vectors)]
    check("trace", invariant == [(0, 0)], "inversion")

    # CLOUD16B finite Ax 7. Exhaust linear traces on the split algebra.
    short = {(i, i) for i in range(3)}
    for a, b in vectors:
        def orthogonal(space):
            return {x for x in vectors if all((a*x[0]*y[0]+b*x[1]*y[1]) % 3 == 0
                                              for y in space)}
        valid = orthogonal(vectors) == {(0, 0)} and orthogonal(short) == short
        check("ax7", valid == (a != 0 and (a+b) % 3 == 0), (a, b))
    for x, y in vectors:
        encoded = (x, -y % 3)
        readout = (encoded[0]-encoded[1]) % 3
        check("ax7", readout == (x+y) % 3 and (encoded in short) == (readout == 0),
              (x, y))


def collision():
    for p in (2, 3, 5, 7):
        q = p*p
        # Scale by 1+p, translate by 1, then undo in commutator order.
        for x in range(q):
            y = (1+p)*((1-p)*(x-1)+1) % q
            check("order", y == (x+p) % q and y != x, (p, x))


def boundary():
    # Compute the p-th power on each basis vector using the shift relation
    # t^n = -sum c_i t^i. Reduction is done only after the integer calculation.
    def action(coefficients, p):
        n = len(coefficients)
        result = []
        for i in range(n):
            start = [int(i == j) for j in range(n)]
            v = start
            for _ in range(p):
                v = [x+y-c*v[-1] for x, y, c in zip(v, [0]+v[:-1], coefficients)]
            result.append(tuple(x-y for x, y in zip(v, start)))
        return result

    for p in (3, 5, 7):
        phi = [comb(p, i+1) for i in range(p-1)]
        shifted = phi.copy()
        shifted[1] -= p
        for coeffs, vanishes in ((phi, True), (shifted, False)):
            columns = action(coeffs, p)
            check("edge", (not any(map(any, columns))) == vanishes, (p, coeffs))
        f = [0]+phi
        # All possible ranks at r=p, including the zero carry for chi=f.
        for rank in range(p+1):
            coeffs = f.copy()
            if rank:
                coeffs[p-rank] -= p
            cols = action(coeffs, p)
            check("edge", all((x-p*int(j == i+p-rank)) % (p*p) == 0
                              for i, col in enumerate(cols) for j, x in enumerate(col)),
                  (p, rank))


if __name__ == "__main__":
    intertwining()
    projective()
    trace_tests()
    collision()
    boundary()
    print("PASS", sorted(checks.items()), "total", sum(checks.values()))
