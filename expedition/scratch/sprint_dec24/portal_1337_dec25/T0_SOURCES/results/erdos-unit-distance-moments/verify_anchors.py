"""Exact examples for ANCHORS.md. Requires Python 3 and SymPy.

The finite checks do not certify the general estimates.
"""
from fractions import Fraction
from itertools import combinations, product
import sympy as sp


def check_fans():
    # Chords between rational points on a circle. Each pair of centres
    # already shares the origin and has one more common neighbour.
    def unit(x):
        a, b = x
        return a*a + b*b == 1

    def sub(x, y):
        return x[0]-y[0], x[1]-y[1]

    pairs = 0
    for q in (12, 16, 18, 24, 30, 36):
        b = q//6
        points = []
        for i in range(1, q+1):
            t = Fraction(i, q+1)
            points.append(((1-t*t)/(1+t*t), (2*t)/(1+t*t)))
        assert all(map(unit, points))
        neighbours = [{(0, 0)} for _ in points]
        for i, j in combinations(range(q), 2):
            a, c = points[i], points[j]
            x = (a[0]+c[0], a[1]+c[1])
            assert unit(sub(x, a)) and unit(sub(x, c))
            neighbours[i].add(x)
            neighbours[j].add(x)
            pairs += 1
        assert all(len(s) == q for s in neighbours)
        selected = neighbours[:3*b]
        pools = [s.difference(*(t for t in selected if t is not s)) for s in selected]
        assert all(len(pool) == q-3*b >= 3*b for pool in pools)
        assert len(set().union(*pools)) == sum(map(len, pools))
    return pairs


def check_centres():
    # The oblique lattice has squared norm x^2+xy+y^2.
    def norm(v):
        x, y = v
        return x*x+x*y+y*y

    def near(a, b):
        return norm((a[0]-b[0], a[1]-b[1])) == 1

    def row(a, b):
        x, y = b[0]-a[0], b[1]-a[1]
        return 2*x+y, x+2*y, norm(b)-norm(a)

    def recover(a, b, c):
        x, y, u = row(a, b)
        z, w, v = row(a, c)
        det = x*w-y*z
        assert det
        return Fraction(u*w-y*v, det), Fraction(x*v-u*z, det)

    triples, rounds = 0, []
    for r in range(1, 7):
        def radius(v):
            x, y = v
            return max(abs(x), abs(y), abs(x+y))

        ball = {v for v in product(range(-r, r+1), repeat=2) if radius(v) <= r}
        active = {v for v in ball if radius(v) == r}
        assert len(active) == 6*r and len(ball) == 3*r*(r+1)+1
        depth = 0
        while active != ball:
            more = set()
            for v in ball-active:
                parents = [u for u in active if near(v, u)]
                for a, b, c in combinations(parents, 3):
                    assert recover(a, b, c) == v
                    more.add(v)
                    triples += 1
            assert more
            active.update(more)
            depth += 1
        rounds.append(depth)
    return triples, rounds


def check_sampling():
    # Weights (1, 2) give M=4, D=(4, 2), with eight monomials.
    x, y, z, t = sp.symbols("x y z t")
    polynomial = (x**2-y)**2 + (y-2)**2
    gradient = [sp.diff(polynomial, v) for v in (x, y)]
    powers = [4, 2]
    basis = list(product(range(4), range(2)))

    def reduce_poly(expr):
        terms = {}
        for (i, j), coeff in sp.Poly(expr, x, y).terms():
            if (i, j) in basis:
                terms[i, j] = terms.get((i, j), 0) + coeff
                continue
            k = 0 if i >= powers[0] else 1
            a, b = (i-4, j) if k == 0 else (i, j-2)
            new = -coeff * x**a * y**b * gradient[k] / ((powers[k]+1)*z)
            for index, value in reduce_poly(new).items():
                assert index[0]+2*index[1] < i+2*j
                terms[index] = terms.get(index, 0) + value
        return terms

    for linear in (x, y, x+2*y, 3*x-y):
        rows = []
        for i, j in basis:
            reduced = reduce_poly(linear * x**i * y**j)
            rows.append([reduced.get(index, 0) for index in basis])
        poly = sp.Matrix(rows).charpoly(t).as_expr()
        numerator, denominator = sp.fraction(sp.cancel(poly))
        assert len(sp.Poly(denominator, z).terms()) == 1
        initial = sp.Poly(numerator, z).terms()[-1][1]
        assert 0 < sp.degree(initial, t) <= len(basis)
        for sign in (-1, 1):
            value = linear.subs({x: sign*sp.sqrt(2), y: 2})
            assert sp.expand(initial.subs(t, value)) == 0
    return 4


if __name__ == "__main__":
    print("SymPy", sp.__version__)
    print("circle pairs", check_fans())
    print("centre triples and rounds", check_centres())
    print("weighted multiplication matrices", check_sampling())
