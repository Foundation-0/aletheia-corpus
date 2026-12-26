"""Small exact checks for SINGULARITY.md. Requires Python 3 and SymPy.

These examples do not verify the limiting argument or the theorem in general.
"""
from itertools import combinations, permutations, product
from math import factorial, prod
from fractions import Fraction
import sympy as sp


def check_jacobian():
    x, y, a, b, c, d = sp.symbols("x y a b c d")
    r1, r2 = (x-a)**2 + (y-b)**2, (x-c)**2 + (y-d)**2
    jac = sp.Matrix([r1, r2]).jacobian([x, y]).det()
    det = (x-a)*(y-d)-(x-c)*(y-b)
    assert sp.expand(jac-4*det) == 0
    # For horizontal parents at 0 and c, recover x from r1-r2.
    assert sp.expand((r1-r2).subs({a: 0, b: 0, d: 0})+c*c-2*c*x) == 0
    return 2


def check_orders():
    # Oblique coordinates in the equilateral triangular lattice.
    points = ((0, 0), (1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))
    n = len(points)

    def diff(i, j):
        return tuple(a-b for a, b in zip(points[i], points[j]))

    def unit(i, j):
        x, y = diff(i, j)
        return x*x+x*y+y*y == 1

    def independent(i, a, b):
        x, y = diff(i, a)
        u, v = diff(i, b)
        return x*v != u*y

    edges = {(i, j) for i, j in combinations(range(n), 2) if unit(i, j)}
    deg = [sum(i in e for e in edges) for i in range(n)]
    assert len(edges) == 12
    counts = [0]*n
    for order in permutations(range(n)):
        chosen = set()
        good = 0
        for k, i in enumerate(order):
            earlier = [j for j in order[:k] if unit(i, j)]
            if len(earlier) < 3:
                counts[i] += 1
                continue
            good += 1
            a, b = next((a, b) for a, b in combinations(earlier, 2)
                        if independent(i, a, b))
            chosen.update(tuple(sorted((i, j))) for j in (a, b))
        assert chosen <= edges and len(chosen) == 2*good
    for i, d in enumerate(deg):
        assert Fraction(counts[i], factorial(n)) == min(1, Fraction(3, d+1))
    return factorial(n)


def check_displacements():
    factors = [(2, 1), (3, 2), (4, 1), (5, 2), (6, 1), (5, 4), (7, 2), (6, 5)]
    norms = [x*x+y*y for x, y in factors]
    assert len(set(norms)) == len(norms) and all(sp.isprime(p) for p in norms)
    vectors = set()
    for signs in product((-1, 1), repeat=len(factors)):
        a, b = 1, 0
        for (x, y), sign in zip(factors, signs):
            a, b = a*x-b*sign*y, b*x+a*sign*y
        assert a*a+b*b == prod(norms)
        vectors.add((a, b))
    assert len(vectors) == 2**len(factors)
    return len(vectors)


if __name__ == "__main__":
    print("SymPy", sp.__version__)
    print("Jacobian and coordinate identities", check_jacobian())
    print("triangular lattice orders", check_orders())
    print("equal-length displacements", check_displacements())
