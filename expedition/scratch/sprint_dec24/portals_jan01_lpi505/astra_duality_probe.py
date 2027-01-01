"""Exact residual linear algebra for the adjacent quintic and cubic over F_29.

Run python3 astra_duality_probe.py > astra_duality_probe.json.
The split models are abstract local/global dimension data, not computed
Galois classes. No points of the degree-210 elliptic curve are supplied.
"""
from itertools import product
from math import comb
import json

p = 29


def rank(rows):
    a = [[x % p for x in row] for row in rows]
    r = 0
    for j in range(len(a[0]) if a else 0):
        piv = next((k for k in range(r, len(a)) if a[k][j]), None)
        if piv is None:
            continue
        a[r], a[piv] = a[piv], a[r]
        u = pow(a[r][j], -1, p)
        a[r] = [x*u % p for x in a[r]]
        for k in range(r+1, len(a)):
            a[k] = [(x-a[k][j]*y) % p for x, y in zip(a[k], a[r])]
        r += 1
    return r


def pair(x, y):
    return sum(x[i]*y[(i+5)%10] for i in range(10)) % p


def lagrangian(rows):
    return rank(rows) == 5 and all(pair(x, y) == 0 for x, y in product(rows, repeat=2))


def plus(x, t, y):
    return [(a+t*b) % p for a, b in zip(x, y)]


def isect(xs, ys):
    return rank(xs) + rank(ys) - rank(xs+ys)


def saturation():
    basis = [[int(i == j) for j in range(10)] for i in range(10)]
    e, f = basis[:5], basis[5:]
    # Indices 0,1,2 are quintic, 3,4 cubic. Break-one axes are 0 and 3.
    L = e
    J = [e[0], e[3], plus(e[1], 1, e[4])]
    X = [f[0], e[1], e[2], f[3], f[4]]
    assert lagrangian(L) and lagrangian(X) and isect(X, J) == 0
    assert isect(X, L[:3]) == 2 and isect(X, L[3:]) == 0
    # Mod J, D is a graph from the dual plane to L/J.
    # All skew two-by-two graphs occur as t varies.
    for t in range(p):
        D = J + [plus(plus(f[1], -1, f[4]), -t, e[2]), plus(f[2], t, e[1])]
        assert lagrangian(D) and isect(L, D) == 3
        assert isect(X, D) == 0
    return dict(skew_graphs_tested=p, finite_localization_ranks=[2, 0],
                strict_dimensions=[56, 0], n5=58, n3=0, dim_P=56, c=0, h=0)


# The next operations are in F_29[s]/(s^2-2).
def mul(a, b):
    return ((a[0]*b[0]+2*a[1]*b[1]) % p, (a[0]*b[1]+a[1]*b[0]) % p)


def add(a, b):
    return ((a[0]+b[0]) % p, (a[1]+b[1]) % p)


def power(a, n):
    x = (1, 0)
    for _ in range(n):
        x = mul(x, a)
    return x


def tail():
    assert pow(2, 14, p) == p-1
    roots = [z for z in product(range(p), repeat=2) if mul(z, (z[0], -z[1])) == (1, 0)]
    assert len(roots) == 30
    multipliers = {}
    for i in range(1, 31):
        total = (0, 0)
        for z in roots:
            total = add(total, mul(power(z, i), ((2*z[0]-2)**2, 0)))
        if total != (0, 0):
            multipliers[i] = total[0]
            j = i if i <= 2 else i-30
            assert total == (((-1)**(2+j)*comb(4, 2+j)) % p, 0)
    assert multipliers == {1: p-4, 2: 1, 28: 1, 29: p-4, 30: 6}
    # Projecting the u-column of alpha(X^3 Y^2) and beta(X^2 Y)
    # to coordinates (Y,X) gives columns (-2,3), (1,1) up to scaling.
    assert rank([[-2,3], [1,1]]) == 2
    counts = dict(zero=0, quintic_only=0, cubic_only=0, both=0)
    for u, v in product(range(p), repeat=2):
        a, b = multipliers[29]*u, multipliers[30]*v
        quintic = (b-a)*pow(5, -1, p) % p
        cubic = (3*a+2*b)*pow(5, -1, p) % p
        assert (a+2*quintic-cubic) % p == (b-3*quintic-cubic) % p == 0
        assert (quintic == 0) == ((2*u+3*v) % p == 0)
        assert (cubic == 0) == ((u-v) % p == 0)
        counts[['zero','quintic_only','cubic_only','both'][bool(quintic)+2*bool(cubic)]] += 1
    return dict(R_up_to_common_unit=multipliers, inverse_tail_counts=counts)


if __name__ == '__main__':
    print(json.dumps(dict(abstract_model=saturation(), row_algebra=tail()), indent=2))
