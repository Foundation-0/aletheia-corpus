"""Exact linear probes of the nested tensor. Run with sage -python."""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from math import gcd
import csv
import sys

from sage.all import GF, ZZ, identity_matrix, matrix, prime_range, vector, xgcd


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def nested(u, v):
    """The repository's row order is 1, 2, 3, 6. Consecutive columns share a prime."""
    return matrix(ZZ, [[1, 0, 1, 0], [0, u, 1, 0], [1, 0, 0, v], [0, u, 0, v]])


def additive(m):
    return m.nrows() == m.ncols() == 4 and m[0] + m[3] == m[1] + m[2]


def view(m, ab):
    """One covector for both inner indices. The fourth row is redundant only on this domain."""
    if not additive(m):
        raise ValueError("the six-entry view requires the squarefree row relation")
    a, b = ab
    return (m[:3, :] * matrix(ZZ, [[a,0], [b,0], [0,a], [0,b]])).transpose()


def probes(a, b):
    return matrix(ZZ, [[a, b], [a+b, b], [a, a+b]])


def decoder(a, b):
    """A left inverse over the integers. No field division at bad primes."""
    g, s, t = xgcd(ZZ(a), ZZ(b))
    if g != 1:
        raise ValueError("no integral linear decoder at this scale")
    d, h = 2*s*t*a+t*t*b, 2*s*t*b+s*s*a
    return matrix(ZZ, [[s*s*(a+b)-d, d, -s*s*b], [t*t*(a+b)-h, -t*t*a, h]])


def restore(views, inv):
    rows = []
    for i in range(3):
        row = []
        for p in range(2):
            row.extend(inv * vector([v[p, i] for v in views]))
        rows.append(row)
    m = matrix(rows)
    return m.stack(matrix([m[1]+m[2]-m[0]]))


def basis():
    # Test the entire twelve-dimensional domain, not just two prime weights.
    for i, j in product(range(3), range(4)):
        m = matrix(ZZ, 4, 4)
        m[i,j] = 1
        m[3] = m[1]+m[2]-m[0]
        yield m


def rank_table(a, b, primes):
    t = probes(a, b)
    swap = matrix(ZZ, [[a, b], [b, a]])
    cases = [swap, t[[0,1],:], t[[0,2],:], t[[1,2],:], t]
    for p in primes:
        field = GF(p)
        yield [p] + [m.change_ring(field).rank() for m in cases]


def reject(f):
    try:
        f()
    except ValueError:
        return
    raise ArithmeticError("negative control was accepted")


def controls():
    m = nested(2, 3)
    # A perfectly valid block perturbation invisible to the chosen single sample.
    n = m + matrix(ZZ, [[2,-3,0,0]]*4)
    require(view(m,(3,2)) == view(n,(3,2)) and m != n, "single probe collision")
    require(view(m,(2,3)) != view(n,(2,3)), "reversed probe")
    bad = matrix(m)
    bad[3,0] += 1
    reject(lambda: view(bad,(3,2)))
    reject(lambda: decoder(6,4))
    # On the original normalized template alone, the sum channel reads both weights.
    for u, v in product(range(-2,4), repeat=2):
        w = view(nested(u,v),(1,1))
        require((w[0,1],w[1,2]) == (u,v), "template inverse")
    H = matrix(ZZ, [[1,1],[1,-1]])
    J = matrix(ZZ, [[0,1],[1,0]])
    require(H*H == 2*identity_matrix(2) and H*J == matrix.diagonal([1,-1])*H, "Hadamard")
    require(H.change_ring(GF(2)).rank() == 1, "characteristic two")
    # Swap two binary choices in the order experiment. Only the mixed term changes.
    I = identity_matrix(ZZ,2)
    L, R = matrix(ZZ,[[1,1],[0,1]]), matrix(ZZ,[[1,0],[1,1]])
    require(J*L*J == R, "orientation conjugacy")
    ml, mr = L*R-L-R+I, R*L-L-R+I
    require(ml+mr == I and ml*mr == 0 and ml*ml == ml and mr*mr == mr, "mixed terms")
    require((H*(ml-mr)*H) == 2*J, "mixed term in sum and difference coordinates")
    for last in (L*R,R*L):
        require(matrix([m.list() for m in (I,L,R,last)]).rank() == 4, "ordered square rank")
    require(m.rank() == 3, "additive square rank")
    # Transform a diagonal three-leg tensor by the same Hadamard on every leg.
    # Even parity reads the sum. Odd parity reads the signed difference.
    for x, y in [(1,1),(1,10),(5,1)]:
        for i, j, k in product(range(2), repeat=3):
            value = sum(w*H[i,z]*H[j,z]*H[k,z] for z,w in enumerate((x,y)))
            require(value == x + (-1)**(i+j+k)*y, "shared-label parity")
    tri = probes(3,2)
    joint = vector(ZZ,[tri[0,j]*tri[1,j]*tri[2,j] for j in range(2)])
    u, v = vector(ZZ,[1,10]), vector(ZZ,[5,1])
    require(joint*u == joint*v == 245 and tri*u != tri*v, "joint versus marginal")
    require(tri*u == vector([23,25,53]) and tri*v == vector([17,27,20]), "marginals")
    require(probes(1,1).change_ring(GF(3)).rank() == 2, "root")
    require(probes(6,4).change_ring(GF(2)).rank() == 0, "scaled root")


def check(limit):
    controls()
    count = Counter()
    primes = list(prime_range(2, 32))
    id2 = identity_matrix(ZZ, 2)
    data = list(basis())
    for a, b in product(range(1,limit+1), repeat=2):
        t = probes(a,b)
        # The minors use the origin. The area uses differences from the parent.
        minors = [t[list(rows),:].det() for rows in ((0,1),(0,2),(1,2))]
        require(minors == [-b*b,a*a,a*a+a*b+b*b], ("minors",a,b))
        require(matrix([t[1]-t[0],t[2]-t[0]]).det() == a*b, ("area",a,b))
        g = gcd(a,b)
        require(list(t.elementary_divisors()) == [g,g,0], ("Smith invariants",a,b))
        count['pairs'] += 1
        for p in primes:
            require(t.change_ring(GF(p)).rank() == (0 if g%p==0 else 2), ("field rank",a,b,p))
            count['field checks'] += 1
        if g==1:
            inv = decoder(a,b)
            require(inv*t==id2, ("left inverse",a,b))
            count['primitive pairs'] += 1
            if a>1 and b>1:
                require(all(abs(m)>1 for m in minors), "two-sample integral obstruction")
                count['primitive pairs needing all three for integral linear recovery'] += 1
            for m in data:
                samples = [view(m,v) for v in t.rows()]
                require(restore(samples, inv) == m, ("basis reconstruction",a,b))
                count['basis reconstructions'] += 1
    print('Exact Sage checks on positive depths through',limit)
    for name, n in count.items():
        print(name, n)
    print('Passed negative controls for nonadditive rows, one-view collision, and common scale.')
    print('Passed the Hadamard, mixed-term and normalized-template controls.')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--limit', default=24, type=int)
    parser.add_argument('--ranks', nargs=2, type=int, metavar=('LEFT','RIGHT'))
    args = parser.parse_args()
    if args.limit < 1 or (args.ranks and min(args.ranks)<1):
        parser.error('depths and limit must be positive')
    if args.ranks:
        out = csv.writer(sys.stdout,lineterminator='\n')
        out.writerow(['prime','swap pair','parent and left','parent and right','children','all three'])
        out.writerows(rank_table(*args.ranks, prime_range(2,32)))
    else:
        check(args.limit)


if __name__ == '__main__':
    main()
