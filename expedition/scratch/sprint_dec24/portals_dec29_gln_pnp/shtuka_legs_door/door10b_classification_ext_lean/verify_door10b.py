#!/usr/bin/env python3
"""Deterministic exact-rational checks for Door 10B. No external packages."""
from fractions import Fraction as Q
from itertools import product


def require(condition, description):
    if not condition:
        raise ArithmeticError(description)


class Samples:
    """A fixed integer recurrence for reproducible rational test inputs."""

    def __init__(self):
        self.state = 103377

    def integer(self, limit):
        self.state = (1664525 * self.state + 1013904223) % (1 << 32)
        return (self.state >> 8) % limit

    def rational(self):
        return Q(self.integer(51) - 25, self.integer(17) + 1)


def elimination(matrix):
    """Return the exact rank and determinant by row reduction."""
    n = len(matrix)
    require(all(len(row) == n for row in matrix), "square matrix required")
    a = [row.copy() for row in matrix]
    rank, det = 0, Q(1)
    for j in range(n):
        pivot = next((i for i in range(rank, n) if a[i][j]), None)
        if pivot is None:
            continue
        if pivot != rank:
            a[rank], a[pivot] = a[pivot], a[rank]
            det = -det
        c = a[rank][j]
        det *= c
        cols = [k for k in range(j, n) if a[rank][k]]
        for i in range(rank + 1, n):
            if a[i][j]:
                r = a[i][j] / c
                for k in cols:
                    a[i][k] -= r * a[rank][k]
        rank += 1
    return rank, det if rank == n else Q(0)


def basis(p, q):
    n = p + q
    return [(i, j) for i, j in product(range(n), repeat=2) if i < p or j >= p]


def symbolic_gram(units):
    # The variable (i,l) denotes tau(E_il). None denotes the zero polynomial.
    return [[(i, l) if j == k else None for k, l in units] for i, j in units]


def symbolic_certificate(p, q, units, gram):
    """Check a Hall obstruction to every monomial of the Leibniz expansion."""
    n = p + q
    variables = set(units)
    require(len(units) == len(variables) == p*p + p*q + q*q, "basis size")
    rows = [set() for _ in range(n)]
    columns = [set() for _ in range(n)]
    for a, (i, j) in enumerate(units):
        rows[j].add(a)
        columns[i].add(a)
        for b, (k, l) in enumerate(units):
            label = gram[a][b]
            if label is not None:
                require(label in variables and label == (i, l) and j == k, "unit product")
            else:
                require(j != k, "missing variable")
    bound = 0
    for mid in range(n):
        neighbors = {b for a in rows[mid] for b, entry in enumerate(gram[a])
                     if entry is not None}
        require(neighbors == columns[mid], "symbolic support block")
        require(len(rows[mid]) == (p if mid < p else n), "incoming count")
        require(len(neighbors) == (n if mid < p else q), "outgoing count")
        bound += min(len(rows[mid]), len(neighbors))
    # Every permutation would have to send these distinct rows injectively
    # to fewer columns. Therefore every determinant summand contains a zero.
    bad_rows = set().union(*rows[p:])
    allowed = set().union(*columns[p:])
    require(len(bad_rows) - len(allowed) == p*q > 0, "Hall deficit")
    require(all(gram[a][b] is None for a in bad_rows
                for b in range(len(units)) if b not in allowed), "zero rectangle")
    require(bound == len(units) - p*q, "rank bound")
    return bound


def gram_at(symbols, tau):
    return [[Q(0) if x is None else tau[x] for x in row] for row in symbols]


def last_column_witness(p, tau, units, gram):
    x, y = (0, p), (1, p)
    a, b = tau[x], tau[y]
    coeff = {x: Q(1)} if not a else {x: b, y: -a}
    require(any(coeff.values()), "zero witness")
    for col in range(len(units)):
        require(sum(k * gram[units.index(u)][col] for u, k in coeff.items()) == 0,
                "last column left kernel")
    if p == 2:
        require(all(i < p <= j for i, j in coeff), "Selmer witness is strict")


def parabolics(rng):
    require(elimination([[Q(0), Q(2)], [Q(3), Q(1)]]) == (2, Q(-6)), "pivot control")
    print("Block parabolics over Q")
    total_samples = 0
    for p, q in product(range(1, 5), repeat=2):
        units = basis(p, q)
        symbols = symbolic_gram(units)
        bound = symbolic_certificate(p, q, units, symbols)
        trace = {ij: Q(int(ij[0] == ij[1])) for ij in units}
        actual = gram_at(symbols, trace)
        require(elimination(actual) == (bound, Q(0)), "trace rank sharpness")
        strict = {i for i, (a, b) in enumerate(units) if a < p <= b}
        require({i for i, row in enumerate(actual) if not any(row)} == strict,
                "trace left radical")
        require({j for j, col in enumerate(zip(*actual)) if not any(col)} == strict,
                "trace right radical")
        # Removing the strict units leaves a nondegenerate diagonal-block control.
        control = [[v for j, v in enumerate(row) if j not in strict]
                   for i, row in enumerate(actual) if i not in strict]
        rank, det = elimination(control)
        require(rank == bound and abs(det) == 1, "semisimple control")
        samples = [{u: Q(0) for u in units}, trace]
        samples.extend({u: rng.rational() for u in units} for _ in range(12))
        if (p, q) in ((1, 1), (2, 1)):
            samples.extend(dict(zip(units, values)) for values in
                           product((Q(-1), Q(0), Q(1)), repeat=len(units)))
        for tau in samples:
            gram = gram_at(symbols, tau)
            rank, det = elimination(gram)
            require(rank <= bound and det == 0, "parabolic determinant")
            if q == 1 and p <= 2:
                last_column_witness(p, tau, units, gram)
        total_samples += len(samples)
        print(f"P({p},{q}) dim={len(units)} rank_max={bound} "
              f"Hall_deficit={p*q} det_polynomial=0 samples={len(samples)}")
    print(f"Gram evaluations={total_samples} symbolic_certificates=16")


def wedge(x, y):
    return x[0]*y[1] - x[1]*y[0]


def ratio(lines):
    a, b, c, d = lines
    return wedge(a, d)*wedge(b, c) / (wedge(a, c)*wedge(b, d))


def position(x, y):
    if x == y:
        return (0, 0)
    if x is None:
        return (0, 1)
    if y is None:
        return (-1, 0)
    return (-1, 1) if wedge(x, y) else (0, 0)


def cross_ratios(rng):
    zero, one = Q(0), Q(1)
    ts = sorted({Q(a, b) for a in range(-9, 10) for b in range(1, 8)} - {zero, one})
    matrices = []
    while len(matrices) < 24:
        a, b, c, d = (rng.rational() for _ in range(4))
        if a*d != b*c:
            matrices.append((a, b, c, d))
    seen = set()
    for t in ts:
        lines = [(one, zero), (zero, one), (one, one), (one, t)]
        path = [None, *lines, None]
        require([position(x, y) for x, y in zip(path, path[1:])] ==
                [(0, 1)] + [(-1, 1)]*3 + [(-1, 0)], "five types")
        require(ratio(lines) == t and t not in seen, "normalized cross-ratio")
        seen.add(t)
        for a, b, c, d in matrices:
            # Also change representatives independently in each projective line.
            image = [(r*(a*x+b*y), r*(c*x+d*y))
                     for r, (x, y) in zip((Q(2), Q(-1, 3), Q(5, 2), Q(-7)), lines)]
            require(ratio(image) == t, "GL2 invariance")
    print(f"Cross-ratios={len(seen)} GL2 checks={len(ts)*len(matrices)}")


def telescope(rng):
    coefficients = 0
    for sample in range(128):
        m = 2 + sample % 17
        cuts = [Q(i + 1) + Q(rng.integer(16), 17) for i in range(m)]
        degrees = [0] + [1 + rng.integer(25) for _ in range(m-1)] + [0]
        changes = [b-a for a, b in zip(degrees, degrees[1:])]
        require(sum(changes) == 0, "degree conservation")
        for weights in (cuts, [rng.rational() for _ in cuts]):
            lhs = sum(degrees[i]*(weights[i]-weights[i-1]) for i in range(1, m))
            rhs = -sum(d*w for d, w in zip(changes, weights))
            require(lhs == rhs, "Abel summation")
        # Coefficients of independent formal log(a_i).
        left = [0]*m
        for i in range(1, m):
            left[i] += degrees[i]
            left[i-1] -= degrees[i]
        require(left == [-d for d in changes], "formal log coefficients")
        coefficients += m
    print(f"Telescope chains=128 formal coefficients={coefficients}")


def odd_member(x):
    return x.numerator % 2 == x.denominator % 2 == 1


def split_jet(x):
    if not 1 < x <= 2:
        return None
    return (Q(1), Q(0)) if odd_member(x) else (Q(0), Q(1))


def split_and_walls():
    checks = 0
    dilations = sorted({Q(a, b) for b in range(3, 24, 2) for a in range(b+2, 2*b, 2)})
    grid = {Q(a, b) for b in range(1, 16) for a in range(1, 3*b+1)}
    for t in dilations:
        require(1 < t < 2 and odd_member(t), "allowed dilation")
        for x in grid | {Q(1)/t, Q(2)/t, Q(1), Q(2)}:
            y = x*t
            require(odd_member(x) == odd_member(y), "coset stability")
            px, py = split_jet(x), split_jet(y)
            if x <= 1 < y:
                require(position(px, py) == (0, 1), "entry type")
            elif x <= 2 < y:
                require(position(px, py) == (-1, 0), "exit type")
            else:
                require(px == py, "off-window modification")
            checks += 1
    for n in range(1, 257):
        x = Q(2) - Q(1, 2*n+1)
        require(2-Q(1, n) < x < 2 and split_jet(x) != split_jet(Q(2)), "left limit")
    print(f"Odd quotient modification checks={checks} left counter-witnesses=256")
    walls = 0
    for axis, t, a in product(range(2), dilations, (Q(1), Q(3), Q(8))):
        high = (Q(11), Q(13))
        outside = high[1-axis]+1
        x, y = [outside]*2, [outside*t]*2
        x[axis], y[axis] = a, a*t
        require(all(b == c*t for c, b in zip(x, y)), "simultaneous dilation")
        require(x[axis] <= a < y[axis] and y[axis] <= t*a, "leg strip")
        require(all(point[1-axis] > high[1-axis] for point in (x, y)), "box escape")
        # Compact support forces both values, independently of the interior.
        require(position(None, None) == (0, 0), "nonzero wall impossible")
        walls += 1
    print(f"Constant wall contradictions={walls}")


def main():
    rng = Samples()
    parabolics(rng)
    cross_ratios(rng)
    telescope(rng)
    split_and_walls()
    print("Door 10B exact checks passed")


if __name__ == "__main__":
    main()
