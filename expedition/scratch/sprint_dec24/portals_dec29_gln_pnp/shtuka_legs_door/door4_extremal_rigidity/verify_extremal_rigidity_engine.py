#!/usr/bin/env python3
"""Door 4. Exact standard-library oracle. No project imports or input files.

Use pos(P,Q) on validated Jet objects. solve_legs(n, legs) returns either a
labelled depth path (including both ends) or None. Every positive path
constructs coordinate jets. Tests in main run under ordinary and optimized
Python. All vector spaces in the rank engine use rational row bases.
"""

from __future__ import annotations

from bisect import bisect_left
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations_with_replacement, permutations, product
from math import prod


class Failure(ValueError):
    """Rejected certificate or malformed input."""


def require(ok, message):
    if not ok:
        raise Failure(message)


def reject(name, f):
    try:
        f()
    except Failure:
        return
    raise Failure(f"planted fault accepted: {name}")


def rational(x):
    require(type(x) in (int, Q), "exact rationals required")
    return Q(x)


def eye(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def dot(x, y):
    return sum((a * b for a, b in zip(x, y, strict=True)), Q(0))


def transpose(a):
    return tuple(zip(*a, strict=True))


def matmul(a, b):
    bt = transpose(b)
    return tuple(tuple(dot(row, col) for col in bt) for row in a)


def rref(rows, n):
    a = [[rational(v) for v in row] for row in rows]
    require(all(len(row) == n for row in a), "wrong row width")
    k = 0
    for j in range(n):
        p = next((i for i in range(k, len(a)) if a[i][j]), None)
        if p is None:
            continue
        a[k], a[p] = a[p], a[k]
        a[k] = [v / a[k][j] for v in a[k]]
        for i, row in enumerate(a):
            if i != k and row[j]:
                a[i] = [x - row[j] * y for x, y in zip(row, a[k], strict=True)]
        k += 1
    return tuple(tuple(row) for row in a[:k])


def rank(rows, n):
    return len(rref(rows, n))


def inverse(a):
    n = len(a)
    b = rref([tuple(x) + y for x, y in zip(a, eye(n), strict=True)], 2 * n)
    require(tuple(row[:n] for row in b) == eye(n), "singular matrix")
    return tuple(row[n:] for row in b)


def determinant(a):
    n = len(a)
    b = [list(map(rational, row)) for row in a]
    require(all(len(row) == n for row in b), "determinant needs a square matrix")
    value = Q(1)
    for k in range(n):
        i = next((j for j in range(k, n) if b[j][k]), None)
        if i is None:
            return Q(0)
        if i != k:
            b[i], b[k] = b[k], b[i]
            value = -value
        value *= b[k][k]
        for j in range(k+1, n):
            c = b[j][k] / b[k][k]
            for l in range(k, n):
                b[j][l] -= c*b[k][l]
    return value


def psd(a, *, strict=False):
    """Exact symmetric Schur complements, including zero diagonal pivots."""
    b = tuple(tuple(map(rational, row)) for row in a)
    if b != transpose(b):
        return False
    while b:
        d, v = b[0][0], b[0][1:]
        if d < 0 or (not d and (strict or any(v))):
            return False
        b = tuple(tuple(x - (u * w / d if d else 0)
                        for x, w in zip(row[1:], v, strict=True))
                  for row, u in zip(b[1:], v, strict=True))
    return True


def diagonal(weights):
    return tuple(tuple(w * e for e in row)
                 for w, row in zip(weights, eye(len(weights)), strict=True))


def bounded(h, f, c):
    """The full operator inequality F^t H F <= c^2 H."""
    c = rational(c)
    require(c >= 0 and psd(h, strict=True), "invalid norm bound")
    gram = matmul(transpose(f), matmul(h, f))
    return psd(tuple(tuple(c*c*x - y for x, y in zip(row, g, strict=True))
                     for row, g in zip(h, gram, strict=True)))


def polar(h, b):
    return matmul(transpose(b), matmul(inverse(h), b))


def quad(h, x):
    return dot(x, tuple(dot(row, x) for row in h))


# ---- Finite jets and Mobius tables ----

@dataclass(frozen=True)
class Jet:
    """Include the whole space and at least one zero level."""
    n: int
    levels: tuple

    def __post_init__(self):
        require(type(self.n) is int and self.n >= 0, "invalid dimension")
        spaces = tuple(rref(b, self.n) for b in self.levels)
        require(len(spaces) >= 2 and len(spaces[0]) == self.n and not spaces[-1],
                "jet endpoints")
        for a, b in zip(spaces, spaces[1:]):
            require(rank(a + b, self.n) == len(a), "jet is not decreasing")
        while len(spaces) > 2 and not spaces[-2]:
            spaces = spaces[:-1]
        object.__setattr__(self, "levels", spaces)

    def degree(self):
        return sum(map(len, self.levels[1:]))

    def profile(self):
        return tuple(len(a) - len(b) for a, b in zip(self.levels, self.levels[1:]))


def split_jet(depths, basis=None):
    n = len(depths)
    require(all(type(k) is int and k >= 0 for k in depths), "invalid depth")
    b = eye(n) if basis is None else tuple(basis)
    require(len(b) == n, "wrong basis length")
    return Jet(n, tuple(tuple(row for k, row in zip(depths, b, strict=True) if k >= i)
                        for i in range(max(depths, default=0) + 2)))


def table(p, q):
    require(p.n == q.n, "ambient spaces differ")
    d = tuple(tuple(len(a) + len(b) - rank(a + b, p.n) for b in q.levels)
              for a in p.levels)
    m = tuple(tuple(d[i][j] - d[i+1][j] - d[i][j+1] + d[i+1][j+1]
                    for j in range(len(q.levels) - 1))
              for i in range(len(p.levels) - 1))
    require(all(v >= 0 for row in m for v in row), "diamond")
    require(tuple(map(sum, m)) == p.profile() and tuple(map(sum, transpose(m))) == q.profile(),
            "row or column marginal")
    require(sum(map(sum, m)) == p.n, "total mass")
    return d, m


def pos(p, q):
    _, m = table(p, q)
    values = tuple(sorted(j - i for i, row in enumerate(m)
                          for j, k in enumerate(row) for _ in range(k)))
    require(len(values) == p.n and sum(values) == q.degree() - p.degree(), "first moment")
    return values


def types(n, legs):
    require(type(n) is int and n >= 0, "invalid dimension")
    result = []
    for leg in legs:
        v = tuple(leg)
        require(len(v) == n and all(type(k) is int for k in v) and any(v),
                "each leg must have n integer entries and be nontrivial")
        result.append(tuple(sorted(v)))
    return tuple(result)


def successors(state, moves):
    """One sorted old profile, one multiset. Enumerate feasible matchings."""
    remaining = Counter(moves)
    out = []
    def visit(i):
        if i == len(state):
            yield tuple(out)
            return
        for v in remaining:
            x = state[i] + v
            if not remaining[v] or x < 0:
                continue
            if i and state[i] == state[i-1] and x < out[-1]:
                continue
            remaining[v] -= 1
            out.append(x)
            yield from visit(i+1)
            out.pop()
            remaining[v] += 1
    yield from visit(0)


def solve_legs(n, legs):
    """Exact existence test for any number of legs. Return a split witness.

    Sorted states quotient out simultaneous relabelling. Backpointers store
    the unsorted target for each edge so labels can be recovered even at ties.
    """
    legs = types(n, legs)
    if sum(map(sum, legs)):
        return None
    zero = (0,) * n
    states = {zero}
    parents = []
    for moves in legs:
        current = {}
        for old in sorted(states):
            for raw in successors(old, moves):
                current.setdefault(tuple(sorted(raw)), (old, raw))
        if not current:
            return None
        parents.append(current)
        states = current.keys()
    if zero not in states:
        return None
    edges, state = [], zero
    for layer in reversed(parents):
        state, raw = layer[state]
        edges.append((state, raw))
    path = [zero]
    for old, raw in reversed(edges):
        labels = sorted(range(n), key=path[-1].__getitem__)
        require(tuple(path[-1][i] for i in labels) == old, "broken backpointer")
        row = [0] * n
        for i, x in zip(labels, raw, strict=True):
            row[i] = x
        path.append(tuple(row))
    verify_path(n, legs, path)
    return tuple(path)


def strata(n, legs):
    """Dimension -> number of feasible sequences of joint multiplicity tables.

    These are incidence strata of chains on the fixed space (before any
    quotient by GL). One matching per table, no multiplicity for labellings.
    """
    legs = types(n, legs)
    zero = (0,)*n
    layers = {zero: Counter({0: 1})}
    for moves in legs:
        targets = {}
        for old, source in layers.items():
            for new in successors(old, moves):
                # Matrix entries allowed by the old filtration but lost upon
                # imposing preservation of the new filtration as well.
                fiber = sum(old[i] >= old[j] and new[i] < new[j]
                            for i, j in product(range(n), repeat=2))
                result = targets.setdefault(tuple(sorted(new)), Counter())
                for d, count in source.items():
                    result[d+fiber] += count
        layers = targets
    return dict(sorted(layers.get(zero, {}).items()))


def verify_path(n, legs, path):
    legs = types(n, legs)
    require(len(path) == len(legs)+1 and path[0] == path[-1] == (0,)*n, "path endpoints")
    for entry in path:
        require(len(entry) == n and all(type(x) is int and x >= 0 for x in entry), "bad depth")
    for a, b, leg in zip(path, path[1:], legs):
        require(tuple(sorted(y-x for x, y in zip(a, b, strict=True))) == leg, "wrong increments")


def verify_chain(n, legs, flags):
    legs = types(n, legs)
    require(len(flags) == len(legs)+1 and flags[0] == flags[-1] == split_jet((0,)*n),
            "compact endpoints")
    for p, q, label in zip(flags, flags[1:], legs):
        require(pos(p, q) == label and pos(q, p) == tuple(sorted(-x for x in label)),
                "position or antisymmetry")
    require(sum(map(sum, legs)) == 0, "compact degree")


def check_windows(scales, flags, t):
    """Exact endpoint and open-cell test for a specified rational dilation."""
    a = tuple(map(rational, scales))
    t = rational(t)
    require(t > 1 and len(flags) == len(a)+1 and all(x > 0 for x in a)
            and all(t*x < y for x, y in zip(a, a[1:])), "overlap or invalid scales")
    walls = sorted([*a, *(t*x for x in a)])
    sample = [*walls, *((x+y)/2 for x, y in zip([Q(0), *walls], [*walls, (walls or [1])[-1]+Q(1)]))]
    for mu in sample:
        p, q = flags[bisect_left(a, mu/t)], flags[bisect_left(a, mu)]
        hits = [i for i, x in enumerate(a) if x < mu <= t*x]
        if hits:
            i = hits[0]
            require((p, q) == (flags[i], flags[i+1]), "dilation boundary convention")
            require(pos(p, q) == pos(flags[i], flags[i+1]), "wrong window")
        else:
            require(p == q, "drift outside legs")
    return len(sample)


def brute(n, legs):
    """Independent finite reference. Retain every label and every permutation."""
    states = {(0,)*n}
    for leg in legs:
        states = {tuple(x+y for x, y in zip(s, v, strict=True))
                  for s in states for v in permutations(leg)
                  if all(x+y >= 0 for x, y in zip(s, v, strict=True))}
    return (0,)*n in states


def test_jets():
    bases = (eye(3), ((1, Q(1, 2), 0), (0, 1, Q(-2, 3)), (1, 0, 1)))
    depths = ((0, 0, 0), (0, 1, 2), (3, 1, 0), (0, 3, 3), (2, 0, 1))
    jets = [split_jet(a, b) for b in bases for a in depths]
    for p, q in product(jets, repeat=2):
        d, m = table(p, q)
        e, k = table(q, p)
        require(d == transpose(e) and m == transpose(k), "transposed intersections")
        require(pos(p, q) == tuple(sorted(-v for v in pos(q, p))), "antisymmetry")
        require((pos(p, q) == (0,)*3) == (p == q), "diagonal position")
    for a, b in product(depths, repeat=2):
        require(pos(split_jet(a, bases[1]), split_jet(b, bases[1])) ==
                tuple(sorted(y-x for x, y in zip(a, b, strict=True))), "basis invariance")
    require(pos(split_jet(()), split_jet(())) == (), "empty rank")
    z = split_jet((0, 0))
    lines = [Jet(2, (eye(2), (v,), ())) for v in [(1, 0), (0, 1), (Q(1, 2), 1)]]
    # Three distinct lines in a plane cannot all be coordinate lines.
    flags = (z, *lines, z)
    labels = ((0, 1), (-1, 1), (-1, 1), (-1, 0))
    verify_chain(2, labels, flags)
    verify_chain(2, ((1, 0), (0, -1)), (z, lines[0], z))
    cells = sum(check_windows((1, 2, 3, 5), flags, t)
                for t in (Q(101, 100), Q(5, 4), Q(149, 100)))
    path = solve_legs(2, labels)
    require(path is not None, "missing coordinate representative")
    verify_chain(2, labels, tuple(map(split_jet, path)))
    require(solve_legs(2, ()) == ((0, 0),), "no legs")
    require(solve_legs(1, ((-1,), (1,))) is None, "negative prefix")
    require(solve_legs(1, ((1,),)) is None, "unclosed total")
    bad = ((0, 2), (-1, 1), (-2, 0))
    require(sum(map(sum, bad)) == 0 and solve_legs(2, bad) is None, "three-leg obstruction")
    # Hermitian alternative: A=diag(2,0), B has off-diagonal squared 3/4,
    # C=-A-B. Check characteristic polynomial from trace and determinant.
    for x, y, u, spectrum in ((2, 0, 0, bad[0]), (Q(-1, 2), Q(1, 2), Q(3, 4), bad[1]),
                               (Q(-3, 2), Q(-1, 2), Q(3, 4), bad[2])):
        require((x+y, x*y-u) == (sum(spectrum), prod(spectrum)), "spectral comparison")
    reject("silent leg", lambda: solve_legs(2, [(0, 0)]))
    reject("truncated label", lambda: solve_legs(2, [(1,)]))
    reject("negative depth", lambda: verify_path(1, ((-1,), (1,)), ((0,), (-1,), (0,))))
    reject("swapped sign", lambda: verify_chain(2, ((-1, 0), *labels[1:]), flags))
    reject("open endpoints", lambda: verify_chain(2, labels[:-1], flags[:-1]))
    reject("false nesting", lambda: Jet(2, (eye(2), ((1, 0),), ((0, 1),), ())))
    reject("overlap", lambda: check_windows((1, 2, 3, 5), flags, Q(8, 5)))
    reject("inexact input", lambda: split_jet((0,), (("1.0",),)))
    for n in (2, 3, 4):
        plus = (0,)*(n-1)+(1,)
        minus = (-1,)+(0,)*(n-1)
        require(strata(n, [plus, minus]) == {n-1: 1}, "line stratum")
        if n == 2:
            require(strata(n, [plus, plus, minus, minus]) == {1: 1, 2: 1}, "two strata")
    require(strata(2, bad) == {} and strata(2, labels) == {3: 1}, "chain dimensions")
    total = accepted = 0
    for n, length in ((2, 3), (2, 4), (3, 4)):
        limit = 2 if length == 3 else 1
        alphabet = [v for v in combinations_with_replacement(range(-limit, limit+1), n) if any(v)]
        for spec in product(alphabet, repeat=length):
            total += 1
            path = solve_legs(n, spec)
            require((path is not None) == brute(n, spec), "solver disagrees with enumeration")
            require(bool(strata(n, spec)) == (path is not None), "stratum mismatch")
            if path is not None:
                accepted += 1
                verify_chain(n, spec, tuple(map(split_jet, path)))
    print(f"jets: {len(jets)**2} ordered pairs, {cells} dilation probes, non-split chain PASS")
    print(f"moduli: {total} sequences vs labelled enumeration, {accepted} realized; balanced obstruction PASS")


# ---- Finite groups, represented by their full multiplication tables ----

def groups():
    for n in (3, 4):
        yield f"S{n}", tuple(permutations(range(n))), lambda x, y: tuple(x[i] for i in y)

    # r^i s^j with s r s^-1 = r^-1, s^2 = 1 or r^2.
    for name, twist in (("D8", 0), ("Q8", 2)):
        def mult(x, y, t=twist):
            i, j = x
            k, l = y
            return ((i + (-1)**j * k + t*j*l) % 4, (j+l) % 2)
        yield name, tuple(product(range(4), range(2))), mult

    def sl(x, y):
        a, b, c, d = x
        e, f, g, h = y
        return tuple(v % 3 for v in (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h))
    yield "SL2(F3)", tuple((a, b, c, d) for a, b, c, d in product(range(3), repeat=4)
                          if (a*d-b*c) % 3 == 1), sl


def group_table(elements, multiply):
    idx = {x: i for i, x in enumerate(elements)}
    n = len(elements)
    require(len(idx) == n, "repeated element")
    tab = tuple(tuple(idx[multiply(x, y)] for y in elements) for x in elements)
    r = range(n)
    e, = [x for x in r if tab[x] == tuple(r) and all(tab[y][x] == y for y in r)]
    inv = tuple(row.index(e) for row in tab)
    require(all(tab[inv[i]][i] == e for i in r), "inverse")
    require(all(tab[tab[i][j]][k] == tab[i][tab[j][k]] for i, j, k in product(r, repeat=3)),
            "associativity")
    return tab, inv, e


def test_groups():
    expected = {"S3": 6, "S4": 24, "D8": 8, "Q8": 8, "SL2(F3)": 24}
    for name, elements, multiply in groups():
        tab, inv, e = group_table(elements, multiply)
        n = len(tab)
        require(n == expected[name], "order")
        r = range(n)
        b = tuple(tuple(int(x == e) for x in row) for row in tab)
        require(transpose(b) == b and rank(b, n) == n, "symmetric perfect trace")
        # H=I for coefficient trace. For regular trace, H=nI.
        for k in (1, n):
            h = diagonal([k]*n)
            bk = tuple(tuple(k*x for x in row) for row in b)
            require(polar(h, bk) == h, "group polarity")
            # Nuclear trace score on SPD forms, normalized by k.
            require(trace(h) + k*k*trace(inverse(h)) == 2*k*n, "group optimum")
        for g in r:
            # Permutations are exact orthogonal maps for both forms.
            left, right = tab[g], tuple(tab[i][g] for i in r)
            ad = tuple(tab[left[i]][inv[g]] for i in r)
            require(all(sorted(p) == list(r) for p in (left, right, ad)), "group isometry")
            require(all(b[ad[i]][ad[j]] == b[i][j] for i, j in product(r, repeat=2)),
                    "conjugation lost trace")
        # u = sum g, u*u = n*u. This saturates the sharp bound sqrt(n).
        uu = Counter(x for row in tab for x in row)
        require([uu[i] for i in r] == [n]*n, "convolution")
        for k in (1, n):
            norm_u_sq, norm_uu_sq = k*n, k*sum(v*v for v in uu.values())
            require((norm_uu_sq <= norm_u_sq**2) == (k == n), "convolution threshold")
        # Integral lattice Z[G] has unit, integral products and perfect trace.
        require(all(type(x) is int and 0 <= x < n for row in tab for x in row)
                and inverse(b) == b, "group order certificate")
        involutions = sum(i != e and i == inv[i] for i in r)
        require(involutions == {"S3": 3, "S4": 9, "D8": 5, "Q8": 1, "SL2(F3)": 1}[name],
                "wrong group presentation")
        print(f"{name}: order {n}, {involutions} involutions, all actions and trace PASS; "
              f"sharp convolution constant squared {n}")


# ---- Matrix algebras, weighted Frobenius norms, filtered matrix units ----

def scale(c, x):
    c = rational(c)
    return tuple(c*a for a in x)


def mm(x, y, n):
    return tuple(sum(x[i*n+k] * y[k*n+j] for k in range(n))
                 for i, j in product(range(n), repeat=2))


def linear(f, d):
    """Columns of a linear map in the ordered coordinate basis."""
    return transpose(tuple(f(e) for e in eye(d)))


def trace_pair(n):
    return tuple(tuple(int(j == (i % n)*n + i//n) for j in range(n*n))
                 for i in range(n*n))


def trace(a):
    return sum(row[i] for i, row in enumerate(a))


def score(h):
    require(psd(h, strict=True), "height domain")
    return trace(h) + trace(inverse(h))


def submult_matrix_weights(n, weights):
    """Exact iff criterion for positive diagonal Gram on M_n."""
    require(len(weights) == n*n and all(w > 0 for w in weights), "weights")
    return all(weights[i*n+k] <= weights[i*n+j]*weights[j*n+k]
               for i, j, k in product(range(n), repeat=3))


def matrix_probes(w):
    """Nonzero trace probes in the matrix-unit basis, in degrees 1, 2, 3."""
    r = range(len(w))
    self_dual = all(w[i][j] == -w[j][i] for i, j in product(r, repeat=2))
    unit = all(w[i][i] >= 0 for i in r)
    triple = all(w[i][j]+w[j][k]+w[k][i] >= 0 for i, j, k in product(r, repeat=3))
    return self_dual, unit, triple


def graded_units(n):
    """Weight at phase s on E_ij. Shift s to s+1, conjugate by the cycle."""
    indices = tuple(product(range(n), repeat=2))
    def w(s, i, j):
        return (i+s) % n - (j+s) % n
    for s in range(n):
        grades = tuple(tuple(w(s, i, j) for j in range(n)) for i in range(n))
        require(all(matrix_probes(grades)), "trace probe")
        for i, j in indices:
            require(w(s, i, i) == 0 and w(s, i, j) == -w(s, j, i), "unit or dual grade")
            for k in range(n):
                require(w(s, i, j)+w(s, j, k) == w(s, i, k), "product grade")
            for step in range(n):
                require(w(s+step, i, j) == w(s, (i+step) % n, (j+step) % n), "phase transport")
        b = trace_pair(n)
        for a in range(-n, n+1):
            low = [i for i, ij in enumerate(indices) if w(s, *ij) <= a]
            opp = [i for i, ij in enumerate(indices) if w(s, *ij) <= -a-1]
            require(all(b[i][j] == 0 for i in low for j in opp)
                    and len(low) + rank([b[j] for j in opp], n*n) == n*n, "filtered polar")
    require(w(0, 0, n-1) != w(1, 0, n-1), "constant phase")


def test_matrices():
    for n in (2, 3, 4):
        d = n*n
        b = trace_pair(n)
        factors = tuple(2**i for i in range(n))
        weights = tuple(Q(x*x, y*y) for x, y in product(factors, repeat=2))
        h = diagonal(weights)
        require(psd(h, strict=True) and b == transpose(b) and inverse(b) == b, "matrix trace")
        require(polar(h, b) == h and submult_matrix_weights(n, weights), "matrix metric")
        identity = tuple(int(i == j) for i, j in product(range(n), repeat=2))
        require(quad(h, identity) == n, "unit cost")
        require(score(eye(d)) == 2*d < score(h), "free strict minimum")
        # The vectors E_ij have squared budgets w_ij. Hadamard saturation.
        require(prod(weights) == 1 and all(quad(h, e) == w
                for e, w in zip(eye(d), weights, strict=True)), "determinant certificate")
        require(determinant(h) == prod(weights), "log-det optimum")
        competitor = [list(row) for row in h]
        competitor[0][1] = competitor[1][0] = Q(1, 4)
        require(psd(competitor, strict=True) and determinant(competitor) == Q(3, 4),
                "strict off-diagonal log-det loss")
        graded_units(n)
        print(f"M{n}(Q): det 1, phase period {n}, Frobenius submultiplicative, unit squared {n}")
    # Signed symmetries and a non-orthogonal involution. Two-sided shortness.
    f = (0, 2, Q(1, 2), 0)
    sign = (1, 0, 0, -1)
    h = diagonal((1, Q(1, 4), 4, 1))
    b = trace_pair(2)
    actions = []
    for g in (f, sign):
        left = linear(lambda x: mm(g, x, 2), 4)
        right = linear(lambda x: mm(x, g, 2), 4)
        for a in (left, right, matmul(left, right)):
            require(matmul(a, a) == eye(4) and bounded(h, a, 1), "active generator")
            require(matmul(transpose(a), matmul(h, a)) == h, "isometry")
            actions.append(a)
    require(not bounded(eye(4), actions[0], 1), "identity should be infeasible")
    # Solve ten homogeneous isometry equations per action on symmetric entries.
    sym = list(combinations_with_replacement(range(4), 2))
    basis = [tuple(tuple(int((i, j) in ((r, s), (s, r))) for j in range(4))
                   for i in range(4)) for r, s in sym]
    constraints = []
    for a in (actions[0], actions[1], actions[3], actions[4]):
        columns = []
        for k in basis:
            shifted = matmul(transpose(a), matmul(k, a))
            columns.append(tuple(shifted[i][j] - k[i][j] for i, j in sym))
        constraints.extend(transpose(columns))
    require(rank(constraints, 10) == 9, "feasible forms must be a single ray")
    require(trace(h) == trace(inverse(h)) == Q(25, 4) and score(h) == Q(25, 2), "optimum")
    # For tr(H) - log det(H), the scalar stationarity equation is t tr(h) = 4.
    t_log = Q(4) / trace(h)
    require(t_log == Q(16, 25), "biased optimizer")
    for t in (Q(1, 3), Q(1), Q(2), t_log):
        ht = tuple(scale(t, row) for row in h)
        require(score(ht) - score(h) == Q(25, 4)*(t-1)**2/t, "height gap")
        require(determinant(ht) == t**4 and trace(ht) == t*trace(h), "log-det ray data")
        require((polar(ht, b) == ht) == (t == 1), "scale duality")
        require(submult_matrix_weights(2, tuple(ht[i][i] for i in range(4))) == (t >= 1),
                "scale product")
    # Transport needs feasibility of the pullback, not a loose bound on F.
    loose = (2, 0, 0, 1)
    ad = linear(lambda x: mm(mm(loose, x, 2), (Q(1, 2), 0, 0, 1), 2), 4)
    require(bounded(eye(4), ad, 2) and not bounded(eye(4), ad, 1), "loose transport")
    reject("wrong conjugator", lambda: require(bounded(h, ad, 1), "transport"))
    reject("scalar drift", lambda: require(polar(diagonal((2,)*4), b) == diagonal((2,)*4), "dual"))
    reject("singular Gram", lambda: bounded(diagonal((1, 0)), eye(2), 1))
    require(not psd(((0, 1), (1, 0))), "zero pivot with coupling")
    print("active M2: rank 9/10, unique height 25/2; loose conjugator and scalar drift rejected")


def test_obstructions():
    # A skew degree matrix automatically passes all pair probes.
    # The triple E01,E12,E20 has trace 1 in total degree -1.
    skew = ((0, 0, 1), (0, 0, 0), (-1, 0, 0))
    require(matrix_probes(skew) == (True, True, False), "missing triple obstruction")
    e = eye(9)
    require(mm(e[1], e[5], 3) == e[2] and skew[0][2] > skew[0][1]+skew[1][2],
            "multiplication escaped the degree")
    h = eye(2)
    b = ((0, 1), (1, 0))
    require(polar(h, b) == h and score(h) == 4, "quadratic trace optimum")
    # Same basis, generator budget, functional tau(a+b*u)=b, Gram and height.
    # u^2=-1 gives a field, u^2=0 gives a nilpotent ideal.
    for square in (-1, 0):
        def times(x, y, k=square):
            a, c = x
            d, e = y
            return (a*d+k*c*e, a*e+c*d)
        u = (0, 1)
        left_u = linear(lambda x: times(u, x), 2)
        require(bounded(h, left_u, 1) and quad(h, u) == 1, "generator shortness")
        require(tuple(tuple(times(x, y)[1] for y in eye(2)) for x in eye(2)) == b, "trace")
        require(times(u, u) == (square, 0), "quadratic relation")
        x = (1, 1)
        require(quad(h, times(x, x)) == (4 if square == -1 else 5), "minimal product witness")
        if square == 0:
            reject("nilpotent multiplication",
                   lambda: require(quad(h, times(x, x)) <= quad(h, x)**2, "product"))
        else:
            vectors = tuple(product(range(-2, 3), repeat=2))
            for x, y in product(vectors, repeat=2):
                require(quad(h, times(x, y)) == quad(h, x)*quad(h, y), "complex norm")
    # Traces on Q and Q x Q. The latter is nonzero but degenerate.
    for k, trace_form in ((1, ((0,),)), (2, diagonal((1, 0)))):
        h0 = eye(k)
        require(rank(trace_form, k) == k-1 and score(h0) == 2*k, "one-dimensional radical")
        reject("degenerate polar", lambda: require(polar(h0, trace_form) == h0, "polarity"))
    # Convex, geodesically convex and nonconstant but with a flat minimum.
    def flat(t):
        return max(0, t-2, 1/t-1)
    require([flat(Q(i, 2)) for i in range(1, 6)] == [1, 0, 0, 0, Q(1, 2)], "flat interval")
    require(all(bounded(((k,),), eye(1), 1) for k in (1, 2)), "two optimizers")
    # Strictly convex, normalized to the wrong scale: vector 1 is short,
    # but the unique optimum h=1/4 violates both product and trace tests.
    hbad = ((Q(1, 4),),)
    require(quad(hbad, (1,)) <= 1 and polar(hbad, eye(1)) != hbad
            and quad(hbad, (1,)) > quad(hbad, (1,))**2, "unconditional implication")
    require(bounded(hbad, eye(1), 1), "scalar operator")
    require(score(diagonal((1,))) == 2 and score(hbad) > 2, "height bias detectable")
    require(quad(diagonal((4,)), (1,)) > 1, "unit obstruction in dimension one")
    print("sharp faults: dual numbers 5 > 4, trace radicals 1D/2D, flat interval, biased scale PASS")


def test_quotient():
    # Fixed labels (+,+,-,-) in dimension two. Give each transition a
    # nonnegative rational cost equal to 1 + half its post-step spread.
    p, m = (0, 1), (-1, 0)
    z = (0, 0)
    layers = [{z}]
    edges = []
    for moves in (p, p, m, m):
        arcs = []
        for old in sorted(layers[-1]):
            for raw in successors(old, moves):
                new = tuple(sorted(raw))
                arcs.append((old, new, 1 + Q(new[-1]-new[0], 2)))
        edges.append(arcs)
        layers.append({v for _, v, _ in arcs})
    require(list(map(len, layers)) == [1, 1, 2, 1, 1], "quotient layers")
    h = [{s: Q(0) for s in layer} for layer in layers]
    for t in reversed(range(4)):
        for s in layers[t]:
            h[t][s] = min(c + h[t+1][v] for u, v, c in edges[t] if u == s)
    def check_potential(values):
        require(values[-1][z] == 0 and all(values[t][u]-values[t+1][v] <= c
                for t, layer in enumerate(edges) for u, v, c in layer), "inconsistent potential")
    check_potential(h)
    flow_path = (z, p, (1, 1), p, z)
    flow_cost = sum(next(c for u, v, c in arcs if (u, v) == flow_path[t:t+2])
                    for t, arcs in enumerate(edges))
    require(h[0][z] == flow_cost == 5, "primal-dual gap")
    faulty = [layer.copy() for layer in h]
    faulty[1][p] += Q(1, 7)
    reject("inflated quotient potential", lambda: check_potential(faulty))
    print("quotient graph: 6 vertices, 6 arcs, potential = unit-flow cost = 5 PASS")


def main():
    test_matrices()
    test_groups()
    test_obstructions()
    test_jets()
    test_quotient()
    print("DOOR4 EXACT ORACLE PASS")


if __name__ == "__main__":
    main()
