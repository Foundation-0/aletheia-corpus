"""Finite checks for NORM.md. The general argument is in the note.

Every quantity is an exact integer or fraction; no floating point is used.
Run from the repository root:

    python3 research/malek-compound-norm/check.py
"""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, permutations, product
import json
from math import comb


def require(test, *detail):
    if not test:
        raise ArithmeticError(repr(detail))


def digest(values):
    return sha256(json.dumps(values, sort_keys=True, default=str).encode()).hexdigest()


def transpose(A):
    return tuple(zip(*A))


def compound(A):
    """Second permanental compound, indexed by unordered pairs in lexicographic order."""
    pairs = list(combinations(range(len(A)), 2))
    return tuple(tuple(A[i][p] * A[j][q] + A[j][p] * A[i][q] for p, q in pairs)
                 for i, j in pairs)


def mv(A, x):
    return [sum(a * b for a, b in zip(row, x)) for row in A]


def norm_square_bounds(P, scale):
    """Rational bounds lo <= ||P/scale||_2^2 <= hi for a nonnegative integer matrix P.

    lo is the larger Rayleigh quotient of P^T P and P P^T after power steps from
    the all-ones vector. hi is the Collatz-Wielandt bound for P^T P at the final
    positive vector.
    """
    T = transpose(P)
    lo = Q(0)
    for M, N in ((P, T), (T, P)):
        x = [1] * len(P)
        for _ in range(14):
            y = mv(N, mv(M, x))
            if not all(y):
                break
            x = y
        y = mv(N, mv(M, x))
        lo = max(lo, Q(sum(a * b for a, b in zip(x, y)), scale ** 2 * sum(a * a for a in x)))
        if M is P:
            hi = max(Q(b, a * scale ** 2) for a, b in zip(x, y))
    return lo, hi


def sums(P):
    return [x for M in (P, transpose(P)) for x in map(sum, M)]


def samples(n):
    idx = range(n)
    perms = list(permutations(idx))
    if n == 3:
        triples = product(perms, repeat=3)
    else:
        triples = [(tuple(idx), p, tuple(idx)) for p in perms[:20]] + [
            (p, perms[-1 - i], perms[(7 * i + 3) % len(perms)]) for i, p in enumerate(perms[:16])]
    # Averages of three permutation matrices, scaled by 3.
    return sorted({tuple(tuple(sum(p[i] == j for p in pp) for j in idx) for i in idx)
                   for pp in triples})


def envelopes():
    tested = equality = symmetric = transforms = 0
    data = []
    for n in range(3, 8):
        N, b = comb(n, 2), Q(n - 1, n)
        for M in samples(n):
            P = compound(M)
            R = Q(sum(c * c for row in M for c in row), 9) - 1
            m = b + R / (2 * N)
            row = [Q(x, 9) for x in sums(P)]
            require(sum(row) / (2 * N) == m, 'mean')
            V = sum((x - m) ** 2 for x in row) / (2 * N)
            lo, _ = norm_square_bounds(P, 9)
            require(lo >= (m + V / (1 + m)) ** 2, 'lower envelope', n, M)
            for t in sorted({Q(1, 4), Q(1, 3), Q(1, 2), Q(1, n - 1)}):
                # T_t = (1+t)J - tA, scaled to integers by 3n*den(t).
                p, q = t.numerator, t.denominator
                T = tuple(tuple(3 * (q + p) - n * p * a for a in r) for r in M)
                if min(min(r) for r in T) < 0:
                    continue
                scale = 3 * n * q
                H = compound(T)
                other = [Q(x, scale ** 2) for x in sums(H)]
                mt = b + t * t * (m - b)
                require(other == [mt + t * t * (x - m) for x in row], 'residual transform', n, t)
                gamma = ((n - 2) * t + 2 * t * t) / n
                require(mt - gamma >= Q(n - 1, 2 * n), 'denominator', n, t)
                _, hi = norm_square_bounds(H, scale ** 2)
                require(hi <= (mt + t ** 4 * V / (mt - gamma)) ** 2, 'upper envelope', n, t, M)
                if t == Q(1, n - 1):
                    ell = t
                    require(1 / (1 + m) - t ** 4 / (mt - gamma) >= Q(1, 2) - ell ** 4 / (b - ell),
                            'first form', n)
                transforms += 1
            if not V:
                equality += 1
                Ml = [[Q(a, 3) for a in r] for r in M]
                gram = {sum(x * y for x, y in zip(Ml[i], Ml[j])) for i in range(n) for j in range(n) if i != j}
                require(len(gram) == 1 and lo == m * m, 'equality', n, M)
            symmetric += M == transpose(M)
            tested += 1
            data.append([M, str(R), str(V)])
    return dict(matrices=tested, symmetric=symmetric, zero_variance=equality,
                transforms=transforms, sha256=digest(data))


def coefficient():
    """The variance coefficient at m=1, t=1/2 is 1/2-n/(4(2n-1)), smallest at n=3."""
    values = []
    for n in range(3, 200):
        b, t = Q(n - 1, n), Q(1, 2)
        mt = b + t * t / n
        gamma = ((n - 2) * t + 2 * t * t) / n
        c = Q(1, 2) - t ** 4 / (mt - gamma)
        require(c == Q(1, 2) - Q(n, 4 * (2 * n - 1)) and c >= Q(7, 20), 'coefficient', n)
        values.append(c)
    require(values[0] == Q(7, 20) and values == sorted(values), 'monotone')
    # On a rational grid the coefficient never drops below 7/20.
    grid = 0
    for n in range(3, 12):
        b = Q(n - 1, n)
        for i, j in product(range(0, 11), range(0, 11)):
            t, m = Q(i, 20), b + Q(j, 10) * (1 - b)
            mt = b + t * t * (m - b)
            gamma = ((n - 2) * t + 2 * t * t) / n
            require(1 / (1 + m) - t ** 4 / (mt - gamma) >= Q(7, 20), 'grid', n, t, m)
            grid += 1
    require(Q(-1, 4) + Q(9, 64) < 0, 'derivative')
    return dict(min_coefficient='7/20', grid=grid)


def directed():
    """A = M/2 with M below. Collatz and subinvariance bounds, then the exact roots."""
    M = ((1, 1, 0), (0, 0, 2), (1, 1, 0))
    T = tuple(tuple(2 - a for a in r) for r in M)  # T = J-(A-J)/2 = (2-M)/4 at n=3
    PA, PT = compound(M), compound(T)  # PA = 4P(A), PT = 16P(T)
    require(PA == ((0, 2, 2), (2, 0, 0), (0, 2, 2)) and PT == ((4, 4, 4), (2, 4, 4), (4, 4, 4)),
            'compounds')
    x, y = [13, 8, 13], [136, 112, 136]
    require(all(16 * a <= 13 * 4 * c for a, c in zip(mv(PA, x), x)), 'upper 13/16')
    require(all(112 * a >= 79 * 16 * c for a, c in zip(mv(PT, y), y)), 'lower 79/112')
    require(Q(13, 16) - Q(79, 112) == Q(3, 28) < Q(1, 8), 'gap')
    # Leading norm term (1-l^2)R/(2N) with l=1/2, N=3 and R = ||A-J||_F^2 = 1.
    R = sum((Q(a, 2) - Q(1, 3)) ** 2 for r in M for a in r)
    require(R == 1 and (1 - Q(1, 4)) * R / 6 == Q(1, 8), 'leading term')
    # Characteristic polynomials: lambda(lambda^2-2lambda-4), lambda(lambda^2-12lambda+8).
    def charpoly(P):
        tr = sum(P[i][i] for i in range(3))
        minors = sum(P[i][i] * P[j][j] - P[i][j] * P[j][i] for i, j in combinations(range(3), 2))
        det = sum((-1) ** (i + j + k + (i > j) + (i > k) + (j > k)) * P[0][i] * P[1][j] * P[2][k]
                  for i, j, k in permutations(range(3)))
        return tr, minors, det
    require(charpoly(PA) == (2, -4, 0) and charpoly(PT) == (12, 8, 0), 'quotients')
    # Roots 1+sqrt5 and 6+2sqrt7 divided by 4 and 16 lie in the certified intervals.
    require(Q(13, 16) >= (1 + Q(2237, 1000)) / 4 and Q(2237, 1000) ** 2 > 5 > Q(2236, 1000) ** 2,
            'sqrt5 interval')
    require(Q(79, 112) <= Q(3, 8) + Q(2645, 8000) and Q(2646, 1000) ** 2 > 7 > Q(2645, 1000) ** 2,
            'sqrt7 interval')
    return dict(upper='13/16', lower='79/112', gap='3/28', leading='1/8')


def main():
    record = dict(envelopes=envelopes(), coefficient=coefficient(), directed=directed())
    raw = json.dumps(record, sort_keys=True, default=str).encode()
    e = record['envelopes']
    print('norm: both envelopes on', e['matrices'], 'doubly stochastic matrices of orders 3..7 and',
          e['transforms'], 'nonnegative T_t;', e['zero_variance'], 'zero-variance cases')
    print('norm: coefficient >= 7/20 with equality at n=3, t=1/2; directed gap 3/28 < 1/8')
    print('PASS', sha256(raw).hexdigest())


if __name__ == '__main__':
    main()
