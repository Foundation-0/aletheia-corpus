"""Finite checks for CAPACITIES.md. The general arguments are in the note.

Every quantity is an exact integer. Run from the repository root:

    python3 research/saxton-yu-capacities/check.py
"""
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, permutations, product
import json
from math import ceil, comb, factorial, prod


def require(test, *detail):
    if not test:
        raise ArithmeticError(repr(detail))


def digest(values):
    return sha256(json.dumps(values, sort_keys=True, default=str).encode()).hexdigest()


def slack(rows, weights, caps):
    """Largest c with sum_{N(S)} b_j >= sum_S a_i + |S| - 1 + c for every nonempty S."""
    return min(sum(caps[j] for j in range(len(caps)) if any(rows[i][j] for i in S))
               - sum(weights[i] for i in S) - len(S) + 1
               for n in range(1, len(rows) + 1) for S in combinations(range(len(rows)), n))


def minors(rows, weights, caps):
    """Nonzero maximal permanents of the repeated matrix, by labelled slot sets."""
    slots = [j for j, b in enumerate(caps) for _ in range(b)]
    flat = [r for r, w in zip(rows, weights) for _ in range(w)]
    found = []
    for cols in combinations(range(len(slots)), len(flat)):
        value = sum(prod(r[slots[j]] for r, j in zip(flat, pi)) for pi in permutations(cols))
        if value:
            found.append((frozenset(cols), value))
    return found


def missed(rows, caps, constants):
    return sum(all(sum(a * x for a, x in zip(r, point)) != c for r, c in zip(rows, constants))
               for point in product(*(range(b + 1) for b in caps)))


def box_minimum(caps, degree):
    return min(prod(b + 1 - e for b, e in zip(caps, exps))
               for exps in product(*(range(b + 1) for b in caps)) if sum(exps) == degree)


def greedy_box(caps, degree):
    """Fill B-D units into the largest capacities first."""
    rest, out = sum(caps) - degree, []
    for b in sorted(caps, reverse=True):
        r = min(b, rest)
        out.append(r + 1)
        rest -= r
    return prod(out)


def schonheim(B, D, c):
    return 1 if c == 0 else ceil(B * schonheim(B - 1, D, c - 1) / (B - D))


def unequal_grids():
    families = vanishing = evaluations = coefficients = 0
    counts = []
    for caps, weights in [((2, 1), (1, 1)), ((2, 2), (2, 1)), ((1, 2, 2), (2, 1)),
                          ((1, 1, 1, 1), (1, 1)), ((2, 1, 1), (1, 1, 1))]:
        B, D = sum(caps), sum(weights)
        floor = box_minimum(caps, D)
        require(floor == greedy_box(caps, D), 'greedy evaluation', caps, D)
        for rows in product(product((-1, 0, 1), repeat=len(caps)), repeat=len(weights)):
            c = slack(rows, weights, caps)
            if c < 0:
                continue
            families += 1
            found = minors(rows, weights, caps)
            M = len(found)
            require(M >= max(c + 1, -(-comb(B, c) // comb(B - D, c)), schonheim(B, D, c)),
                    'labelled minors', rows, caps, weights)
            for gone in combinations(range(B), c):
                require(any(g.isdisjoint(gone) for g, _ in found), 'deletion', rows, gone)
            # Each surviving permanent is prod(e_j!) times the coefficient of x^e,
            # recovered here by mixed finite differences of the product of forms.
            slots = [j for j, b in enumerate(caps) for _ in range(b)]
            for g, value in found:
                e = [sum(slots[j] == i for j in g) for i in range(len(caps))]
                diff = sum((-1) ** (D - sum(z)) * prod(comb(a, i) for a, i in zip(e, z)) *
                           prod(sum(a * x for a, x in zip(r, z)) ** w for r, w in zip(rows, weights))
                           for z in product(*(range(a + 1) for a in e)))
                require(diff == value, 'polarization', rows, caps, g)
                coefficients += 1
            for constants in product((0, 1), repeat=len(rows)):
                size = missed(rows, caps, constants)
                require(size >= floor, 'missed points', rows, weights, caps, size, floor)
                evaluations += 1
                vanishing += size == floor
            counts.append([c, M])
    require(schonheim(6, 2, 3) == 6 and -(-comb(6, 3) // comb(4, 3)) == 5, 'recursion gain')
    # Loss of a single slot permits cancellation; positive characteristic is excluded.
    require(not minors(((1, 1), (1, -1)), (1, 1), (1, 1)), 'one-slot failure')
    require(factorial(3) % 3 == 0 and minors(((1,),), (3,), (3,))[0][1] == 6, 'factorial')
    return dict(families=families, coefficients=coefficients, assignments=evaluations,
                attained=vanishing, sha256=digest(counts))


def two_rows():
    """M >= floor((c+2)^2/4) for two unit-weight rows, sharp at c+3 columns (1,+-1)."""
    columns = [v for v in product((-1, 0, 1, 2), repeat=2) if any(v)]
    tested = 0
    best = {}
    for n in range(3, 7):
        for chosen in combinations_with_replacement(columns, n):
            rows = tuple(zip(*chosen))
            c = slack(rows, (1, 1), (1,) * n)
            if c < 0:
                continue
            M = sum(a[0] * b[1] + a[1] * b[0] != 0 for a, b in combinations(chosen, 2))
            require(M >= (c + 2) ** 2 // 4, 'two rows', chosen)
            best[c] = min(best.get(c, M), M)
            tested += 1
    for c in range(0, 8):
        n = c + 3
        cols = [(1, 1)] * ((n + 1) // 2) + [(1, -1)] * (n // 2)
        rows = tuple(zip(*cols))
        require(slack(rows, (1, 1), (1,) * n) == c, 'sharp slack', c)
        M = sum(a[0] * b[1] + a[1] * b[0] != 0 for a, b in combinations(cols, 2))
        require(M == (c + 2) ** 2 // 4, 'sharp count', c)
    require(all(best[c] == (c + 2) ** 2 // 4 for c in best), 'search minimum', best)
    return dict(tested=tested, minimum_by_slack=best)


def covers(rows, caps, constants):
    """Cover, inclusion-minimal, and every coordinate used."""
    return (missed(rows, caps, constants) == 0 and
            all(missed(rows[:i] + rows[i + 1:], caps, constants[:i] + constants[i + 1:]) > 0
                for i in range(len(rows))) and
            all(any(r[j] for r in rows) for j in range(len(caps))))


def levels(n):
    """n affine functions of n-1 bits permuting the n levels at every vertex.

    Each function is (coefficients, constant)."""
    if n == 1:
        return [((), 0)]
    if n == 3:
        return [((-1, -1), 2), ((-1, 1), 1), ((2, 0), 0)]
    h = n // 2
    F = levels(h)
    bits = h - 1
    out = []
    for f, c in F:   # first copy: + h z, z is the last bit
        out.append((f + (0,) * bits + (h,), c))
    for f, c in F:   # second copy: + h(1-z)
        out.append(((0,) * bits + f + (-h,), c + h))
    return out


def sharp_mixed():
    # Ternary-Boolean family of size k+3 on {0,1,2} x {0,1}^(2k+1).
    for k in range(5):
        caps = (2, 1) + (1, 1) * k
        rows = [(1, -1) + (0, 0) * k] * 2 + [
            (0, 0) + (0, 0) * j + (1, -1) + (0, 0) * (k - j - 1) for j in range(k)]
        rows.append((1, 2) + (1, 1) * k)
        constants = [0, 1] + [0] * k + [2 + k]
        require(len(rows) == (sum(caps) + 1) // 2 + 1 == k + 3 and covers(rows, caps, constants),
                'ternary family', k)
    # Boolean cube family of size ceil(n/2)+1.
    for n in range(1, 10):
        rows = [tuple(int(j == 2 * i) - int(j == 2 * i + 1) for j in range(n)) for i in range(n // 2)]
        constants = [0] * len(rows)
        for t in range(n // 2, (n + 1) // 2 + 1):
            rows.append((1,) * n)
            constants.append(t)
        require(len(rows) == (n + 1) // 2 + 1 and covers(rows, (1,) * n, constants), 'cube', n)
    # Level permutations for n = 2^a and 3*2^a.
    sizes = (2, 3, 4, 6, 8, 12)
    for n in sizes:
        F = levels(n)
        require(len(F) == n and all(len(f) == n - 1 for f, _ in F), 'shape', n)
        for z in product((0, 1), repeat=n - 1):
            require(sorted(sum(a * b for a, b in zip(f, z)) + c for f, c in F) == list(range(n)),
                    'permutation', n, z)
        require(all(any(f[j] for f, _ in F) for j in range(n - 1)), 'bits used', n)
    # Combined grids: keep all but the last equation in each factor, sum the residuals.
    combos = 0
    for parts, ternary in [((2,), True), ((3,), False), ((2, 3), False), ((3,), True),
                           ((4,), False), ((2, 2), True), ((4,), True)]:
        caps, rows, constants, residual, residual_const = [], [], [], [], 0
        for n in parts:
            F = levels(n)
            caps += [n - 1] + [1] * (n - 1)
            local = len(caps) - n
            for f, c in F[:-1]:
                rows.append((local, (1,) + tuple(-a for a in f), c))
            f, c = F[-1]
            residual.append((local, (1,) + tuple(-a for a in f)))
            residual_const += c
        if ternary:
            local = len(caps)
            caps += [2, 1]
            rows.append((local, (1, -1), 0))
            rows.append((local, (1, -1), 1))
            residual.append((local, (1, 2)))
            residual_const += 2
        width = len(caps)

        def place(start, coeffs):
            v = [0] * width
            v[start:start + len(coeffs)] = coeffs
            return v
        full = [tuple(place(s, co)) for s, co, _ in rows]
        cons = [c for _, _, c in rows]
        last = [0] * width
        for s, co in residual:
            for i, a in enumerate(co):
                last[s + i] += a
        full.append(tuple(last))
        cons.append(residual_const)
        B = sum(caps)
        require(len(full) == -(-B // 2) + 1 and covers(full, tuple(caps), cons), 'combined', parts, ternary)
        combos += 1
    # Four levels times two: at least 1 + max b_j = 4 members, not 3.
    caps = (3, 1)
    planes = set()
    for a, b in product(range(-3, 4), repeat=2):
        if (a, b) == (0, 0):
            continue
        for c in range(-12, 13):
            pts = frozenset(p for p in product(range(4), range(2)) if a * p[0] + b * p[1] == c)
            if pts:
                planes.add((pts, (a != 0, b != 0)))
    planes = sorted(planes, key=lambda x: (sorted(x[0]), x[1]))
    everything = frozenset(product(range(4), range(2)))
    small = 0
    for size in (1, 2, 3):
        for fam in combinations(planes, size):
            if frozenset().union(*(p for p, _ in fam)) != everything:
                continue
            if not all(any(u[j] for _, u in fam) for j in range(2)):
                continue
            if any(frozenset().union(*(p for i, (p, _) in enumerate(fam) if i != r)) == everything
                   for r in range(size)):
                continue
            small += 1
    require(small == 0, 'four by two')
    require(1 + max(caps) == 4 > -(-sum(caps) // 2) + 1, 'stronger')
    return dict(ternary_k_max=4, cube_to=9, level_sizes=list(sizes), combined=combos,
                four_by_two_hyperplanes=len(planes))


def main():
    record = dict(grids=unequal_grids(), two_rows=two_rows(), covers=sharp_mixed())
    raw = json.dumps(record, sort_keys=True, default=str).encode()
    g, t = record['grids'], record['two_rows']
    print('capacities:', g['families'], 'weighted families,', g['coefficients'],
          'surviving coefficients,', g['assignments'], 'missed-point counts')
    print('capacities: two-row bound on', t['tested'], 'column multisets, minimum by slack',
          t['minimum_by_slack'], '; sharp covers and level permutations')
    print('PASS', sha256(raw).hexdigest())


if __name__ == '__main__':
    main()
