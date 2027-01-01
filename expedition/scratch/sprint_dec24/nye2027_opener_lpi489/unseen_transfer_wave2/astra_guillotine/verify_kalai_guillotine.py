#!/usr/bin/env python3
"""Independent exact referee for generic complete multipartite ranks.

Run with Python 3.11+. Only integers are used. Modular trials certify
attainment at specializations. Universal upper bounds require the proof.
The default run checks the saved record digest and a short regression set.
The long campaigns are separate functions and never run on startup.
"""
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from functools import cache
from hashlib import shake_256, sha256
from itertools import combinations
from operator import mul
from struct import unpack

FIELDS = (524287, 131071)  # Mersenne primes, both 3 mod 4


def check(ok, *details):
    if not ok:
        raise ValueError(details)


def draws(key, count, p):
    raw = shake_256(repr(key).encode("ascii")).digest(8 * count)
    return [x % p for x in unpack(f"<{count}Q", raw)]


def placements(a, d, p, trial=0):
    data = draws(("site", a, d, p, trial), sum(a) * d, p)
    return [data[i:i+d] for i in range(0, len(data), d)]


def graph(a):
    groups, n = [], 0
    for size in a:
        groups.append(range(n, n + size))
        n += size
    return [(u, v) for left, right in combinations(groups, 2)
            for u in left for v in right]


@cache
def masks(width, p):
    check(p in FIELDS and width < p, "packed field or width", width, p)
    one = ((1 << (64 * width)) - 1) // ((1 << 64) - 1)
    return one, one * p, one * (p + 1)


def pack(values, p):
    return sum((x % p) << (64 * j) for j, x in enumerate(values))


class Equations:
    """Streaming elimination of equations in little-endian 64-bit slots.

    On insertion each pivot tail is reduced, with no need to scale its lead.
    A working row adds at most width reduced rows times factors < p. Thus
    each slot stays below p**3 < 2**64. A pivot operation drops the leading
    slot and adds a nonnegative multiple of the old tail, so there is never
    borrowing or carrying between slots. For p=2**b-1, fold the three b-bit
    pieces, fold again, then subtract p in slots where the value is >=p.
    """
    def __init__(self, width, p, rows):
        self.p, self.width = p, width
        one, mask, guard = masks(width, p)
        b = p.bit_length()
        self.pivots = pivots = [None] * width
        self.rank = 0
        word = (1 << 64) - 1
        for v in rows:
            j = 0
            while v:
                if not (v & word):
                    skip = ((v & -v).bit_length() - 1) >> 6
                    v >>= 64 * skip
                    j += skip
                lead = (v & word) % p
                v >>= 64
                if lead:
                    prior = pivots[j]
                    if prior is None:
                        w = (v & mask) + ((v >> b) & mask) + ((v >> (2*b)) & mask)
                        w = (w & mask) + ((w >> b) & mask)
                        high = (w + one) & guard
                        pivots[j] = (p - pow(lead, -1, p), w - high + (high >> b))
                        self.rank += 1
                        break
                    inverse, tail = prior
                    v += (lead * inverse % p) * tail
                j += 1

    def solve(self, x):
        """Fill pivot coordinates in a private vector of free choices."""
        check(len(x) == self.width, "wrong vector size")
        for j in range(self.width - 1, -1, -1):
            if self.pivots[j] is not None:
                inverse, v = self.pivots[j]
                length = (v.bit_length() + 63) // 64
                row = unpack(f"<{length}Q", v.to_bytes(8 * length, "little"))
                x[j] = sum(map(mul, row, x[j+1:j+1+length])) * inverse % self.p
        return x

    def basis(self):
        for j, pivot in enumerate(self.pivots):
            if pivot is None:
                x = [0] * self.width
                x[j] = 1
                yield self.solve(x)


def equilibrium(edges, sites, p, bars=False):
    """Direct vertex equations. A column corresponds to one oriented edge."""
    d = len(sites[0])
    equations = [0] * (len(sites) * d)
    for e, (u, v) in enumerate(edges):
        i, j, shift = u * d, v * d, e * 64
        for c, (x, y) in enumerate(zip(sites[u], sites[v])):
            left, right = ((x-y) % p, (y-x) % p) if bars else (y, -x % p)
            equations[i+c] |= left << shift
            equations[j+c] |= right << shift
    return equations


def stress(n, edges, weights, p, bars=False):
    matrix = [[0] * n for _ in range(n)]
    for (u, v), w in zip(edges, weights, strict=True):
        matrix[u][v] = -w % p if bars else w
        matrix[v][u] = -w % p
        if bars:
            matrix[u][u] += w
            matrix[v][v] += w
    if bars:
        for u in range(n):
            matrix[u][u] %= p
    return matrix


def row_rank(rows, p):
    """Separate, ordinary scalar elimination for stress ranks and controls."""
    basis = {}
    for row in rows:
        z = list(row)
        for j in range(len(z)):
            c = z[j] % p
            if c:
                if j not in basis:
                    inv = pow(c, -1, p)
                    basis[j] = [v * inv % p for v in z[j+1:]]
                    break
                for i, x in enumerate(basis[j], j+1):
                    z[i] -= c * x
    return len(basis)


def annihilates(matrix, sites, p):
    cols = list(zip(*sites))
    return all(sum(map(mul, row, col)) % p == 0 for row in matrix for col in cols)


def C(x):
    return x * (x - 1) // 2 if x > 1 else 0


def bars632(a, d):
    """Stress dimension and maximum rank from PR 632, PROOF.md, Thm 1."""
    q = sum(a) - d - 1
    if q < a[0]:
        return 0, 0
    b = q - a[0]
    mu = sum(map(C, a)) - C(q + 1)
    star = sum(max(0, C(x - b + 1) - x) for x in a[1:]) - a[0]
    tri = -1
    if len(a) >= 3:
        t = 2 * q - sum(a[:3])
        tri = sum(C(i + j - q + 1) for i, j in combinations(a[:3], 2))
        tri -= C(1 - t) + sum(a[:3])
    loss = max(0, mu, star, tri)
    if loss == mu:
        return 0, 0
    if max(mu, star, tri) < 0:
        rho = q
    elif loss == tri and a[1] + a[2] >= q:
        rho = 4 * (t // 2)
    else:
        rho = 2 * b
    return loss - mu, rho


def branch(a, m):
    """Sorted parts. Keep lines, which cost zero, for the support test."""
    kill = (0, 0, ())
    if m < 2 or a[0] >= m:
        return kill
    if len(a) < 2 or sum(a[:2]) <= m:
        return 1, m, a
    t = 2*m - sum(a[:3])
    if (len(a) >= 3 and t <= 0) or (len(a) >= 4 and a[3] > t):
        return kill
    if len(a) >= 3 and a[1] + a[2] > m:
        return 3, 2*t, (t, t, t) + a[3:]
    b = m - a[0]
    drop = sum(max(0, x - b) for x in a[1:])
    if drop > a[0] - b:
        return kill
    return 2, m-drop, (a[0]-drop,) + tuple(min(x, b) for x in a[1:])


def cascade(a, m):
    """Quotient one forced intersection at a time, with re-sorting."""
    while m >= 2 and a[0] < m:
        r = sum(a[:2]) - m
        if r <= 0:
            return m, a
        a = tuple(sorted((a[0]-r, a[1]-r) + a[2:], reverse=True))
        m -= r
    return 0, ()


def prediction(a, m):
    label, size, core = branch(a, m)
    s = max(0, C(size) - sum(map(C, core)))
    rho = 2 * min(size//2, size-core[0]) if s else 0
    return label, s, rho


def pair_estimate(a, m):
    return max(0, C(m) - sum(map(C, a)) +
               sum(C(x+y-m) for x, y in combinations(a, 2)))


def span_tests(a, m):
    if m < 2:
        return a[0] == 1, False
    cost = sum(map(C, a))
    small = sum(a[:2]) <= m + 1
    return (cost <= C(m) and (a[0] == m or small), cost < C(m) and small)


def frames(a, d, p, attempt):
    """Use a sparse coordinate chart for large cases, with the same sites.

    Right GL_d action makes the first d rows the standard basis for H.
    To sparsify R as well, translate row d to zero and apply the inverse
    of I - 1 q^T. Both changes preserve the respective row dependencies.
    """
    sites = placements(a, d, p, attempt)
    if sum(a) <= 14 or d >= len(sites):
        return sites, sites
    sites[:d] = [[int(i == j) for j in range(d)] for i in range(d)]
    q = sites[d]
    if (1-sum(q)) % p == 0:
        return sites, sites
    scale = pow(1-sum(q), -1, p)
    affine = []
    for row in sites:
        factor = (sum(row)-1)*scale % p
        affine.append([(x+factor*y) % p for x, y in zip(row, q)])
    return sites, affine


def direct(a, d, p, stats, *, sparse=False):
    n = sum(a)
    edges = graph(a)
    m = n-d
    label, s, rho = prediction(a, m)
    sr, _ = bars632(a, d)
    target = (len(edges)-s, len(edges)-sr)
    tag = a, d, p
    for attempt in range(5):
        if sparse:
            sites, bar_sites = frames(a, d, p, attempt)
        else:
            sites = bar_sites = placements(a, d, p, attempt)
        eq = Equations(len(edges), p, equilibrium(edges, sites, p))
        rh = eq.rank
        rr = Equations(len(edges), p, equilibrium(edges, bar_sites, p, True)).rank
        check(rh <= target[0] and rr <= target[1], "rank exceeded", tag, rh, rr, target)
        if (rh, rr) != target:
            stats["rank_resamples"] += 1
            continue
        span, red = span_tests(a, m)
        full = C(n) - C(m)
        check(rh <= rr and (rh == full) == span, "rank or span", tag)
        odd = m % 2 and 2*a[0] < m and s >= 2
        if s:
            stack = []
            for sample in range(6):
                x = eq.solve(draws(("stress", tag, attempt, sample), len(edges), p))
                omega = stress(n, edges, x, p)
                check(annihilates(omega, sites, p), "not in kernel", tag)
                rank = row_rank(omega, p)
                check(rank <= rho, "stress exceeds formula", tag, rank, rho)
                stack.extend(omega)
                if rank == rho and all(x) and (not odd or row_rank(stack, p) == m):
                    break
            else:
                stats["stress_resamples"] += 1
                continue
            stats["supported_edges"] += len(edges)
            stats["max_rank_attained"] += 1
            stats["odd_kernel"] += int(bool(odd))
        check(red == (rh == full and s > 0), "redundancy", tag)
        check((rho == m and m > 0) == (m > 0 and m % 2 == 0 and
              2*a[0] <= m and sum(map(C, a)) < C(m)), "full skew", tag)
        stats["B" + str(label)] += 1
        stats["strict"] += int(rh < rr)
        stats["matrix_pairs"] += 1
        return rh, rr, rho
    raise RuntimeError(("specializations exhausted", tag, target, rho))


def partitions(n):
    """Descending partitions by incrementing the last non-unit part's tail."""
    a = [n]
    while a:
        yield tuple(a)
        tail = 0
        while a and a[-1] == 1:
            a.pop()
            tail += 1
        if not a:
            return
        a[-1] -= 1
        repeat, rem = divmod(tail+1, a[-1])
        a += [a[-1]] * repeat
        if rem:
            a.append(rem)


# Each entry is (parts, bar dimension, expected Hermitian rank).
PARITY = (
    ((12, 9, 6), 11, 6), ((12, 9, 6, 2), 13, 6), ((13, 8, 8, 2), 14, 6),
    ((16, 12, 9), 15, 10), ((16, 12, 9, 4), 19, 10),
    ((8, 6, 3), 7, 2), ((9, 7, 3), 8, 2), ((10, 7, 4), 9, 2),
    ((13, 11, 7), 13, 6), ((8, 7, 4), 8, 2),
)
GAPS = {((4, 4, 1), 3): (20, 21), ((8, 6, 2, 2, 2), 10): (139, 144),
        ((3, 3), 2): (8, 9), ((3, 3, 3), 4): (26, 26), ((4, 4, 4), 5): (45, 45)}
BAD_IE = {((4, 4, 4), 7): 1, ((3,)*5, 11): 1, ((5,)*4, 14): 11,
          ((4,)*11, 38): 4}


def campaigns():
    tasks = set()
    for n in range(2, 27):
        for i, a in enumerate(partitions(n)):
            if len(a) < 2:
                continue
            if n <= 14:
                for d in range(1, n):
                    tasks.add((a, d, FIELDS[0]))
                    if n <= 10:
                        tasks.add((a, d, FIELDS[1]))
            else:
                cliff = (sum(a[:4]) + i % 3 - 1) // 2
                choices = (1, 2, 3, 4, n-cliff, n-a[0]-1,
                           n-sum(a[:2])+1, n//2, n-1, 2, 3, 1+i % (n-1))
                d = max(1, min(n-1, choices[(i*7+n) % len(choices)]))
                tasks.add((a, d, FIELDS[0]))
    special = set(BAD_IE) | set(GAPS)
    # The direct sweep predates the last two Hermitian witness substitutions.
    seeds = [(a, d) for a, d, _ in PARITY[:8]] + [((5,)*3, 5), ((3,)*3, 3)]
    for a, d in seeds:
        special.update(((a, d), (a, d+1)))
    for k in range(5, 11):
        for a in [(2,)*k, (3,)*k, (15, 3, 2)+(1,)*(k-3),
                  (6, 3, 3, 3)+(2,)*(k-4), (7, 5, 4, 3)+(1,)*(k-4)]:
            n = sum(a)
            for m in {1, a[0]+1, sum(a[:2])-1, (sum(a[:4])+1)//2, n-3}:
                special.add((a, n-m))
    for a in [(6, 3, 3, 3, 3), (6, 3, 3, 3, 3, 3), (6, 4, 3, 3),
              (4, 2, 2, 2), (9, 5, 5, 4, 4), (8, 5, 5, 2), (7, 6, 6, 3),
              (7, 6, 5, 3, 2), (5, 5, 5, 4, 2), (5, 4, 3, 2, 2, 1, 1, 1, 1, 1)]:
        n = sum(a)
        for m in range(a[0]-1, sum(a[:2])+2):
            special.add((a, n-m))
    for a in [(1,)*7, (2, 1), (3, 3, 1, 1), (8, 7, 4), (2,)*8]:
        for d in (sum(a), sum(a)+2):
            special.add((a, d))
    for a, d in special:
        for p in FIELDS:
            tasks.add((a, d, p))
    return sorted(tasks)


def batch(tasks, *, sparse=False):
    counts, records = Counter(), []
    for a, d, p in tasks:
        m = sum(a) - d
        rh, rr, rho = direct(a, d, p, counts, sparse=sparse)
        if (a, d) in GAPS:
            check((rh, rr) == GAPS[a, d], "published gap", a, d)
        if (a, d) in BAD_IE:
            check(pair_estimate(a, m) == BAD_IE[a, d] and rh == len(graph(a)),
                  "unguarded IE control", a, d)
        if m > a[0]:
            if len(a) >= 3 and sum(a[:3]) > 2*m:
                counts["proper_triple"] += 1
            if len(a) >= 4:
                excess = sum(a[:4]) - 2*m
                if excess in (-1, 0, 1):
                    counts[f"S4={excess}"] += 1
                if sum(a[:4]) > 3*m:
                    counts["proper_quad"] += 1
            if pair_estimate(a, m) != C(sum(a))-sum(map(C, a))-rh:
                check(branch(a, m)[0] == 0, "survivor IE", a, d)
                counts["direct_proper_bad_IE"] += 1
        records.append((rh, rr, rho))
    return counts, records


def sweep():
    tasks = campaigns()
    counts, receipt = Counter(), sha256()
    unique = {a for a, d, p in tasks}
    check(len(unique) >= 10000, "not enough distinct partitions")
    print("distinct partitions", len(unique), "profiles", len({t[:2] for t in tasks}),
          "k=5..10", [sum(len(a) == k for a in unique) for k in range(5, 11)], flush=True)
    chunks = [tasks[i:i+20] for i in range(0, len(tasks), 20)]
    with ProcessPoolExecutor(max_workers=4) as pool:
        for chunk, (part, results) in zip(chunks, pool.map(batch, chunks), strict=True):
            counts.update(part)
            receipt.update(repr(list(zip(chunk, results, strict=True))).encode("ascii"))
    check(all(counts[key] for key in ("B0", "B1", "B2", "B3", "proper_quad",
              "S4=-1", "S4=0", "S4=1")), "coverage", counts)
    print("direct", sorted(counts.items()))
    print("direct records sha256", receipt.hexdigest(), flush=True)


def hermitian_equations(edges, affine, p):
    """Impose Omega [1 P] = 0 with one real diagonal and two slots per edge.

    Slots are ordered by component. Neither the row sums nor the real
    diagonal are eliminated in advance. Conjugation negates the i component.
    """
    n, e = len(affine), len(edges)
    incidence = [[] for _ in affine]
    for h, (u, v) in enumerate(edges):
        incidence[u].append((v, h, 1))
        incidence[v].append((u, h, -1))
    for u, nbrs in enumerate(incidence):
        for col in zip(*affine):
            re = col[u] << (64*u)
            im = 0
            for v, h, sign in nbrs:
                re |= col[v] << (64*(n+h))
                im |= ((sign*col[v]) % p) << (64*(n+e+h))
            yield re
            yield im


def complex_rank(real, imag, p):
    # Restriction of scalars from F_p[i] doubles the rank.
    check(p % 4 == 3, "reducible i")
    block = [x + [-t for t in y] for x, y in zip(real, imag)]
    block.extend(y + x for x, y in zip(real, imag))
    q, rem = divmod(row_rank(block, p), 2)
    check(rem == 0, "realification")
    return q


def hermitian(a, d, p, goal=None):
    edges = graph(a)
    n, e = sum(a), len(edges)
    sites = placements(a, d, p)
    affine = [[1] + row for row in sites]
    sym = Equations(e, p, equilibrium(edges, sites, p, True))
    skew = Equations(e, p, equilibrium(edges, affine, p))
    both = Equations(n+2*e, p, hermitian_equations(edges, affine, p))
    sr, rs = bars632(a, d)
    _, sh, rh = prediction(a, n-d-1)
    sizes = (e-sym.rank, e-skew.rank, both.width-both.rank)
    check(sizes == (sr, sh, sr+sh), "Hermitian dimension", a, d, sizes)
    # Check each independent solution of the direct system projects into
    # the two ordinary kernels, including the free real diagonal.
    for sol in both.basis():
        x, y = sol[n:n+e], sol[n+e:]
        re = stress(n, edges, [-w for w in x], p, True)
        im = stress(n, edges, y, p)
        check(all(re[i][i] == sol[i] for i in range(n)) and
              annihilates(re, affine, p) and annihilates(im, affine, p),
              "Hermitian projection", a, d)
    re = stress(n, edges, sym.solve(draws(("real", a, d), e, p)), p, True)
    im = stress(n, edges, skew.solve(draws(("imag", a, d), e, p)), p)
    check(annihilates(re, affine, p) and annihilates(im, affine, p), "lift", a, d)
    got = row_rank(re, p), row_rank(im, p), complex_rank(re, im, p)
    check(got[:2] == (rs, rh), "component ranks", a, d, got, rs, rh)
    if goal is not None:
        check(got == (goal-2, goal, goal), "parity", a, d, got)
        if goal == 2:
            check((sr, sh) == (0, 1), "separation", a, d)
    return sizes, got


def hermitian_suite():
    total = 0
    for p in FIELDS:
        for a, d, target in PARITY:
            sizes, ranks = hermitian(a, d, p, target)
            if p == FIELDS[0]:
                print("parity", a, d, sizes, ranks, flush=True)
            total += 1
        for n in range(2, 9):
            for a in partitions(n):
                if len(a) > 1:
                    for d in range(1, n):
                        hermitian(a, d, p)
                        total += 1
        # Whole-isotropic restrictions would wrongly predict zero real stresses.
        check(hermitian((2,)*4, 3, p)[0][0] == 6, "diagonal control")
        total += 1
    print("Hermitian systems", total, flush=True)


def symbolic_sweep():
    total = proper = bad = survived = 0
    for n in range(2, 31):
        for a in partitions(n):
            if len(a) < 2:
                continue
            cost = sum(map(C, a))
            for m in range(1, n):
                total += 1
                label, size, core = branch(a, m)
                check((size, core) == cascade(a, m), "cascade", a, m)
                s = max(0, C(size) - sum(map(C, core)))
                if a[0] < m:
                    proper += 1
                    ie = pair_estimate(a, m)
                    bad += int(s != ie)
                    if label:
                        survived += 1
                        check(s == ie, "guarded pair formula", a, m, s, ie)
                full = s == C(m) - cost
                check(span_tests(a, m) == (full, full and s > 0), "span", a, m)
                check(s >= bars632(a, n-m)[0], "order", a, m)
    check(bad > 0, "unguarded pair formula should fail")
    print("integer profiles", total, "proper", proper, "IE guarded", survived,
          "unguarded failures on proper parts", bad, flush=True)


def bounds():
    # Cross-multiply the two ratios, including equality at the last rank.
    tests = 0
    for m in range(4, 81):
        for largest in range(2, m):
            cap = min(m//2, m-largest)
            big = largest if largest*2 > m else 0
            for r in range(1, cap+1):
                num = C(m-2*r) - C(big-r)
                den = C(m) - C(big)
                for a in range(2, min(cap, largest)+1):
                    diff = C(a)*num - C(a-r)*den
                    check(diff > 0 if r < cap else diff == 0, "ratio", m, largest, a, r)
                    tests += 1
    for n in range(2, 101):
        for u in range(1, n):
            z = C(2*u+1)*C(n) - C(u)*(C(2*n+1)-2)
            check(z*(n-1) >= 3*u*(n-u)*C(n) >= 3*(n-1)*C(n), "odd", n, u)
            tests += 1
    print("incidence inequalities", tests)


def binary_suite():
    """Fresh scalar elimination in characteristic two with x^16+x^12+x^3+x+1."""
    order = (1 << 16) - 1
    log, power = [-1]*(order+1), []
    x = 1
    for j in range(order):
        check(log[x] == -1 and x, "short binary orbit", j)
        log[x] = j
        power.append(x)
        x <<= 1
        if x > order:
            x ^= 0x1100B
    check(x == 1, "binary period")
    power *= 2

    def eliminate(matrix, width, choice=None):
        pivot = {}
        for v in matrix:
            for j in range(width):
                if v[j]:
                    h = log[v[j]]
                    if j not in pivot:
                        pivot[j] = [power[log[y]+order-h] if y else 0 for y in v]
                        break
                    for k, y in enumerate(pivot[j][j:], j):
                        if y:
                            v[k] ^= power[h+log[y]]
        if choice is not None:
            for j in sorted(pivot, reverse=True):
                val = 0
                for k, y in enumerate(pivot[j][j+1:], j+1):
                    if y and choice[k]:
                        val ^= power[log[y]+log[choice[k]]]
                choice[j] = val
        return len(pivot)

    tasks = {(a, d) for n in range(2, 10) for a in partitions(n) if len(a) > 1
             for d in range(1, n)}
    tasks.update(GAPS)
    tasks.update([((4, 4, 4), 7), ((3,)*5, 11), ((6, 3, 3, 3, 3), 10),
                  ((5, 5, 5), 6), ((3, 3, 3), 4), ((4,)*4, 8)])
    for a, d in sorted(tasks):
        n = sum(a)
        edges = graph(a)
        _, s, rho = prediction(a, n-d)
        for trial in range(4):
            pts = placements(a, d, order+1, trial)
            mat = [[0]*len(edges) for _ in range(n*d)]
            for j, (u, v) in enumerate(edges):
                for c in range(d):
                    mat[u*d+c][j] = pts[v][c]
                    mat[v*d+c][j] = pts[u][c]
            w = draws(("binary", a, d, trial), len(edges), order+1)
            dim = len(edges) - eliminate(mat, len(edges), w)
            check(dim >= s, "binary rank excess", a, d)
            if dim != s:
                continue
            omega = [[0]*n for _ in range(n)]
            for (u, v), value in zip(edges, w):
                omega[u][v] = omega[v][u] = value
            for row in omega:
                for col in zip(*pts):
                    val = 0
                    for x, y in zip(row, col):
                        if x and y:
                            val ^= power[log[x]+log[y]]
                    check(not val, "binary equilibrium", a, d)
            got = eliminate(omega, n)
            check(got <= rho, "binary stress rank excess", a, d)
            if got == rho and (not s or all(w)):
                break
        else:
            raise RuntimeError(("binary trials exhausted", a, d))
    print("GF(2^16) direct profiles", len(tasks), flush=True)


def check_saved_ranks():
    """Match formula predictions to the historical matrix receipt, without elimination."""
    saved = "599f39666200452f508defdd619c19ae596bef4d2cf07f0771577b4510cee1cb"
    tasks = campaigns()
    digest = sha256()
    for start in range(0, len(tasks), 20):
        records = []
        for a, d, p in tasks[start:start+20]:
            n = sum(a)
            e = C(n) - sum(map(C, a))
            _, s, rho = prediction(a, n-d)
            sr, _ = bars632(a, d)
            records.append(((a, d, p), (e-s, e-sr, rho)))
        digest.update(repr(records).encode("ascii"))
    check(digest.hexdigest() == saved, "saved rank records", digest.hexdigest())
    print("predictions matched saved records", len(tasks), saved)


def check_pencil(p):
    """For eight pairs and m=5, certify rank four at every projective parameter."""
    a, d = (2,)*8, 11
    edges = graph(a)
    sites = placements(a, d, p)
    system = Equations(len(edges), p, equilibrium(edges, sites, p))
    check(len(edges)-system.rank == 2, "pencil dimension", p)
    x, y = [stress(16, edges, w, p) for w in system.basis()]
    check(row_rank(sites, p) == 11 and row_rank(x+y, p) == 5 and
          annihilates(x, sites, p) and annihilates(y, sites, p), "pencil kernel", p)
    z = [[(u+v) % p for u, v in zip(r, s)] for r, s in zip(x, y)]

    def pfaffian(w, i, j, k, l):
        return w[i][j]*w[k][l] - w[i][k]*w[j][l] + w[i][l]*w[j][k]

    # If these Pfaffians span all binary quadratics, they have no common
    # projective zero even over the algebraic closure. The odd size caps rank.
    rows = []
    for indices in combinations(range(16), 4):
        xx, yy, zz = (pfaffian(w, *indices) for w in (x, y, z))
        rows.append((xx, zz-xx-yy, yy))
    check(row_rank(rows, p) == 3, "Pfaffian span", p)


def quick_check():
    check_saved_ranks()
    cases = set(GAPS) | set(BAD_IE) | {
        ((1,)*6, 1), ((2,)*8, 11), ((2, 2, 2, 1), 3), ((2,)*4, 4),
        ((3, 2, 2, 2), 5), ((3, 1, 1), 2), ((2, 1), 3),
    }
    for a, d in cases:
        m = sum(a)-d
        label, size, core = branch(a, m)
        check((size, core) == cascade(a, m), "cascade", a, d)
        if label:
            check(pair_estimate(a, m) == prediction(a, m)[1], "pair count", a, d)
    for p in FIELDS:
        counts, _ = batch([(a, d, p) for a, d in sorted(cases)], sparse=True)
        check(all(counts[key] for key in ("B0", "B1", "B2", "B3", "proper_quad",
              "S4=-1", "S4=0", "S4=1", "odd_kernel")), "coverage", counts)
        check_pencil(p)
        ranks = [hermitian(a, d, p, goal)[1] for a, d, goal in (PARITY[0], PARITY[5])]
        check(hermitian((2,)*4, 3, p)[0][0] == 6, "diagonal control", p)
        print("prime", p, "direct pairs", counts["matrix_pairs"],
              "pencil OK, Hermitian ranks", ranks, "diagonal OK")
    print("PASS")


if __name__ == "__main__":
    quick_check()
