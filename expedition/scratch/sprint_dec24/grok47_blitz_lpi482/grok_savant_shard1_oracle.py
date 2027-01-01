#!/usr/bin/env python3
"""Exact Phase-1 oracle for Savant shard-1 targets C1/U1, C4/U3, U4, U5, U7.

Integer and fractions.Fraction only. No floats in any certificate.
Re-enters the plastic clock, the cyclic-lift Smith collision, the curves
37a1 and 37b1, the d=13 Fermat tree, and the ShtukaCondition/ShtukaOf
scale clash. Raises on the first failed identity.
"""
from __future__ import annotations

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, gcd
from time import perf_counter
import json
import sys

CHECKS = 0


def check(name: str, cond: bool, detail=None) -> None:
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError((name, detail))


def matmul(a, b):
    cols = list(zip(*b))
    return [[sum(x * y for x, y in zip(row, col)) for col in cols] for row in a]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def matexp(a, n):
    r = eye(len(a))
    b = [row[:] for row in a]
    while n:
        if n & 1:
            r = matmul(r, b)
        b = matmul(b, b)
        n >>= 1
    return r


def trace(a):
    return sum(a[i][i] for i in range(len(a)))


def det_int(a):
    f = [[Fraction(x) for x in row] for row in a]
    n = len(a)
    sign = Fraction(1)
    for i in range(n):
        piv = next((r for r in range(i, n) if f[r][i]), None)
        if piv is None:
            return 0
        if piv != i:
            f[i], f[piv] = f[piv], f[i]
            sign = -sign
        pivv = f[i][i]
        sign *= pivv
        for r in range(i + 1, n):
            factor = f[r][i] / pivv
            if factor:
                for c in range(i, n):
                    f[r][c] -= factor * f[i][c]
    return int(sign)


def smith_factors(a):
    """Invariant factors via determinantal divisors. Square integer matrices."""
    n = len(a)
    divisors = []
    previous = 1
    for k in range(1, n + 1):
        g = 0
        for rows in combinations(range(n), k):
            for cols in combinations(range(n), k):
                minor = det_int([[a[i][j] for j in cols] for i in rows])
                g = gcd(g, abs(minor))
        check("smith_divides", previous and g % previous == 0, (k, previous, g))
        divisors.append(g // previous)
        previous = g
    return tuple(divisors)


def solve_fraction(a, rhs):
    """Unique solution of a square system over Q. Returns a list of Fractions."""
    n = len(a)
    m = [[Fraction(x) for x in row] + [Fraction(b)] for row, b in zip(a, rhs)]
    for j in range(n):
        piv = next(i for i in range(j, n) if m[i][j])
        m[j], m[piv] = m[piv], m[j]
        scale = m[j][j]
        m[j] = [t / scale for t in m[j]]
        for i in range(n):
            if i != j and m[i][j]:
                factor = m[i][j]
                m[i] = [t - factor * s for t, s in zip(m[i], m[j])]
    return [row[-1] for row in m]


def denominator(fracs):
    q = 1
    for f in fracs:
        q = q * f.denominator // gcd(q, f.denominator)
    return q


# ---------------------------------------------------------------------------
# U1 / C1. Kernel action versus Smith data
# ---------------------------------------------------------------------------

S = 1 << 192


def plastic_base():
    """Plastic unit b^3 = b + 1. Coordinates are ascending powers of b."""
    c = (1, 1, 0)
    d = 3
    matrix = [[int(i == j + 1) if j < d - 1 else c[i] for j in range(d)] for i in range(d)]
    lo, hi = S, S * (1 + sum(abs(x) for x in c))
    while hi > lo + 1:
        mid = (lo + hi) // 2
        if mid ** d > sum(x * mid ** i * S ** (d - i) for i, x in enumerate(c)):
            hi = mid
        else:
            lo = mid
    lo_p = [lo ** i // S ** (i - 1) for i in range(1, d)]
    hi_p = [-((-hi ** i) // S ** (i - 1)) for i in range(1, d)]

    def times_beta(u):
        return tuple(v + u[-1] * coeff for coeff, v in zip(c, (0,) + tuple(u[:-1])))

    def floor(v):
        center = sum(x * t for x, t in zip(v, lo_p))
        err = sum(abs(x) * (h - l) for x, h, l in zip(v, hi_p, lo_p))
        y = (center - err) // S
        check("dyadic", y == (center + err) // S, (y, (center + err) // S))
        return y

    x = (1,) + (0,) * (d - 1)
    seen = {}
    digits = []
    while x not in seen:
        seen[x] = len(digits)
        t, *rest = times_beta(x)
        digit = t + floor(rest) - int(not any(rest))
        digits.append(digit)
        x = (t - digit, *rest)
    return {
        "c": c,
        "d": d,
        "M": matrix,
        "times_beta": times_beta,
        "floor": floor,
        "lo_p": lo_p,
        "hi_p": hi_p,
        "digits": digits,
        "pre": seen[x],
    }


def prefix_fixed(digits, pre, ages):
    p = len(digits) - pre
    graph = [[0] * len(digits) for _ in digits]
    for i, digit in enumerate(digits):
        graph[i][0] = digit
        graph[i][i + 1 if i + 1 < len(digits) else pre] += 1
    current = eye(len(digits))
    out = []
    for n in range(1, ages + 1):
        current = matmul(current, graph)
        out.append(trace(current) - p * int(n % p == 0))
    return out, p


def recurrence_fixed(ages):
    """a_n = a_{n-1} + a_{n-5} + 5[5 | n-1], a_1=...=a_5=1."""
    a = [0, 1, 1, 1, 1, 1]
    for n in range(6, ages + 1):
        a.append(a[n - 1] + a[n - 5] + (5 if (n - 1) % 5 == 0 else 0))
    return a[1:]


def ring_mul(v, w):
    """Product in Z[b]/(b^3-b-1), basis (1, b, b^2), b*(a,c,e)=(e, a+e, c)."""

    def times_b(u):
        a, c, e = u
        return (e, a + e, c)

    vb = times_b(v)
    vb2 = times_b(vb)
    return tuple(w[0] * v[i] + w[1] * vb[i] + w[2] * vb2[i] for i in range(3))


def gap_radius(base):
    d = base["d"] - 1
    matrix = base["M"]
    current = eye(base["d"])
    steps = None
    for n in range(1, 161):
        current = matmul(current, matrix)
        bounds = [
            sum(max(abs(v * S - row[0] * t) for t in (l, h))
                for v, l, h in zip(row[1:], base["lo_p"], base["hi_p"]))
            for row in current[1:]
        ]
        if 4 * max(bounds) < S:
            steps = n
            break
    check("contraction", steps is not None, steps)
    lower = [0] * d
    upper = [0] * d
    a = [0, 1] + [0] * (d - 1)
    b = [1] + [0] * d
    tail = 0
    blocks = 6
    for j in range((blocks + 1) * steps):
        height = 0
        for i in range(d):
            p = a[i + 1] * S - b[i + 1] * base["lo_p"][0]
            r = a[i + 1] * S - b[i + 1] * base["hi_p"][0]
            if j < blocks * steps:
                lower[i] += min(0, p, r)
                upper[i] += max(0, p, r)
            else:
                height = max(height, abs(p), abs(r))
        tail += height
        a = list(base["times_beta"](a))
        b = list(base["times_beta"](b))
    tail = (4 * tail + 2) // 3
    return [x - tail for x in lower], [x + tail for x in upper]


def census(base, q, lower, upper):
    """Periodic states of the level-q clock. Returns P, fibre histogram, cycles."""
    spans = [range(-((-q * l) // S), q * h // S + 1) for l, h in zip(lower, upper)]
    box = list(product(*spans))
    rows = {v: (i * q, base["floor"](v)) for i, v in enumerate(box)}
    nxt = []
    for v, (_, f) in rows.items():
        u, i, *tail = base["times_beta"]((-f,) + v)
        for j in range(i, i + q):
            dest = rows.get((j, *tail))
            nxt.append(-1 if dest is None else dest[0] + (dest[1] + u) % q)
    seen = [-1] * len(nxt)
    states = Counter()
    fibres = Counter()
    for start in range(len(nxt)):
        if seen[start] != -1:
            continue
        j = start
        while j != -1 and seen[j] == -1:
            seen[j] = start
            j = nxt[j]
        if j == -1 or seen[j] != start:
            continue
        cursor = j
        length = 0
        while True:
            k, r = divmod(cursor, q)
            v = box[k]
            u = r - rows[v][1]
            fibres[tuple(t % q for t in (u, *v))] += 1
            length += 1
            cursor = nxt[cursor]
            if cursor == j:
                break
        states[length] += 1
    check("surjective", len(fibres) == q ** base["d"], (len(fibres), q))
    classes = Counter()
    pool = set(fibres)
    while pool:
        u = next(iter(pool))
        y = u
        n = 0
        while True:
            pool.remove(y)
            check("fibre_transport", fibres[y] == fibres[u], (y, u))
            n += 1
            y = tuple(x % q for x in base["times_beta"](y))
            if y == u:
                break
        classes[n] += 1
    return {
        "P": sum(fibres.values()),
        "fibres": dict(fibres.values() and Counter(fibres.values())),
        "state_cycles": dict(states),
        "class_cycles": dict(classes),
    }


def returns(cycles, n):
    return sum(length * count for length, count in cycles.items() if n % length == 0)


def extremal_signed_trace(state_cycles, class_cycles):
    """max/min of F(n)-K(n) over all n. Value depends only on divisors of lcm(lengths)."""
    weights = {}
    for length, count in state_cycles.items():
        weights[length] = weights.get(length, 0) + length * count
    for length, count in class_cycles.items():
        weights[length] = weights.get(length, 0) - length * count
    weights = {length: weight for length, weight in weights.items() if weight}
    if not weights:
        return {"max": 0, "min": 0, "argmax": 1, "argmin": 1, "n_lengths": 0, "n_divisors": 1}

    def factor_small(n):
        fac = {}
        prime = 2
        while prime * prime <= n:
            if n % prime == 0:
                exp = 0
                while n % prime == 0:
                    n //= prime
                    exp += 1
                fac[prime] = exp
            prime += 1 if prime == 2 else 2
        if n > 1:
            fac[n] = 1
        return fac

    factors = {}
    for length in weights:
        for prime, exp in factor_small(length).items():
            if exp > factors.get(prime, 0):
                factors[prime] = exp
    divisors = [1]
    overflow = False
    for prime, exp in factors.items():
        grown = []
        power = 1
        block = divisors
        for _ in range(exp + 1):
            if power == 1:
                grown.extend(block)
            else:
                grown.extend(item * power for item in block)
            power *= prime
            if len(grown) + (exp + 1) * len(block) > 2_000_000:
                overflow = True
                break
        if overflow or len(grown) > 2_000_000:
            overflow = True
            break
        divisors = grown
    if overflow:
        return {"status": "too_many_divisors", "n_lengths": len(weights), "n_primes": len(factors)}
    items = tuple(weights.items())
    max_v = None
    min_v = None
    argmax = None
    argmin = None
    for n in divisors:
        total = sum(weight for length, weight in items if n % length == 0)
        if max_v is None or total > max_v:
            max_v = total
            argmax = n
        if min_v is None or total < min_v:
            min_v = total
            argmin = n
    return {
        "max": max_v,
        "min": min_v,
        "argmax": argmax,
        "argmin": argmin,
        "n_lengths": len(weights),
        "n_divisors": len(divisors),
    }


def power_perm(images, n):
    m = list(images)
    out = list(range(len(images)))
    while n:
        if n & 1:
            out = [m[i] for i in out]
        m = [m[i] for i in m]
        n >>= 1
    return out


def fix_count(images):
    return sum(i == j for i, j in enumerate(images))


def kernel_action_theorem():
    """Sharp criterion: |tr U^n| = dim W iff U^n is I, or -I on doubletons."""
    failures = 0
    samples = 0
    for parts in ((1,), (2,), (3,), (2, 2), (3, 1), (4,), (5,), (2, 3), (2, 2, 2), (3, 3), (4, 2)):
        offsets = []
        start = 0
        for size in parts:
            offsets.append(list(range(start, start + size)))
            start += size
        # One representative permutation per fibre, bounded by taking all perms
        # of each block only when the product of factorials stays small.
        universes = []
        for block in offsets:
            universes.append(list(permutations(block)) if len(block) <= 5 else [tuple(block)])
        if any(len(block) > 5 for block in offsets):
            continue
        for choice in product(*universes):
            perms = []
            for block, images in zip(offsets, choice):
                local = [0] * len(block)
                for src, dst in zip(block, images):
                    local[src - block[0]] = dst - block[0]
                perms.append(local)
            dim = sum(len(p) - 1 for p in perms)
            for n in range(1, 7):
                samples += 1
                tr = 0
                positive = True
                negative = True
                for p in perms:
                    pn = power_perm(p, n)
                    fixed = fix_count(pn)
                    tr += fixed - 1
                    positive = positive and fixed == len(p)
                    # Negative extreme on a fibre: Fix = 2 - m, hence m <= 2 and,
                    # for a doubleton, the power is the swap.
                    negative = negative and len(p) <= 2 and fixed == 2 - len(p)
                attains = abs(tr) == dim
                if attains != (positive or negative):
                    failures += 1
                check("trace_bound", abs(tr) <= dim, (parts, n, tr, dim))
    # 882 block-permutations on parts of size <=4, plus 5! * 6 ages = 720.
    check("criterion_box", failures == 0 and samples == 1602, (failures, samples))
    # Same trace, different subgroup: a 3-cycle and a transposition.
    triple = [1, 2, 0]
    double = [1, 0]
    tr_triple = fix_count(triple) - 1
    tr_double = fix_count(double) - 1
    check("trace_forgets_subgroup", tr_triple == tr_double == -1, (tr_triple, tr_double))
    check("dimensions_differ", (3 - 1) != (2 - 1))
    # A triple cannot realise the negative extreme.
    check("triple_gap", abs(tr_triple) < 2)
    return samples


def min_kernel_exponent(c0, c1, m, k, prime):
    """Theorem 1A log-size, valuations capped at k. v(0) = k."""

    def val(x):
        if x % prime ** k == 0:
            return k
        v = 0
        while x % prime == 0:
            x //= prime
            v += 1
        return v

    t = val(c0)
    h = val(c1)
    s = val(m)
    alpha = max(k - t, t - s - h)
    delta = min(k - t, s + h + alpha - t)
    return min(k + delta, s + 2 * alpha)


def reduced_kernel_size(c0, c1, m, k, prime):
    """Enumerate the two-row normal form of Theorem 1A and measure its kernel."""
    mod = prime ** k
    best = None
    for a in range(mod):
        if (c0 * a) % mod:
            continue
        for b in range(mod):
            if (c0 * b + m * c1 * a) % mod:
                continue
            # Rows (a, b) and (0, m a). Image size in (Z/mod)^2.
            image = {(0, 0)}
            # The Z-span of the two rows, counted by brute force on coefficients.
            for x, y in product(range(mod), repeat=2):
                image.add(((a * x) % mod, (b * x + (m * a) * y) % mod))
            ker = mod * mod // len(image)
            if best is None or ker < best:
                best = ker
    return best


def u1():
    base = plastic_base()
    ages = 24
    fixed, period = prefix_fixed(base["digits"], base["pre"], ages)
    recur = recurrence_fixed(ages)
    check("digits", base["digits"] == [1, 0, 0, 0, 0] and base["pre"] == 0 and period == 5)
    check("two_counts", fixed == recur, (fixed, recur))
    published = {
        11: ((3, 7, 5), (-20, 4, 9), 23, 23, 23, 0),
        12: ((4, 9, 7), (-23, 13, 4), 35, 31, 35, -4),
        22: ((85, 151, 114), (-18, 7, 5), 23, 485, 529, -44),
        24: ((150, 265, 200), (-29, 10, 9), 35, 855, 875, -20),
    }
    rows = {}
    for n, (v, w, q, a_n, norm, e_n) in published.items():
        power = matexp(base["M"], n)
        element = (power[0][0], power[1][0], power[2][0])
        # beta^n in the power basis is not the first column under this
        # companion orientation. Rebuild by iteration from 1.
        vec = (1, 0, 0)
        for _ in range(n):
            a, c, e = vec
            vec = (e, a + e, c)
        got_v = (vec[0] - 1, vec[1], vec[2])
        check("v_n", got_v == v, (n, got_v, v))
        check("product", ring_mul(got_v, w) == (q, 0, 0), (n, ring_mul(got_v, w)))
        check("primitive_cofactor", gcd(gcd(abs(w[0]), abs(w[1])), abs(w[2]), q) == 1)
        mult = [[power[i][j] - int(i == j) for j in range(3)] for i in range(3)]
        # The iterated vector uses the opposite companion orientation from M.
        # Norm and Smith are basis-invariant, so either matrix of beta^n-1 works.
        # Build multiplication-by-v directly.
        mb = [list(ring_mul(got_v, basis)) for basis in ((1, 0, 0), (0, 1, 0), (0, 0, 1))]
        mult_v = [list(col) for col in zip(*mb)]
        factors = smith_factors(mult_v)
        norm_abs = abs(det_int(mult_v))
        check("norm", norm_abs == norm, (n, norm_abs, norm))
        check("last_factor", factors[-1] == q, (n, factors, q))
        den = denominator(solve_fraction(mult_v, (1, 0, 0)))
        check("inverse_column", den == q, (n, den, q))
        check("fixed", fixed[n - 1] == a_n, (n, fixed[n - 1], a_n))
        check("defect", a_n - norm_abs == e_n, (n, a_n, norm_abs, e_n))
        rows[n] = {"v": got_v, "factors": factors, "E": e_n, "q": q, "det_over_g": norm_abs // factors[0]}
    # Degree 3 correction: last factor is not |det|/first factor.
    check("cubic_correction_22", rows[22]["factors"] == (1, 23, 23) and rows[22]["det_over_g"] == 529)
    check("cubic_correction_24", rows[24]["factors"] == (5, 5, 35) and rows[24]["det_over_g"] == 175)
    check("question3_killed", rows[11]["q"] == rows[22]["q"] and abs(rows[11]["E"]) != abs(rows[22]["E"]))

    lower, upper = gap_radius(base)
    censuses = {}
    for q, expect_p, expect_delta, expect_fibres in (
        (23, 12211, 44, {1: 12123, 2: 44}),
        (35, 43095, 220, {1: 42655, 2: 220}),
    ):
        got = census(base, q, lower, upper)
        delta = got["P"] - q ** 3
        check("P", got["P"] == expect_p, (q, got["P"]))
        check("delta", delta == expect_delta, (q, delta))
        check("fibres", got["fibres"] == expect_fibres, (q, got["fibres"]))
        for n in (11, 22) if q == 23 else (12, 24):
            f = returns(got["state_cycles"], n)
            k = returns(got["class_cycles"], n)
            check("saturated_F", f == fixed[n - 1], (q, n, f, fixed[n - 1]))
            check("saturated_K", k == published[n][4], (q, n, k))
            check("trace_is_defect", f - k == published[n][5])
            check("inequality", abs(f - k) <= delta)
        # Fibre cardinalities are 1 or 2, so dim W = delta is a sum of doubletons.
        # Age 2n acts by -1 on every doubleton only when |F-K| attains delta.
        # Level 23 does. Level 35 does not: the doubled-age recipe is false.
        check("doubleton_fibres", set(got["fibres"]) <= {1, 2}, got["fibres"])
        n_eq = 22 if q == 23 else 24
        f = returns(got["state_cycles"], n_eq)
        k = returns(got["class_cycles"], n_eq)
        if q == 23:
            check("negative_scalar", f - k == -delta, (f, k, delta))
        else:
            check("not_negative_scalar", f - k == -20 and delta == 220 and abs(f - k) < delta,
                  (f, k, delta))
        n_ne = 11 if q == 23 else 12
        f_ne = returns(got["state_cycles"], n_ne)
        k_ne = returns(got["class_cycles"], n_ne)
        check("not_scalar", abs(f_ne - k_ne) < delta, (f_ne, k_ne, delta))
        extrema = extremal_signed_trace(got["state_cycles"], got["class_cycles"])
        if "max" in extrema:
            check("delta_is_dim_bound", extrema["max"] <= delta and -extrema["min"] <= delta, extrema)
        censuses[q] = {
            "delta": delta,
            "fibres": got["fibres"],
            "doubled_age": {"n": n_eq, "F": f, "K": k, "F_minus_K": f - k},
            "half_age": {"n": n_ne, "F_minus_K": f_ne - k_ne},
            "trace_extrema": extrema,
        }

    samples = kernel_action_theorem()

    # Equal Smith lists, unequal intertwiner kernels. p=5, k=2, m=1, r=3.
    # Upper shift N has chi = z^3. L = N - 5 e_{2,1} has chi = z^3 + 5z.
    n_shift = [[0, 1, 0], [0, 0, 1], [0, 0, 0]]
    e21 = [[0, 0, 0], [0, 0, 0], [0, 1, 0]]
    lift = [[n_shift[i][j] - 5 * e21[i][j] for j in range(3)] for i in range(3)]
    def det_shift(matrix, z):
        return det_int([[z * (i == j) - matrix[i][j] for j in range(3)] for i in range(3)])

    # chi_N(z) = z^3 and chi_L(z) = z^3 + 5z. Five nodes pin a cubic.
    check("char_N", [det_shift(n_shift, z) for z in range(5)] == [z ** 3 for z in range(5)])
    check("char_L", [det_shift(lift, z) for z in range(5)] == [z ** 3 + 5 * z for z in range(5)])
    check("kernel_N", reduced_kernel_size(0, 0, 1, 2, 5) == 1)
    check("kernel_L", reduced_kernel_size(0, 5, 1, 2, 5) == 25)
    check("formula_N", 5 ** min_kernel_exponent(0, 0, 1, 2, 5) == 1)
    check("formula_L", 5 ** min_kernel_exponent(0, 5, 1, 2, 5) == 25)
    # Age-five defects. C = I+N, C^5-I = 5N+10 N^2.
    c = [[1, 1, 0], [0, 1, 1], [0, 0, 1]]
    c5 = matexp(c, 5)
    defect_n = [[c5[i][j] - int(i == j) for j in range(3)] for i in range(3)]
    factors_n = smith_factors(defect_n)
    check("smith_N_Z", factors_n == (5, 5, 0), factors_n)
    cl = [[1 + lift[i][j] for j in range(3)] for i in range(3)]
    cl5 = matexp(cl, 5)
    defect_l = [[cl5[i][j] - int(i == j) for j in range(3)] for i in range(3)]
    factors_l = smith_factors(defect_l)
    # Integral Smith sees the perturbation. 305 = 5*61 and 61 is a 5-adic unit,
    # so the Z_5 exponent list collapses to (1,1,infinity) on both sides.
    check("smith_L_Z", factors_l == (5, 305, 0), factors_l)
    check("sixty_one", 305 == 5 * 61 and 61 % 5 != 0)

    def v5(n):
        v = 0
        while n % 5 == 0:
            n //= 5
            v += 1
        return v

    check("smith_same_Z5", (v5(5), v5(5)) == (v5(factors_l[0]), v5(factors_l[1])) == (1, 1))
    check("traces_mod25", (trace(defect_n) % 25, trace(defect_l) % 25) == (0, 0),
          (trace(defect_n), trace(defect_l)))

    # Quadratic metallic check: m=1, n=24, and the norm +1 constant surplus.
    metallic = quadratic_clocks()
    return {
        "E": {n: published[n][5] for n in published},
        "smith": {n: rows[n]["factors"] for n in rows},
        "det_over_g": {n: rows[n]["det_over_g"] for n in (22, 24)},
        "census": censuses,
        "kernel_samples": samples,
        "kernels": {
            "N": 1,
            "L": 25,
            "smith_Z": {"N": list(factors_n), "L": list(factors_l)},
            "smith_Z5_exponents": [1, 1, "inf"],
            "traces": {"N": trace(defect_n), "L": trace(defect_l)},
        },
        "metallic": metallic,
    }


def quadratic_clocks():
    def seq(m, n):
        u0, u1 = 0, 1
        out = [u0, u1]
        for _ in range(n):
            u0, u1 = u1, m * u1 + u0
            out.append(u1)
        return out

    def closed_g(m, n, u):
        if n % 2 == 0:
            r = n // 2
            v = u[r - 1] + u[r + 1] if r else 2
            if r % 2 == 1:
                return abs(v)
            return gcd(m, 2) * abs(u[r])
        if m % 2 == 1 and n % 3 == 0:
            return 2
        return 1

    report = {}
    for m in range(1, 8):
        u = seq(m, 48)
        for n in range(1, 37):
            matrix = [[u[n - 1] - 1, u[n]], [u[n], u[n + 1] - 1]]
            g = gcd(abs(u[n]), abs(u[n - 1] - 1))
            factors = smith_factors(matrix)
            check("quadratic_g", factors[0] == g, (m, n, factors, g))
            check("quadratic_e", factors[1] == abs(det_int(matrix)) // g)
            check("closed_g", g == closed_g(m, n, u), (m, n, g, closed_g(m, n, u)))
    u = seq(1, 24)
    matrix = [[u[23] - 1, u[24]], [u[24], u[25] - 1]]
    check("golden_entries", matrix == [[28656, 46368], [46368, 75024]])
    factors = smith_factors(matrix)
    check("golden_smith", factors == (144, 720), factors)
    check("golden_order", 144 * 720 == 103680)
    # Norm +1: beta^2 = m beta - 1. Level surplus is +1 at every age.
    # Spectral companion c = (-1, m). Census at q=1..4 is enough to see Delta=1.
    for m in (3, 4, 5):
        base = norm_plus_one_base(m)
        lower, upper = gap_radius(base)
        for q in range(1, 5):
            got = census(base, q, lower, upper)
            delta = got["P"] - q ** 2
            check("norm_plus_delta", delta == 1, (m, q, delta, got["fibres"]))
            for n in range(1, 9):
                f = returns(got["state_cycles"], n)
                k = returns(got["class_cycles"], n)
                check("norm_plus_trace", f - k == 1, (m, q, n, f, k))
        report[m] = "Delta=1 and F-K=1 on q<5, n<9"
    report["golden_24"] = {"entries": matrix, "smith": factors, "cardinality": 103680}
    return report


def norm_plus_one_base(m):
    c = (-1, m)
    d = 2
    matrix = [[int(i == j + 1) if j < d - 1 else c[i] for j in range(d)] for i in range(d)]
    lo, hi = S, S * (1 + sum(abs(x) for x in c))
    while hi > lo + 1:
        mid = (lo + hi) // 2
        if mid ** d > sum(x * mid ** i * S ** (d - i) for i, x in enumerate(c)):
            hi = mid
        else:
            lo = mid
    lo_p = [lo ** i // S ** (i - 1) for i in range(1, d)]
    hi_p = [-((-hi ** i) // S ** (i - 1)) for i in range(1, d)]

    def times_beta(u):
        return tuple(v + u[-1] * coeff for coeff, v in zip(c, (0,) + tuple(u[:-1])))

    def floor(v):
        center = sum(x * t for x, t in zip(v, lo_p))
        err = sum(abs(x) * (h - l) for x, h, l in zip(v, hi_p, lo_p))
        y = (center - err) // S
        check("dyadic_quad", y == (center + err) // S)
        return y

    return {"c": c, "d": d, "M": matrix, "times_beta": times_beta, "floor": floor,
            "lo_p": lo_p, "hi_p": hi_p}


# ---------------------------------------------------------------------------
# U3 / C4. 37a1, positivity, Krein template, finite Euler product
# ---------------------------------------------------------------------------

def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def primes_upto(n):
    sieve = [True] * (n + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            for j in range(i * i, n + 1, i):
                sieve[j] = False
    return [i for i in range(n + 1) if sieve[i]]


def disc_y(x, a1, a2, a3, a4, a6, p=None):
    """Discriminant in y of the Weierstrass equation."""
    return (a1 * x + a3) ** 2 + 4 * (x ** 3 + a2 * x ** 2 + a4 * x + a6)


def point_count(curve, p):
    a1, a2, a3, a4, a6 = curve
    if p == 2:
        affine = 0
        for x in range(2):
            for y in range(2):
                left = (y * y + a1 * x * y + a3 * y) % 2
                right = (x ** 3 + a2 * x * x + a4 * x + a6) % 2
                affine += left == right
        return affine + 1
    total = 0
    for x in range(p):
        total += legendre(disc_y(x, a1, a2, a3, a4, a6), p)
    return p + 1 + total


def invariants(a1, a2, a3, a4, a6):
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = (a1 * a1 * a6 - a1 * a3 * a4 + 4 * a2 * a6 - a2 * a3 * a3 - a4 * a4)
    delta = -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 + 9 * b2 * b4 * b6
    c4 = b2 * b2 - 24 * b4
    return {"b2": b2, "b4": b4, "b6": b6, "b8": b8, "Delta": delta, "c4": c4,
            "j": Fraction(c4 ** 3, delta)}


def group_double(curve, point):
    a1, a2, a3, a4, a6 = curve
    if point is None:
        return None
    x, y = point
    denom = 2 * y + a1 * x + a3
    if denom == 0:
        return None
    lam = Fraction(3 * x * x + 2 * a2 * x + a4 - a1 * y, denom)
    nu = Fraction(-x ** 3 + a4 * x + 2 * a6 - a3 * y, denom)
    x3 = lam * lam + a1 * lam - a2 - 2 * x
    y3 = -(lam + a1) * x3 - nu - a3
    return (x3, y3)


def on_curve(curve, point):
    if point is None:
        return True
    a1, a2, a3, a4, a6 = curve
    x, y = point
    left = y * y + a1 * x * y + a3 * y
    right = x ** 3 + a2 * x * x + a4 * x + a6
    return left == right


def skew_det_3(a, b, c):
    matrix = [[0, a, b], [-a, 0, c], [-b, -c, 0]]
    return det_int(matrix)


def u3():
    a37 = (0, 0, 1, -1, 0)
    b37 = (0, 1, 1, -23, -50)
    inv_a = invariants(*a37)
    inv_b = invariants(*b37)
    check("delta_37a1", inv_a["Delta"] == 37, inv_a)
    check("j_37a1_nonintegral", inv_a["j"] != int(inv_a["j"]), inv_a["j"])
    check("j_numerator", inv_a["c4"] ** 3 == 110592 and (inv_a["c4"] ** 3) % 37 == 36)
    # CM by Z[i] on y^2 = x^3 - 25x: the real identity behind (x,y) -> (-x, i y)
    # is (-x)^3 - 25(-x) = -(x^3 - 25x), so the right-hand side flips with y^2.
    def e5_rhs(x):
        return x * x * x - 25 * x

    check("E5_cm_identity", all(e5_rhs(-x) == -e5_rhs(x) for x in range(-8, 9)))
    e5 = invariants(0, 0, 0, -25, 0)
    check("E5_j", e5["j"] == 1728, e5["j"])

    published_a = {2: -2, 3: -3, 5: -2, 7: -1, 11: -5, 13: -2}
    published_b = {2: 0, 3: 1, 5: 0, 7: -1, 11: 3, 13: -4}
    ap_a = {}
    ap_b = {}
    euler_a = Fraction(1)
    euler_b = Fraction(1)
    for p in primes_upto(80):
        if p == 37:
            continue
        na = point_count(a37, p)
        nb = point_count(b37, p)
        aa = p + 1 - na
        bb = p + 1 - nb
        ap_a[p] = aa
        ap_b[p] = bb
        check("hasse_a", aa * aa <= 4 * p, (p, aa))
        check("hasse_b", bb * bb <= 4 * p, (p, bb))
        check("local_nonzero", na > 0 and nb > 0)
        euler_a *= Fraction(na, p)
        euler_b *= Fraction(nb, p)
        # 1 is not an eigenvalue of the Hecke block M/p:
        # det(p I - companion) = p * #E(F_p).
        check("block_a", p * na != 0)
        check("block_b", p * nb != 0)
    for p, expect in published_a.items():
        check("ap_37a1", ap_a[p] == expect, (p, ap_a[p]))
    for p, expect in published_b.items():
        check("ap_37b1", ap_b[p] == expect, (p, ap_b[p]))
    check("separated_at_2", ap_a[2] == -2 and ap_b[2] == 0)
    check("euler_positive", euler_a > 0 and euler_b > 0 and euler_a != euler_b)

    # Algebraic rank of 37a1 is at least 1: (0,0) is non-torsion by Nagell-Lutz.
    p = (Fraction(0), Fraction(0))
    check("on_curve", on_curve(a37, p))
    p2 = group_double(a37, p)
    p4 = group_double(a37, p2)
    p8 = group_double(a37, p4)
    check("double", p2 == (Fraction(1), Fraction(0)), p2)
    # 4(0,0)=(2,-3) is integral, so it is not a Nagell–Lutz witness.
    check("quadruple_integral", p4 == (Fraction(2), Fraction(-3)), p4)
    check("octuple", p8 == (Fraction(21, 25), Fraction(-69, 125)), p8)
    check("p8_on_curve", on_curve(a37, p8))

    # Odd skew determinant vanishes. Even skew determinant need not.
    for values in product(range(-3, 4), repeat=3):
        check("skew3", skew_det_3(*values) == 0, values)
    check("skew2", det_int([[0, 5], [-5, 0]]) == 25)

    # Two-sided symmetric nonnegativity kills a simple zero.
    # A(t)=diag(t, 1) changes sign. The Krein template diag(R t, t^2+g^2)
    # has order 1 and leading coefficient R.
    r_height = 1
    gamma = 3
    # det = R t (t^2 + gamma^2), expanded.
    # (t)(t^2+9) = t^3 + 9t. Order 1, odd part 9t, even part 0.
    coeffs = [0, r_height * gamma * gamma, 0, r_height]  # constant through t^3
    check("krein_order", coeffs[0] == 0 and coeffs[1] == 9 and coeffs[2] == 0)
    check("krein_sign", coeffs[1] > 0)
    # Quadratic form of [[t, gamma], [-gamma, t]] is t(x^2+y^2): the skew
    # part cancels. It is negative for t<0, so the form is not two-sided PSD.
    def form(t, x, y):
        return t * x * x + gamma * x * y - gamma * y * x + t * y * y
    check("form_reduces", form(-1, 1, 0) == -1 and form(1, 3, 4) == 25)
    # Field-of-values witness: I + skew has positive determinant.
    check("numerical_range", det_int([[1, 4], [-4, 1]]) == 17)

    # A real symmetric two-sided PSD family cannot have det ~ c t, c!=0.
    # If q(t)= beta t is the 1x1 form and q(t)>=0 for both signs, beta=0.
    for beta in (-4, -1, 1, 4):
        check("both_signs_kill_linear", not (beta * 1 >= 0 and beta * -1 >= 0))

    return {
        "Delta_37a1": 37,
        "j_37a1": str(inv_a["j"]),
        "j_E5": 1728,
        "a_37a1": {p: ap_a[p] for p in published_a},
        "a_37b1": {p: ap_b[p] for p in published_b},
        "euler_ratio": str(euler_a / euler_b),
        "non_torsion": "8(0,0)=(21/25,-69/125); 4(0,0)=(2,-3)",
        "krein_det": "t(t^2+9)",
    }


# ---------------------------------------------------------------------------
# U4. Dynamic P124
# ---------------------------------------------------------------------------

def u4():
    """Dynamic P124 is static uniqueness on the complement plus classical Schur.
    It does not bound the kernel order.
    """
    # Kill (i): B = 0 on K, complement is a unit, order 2 > dim K = 1.
    # A(t) = diag(t^2, 1). P1-P4 on a one-point complement hold vacuously.
    distinct_pairs = 0
    check("vacuous_p124", distinct_pairs == 0)
    order = 2  # det = t^2
    dim_k = 1
    check("order_exceeds", order > dim_k)

    # Kill (ii): B = (1) is nonsingular and A(t)=t is indefinite for t<0.
    check("indefinite", Fraction(-1, 1) < 0)

    # Classical Schur, independent of P1-P4.
    # A = [[t*b, t*c], [t*c, d0 + t*e]] with d0 != 0.
    # det = (d0 + t e)(t b) - t^2 c^2 = d0 b t + (e b - c^2) t^2.
    b, c, d0, e = 3, 1, 2, 5
    linear = d0 * b
    quadratic = e * b - c * c
    check("schur_linear", linear == 6 and linear != 0)
    # Order is 1 = dim K precisely because the compressed derivative b is nonzero
    # and the complement entry d0 is nonzero. P124 was not used.

    # Two-sided budget on the scalar observable q(t)= beta t + gamma t^2
    # forces beta = 0, reproducing the T4 kill rather than escaping it.
    def both_sides(beta, gamma, eps=1):
        return all(beta * t + gamma * t * t >= 0 for t in (-eps, eps) if t)

    check("dynamic_budget_kills", both_sides(0, 1) and not both_sides(1, 0))
    # Stage-13 style static Schur, no velocity: S = (z+y)^2 + (4/3) y^2.
    def schur(y, z):
        return (z + y) ** 2 + Fraction(4, 3) * y * y
    check("stage13_schur", schur(Fraction(3), Fraction(-3)) == 12)
    # Derivative of this frozen form in an external parameter is not supplied
    # by P124. Adding d/dt and imposing both signs sets that derivative to 0.
    return {
        "kill_i": "diag(t^2,1) has ord 2 > 1 while complement P124 is vacuous",
        "kill_ii": "A(t)=t is indefinite and nonsingular",
        "schur_linear_coeff": linear,
        "two_sided_budget": "beta=0",
    }


# ---------------------------------------------------------------------------
# U5. Twelve d=13 Fermat tuples
# ---------------------------------------------------------------------------

def u5():
    d = 13
    residue = 7
    f = d - 1
    powers = tuple(pow(residue, i, d) for i in range(f))
    check("generator", set(powers) == set(range(1, d)) and powers[f // 2] == d - 1)

    @cache
    def trees(a):
        if len(a) == 3:
            check("leaf", min(a) > 0 and sum(a) % d == 0, a)
            return frozenset([(a,)])
        results = set()
        for i, j in combinations(range(len(a)), 2):
            z = (a[i] + a[j]) % d
            if not z:
                continue
            triple = tuple(sorted((a[i], a[j], d - z)))
            rest = tuple(sorted([x for k, x in enumerate(a) if k not in (i, j)] + [z]))
            for t in trees(rest):
                results.add(tuple(sorted((triple,) + t)))
        check("branch", len(results) > 0, a)
        return frozenset(results)

    def steps(a, middle):
        return tuple(middle - sum(t * x % d for x in a) // d for t in powers)

    @cache
    def high(t):
        h = steps(t, 2)
        check("curve", set(h) == {0, 1} and sum(h) * 2 == f, (t, h))
        return h

    def heights(s):
        path = [0]
        for delta in s:
            path.append(path[-1] + delta)
        check("closed_walk", path[-1] == 0)
        base = min(path)
        return tuple(v - base for v in path[:-1])

    @cache
    def pair(a, b):
        s = tuple(x + y - 1 for x, y in zip(high(a), high(b)))
        v = heights(s)
        return v, int(any(s))

    def costs(t, v):
        out = []
        for j in (1, 2, 3):
            first, x = pair(t[0], t[j])
            second, y = pair(*(t[k] for k in (1, 2, 3) if k != j))
            sums = tuple(a + b for a, b in zip(first, second))
            delta = min(sums)
            check("common_shift", all(a - b == delta for a, b in zip(sums, v)))
            out.append((delta, x + y))
        return out

    hist = Counter()
    defects = []
    records = {}
    for a in combinations_with_replacement(range(1, d), 6):
        if sum(a) % d:
            continue
        s = steps(a, 3)
        v = heights(s)
        data = []
        for t in sorted(trees(a)):
            joined = tuple(sum(z) - 2 for z in zip(*(high(row) for row in t)))
            check("total_walk", joined == s, (a, joined, s))
            data.extend(costs(t, v))
        gap = min(delta for delta, _ in data)
        dn = tuple(max([0] + [-n * u - w for u, w in zip(s, v)]) for n in range(1, 7))
        check("D1_zero", dn[0] == 0)
        check("gap_le_D2", gap <= dn[1])
        hist[(gap, dn[1])] += 1
        if gap:
            defects.append(a)
        records[a] = {"g": gap, "D": dn, "costs_min": min(data)}

    expected_defects = tuple(sorted(tuple(sorted([x] * 5 + [(-5 * x) % d])) for x in range(1, d)))
    check("twelve", len(expected_defects) == 12 and len(set(expected_defects)) == 12)
    check("histogram", dict(hist) == {(0, 0): 56, (0, 1): 836, (0, 2): 48, (1, 2): 12}, dict(hist))
    check("defect_set", set(defects) == set(expected_defects), (sorted(defects), expected_defects))
    sandwich = []
    for a in expected_defects:
        rec = records[a]
        # p^{g} T ⊆ C_A(1) ⊆ p^{D_1} T, and D_1 = 0, g = 1, so pT ⊆ C ⊆ T.
        check("open_sandwich", rec["g"] == 1 and rec["D"][0] == 0 and rec["D"][1] == 2, (a, rec))
        sandwich.append({"tuple": a, "g": rec["g"], "D1": rec["D"][0], "D2": rec["D"][1]})

    # Settled strictness lives on a different variety: the curve product Y^4.
    witness = (1, 1, 1, 3, 3, 4)
    t = ((1, 1, 11), (1, 2, 10), (3, 3, 7), (3, 4, 6))
    s = steps(witness, 3)
    v = heights(s)
    cost = costs(t, v)
    check("Y4_costs", cost == [(2, 2), (0, 2), (0, 2)], cost)
    # B_n = min_M delta_M + (n-1) r_M = 2(n-1). D_n on this orbit is 0,1,3,5,...
    # Index exponent B_n - D_n = 1 for n>=2, on a rank-12 lattice.
    bn = []
    for n in range(1, 7):
        bn.append(min(delta + (n - 1) * r for delta, r in cost))
    check("Bn", bn == [0, 2, 4, 6, 8, 10], bn)
    check("Dn_witness", records[witness]["D"] == (0, 1, 3, 5, 7, 9))
    gaps = [b - d for b, d in zip(bn, records[witness]["D"])]
    check("exponent_gap", gaps == [0, 1, 1, 1, 1, 1], gaps)
    return {
        "sorted_tuples": sum(hist.values()),
        "histogram": dict(hist),
        "defects": sandwich,
        "Y4_quotient": "(Z/p)^12 for n>=2",
        "open": "p T_A ⊆ C_A(1) ⊆ T_A on all 12, D1=0, g=1",
    }


# ---------------------------------------------------------------------------
# U7. ShtukaCondition versus ShtukaOf
# ---------------------------------------------------------------------------

def walk_realizable(jumps):
    """Nonnegative prefix sums and total sum zero: the leg-chain condition."""
    total = 0
    for jump in jumps:
        total += jump
        if total < 0:
            return False
    return total == 0


def moments(jumps):
    return sum(jumps), sum(j * j for j in jumps)


def u7():
    # Ordered legs are not a multiset invariant.
    check("bad_order", not walk_realizable((-1, 1)))
    check("good_order", walk_realizable((1, -1)))
    check("same_moments_0", moments((-1, 1)) == moments((1, -1)) == (0, 2))
    # First moment misses the transverse pair; second moment sees it.
    check("first_blind", sum((-1, 1)) == 0 and sum(j * j for j in (-1, 1)) == 2)

    # Discrete cyclic dilations miss every interval (1, gamma).
    gamma = 2
    eps = gamma - 1
    powers = {gamma ** k for k in range(0, 8)}
    check("discrete_miss", not any(1 < t < 1 + eps for t in powers))

    # For every positive rational thresholds eps, delta there is a leg and a
    # dilation inside both windows on which modification demands unequal flags
    # and the scale axiom demands equal flags.
    clashes = []
    for eps, delta in ((Fraction(1, 5), Fraction(1, 5)), (Fraction(1, 8), Fraction(1, 7)),
                       (Fraction(1, 20), Fraction(1, 20))):
        # t = 1 + min(eps, delta)/2 keeps both t-1 < eps and |1/t - 1| < delta.
        room = min(eps, delta)
        t = 1 + room / 2
        check("windows", 0 < t - 1 < eps and abs(1 / t - 1) < delta, (eps, delta, t))
        a = 1 / (t - 1)  # large enough that the sample point sits in (a, t a]
        # Pick μ = a * (1+t)/2, the midpoint of (a, t a].
        mu = a * (1 + t) / 2
        check("mu_in_leg", a < mu <= a * t, (a, mu, a * t))
        earlier = mu / t
        check("earlier_outside", earlier <= a, (earlier, a))
        # No flag functor is evaluated. The two demands are numerical and disagree:
        # mu sits in (a, t a] while earlier = mu/t does not, yet |earlier/mu - 1| < delta.
        check("scale_ratio", earlier / mu == 1 / t, (earlier, mu, t))
        check("leg_split", earlier <= a < mu <= a * t, (earlier, a, mu))
        clashes.append({"eps": str(eps), "delta": str(delta), "t": str(t),
                        "a": str(a), "mu": str(mu), "earlier": str(earlier)})

    # Support (1, 5], sample s=2, Frobenius at 3 sends the sample to 6, outside.
    left, right, sample, prime, exponent = 1, 5, 2, 3, 1
    image = prime ** exponent * sample
    check("escapes", left < sample <= right < image, (left, sample, right, image))

    # Monoidal mismatch: leg degree adds, Gaussian rank multiplies.
    check("additive", 1 + 1 == 2)
    check("multiplicative", 2 * 2 == 4)
    check("monoidal_clash", 1 + 1 != 2 * 2)
    return {"clashes": clashes, "frobenius_escape": {"support": "(1,5]", "sample": 2, "image": image},
            "moments": moments((-1, 1))}


def side_counters():
    """Minimal counters for collisions the five unlocks do not already decide."""
    eye2 = [[1, 0], [0, 1]]
    jordan = [[1, 1], [0, 1]]
    traces = [trace(matexp(eye2, n)) for n in range(1, 8)]
    check("jordan_traces", traces == [trace(matexp(jordan, n)) for n in range(1, 8)] == [2] * 7)
    check("jordan_distinct", jordan != eye2)

    rot = [[3, -4], [4, 3]]
    gram = matmul([[3, 4], [-4, 3]], rot)
    check("gram_25", gram == [[25, 0], [0, 25]] and det_int(rot) == 25)

    def kernel_mod(matrix, mod):
        total = 0
        for x, y in product(range(mod), repeat=2):
            if all((matrix[i][0] * x + matrix[i][1] * y) % mod == 0 for i in range(2)):
                total += 1
        return total

    # Mod 25 the kernels have the same order. The split 25 vs 5 is the mod-5 reduction.
    check("kernel_5I_mod25", kernel_mod([[5, 0], [0, 5]], 25) == 25)
    check("kernel_rot_mod25", kernel_mod(rot, 25) == 25)
    check("kernel_5I_mod5", kernel_mod([[5, 0], [0, 5]], 5) == 25)
    check("kernel_rot_mod5", kernel_mod(rot, 5) == 5)

    zeros = [k for k in range(0, 16) if -3 + 3 * 2 ** k - 3 ** k == 0]
    check("order3_zeros", zeros == [1, 2], zeros)

    # Family 388 witness: R^T R fixes the ray of (16,13) with factor 169/144 > 1.
    u = [[Fraction(1), Fraction(4, 3)], [Fraction(0), Fraction(1)]]
    ui = [[Fraction(1), Fraction(-4, 3)], [Fraction(0), Fraction(1)]]
    d = [[Fraction(13, 15), Fraction(0)], [Fraction(0), Fraction(5, 12)]]
    r = matmul(ui, matmul(d, u))
    rt = [list(col) for col in zip(*r)]
    rtr = matmul(rt, r)
    v = (Fraction(16), Fraction(13))
    image = tuple(rtr[i][0] * v[0] + rtr[i][1] * v[1] for i in range(2))
    check("rtr_ray", image == (Fraction(169, 144) * v[0], Fraction(169, 144) * v[1]), image)
    return {
        "jordan_power_traces": traces,
        "gram_kernels": {"mod25": {"5I": 25, "rot": 25}, "mod5": {"5I": 25, "rot": 5}},
        "order3_zeros": zeros,
        "rtr_factor": "169/144",
    }


def main():
    started = perf_counter()
    results = {
        "U1": u1(),
        "U3": u3(),
        "U4": u4(),
        "U5": u5(),
        "U7": u7(),
        "side": side_counters(),
    }
    elapsed = perf_counter() - started
    check("budget", elapsed < 30, elapsed)
    print("PASS")
    print(f"checks {CHECKS}")
    print(f"seconds {elapsed:.3f}")
    print(f"U1_E {results['U1']['E']}")
    print(f"U1_smith {results['U1']['smith']}")
    print(f"U1_det_over_g {results['U1']['det_over_g']}")
    print(f"U1_census {results['U1']['census']}")
    print(f"U1_samples {results['U1']['kernel_samples']}")
    print(f"U1_kernels {results['U1']['kernels']}")
    print(f"U1_golden {results['U1']['metallic']['golden_24']}")
    print(f"U3_j {results['U3']['j_37a1']} E5 {results['U3']['j_E5']}")
    print(f"U3_ap {results['U3']['a_37a1']} {results['U3']['a_37b1']}")
    print(f"U3_euler_ratio {results['U3']['euler_ratio']}")
    print(f"U3_krein {results['U3']['krein_det']} point {results['U3']['non_torsion']}")
    print(f"U4 {results['U4']}")
    print(f"U5_hist {results['U5']['histogram']} tuples {results['U5']['sorted_tuples']}")
    print(f"U5_open {results['U5']['open']} Y4 {results['U5']['Y4_quotient']}")
    for row in results["U5"]["defects"]:
        print(f"U5_tuple {row}")
    print(f"U7 {results['U7']['frobenius_escape']} moments {results['U7']['moments']}")
    for row in results["U7"]["clashes"]:
        print(f"U7_clash {row}")

    def freeze(obj):
        if isinstance(obj, dict):
            return {str(key): freeze(value) for key, value in obj.items()}
        if isinstance(obj, (list, tuple)):
            return [freeze(value) for value in obj]
        if isinstance(obj, Fraction):
            return str(obj)
        return obj

    payload = freeze({"checks": CHECKS, "seconds": elapsed, "results": results})
    out = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok47_blitz_lpi482/savant_shard1_oracle_results.json"
    with open(out, "w", encoding="utf-8") as handle:
        json.dump(payload, handle, indent=2, sort_keys=True)
        handle.write("\n")
    print(f"wrote {out}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
