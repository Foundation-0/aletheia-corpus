#!/usr/bin/env python3
"""Independent certificate for foundry/DEFINITION_FOUNDRY_WAVE7.md.

Arithmetic is Python int only. There is no assert statement.
Failures are collected and reported; the process exits 1 if any check fails.

Out-of-sample primes are 29, 31, 37, 41, 43.
Powers include 4, 8, 9, 16, 25, 27, 32, 49, 121, 125, 243.
"""

from __future__ import annotations

import itertools
import math
import sys


FAILURES = []
CHECKS = 0


def check(name, cond, detail=""):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILURES.append("%s: %s" % (name, detail))


def check_eq(name, got, expected):
    global CHECKS
    CHECKS += 1
    if got != expected:
        FAILURES.append("%s: got %s expected %s" % (name, got, expected))


def det_leibniz(matrix):
    n = len(matrix)
    if n == 0:
        return 1
    total = 0
    for perm in itertools.permutations(range(n)):
        inversions = 0
        for i in range(n):
            pi = perm[i]
            for j in range(i):
                if perm[j] > pi:
                    inversions += 1
        term = -1 if inversions % 2 else 1
        for i in range(n):
            term *= matrix[i][perm[i]]
        total += term
    return total


def det2(matrix):
    return matrix[0][0] * matrix[1][1] - matrix[0][1] * matrix[1][0]


def invariant_factors(matrix):
    """Full Smith tuple of a square integer matrix, zeros included."""
    n = len(matrix)
    deltas = [1]
    rank = 0
    for k in range(1, n + 1):
        g = 0
        for rows in itertools.combinations(range(n), k):
            for cols in itertools.combinations(range(n), k):
                minor = [[matrix[i][j] for j in cols] for i in rows]
                g = math.gcd(g, abs(det_leibniz(minor)))
        if g == 0:
            factors = [deltas[i] // deltas[i - 1] for i in range(1, rank + 1)]
            factors.extend([0] * (n - rank))
            return factors
        if g % deltas[-1] != 0:
            FAILURES.append(
                "determinantal divisibility failed at k=%s g=%s prev=%s" % (k, g, deltas[-1])
            )
            return None
        deltas.append(g)
        rank = k
    return [deltas[i] // deltas[i - 1] for i in range(1, n + 1)]


def hankel(seq, k):
    return [[seq[i + j] for j in range(k)] for i in range(k)]


def phi5(a):
    return 1 + a + a * a + a * a * a + a * a * a * a


def odd_tau(b):
    step = 1 + b
    quad = 1 + b + b * b
    return [1, 1, 1, 1, 1, step, step, step * quad, step * step * quad]


def even_tau(a):
    step = 1 + a
    quad = 1 + a + a * a
    cube = 1 + 2 * a + a * a + a * a * a
    t4 = step
    t6 = step * quad
    t7 = step * step * quad
    t8 = step * quad * cube
    return [1, 1, 1, 1, t4, step, t6, t7, t8]


def odd_factors(b):
    bb = abs(b)
    return [1, bb, bb, bb, bb]


def even_factors(a):
    aa = abs(a)
    last = abs(a * (a + 1) * phi5(a))
    return [1, aa, aa, aa, last]


def segment_tau(a, beta5, beta6):
    t4 = 1 + a
    t5 = 1 + a + beta5
    t6 = 1 + a + beta5 + beta6 * (1 + a) * (1 + a)
    return [1, 1, 1, 1, t4, t5, t6]


def admissible_factors(a):
    aa = abs(a)
    return [1, aa, aa, aa]


def somos4_prefix(beta, gamma, nmax):
    terms = [1, 1, 1, 1]
    for n in range(4, nmax + 1):
        sign = 1 if n % 2 == 0 else -1
        coeff = beta + gamma * sign
        numer = terms[n - 1] * terms[n - 3] + coeff * terms[n - 2] * terms[n - 2]
        denom = terms[n - 4]
        if denom == 0 or numer % denom != 0:
            return None
        terms.append(numer // denom)
    return terms


def binom(n, k):
    if k < 0 or n < 0 or k > n:
        return 0
    k = min(k, n - k)
    c = 1
    for i in range(k):
        c = c * (n - i) // (i + 1)
    return c


def cartier_entry(m, t, exponent):
    total = 0
    for alpha in range(m + 1):
        beta = exponent - 5 * alpha
        if beta < 0:
            continue
        gamma = m - alpha - beta
        if gamma < 0:
            continue
        total += binom(m, alpha) * binom(m - alpha, beta) * (t ** beta)
    return total


def cartier_matrix(n, t):
    m = (n - 1) // 2
    return [
        [cartier_entry(m, t, 2 * m), cartier_entry(m, t, 4 * m + 1)],
        [cartier_entry(m, t, 2 * m - 1), cartier_entry(m, t, 4 * m)],
    ]


def cartier_closed(n, t):
    if n == 3:
        return [[0, 1], [t, 0]]
    if n == 5:
        return [[0, 0], [0, 0]]
    if n == 7:
        return [[6 * t, 0], [3, 0]]
    if n == 9:
        return [[4 * t * t * t, 0], [12 * t * t, 4 * t]]
    if n == 11:
        return [[10, 5 * t], [5 * (t ** 4), 5]]
    if n == 13:
        return [[90 * t * t, 6], [60 * t, 0]]
    if n == 15:
        return [[105 * (t ** 4), 0], [210 * (t ** 3), 0]]
    return None


def cartier_factors(n, t):
    if n == 3:
        return [1, 0] if t == 0 else [1, abs(t)]
    if n == 5:
        return [0, 0]
    if n == 7:
        return [3, 0]
    if n == 9:
        return [0, 0] if t == 0 else [4 * abs(t), 4 * (abs(t) ** 3)]
    if n == 11:
        return [5, 5 * abs((t ** 5) - 2)]
    if n == 13:
        return [6, 0] if t == 0 else [6, 60 * abs(t)]
    if n == 15:
        if t == 0:
            return [0, 0]
        return [105 * (abs(t) ** 3) * math.gcd(t, 2), 0]
    return None


def cartier_at_zero(n):
    m = (n - 1) // 2
    residue = n % 5
    if residue in (0, 4):
        return [[0, 0], [0, 0]]
    if residue == 1:
        if (2 * m) % 5 != 0 or (4 * m) % 5 != 0:
            return None
        return [[binom(m, (2 * m) // 5), 0], [0, binom(m, (4 * m) // 5)]]
    if residue == 2:
        if (2 * m - 1) % 5 != 0:
            return None
        return [[0, 0], [binom(m, (2 * m - 1) // 5), 0]]
    if residue == 3:
        if (4 * m + 1) % 5 != 0:
            return None
        return [[0, binom(m, (4 * m + 1) // 5)], [0, 0]]
    return None


def denom_lcm(matrix):
    a, b = matrix[0]
    c, d = matrix[1]
    det = a * d - b * c
    if det == 0:
        return 0
    ell = 1
    for value in (d, -b, -c, a):
        den = abs(det) // math.gcd(value, det)
        ell = abs(ell // math.gcd(ell, den) * den)
    return ell


def newton_gram(coeff_a, coeff_b, coeff_c):
    p0 = 3
    p1 = -coeff_a
    p2 = coeff_a * coeff_a - 2 * coeff_b
    p3 = -coeff_a * p2 - coeff_b * p1 - 3 * coeff_c
    p4 = -coeff_a * p3 - coeff_b * p2 - coeff_c * p1
    powers = (p0, p1, p2, p3, p4)
    return [[powers[i + j] for j in range(3)] for i in range(3)]


def cubic_disc(coeff_a, coeff_b, coeff_c):
    return (
        18 * coeff_a * coeff_b * coeff_c
        - 4 * (coeff_a ** 3) * coeff_c
        + (coeff_a * coeff_a) * (coeff_b * coeff_b)
        - 4 * (coeff_b ** 3)
        - 27 * coeff_c * coeff_c
    )


def node_coeffs(root, delta):
    other = root + delta
    coeff_a = -(2 * root + other)
    coeff_b = root * root + 2 * root * other
    coeff_c = -(root * root) * other
    return coeff_a, coeff_b, coeff_c


def node_factors(delta):
    g = math.gcd(3, delta)
    return [g, (2 * delta * delta) // g, 0]


def self_test():
    check_eq("det-id", det_leibniz([[1, 0], [0, 1]]), 1)
    check_eq("det-2x2-cross", det_leibniz([[4, 6], [2, 8]]), det2([[4, 6], [2, 8]]))
    check_eq("snf-2-4", invariant_factors([[2, 0], [0, 4]]), [2, 4])
    check_eq(
        "snf-2-3-6",
        invariant_factors([[2, 0, 0], [0, 3, 0], [0, 0, 6]]),
        [1, 6, 6],
    )
    check_eq("snf-rank1", invariant_factors([[0, 1], [0, 0]]), [1, 0])
    check_eq("snf-zero", invariant_factors([[0, 0], [0, 0]]), [0, 0])
    check_eq("phi5-1", phi5(1), 5)
    check_eq("phi5-2", phi5(2), 31)


def check_odd_ray(samples):
    for b in samples:
        terms = odd_tau(b)
        check_eq("odd-len-%s" % b, len(terms), 9)
        for index, value in enumerate(terms):
            congruent = (value - 1) % b == 0 if b != 0 else value == 1
            check("odd-cong-b%s-n%s" % (b, index), congruent, "tau=%s" % value)
        h5 = hankel(terms, 5)
        h4 = hankel(terms, 4)
        check_eq("odd-det5-%s" % b, det_leibniz(h5), b ** 4)
        check_eq("odd-snf5-%s" % b, invariant_factors(h5), odd_factors(b))
        bb = abs(b)
        check_eq("odd-snf4-%s" % b, invariant_factors(h4), [1, bb, bb, 0])
        if b != 0:
            check(
                "odd-Q-invisible-%s" % b,
                det_leibniz(h5) != 0 and odd_factors(b)[1] > 0,
                "",
            )
        if abs(b) == 1:
            check_eq("odd-gl5-%s" % b, invariant_factors(h5), [1, 1, 1, 1, 1])
            check_eq("odd-unimodular-%s" % b, abs(det_leibniz(h5)), 1)
        if abs(b) > 1:
            check(
                "odd-torsion-%s" % b,
                odd_factors(b)[1] > 1 and det_leibniz(h5) != 0,
                "",
            )


def check_even_ray(samples):
    for a in samples:
        terms = even_tau(a)
        for index, value in enumerate(terms):
            congruent = (value - 1) % a == 0 if a != 0 else value == 1
            check("even-cong-a%s-n%s" % (a, index), congruent, "tau=%s" % value)
        h5 = hankel(terms, 5)
        h4 = hankel(terms[:7], 4)
        predicted_det = -(a ** 4) * (a + 1) * phi5(a)
        check_eq("even-det5-%s" % a, det_leibniz(h5), predicted_det)
        check_eq("even-snf5-%s" % a, invariant_factors(h5), even_factors(a))
        check_eq("even-det4-%s" % a, det_leibniz(h4), -(a ** 3))
        check_eq("even-snf4-%s" % a, invariant_factors(h4), admissible_factors(a))
        if a not in (0, -1):
            check(
                "even-Q-invisible-%s" % a,
                predicted_det != 0 and max(even_factors(a)) > 1,
                "",
            )
        if a == 2:
            check_eq("even-a2-snf", even_factors(a), [1, 2, 2, 2, 186])
            check("even-a2-31-in-d5", 186 % 31 == 0, "")
            check("even-a2-31-not-in-d4", 2 % 31 != 0, "")
        if a == 3:
            check_eq("even-a3-last", even_factors(a)[4], 1452)
            check("even-a3-11-in-d5", 1452 % 11 == 0, "")
            check("even-a3-11-not-in-d4", 3 % 11 != 0, "")
        if a == 1:
            check_eq("even-a1-classical-integer", even_factors(a), [1, 1, 1, 1, 10])
            check_eq("even-a1-tau5", terms[5], 2)


def check_admissible_wall(samples):
    admissible_pairs = (
        (0, 0),
        (1, 0),
        (0, 1),
        (1, 1),
        (-1, 1),
        (1, -1),
        (2, -3),
        (5, -1),
    )
    for a in samples:
        for u, v in admissible_pairs:
            beta5 = u * a
            beta6 = v * a
            terms = segment_tau(a, beta5, beta6)
            h4 = hankel(terms, 4)
            label = "w4-a%s-b5%s-b6%s" % (a, beta5, beta6)
            check_eq(label + "-det", det_leibniz(h4), -(a ** 3))
            check_eq(label + "-snf", invariant_factors(h4), admissible_factors(a))
    named = (
        (2, 1, 0, [1, 1, 1, 8], -5),
        (2, 0, 1, [1, 1, 2, 4], -6),
        (29, 1, 0, [1, 1, 1, 29 ** 3], 1 - 29 * 30),
        (0, 1, 0, [1, 1, 1, 0], 1),
        (31, 2, 4, None, None),
        (32, 2, 0, None, None),
        (43, 1, 43, None, None),
        (49, 7, 14, None, None),
        (25, 5, 0, None, None),
        (8, 3, 1, None, None),
        (9, 3, 1, None, None),
        (-29, 1, 0, None, None),
        (37, 1, 0, None, None),
        (41, 0, 1, None, None),
    )
    for a, beta5, beta6, expected, minor_expected in named:
        terms = segment_tau(a, beta5, beta6)
        h4 = hankel(terms, 4)
        label = "w4-break-%s-%s-%s" % (a, beta5, beta6)
        check_eq(label + "-det", det_leibniz(h4), -(a ** 3))
        got = invariant_factors(h4)
        if expected is None:
            check(label + "-not-wall", got != admissible_factors(a), "got %s" % got)
        else:
            check_eq(label + "-snf", got, expected)
        minor = terms[5] - terms[4] * terms[4]
        if minor_expected is not None:
            check_eq(label + "-minor", minor, minor_expected)
        divides = (a != 0 and minor % a == 0) or (a == 0 and minor == 0)
        if a == 0:
            escapes = terms != [1, 1, 1, 1, 1, 1, 1]
        elif abs(a) == 1:
            escapes = True
        else:
            escapes = not all((terms[i] - 1) % a == 0 for i in range(7))
        check(label + "-content-escapes", escapes, "tau=%s" % terms)
        if a != 0 and not divides:
            check(label + "-minor-not-div", minor % a != 0, "minor %s" % minor)


def check_recurrence_rays(samples):
    named = (
        (8, 3, [1, 1, 1, 1331]),
        (9, 3, [1, 6, 6, 48]),
    )
    for beta, gamma, expected in named:
        terms = somos4_prefix(beta, gamma, 6)
        check(name_ok(beta, gamma), terms is not None, "nonintegral before tau6")
        if terms is None:
            continue
        check_eq(
            "off-locus-h4-%s-%s" % (beta, gamma),
            invariant_factors(hankel(terms, 4)),
            expected,
        )
    for prime in samples:
        terms = somos4_prefix(0, prime, 6)
        check_eq(
            "alternating-h4-%s" % prime,
            invariant_factors(hankel(terms, 4)),
            admissible_factors(prime),
        )
        terms = somos4_prefix(prime, 0, 6)
        check_eq(
            "autonomous-h4-%s" % prime,
            invariant_factors(hankel(terms, 4)),
            admissible_factors(prime),
        )
        # Odd-step ray in (beta, gamma) coordinates: gamma = -beta, content |2 beta|.
        terms = somos4_prefix(prime, -prime, 8)
        check_eq(
            "odd-ray-coords-h5-%s" % prime,
            invariant_factors(hankel(terms, 5)),
            odd_factors(2 * prime),
        )
        # Even-step ray: beta = gamma, content |2 beta|, checked at H4 for every
        # sample and at H5 for the small samples below.
        terms = somos4_prefix(prime, prime, 6)
        check_eq(
            "even-ray-coords-h4-%s" % prime,
            invariant_factors(hankel(terms, 4)),
            admissible_factors(2 * prime),
        )


def name_ok(beta, gamma):
    return "off-locus-integral-window-%s-%s" % (beta, gamma)


def check_even_h5_coordinates():
    for beta in (1, -1, 2, 3, 5, -5, 15):
        terms = somos4_prefix(beta, beta, 8)
        check(
            "even-ray-h5-defined-%s" % beta,
            terms is not None,
            "",
        )
        if terms is None:
            continue
        check_eq(
            "even-ray-h5-%s" % beta,
            invariant_factors(hankel(terms, 5)),
            even_factors(2 * beta),
        )


def check_nodes(deltas):
    for delta in deltas:
        for root in (0, 1, -4, 7, delta, -delta):
            coeff_a, coeff_b, coeff_c = node_coeffs(root, delta)
            gram = newton_gram(coeff_a, coeff_b, coeff_c)
            label = "node-r%s-d%s" % (root, delta)
            check_eq(label + "-disc", cubic_disc(coeff_a, coeff_b, coeff_c), 0)
            check_eq(label + "-det", det_leibniz(gram), 0)
            check_eq(label + "-snf", invariant_factors(gram), node_factors(delta))
            if delta != 0:
                check(
                    label + "-Q-torsion-dies",
                    node_factors(delta)[0] >= 1 and det_leibniz(gram) == 0,
                    "",
                )
    # Separable discriminant split. Same determinant, two Smith forms.
    gram_a = newton_gram(-4, 2, 0)
    gram_b = newton_gram(-6, 1, 0)
    check_eq("split-disc-a", cubic_disc(-4, 2, 0), 32)
    check_eq("split-disc-b", cubic_disc(-6, 1, 0), 32)
    check_eq("split-det-a", det_leibniz(gram_a), 32)
    check_eq("split-det-b", det_leibniz(gram_b), 32)
    check_eq("split-snf-a", invariant_factors(gram_a), [1, 4, 8])
    check_eq("split-snf-b", invariant_factors(gram_b), [1, 2, 16])
    check("split-distinct", [1, 4, 8] != [1, 2, 16], "")


def check_cartier(t_samples):
    monomial_n = (3, 5, 7, 9, 11, 13, 15)
    for n in monomial_n:
        for t in t_samples:
            matrix = cartier_matrix(n, t)
            closed = cartier_closed(n, t)
            check_eq("cartier-matrix-n%s-t%s" % (n, t), matrix, closed)
            check_eq(
                "cartier-snf-n%s-t%s" % (n, t),
                invariant_factors(matrix),
                cartier_factors(n, t),
            )
            if n == 11:
                det = det2(matrix)
                check_eq("cartier11-det-t%s" % t, det, 25 * (2 - (t ** 5)))
                check_eq("cartier11-gcd-11-t%s" % t, math.gcd(det, 11), 1)
                check_eq("cartier11-d1-t%s" % t, cartier_factors(11, t)[0], 5)
                check_eq(
                    "cartier11-denom-t%s" % t,
                    denom_lcm(matrix),
                    cartier_factors(11, t)[1],
                )
            if n == 9 and t != 0 and t % 3 != 0:
                det = det2(matrix)
                check_eq("cartier9-gap-gcd-t%s" % t, math.gcd(det, 9), 1)
                check("cartier9-gap-d1-t%s" % t, cartier_factors(9, t)[0] > 1, "")
            if n == 13 and t != 0 and t % 13 != 0:
                det = det2(matrix)
                check_eq("cartier13-gap-gcd-t%s" % t, math.gcd(abs(det), 13), 1)
                check_eq("cartier13-d1-t%s" % t, cartier_factors(13, t)[0], 6)
            if n == 7:
                check_eq("cartier7-stable-t%s" % t, cartier_factors(7, t), [3, 0])
    wall_n = list(range(3, 48, 2)) + [49, 81, 121, 125, 243]
    for n in wall_n:
        predicted = cartier_at_zero(n)
        check("wall-shape-defined-%s" % n, predicted is not None, "")
        if predicted is None:
            continue
        check_eq("wall-n%s" % n, cartier_matrix(n, 0), predicted)


def main():
    samples = [
        0, 1, -1, 2, -2, 3, -3, 4, 5, -5, 6, 8, 9, -8, 12, 15, 16,
        25, 27, 32, 49, -25, -32, 29, 31, 37, 41, 43, -29, -31, -43,
        121,
    ]
    cartier_t = [
        0, 1, -1, 2, -2, 3, 4, 5, 8, 9, 16, 25, 27, 32, 49,
        29, 31, 37, 41, 43, -29, -43,
    ]
    self_test()
    check_odd_ray(samples)
    check_even_ray(samples)
    check_admissible_wall(samples)
    check_recurrence_rays([1, 2, 3, 5, 15, 29, 31, 37, 41, 43, -2, -29])
    check_even_h5_coordinates()
    check_nodes(samples)
    check_cartier(cartier_t)
    # Explicit named predictions the guillotine can recompute without this file.
    check_eq("pred-odd-43", odd_factors(43), [1, 43, 43, 43, 43])
    check_eq("pred-odd-43-det", 43 ** 4, 3418801)
    check_eq("pred-even-2-last", even_factors(2)[4], 186)
    check_eq("pred-even-43-last", even_factors(43)[4], abs(43 * 44 * phi5(43)))
    check_eq("pred-node-43", node_factors(43), [1, 2 * 43 * 43, 0])
    check_eq("pred-node-9", node_factors(9), [3, 54, 0])
    check_eq("pred-node-0", node_factors(0), [3, 0, 0])
    check_eq("pred-c11-t43", cartier_factors(11, 43), [5, 5 * abs(43 ** 5 - 2)])
    check_eq("pred-c11-t1", cartier_factors(11, 1), [5, 5])
    print("foundry-wave7")
    print("checks=%s" % CHECKS)
    print("failures=%s" % len(FAILURES))
    print("odd_b_count=%s" % len(samples))
    print("even_a_count=%s" % len(samples))
    print("cartier_t_count=%s" % len(cartier_t))
    print("named_odd_43=%s" % odd_factors(43))
    print("named_even_2=%s" % even_factors(2))
    print("named_even_43_last=%s" % even_factors(43)[4])
    print("named_node_43=%s" % node_factors(43))
    print("named_cartier11_t43=%s" % cartier_factors(11, 43))
    if FAILURES:
        for item in FAILURES:
            print(item)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
