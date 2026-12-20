"""Independent exact arithmetic checks for the two Lean modules."""

from fractions import Fraction
import math
import sys


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def brocard():
    pairs = []
    for n in range(201):
        f = math.factorial(n)
        m = math.isqrt(f + 1)
        if m * m == f + 1:
            pairs.append((n, m))
        k = n // 2
        check(2 * (n - k) >= n and (k + 1) ** (n - k) <= f, f"tail at {n}")
    check(pairs == [(4, 5), (5, 11), (7, 71)], "Brocard search through 200")

    # D1 = 2^(2^101). Compare exponents without constructing the outer power.
    index = 1
    inner = 12 * index + 89
    check(inner == 101 and 2**inner >= 65 and 2**65 >= 7, "D1 threshold")
    check(2**65 // 2 == 2**64, "factorial threshold")
    # Integrate 1/2 <= 1/t <= 1 on [1,2] to bracket log 2.
    log2_lo, log2_hi = Fraction(1, 2), Fraction(1)
    lower = 64 * Fraction(1, 2) * log2_lo
    # 2 log m <= D1 + alpha (n log 4 + log m), log(n!) < 2 log m.
    alpha = 1 + Fraction(1, index + 1)
    check(alpha == Fraction(3, 2) and 2 - alpha > 0, "abc exponent")
    d_coeff = 2 / (2 - alpha)
    n_coeff = d_coeff * alpha * 2 * log2_hi
    check((lower, n_coeff, d_coeff) == (16, 12, 4), "logarithmic coefficients")
    check(lower - n_coeff == d_coeff > 0, "comparison yielding n < D1")
    print("Brocard through 200", pairs, "with coefficients", lower, n_coeff, d_coeff)


def reciprocal(p, q, r):
    value = Fraction(1, p) + Fraction(1, q) + Fraction(1, r)
    check((value < 1) == (q*r + p*r + p*q < p*q*r), "denominator clearing")
    return value


def maximum(minimum, cutoff, witness, target):
    # Sort p <= q <= r by symmetry. If q = 2 then p = 2 and the
    # first two terms already sum to one. Otherwise q >= 3.
    check(minimum in (2, 3) and 2 * Fraction(1, 2) == 1, "small q")
    # For every r > cutoff, monotonicity gives this strict upper bound.
    check(reciprocal(minimum, 3, cutoff + 1) < target, "unbounded tail")
    scores = {}
    for p in range(minimum, cutoff + 1):
        for q in range(p, cutoff + 1):
            for r in range(q, cutoff + 1):
                value = reciprocal(p, q, r)
                if minimum == 3:
                    check((value < 1) == ((p, q, r) != (3, 3, 3)), "cube exception")
                if value < 1:
                    scores[p, q, r] = value
    check(max(scores.values()) == target, "wrong maximum")
    check([key for key in scores if scores[key] == target] == [witness], "equality")
    print("Maximum", target, "at", witness)


def height(index, target, multiplier, inner):
    # log M <= D + alpha * target * log M. Check the full product.
    alpha = 1 + Fraction(1, index + 1)
    margin = 1 - alpha * target
    check(target == Fraction(index, index + 1), "reciprocal threshold")
    check(margin == Fraction(1, multiplier) and multiplier == (index + 1)**2,
          "height margin")
    check(12 * index + 89 == inner, "abc tower")
    print("abc parameter", index, "margin", margin, "inner exponent", inner)


def examples():
    # x, p, y, q, z, r. For the unit base use p = 7, the first hyperbolic choice.
    cases = (
        (1, 7, 2, 3, 3, 2),
        (2, 5, 7, 2, 3, 4),
        (7, 3, 13, 2, 2, 9),
        (2, 7, 17, 3, 71, 2),
        (3, 5, 11, 4, 122, 2),
        (17, 7, 76271, 3, 21063928, 2),
        (1414, 3, 2213459, 2, 65, 7),
        (9262, 3, 15312283, 2, 113, 7),
        (43, 8, 96222, 3, 30042907, 2),
        (33, 8, 1549034, 2, 15613, 3),
    )
    triples = set()
    for x, p, y, q, z, r in cases:
        a, b, c = x**p, y**q, z**r
        check(min(x, y, z) >= 1 and min(p, q, r) >= 2, f"domain at {x}")
        check(a + b == c, f"equation at {x}")
        check(math.gcd(x, y) == math.gcd(a, b) == math.gcd(a, c) == math.gcd(b, c) == 1,
              f"coprimality at {x}")
        check(reciprocal(p, q, r) <= Fraction(41, 42) < 1, f"exponents at {x}")
        # exp(t) >= t for positive t, and 2^(2^581) exceeds 2^100.
        check(c <= 2**100 and 100 <= 2**581, f"height at {x}")
        if min(x, y, z) >= 2:
            check(max(x, y, z, p, q, r) <= c, f"tuple at {x}")
        triples.add((a, b, c))
    check(len(triples) == 10, "distinct solutions")
    print("Fermat–Catalan examples", len(triples))


def main():
    brocard()
    maximum(2, 7, (2, 3, 7), Fraction(41, 42))
    maximum(3, 4, (3, 3, 4), Fraction(11, 12))
    height(41, Fraction(41, 42), 1764, 581)
    height(11, Fraction(11, 12), 144, 221)
    examples()
    print("PASS")


if __name__ == "__main__":
    sys.exit(main())
