"""Independent polynomial checks and negative controls. Run as a script."""

from fractions import Fraction as Q
from math import comb
from pathlib import Path
from runpy import run_path


def evaluate(p, x):
    return sum(c * x**j for j, c in enumerate(p))


def boundary(x):
    """Evaluate at w=x+iy using pairs (real part, coefficient of iy)."""
    square = x * (1 - x)

    def mul(p, q):
        a, b = p
        c, d = q
        return a*c - square*b*d, a*d + b*c

    w2 = mul((x, 1), (x, 1))
    u, v = mul(w2, w2)
    c, e = mul((x - 1, 1), (u, v))
    c += 1
    if v != 4 * x**2 * (2*x - 1):
        raise ValueError("Im(b)")
    return c*c + square*e*e, (4+u)**2 + square*v*v, c, e


def taylor_hull(p, i):
    """Translate in powers of 100x-i, then elevate monomials to Bernstein form."""
    n = len(p) - 1
    power = [sum(Q(p[k] * comb(k, j) * i**(k-j), 100**k)
                 for k in range(j, n + 1)) for j in range(n + 1)]
    values = [sum(power[j] * comb(k, j) / comb(n, j) for j in range(k + 1))
              for k in range(n + 1)]
    return min(values), max(values)


def check_certificate(checker):
    polynomials = [checker[key] for key in "ABCE"]
    for i in range(13):
        x = Q(i, 12)
        if tuple(evaluate(p, x) for p in polynomials) != boundary(x):
            raise ValueError(f"boundary data at {x}")
    for p in polynomials:
        for i in range(100):
            if checker["bounds"](p, i) != taylor_hull(p, i):
                raise ValueError(f"Bernstein bounds at cell {i}")
    verify = checker["verify"]
    if verify() != (100, 22, 121, 23):
        raise ValueError("incomplete cell coverage")

    a, b, c = checker["BANDS"]
    invalid = [
        (iter((a, b, c)), "expected reusable ranges"),
        (((Q(41), 43, 45), b, c), "noninteger range"),
        (((41, 43, True), b, c), "noninteger range"),
        (((41, Q(43), 45), b, c), "noninteger range"),
        ((a, b, c, (None, None, 34)), "noninteger range"),
        ((a, b, c, a), "gap or overlap"),
        ((), "missing infinite tail"),
        ((a, b), "missing infinite tail"),
        ((b, c), "gap or overlap"),
        ((a, c), "gap or overlap"),
        ((a, a, b, c), "gap or overlap"),
        (((41, 40, 45), b, c), "empty range"),
        (((41, 43, 0), b, c), "invalid endpoint"),
        (((41, 43, 48), b, c), "invalid endpoint"),
        (((41, 43, 44), b, c), "positive log modulus"),
        (((41, 43, 46), b, c), "positive phase"),
        (((41, 44, 45), (45, 61, 42), c), "positive phase"),
        ((a, (44, 61, 41), c), "positive log modulus"),
        ((a, b, (62, None, 35)), "positive phase"),
        ((a, b, (62, None, 1)), "growth ratio"),
    ]
    for bands, expected in invalid:
        try:
            verify(bands)
        except ValueError as exc:
            if str(exc) != expected:
                raise
        else:
            raise ValueError(f"accepted invalid ranges {bands}")
    # Widen a single hull. Equality cannot establish a strict bound.
    def reject(key, cell, low, high, reason):
        original = checker["bounds"]

        def widened(p, i):
            if p == checker[key] and i == cell:
                lo, hi = original(p, i)
                return (lo if low is None else low, hi if high is None else high)
            return original(p, i)

        namespace = verify.__globals__
        namespace["bounds"] = widened
        try:
            verify()
        except ValueError as exc:
            if str(exc) != reason:
                raise
        else:
            raise ValueError(f"accepted bad hull for {key} at {cell}")
        finally:
            namespace["bounds"] = original

    for key in "ABC":
        reject(key, 0, 0, None, "positive lower bounds")
    reject("A", 0, None, 2, "exclusion through 40")
    reject("E", 48, None, 0, "negative phase")
    reject("A", 45, Q(42**2, 41**2), None, "growth ratio")
    reject("B", 45, None, 100, "positive log modulus")
    reject("E", 0, -1, None, "positive phase")
    print(f"Passed 13 boundary identities, 400 hulls and {len(invalid)+8} negative controls.")


if __name__ == "__main__":
    check_certificate(run_path(str(Path(__file__).with_name("threshold.py"))))
