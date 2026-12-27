"""Exact rational helpers. Standard library only, no floating point."""
from fractions import Fraction
from math import isqrt


def floor_q(x):
    """Largest integer <= x for an int or Fraction x."""
    return x.numerator // x.denominator


def ceil_q(x):
    """Smallest integer >= x for an int or Fraction x."""
    return -((-x.numerator) // x.denominator)


def sqrt_sandwich(x, bits):
    """Rationals (L, U) with L*L <= x <= U*U, U - L <= 2**-bits, L >= 0.

    The integer square root only proposes the bounds. They are re-checked here
    by exact squaring, so correctness never rests on isqrt itself.
    """
    if x < 0:
        raise ValueError("sqrt_sandwich needs x >= 0")
    unit = 1 << bits
    root = isqrt(floor_q(Fraction(x) * unit * unit))
    low = Fraction(root, unit)
    high = low if low * low == x else Fraction(root + 1, unit)
    if not (low * low <= x <= high * high):
        raise AssertionError("square-root sandwich failed")
    return low, high


def qstr(x):
    """Canonical 'p/q' string of a rational."""
    x = Fraction(x)
    return "%d/%d" % (x.numerator, x.denominator)
