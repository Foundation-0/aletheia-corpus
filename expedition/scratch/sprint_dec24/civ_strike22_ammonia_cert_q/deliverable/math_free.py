"""Exact integer helpers (no inexact standard-library module is imported)."""


def isqrt(n):
    """Floor square root of a nonnegative int by Newton iteration."""
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) // 2)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def gcd(a, b):
    while b:
        a, b = b, a % b
    return abs(a)


def lcm(*v):
    r = 1
    for a in v:
        r = r // gcd(r, a) * a
    return r
