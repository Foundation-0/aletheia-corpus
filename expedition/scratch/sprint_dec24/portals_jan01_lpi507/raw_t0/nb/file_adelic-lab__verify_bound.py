"""Exact checks of the two- and three-frequency bounds in the guide.

Run with Python 3.8 or later. The proof uses no floating-point numbers.
"""
from fractions import Fraction as Q
from math import isqrt


def log_ratio(z):
    """Enclose log((1+z)/(1-z)) on 0 <= z <= 1/3 by a geometric remainder."""
    assert 0 <= z <= Q(1, 3)
    low = 2 * sum(z**k / k for k in range(1, 20, 2))
    return low, low + 2 * z**21 / (21 * (1 - z*z))


L2, U2 = log_ratio(Q(1, 3))


def log_bounds(n):
    k = n.bit_length() - 1
    lo, hi = log_ratio(Q(n - 2**k, n + 2**k))
    return k*L2 + lo, k*U2 + hi


def lower_root(n, steps=2):
    """Round the 2**steps root down to a multiple of 10^(-8)."""
    d = 10**8
    scaled = n * d**(2**steps)
    for _ in range(steps):
        scaled = isqrt(scaled)
    return Q(scaled, d)


def coefficient_upper(p):
    return log_bounds(p)[1] / lower_root((p-1)**7)


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def verify():
    N = 1000
    b = coefficient_upper(5)
    loss = log_bounds(3)[1]**2 / (8 * log_bounds(5)[0])
    rest = sum(coefficient_upper(p) for p in range(7, N+1) if is_prime(p))
    L = log_bounds(2*N)[1]
    sigma = Q(3, 4)
    tail = (L/N + L/sigma + 1/sigma**2) / lower_root(N**3)
    checks = [('log 2', L2, '>', 693), ('b', b, '<', 143),
              ('square term', loss, '<', 94), ('primes 7 to 1000', rest, '<', 318),
              ('prime tail', tail, '<', 68)]
    for name, value, direction, m in checks:
        ok = value > Q(m, 1000) if direction == '>' else value < Q(m, 1000)
        if not ok:
            raise ArithmeticError(name)
        print(name, direction, Q(m, 1000))
    if L2 - b - loss - rest - tail <= Q(70, 1000):
        raise ArithmeticError('insufficient lower bound')
    print('Verified Re C(s) > 7/100 for Re s >= 3/4.')


def verify_three():
    """u = cos(theta), v = 2u^2-1. Use the tangent to 2v^2-1 at -1/5."""
    sigma = Q(21, 32)
    n = 10**6
    b = log_bounds(5)[1] / lower_root(4**53, 5)
    d = log_bounds(17)[1] / lower_root(16**53, 5)
    # a^2/(8(b-4d/5)) after dividing top and bottom by 4^(-1-sigma).
    denominator = log_bounds(5)[0] - Q(4, 5)*log_bounds(17)[1]/lower_root(4**53, 5)
    if denominator <= 0:
        raise ArithmeticError('nonpositive denominator')
    cost = b + Q(7, 25)*d + log_bounds(3)[1]**2 / (8*denominator)
    composite = bytearray(n+1)
    for p in range(2, isqrt(n)+1):
        if not composite[p]:
            composite[p*p::p] = bytes([1])*((n-p*p)//p+1)
    # Use a common denominator to keep the sum small. Round every term up.
    scale = 10**13
    total = 0
    for p in range(7, n+1):
        if composite[p] or p == 17:
            continue
        upper = log_bounds(p)[1] / lower_root((p-1)**53, 5)
        total += -(-upper.numerator*scale // upper.denominator)
    rest = Q(total, scale)
    L = log_bounds(2*n)[1]
    tail = (L/n + L/sigma + 1/sigma**2) / lower_root(n**21, 5)
    for name, value, cap in [('joint cost', cost, 280), ('other primes', rest, 409),
                             ('tail', tail, 3)]:
        if not value < Q(cap, 1000):
            raise ArithmeticError(name)
        print(name, '<', Q(cap, 1000))
    if L2-cost-rest-tail <= Q(1, 1000):
        raise ArithmeticError('insufficient lower bound')
    print('Verified Re C(s) > 1/1000 for Re s >= 21/32.')


if __name__ == '__main__':
    verify()
    verify_three()
