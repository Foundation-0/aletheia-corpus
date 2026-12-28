#!/usr/bin/env python3
"""Second implementation of the certificate checker, and checks of small cases.

Without arguments the program reads the package, recomputes every verdict, compares it with the rows
in the Lean files and with the verdicts printed by Lean, and checks small cases of the theorems by
other methods. With --write it regenerates the certificates, the mutants and the Lean data files.
It uses the standard library and integers only.
"""

import copy
import json
import random
import re
import sys
from math import gcd
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LIB = ROOT / "FiniteFieldsCyclotomy"
PARTS = 8
MUTANTS = 1200

FAULTS = {
    1: "unknownKind", 2: "badArity", 3: "badShape", 4: "outOfRange", 5: "tooLarge", 6: "notPrime",
    7: "badParameter", 10: "notMonic", 11: "reducible", 12: "productMismatch", 13: "reducibleFactor",
    14: "degreeMismatch", 20: "zeroElement", 21: "powerNotOne", 22: "orderTooSmall", 23: "badPrimeList",
    30: "notARoot", 31: "orbitTooShort", 32: "notFixed", 40: "cyclotomicMismatch",
    41: "coefficientMismatch", 42: "smallCoefficient", 43: "valueMismatch", 44: "notADivisor",
    45: "dividesIndex", 50: "countMismatch", 60: "commutes", 61: "productNotZero", 62: "zeroFactor",
    63: "normMismatch", 70: "bezoutMismatch", 71: "squareMismatch", 72: "constantFactor",
    73: "splittingMismatch",
}


class Refused(Exception):
    """A certificate was refused with a fault code."""

    def __init__(self, code):
        super().__init__(code)
        self.code = code


def need(ok, code):
    if not ok:
        raise Refused(code)


# Numbers

def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def factor(n):
    out = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def mobius(n):
    f = factor(n)
    return 0 if any(e > 1 for e in f.values()) else (-1) ** len(f)


def totient(n):
    out = n
    for r in factor(n):
        out = out // r * (r - 1)
    return out


# Polynomials over the integers modulo p, constant term first, without trailing zeros

def trim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


def reduce_mod(a, p):
    return trim([c % p for c in a])


def add(a, b, p):
    n = max(len(a), len(b))
    return reduce_mod([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)], p)


def mul_plain(a, b):
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return out


def mul(a, b, p):
    return reduce_mod(mul_plain(a, b), p)


def divide(a, m, p):
    """Quotient and remainder; the leading coefficient of m must be a unit."""
    a = reduce_mod(a, p)
    m = reduce_mod(m, p)
    inv = pow(m[-1], -1, p)
    quo = [0] * max(0, len(a) - len(m) + 1)
    while len(a) >= len(m):
        c = a[-1] * inv % p
        shift = len(a) - len(m)
        quo[shift] = c
        a = trim([(x - c * m[i - shift]) % p if i >= shift else x for i, x in enumerate(a)])
    return trim(quo), a


def power(a, e, m, p):
    out = divide([1], m, p)[1]
    base = divide(a, m, p)[1]
    while e:
        if e & 1:
            out = divide(mul(out, base, p), m, p)[1]
        base = divide(mul(base, base, p), m, p)[1]
        e >>= 1
    return out


def poly_gcd(a, b, p):
    a, b = reduce_mod(a, p), reduce_mod(b, p)
    while b:
        a, b = b, divide(a, b, p)[1]
    if not a:
        return a
    inv = pow(a[-1], -1, p)
    return [c * inv % p for c in a]


def bezout(a, b, p):
    """u, v with u a + v b = the monic greatest common divisor."""
    r0, r1 = reduce_mod(a, p), reduce_mod(b, p)
    s0, s1, t0, t1 = [1], [], [], [1]
    while r1:
        quo, rem = divide(r0, r1, p)
        neg = [-c for c in quo]
        r0, r1 = r1, rem
        s0, s1 = s1, add(s0, mul(neg, s1, p), p)
        t0, t1 = t1, add(t0, mul(neg, t1, p), p)
    inv = pow(r0[-1], -1, p)
    return mul([inv], r0, p), mul([inv], s0, p), mul([inv], t0, p)


def derivative(a, p):
    return reduce_mod([i * c for i, c in enumerate(a)][1:], p)


def is_irreducible(f, p):
    """Rabin's test, a different method from the trial division used in Lean."""
    n = len(f) - 1
    if n < 1:
        return False
    x = [0, 1]
    for r in factor(n):
        low = add(power(x, p ** (n // r), f, p), [0, -1], p)
        if len(poly_gcd(low, f, p)) != 1:
            return False
    return add(power(x, p ** n, f, p), divide([0, -1], f, p)[1], p) == []


def element_value(f, a, m, p):
    """The value of f at the class of a modulo m."""
    out = []
    for c in reversed(f):
        out = add(divide(mul(out, a, p), m, p)[1], [c], p)
    return divide(out, m, p)[1]


def element_order(g, m, p, limit):
    """The order of a nonzero element, or None when it is larger than the limit."""
    one = divide([1], m, p)[1]
    cur = one
    for k in range(1, limit + 1):
        cur = divide(mul(cur, g, p), m, p)[1]
        if cur == one:
            return k
    return None


def irreducibles(p, d):
    """All monic irreducible polynomials of degree d, by listing."""
    out = []
    for code in range(p ** d):
        f, rest = [], code
        for _ in range(d):
            f.append(rest % p)
            rest //= p
        f.append(1)
        if is_irreducible(f, p):
            out.append(f)
    return out


def necklaces(p, n):
    """The number of monic irreducible polynomials, by subtracting smaller degrees."""
    counts = {}
    for d in divisors(n):
        counts[d] = (p ** d - sum(e * counts[e] for e in divisors(d) if e < d)) // d
    return counts[n]


# Cyclotomic polynomials from the Moebius product

PHI = {}


def cyclotomic(n):
    if n not in PHI:
        top, bottom = [1], [1]
        for d in divisors(n):
            mu = mobius(n // d)
            binomial = [-1] + [0] * (d - 1) + [1]
            if mu == 1:
                top = mul_plain(top, binomial)
            elif mu == -1:
                bottom = mul_plain(bottom, binomial)
        quo = [0] * (len(top) - len(bottom) + 1)
        for i in range(len(quo) - 1, -1, -1):
            quo[i] = top[i + len(bottom) - 1] // bottom[-1]
            for j, y in enumerate(bottom):
                top[i + j] -= quo[i] * y
        if any(top):
            raise RuntimeError("the division must be exact")
        PHI[n] = quo
    return PHI[n]


def value(f, x):
    out = 0
    for c in reversed(f):
        out = out * x + c
    return out


# The checker. The order of the tests is the one of the Lean checker.

def in_range(p, a):
    return all(0 <= c < p for c in a)


def need_prime(p):
    need(p <= 31, 5)
    need(is_prime(p), 6)


def need_degree(p, n):
    need(n >= 1, 7)
    need(n <= 10 and p ** (n // 2) <= 128, 5)


def need_monic(p, n, f):
    need(len(f) == n + 1, 3)
    need(in_range(p, f), 4)
    need(f[n] == 1, 10)


def need_field(p, n, f):
    need_prime(p)
    need_degree(p, n)
    need_monic(p, n, f)
    need(is_irreducible(f, p), 11)


def need_element(p, n, a):
    need(len(a) <= n, 3)
    need(in_range(p, a), 4)


def need_factors(p, fs):
    for f in fs:
        need(len(f) >= 2, 3)
        need_degree(p, len(f) - 1)
        need_monic(p, len(f) - 1, f)
        need(is_irreducible(f, p), 13)


def need_cyclotomic(n, table):
    need(n >= 1, 7)
    need(n <= 105, 5)
    ds = divisors(n)
    need(len(table) == len(ds) and all(len(f) == totient(d) + 1 for d, f in zip(ds, table)), 3)
    need(all(abs(c) <= 1000 for f in table for c in f), 4)
    need(all(f == cyclotomic(d) for d, f in zip(ds, table)), 40)


def product(p, fs):
    out = [1]
    for f in fs:
        out = mul(out, f, p)
    return out


def check_order(p, n, m, f, g, rs):
    need_field(p, n, f)
    need_element(p, n, g)
    need(any(g), 20)
    need(m >= 1, 7)
    need(m <= 1023, 5)
    need(rs == sorted(factor(m)), 23)
    k = element_order(g, f, p, m)
    need(k is not None and m % k == 0, 21)
    need(k == m, 22)


def check_minimal(p, n, d, f, a, m):
    need_field(p, n, f)
    need_element(p, n, a)
    need(d >= 1, 7)
    need(d <= 10 and p ** d <= 1023, 5)
    need_monic(p, d, m)
    need(element_value(m, a, f, p) == [], 30)
    orbit = [reduce_mod(a, p)]
    for _ in range(d):
        orbit.append(power(orbit[-1], p, f, p))
    need(orbit[d] == orbit[0], 32)
    need(all(orbit[j] != orbit[0] for j in range(1, d)), 31)


def mat_mul(p, a, b):
    return [sum(a[2 * i + k] * b[2 * k + j] for k in range(2)) % p for i in range(2) for j in range(2)]


def check_matrices(p, ms):
    need_prime(p)
    need(all(len(m) == 4 for m in ms), 3)
    need(all(in_range(p, m) for m in ms), 4)
    a, b, c, d = ms
    need(mat_mul(p, a, b) != mat_mul(p, b, a), 60)
    need(any(c) and any(d), 62)
    need(not any(mat_mul(p, c, d)), 61)


def quat_mul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return [a * e - b * f - c * g - d * h, a * f + b * e + c * h - d * g,
            a * g - b * h + c * e + d * f, a * h + b * g - c * f + d * e]


def check_quaternions(norm, x, y):
    need(len(x) == 4 and len(y) == 4, 3)
    need(all(abs(c) <= 1000 for c in x + y), 4)
    need(quat_mul(x, y) != quat_mul(y, x), 60)
    need(quat_mul(x, [x[0], -x[1], -x[2], -x[3]]) == [norm, 0, 0, 0], 63)


def check(kind, nums, data):
    shapes = {1: (2, 1), 3: (3, 3), 4: (3, 3), 7: (3, 0), 8: (2, 3), 9: (1, 4), 10: (1, 2), 11: (1, 3),
              12: (1, 3), 2: (1, None), 5: (1, None), 6: (2, None), 13: (3, None), 14: (3, None), 15: (2, None)}
    need(kind in shapes, 1)
    want_nums, want_data = shapes[kind]
    need(len(nums) == want_nums and (want_data is None or len(data) == want_data), 2)
    if kind == 1:
        need_field(nums[0], nums[1], data[0])
    elif kind == 2:
        need(len(data) >= 1, 2)
        p, f, fs = nums[0], data[0], data[1:]
        need_prime(p)
        need(len(f) >= 2, 3)
        need(len(f) <= 40, 5)
        need_monic(p, len(f) - 1, f)
        need_factors(p, fs)
        need(product(p, fs) == f, 12)
    elif kind == 3:
        check_order(*nums, *data)
    elif kind == 4:
        check_minimal(*nums, *data)
    elif kind == 5:
        need_cyclotomic(nums[0], data)
    elif kind == 6:
        need(len(data) >= 1 and len(data[0]) == 1, 2)
        n, k = nums
        c = data[0][0]
        need_cyclotomic(n, data[1:])
        f = cyclotomic(n)
        need((f[k] if k < len(f) else 0) == c, 41)
        need(abs(c) >= 2, 42)
    elif kind == 7:
        p, n, m = nums
        need_prime(p)
        need(n >= 1, 7)
        need(n <= 64, 5)
        need(necklaces(p, n) == m, 50)
    elif kind == 8:
        p, n = nums
        f, g, r = data
        need_field(p, n, f)
        need_field(p, n, g)
        need_element(p, n, r)
        need(element_value(f, r, g, p) == [], 30)
    elif kind == 9:
        check_matrices(nums[0], data)
    elif kind == 10:
        check_quaternions(nums[0], *data)
    elif kind == 11:
        p = nums[0]
        f, u, v = data
        need_prime(p)
        need(all(len(a) <= 40 for a in data), 5)
        need(all(in_range(p, a) for a in data), 4)
        need(add(mul(u, f, p), mul(v, derivative(f, p), p), p) == [1], 70)
    elif kind == 12:
        p = nums[0]
        f, q, c = data
        need_prime(p)
        need(all(len(a) <= 40 for a in data), 5)
        need(all(in_range(p, a) for a in data), 4)
        need(len(q) >= 2, 72)
        need(q[-1] == 1, 10)
        need(mul(mul(q, q, p), c, p) == trim(f), 71)
    elif kind == 13:
        n, a, r = nums
        need_cyclotomic(n, data)
        need(a <= 1000 and r <= 2000, 5)
        need(is_prime(r), 6)
        need(value(cyclotomic(n), a) % r == 0, 44)
        need(n % r != 0, 45)
    elif kind == 14:
        n, q, v = nums
        need(n >= 2 and q >= 2, 7)
        need(q <= 1000, 5)
        need_cyclotomic(n, data)
        need(value(cyclotomic(n), q) == v, 43)
    else:
        p, n = nums
        need_prime(p)
        need(n >= 1, 7)
        need(n <= 10 and p ** n <= 128, 5)
        need_factors(p, data)
        need(all(n % (len(f) - 1) == 0 for f in data), 14)
        need(product(p, data) == reduce_mod([0, -1] + [0] * (p ** n - 2) + [1], p), 73)


def verdict(kind, nums, data):
    try:
        check(kind, nums, data)
    except Refused as r:
        return r.code
    return 0


# Construction of the certificates

FIELDS = [(2, 2), (2, 3), (3, 2), (2, 4), (5, 2), (3, 3), (2, 5), (7, 2), (2, 6), (3, 4), (5, 3), (2, 7)]


def primitive_polynomial(p, n):
    """The first irreducible polynomial for which the class of x generates the nonzero elements."""
    for f in irreducibles(p, n):
        if element_order([0, 1], f, p, p ** n - 1) == p ** n - 1:
            return f
    raise RuntimeError("a primitive polynomial exists")


def minimal_polynomial(a, f, p):
    orbit = [reduce_mod(a, p)]
    while True:
        nxt = power(orbit[-1], p, f, p)
        if nxt == orbit[0]:
            break
        orbit.append(nxt)
    d = len(orbit)
    for g in irreducibles(p, d):
        if element_value(g, a, f, p) == []:
            return d, g
    raise RuntimeError("a minimal polynomial exists")


def table_for(n):
    return [cyclotomic(d) for d in divisors(n)]


def build_certificates():
    acc = []
    polys = {(p, n): primitive_polynomial(p, n) for p, n in FIELDS}
    for (p, n), f in polys.items():
        acc.append((1, [p, n], [f]))
        m = p ** n - 1
        acc.append((3, [p, n, m], [f, [0, 1], sorted(factor(m))]))
    for p, n in [(2, 1), (31, 1), (11, 2), (13, 3), (2, 10)]:
        acc.append((1, [p, n], [irreducibles(p, n)[0] if p ** n < 200 else next(
            g for g in ([c, 1] + [0] * (n - 2) + [1] for c in range(1, p)) if n == 3 and is_irreducible(g, p))]
            if (p, n) != (2, 10) else [[1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1]]))
    for p, n, e in [(2, 4, 3), (2, 4, 5), (3, 4, 16), (5, 3, 4), (2, 6, 9), (7, 2, 6)]:
        f = polys[(p, n)]
        g = power([0, 1], e, f, p)
        m = element_order(g, f, p, p ** n)
        acc.append((3, [p, n, m], [f, g, sorted(factor(m))]))
    for p, fs in [(2, [[1, 1], [1, 1], [1, 1, 1]]), (2, [[0, 1], [1, 1], [1, 1, 0, 1], [1, 0, 1, 1]]),
                  (3, [[1, 1], [2, 1], [1, 0, 1]]), (5, [[1, 1], [2, 1], [3, 1], [4, 1]]),
                  (7, [[3, 1], [3, 1], [1, 0, 1]]), (13, [[5, 1], [8, 1]]), (2, [[1, 1, 0, 0, 1]])]:
        acc.append((2, [p], [product(p, fs)] + fs))
    for p, n, e in [(2, 4, 1), (2, 4, 5), (2, 4, 0), (3, 4, 10), (3, 4, 2), (2, 6, 9), (2, 6, 21), (5, 3, 1),
                    (7, 2, 3), (2, 7, 11), (3, 3, 13)]:
        f = polys[(p, n)]
        a = power([0, 1], e, f, p)
        d, g = minimal_polynomial(a, f, p)
        acc.append((4, [p, n, d], [f, a, g]))
    acc.append((4, [2, 3, 1], [polys[(2, 3)], [], [0, 1]]))
    for n in list(range(1, 31)) + [105]:
        acc.append((5, [n], table_for(n)))
    acc.append((6, [105, 7], [[-2]] + table_for(105)))
    acc.append((6, [105, 41], [[-2]] + table_for(105)))
    for p, n in [(2, 1), (2, 2), (2, 7), (2, 12), (2, 64), (3, 4), (3, 6), (5, 3), (7, 2), (11, 5), (31, 2), (13, 30)]:
        acc.append((7, [p, n, necklaces(p, n)], []))
    for p, n in [(2, 3), (2, 4), (3, 2), (5, 2), (2, 5), (3, 3)]:
        fs = irreducibles(p, n)
        f, g = fs[0], fs[-1]
        for code in range(p ** n):
            r = trim([code // p ** i % p for i in range(n)])
            if element_value(f, r, g, p) == []:
                acc.append((8, [p, n], [f, g, r]))
                break
    acc.append((9, [2], [[1, 1, 0, 1], [1, 0, 1, 1], [1, 0, 0, 0], [0, 0, 0, 1]]))
    acc.append((9, [3], [[1, 2, 0, 1], [1, 0, 2, 1], [1, 1, 2, 2], [1, 2, 2, 1]]))
    acc.append((9, [5], [[0, 1, 0, 0], [0, 0, 1, 0], [1, 2, 2, 4], [3, 1, 1, 2]]))
    acc.append((10, [1], [[0, 1, 0, 0], [0, 0, 1, 0]]))
    acc.append((10, [30], [[1, 2, 3, 4], [0, 1, 1, 0]]))
    acc.append((10, [50], [[0, 3, 4, 5], [7, 0, 0, 1]]))
    for p, f in [(2, [1, 1, 0, 1]), (3, [2, 0, 0, 0, 1]), (5, [4, 0, 0, 1]), (7, [0, 6, 0, 0, 0, 0, 0, 1]), (2, [0, 1, 0, 0, 1])]:
        g, u, v = bezout(f, derivative(f, p), p)
        if g != [1]:
            raise RuntimeError("these polynomials are separable")
        acc.append((11, [p], [f, u, v]))
    for p, q, c in [(2, [1, 1], [1]), (3, [1, 0, 1], [1, 1]), (5, [2, 1], [3, 0, 1]), (2, [1, 1, 1], [1, 1])]:
        acc.append((12, [p], [mul(mul(q, q, p), c, p), q, c]))
    for n, a, r in [(4, 2, 5), (3, 2, 7), (5, 2, 31), (12, 2, 13), (7, 2, 127), (10, 3, 61), (9, 2, 73), (8, 2, 17),
                    (15, 2, 151)]:
        acc.append((13, [n, a, r], table_for(n)))
    for n, q in [(2, 2), (6, 2), (12, 3), (4, 10), (10, 2), (30, 2), (9, 5), (18, 2), (105, 2)]:
        acc.append((14, [n, q, value(cyclotomic(n), q)], table_for(n)))
    for p, n in [(2, 1), (2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (5, 2)]:
        acc.append((15, [p, n], [f for d in divisors(n) for f in irreducibles(p, d)]))

    f16, f8 = polys[(2, 4)], polys[(2, 3)]
    bad = [
        (1, 16, [2, 3], [f8]), (1, 0, [2, 3], [f8]), (2, 1, [2], [f8]), (2, 5, [3, 1], table_for(3)),
        (3, 1, [2, 3], [f8[:3]]), (3, 5, [6], table_for(6)[:3]), (4, 1, [2, 3], [[1, 2, 0, 1]]),
        (5, 1, [2, 12], [[1] * 13]), (5, 1, [37, 1], [[0, 1]]), (6, 1, [9, 1], [[0, 1]]), (7, 1, [2, 0], [[1]]),
        (10, 1, [3, 2], [[1, 0, 2]]), (11, 1, [2, 4], [[1, 0, 1, 0, 1]]), (11, 1, [5, 2], [[1, 0, 1]]),
        (12, 2, [2], [[1, 0, 0, 1], [1, 1], [1, 1], [1, 1]]), (13, 2, [2], [[1, 0, 1], [1, 0, 1]]),
        (14, 15, [2, 2], [[0, 1], [1, 1], [1, 1, 0, 1]]), (20, 3, [2, 4, 15], [f16, [0, 0], [3, 5]]),
        (21, 3, [2, 4, 5], [f16, [0, 1], [5]]), (22, 3, [2, 4, 15], [f16, power([0, 1], 3, f16, 2), [3, 5]]),
        (23, 3, [2, 4, 15], [f16, [0, 1], [5]]), (30, 4, [2, 4, 4], [f16, [0, 1], [1, 1, 1, 1, 1]]),
        (31, 4, [2, 4, 4], [f16, power([0, 1], 5, f16, 2), [1, 0, 1, 0, 1]]),
        (32, 4, [2, 4, 3], [f16, power([0, 1], 5, f16, 2), [1, 0, 0, 1]]),
        (40, 5, [6], [[-1, 1], [1, 1], [1, 1, 1], [1, 1, 1]]),
        (41, 6, [105, 8], [[-2]] + table_for(105)), (42, 6, [15, 1], [[-1]] + table_for(15)),
        (43, 14, [6, 2, 4], table_for(6)), (44, 13, [4, 2, 13], table_for(4)), (45, 13, [2, 3, 2], table_for(2)),
        (50, 7, [2, 4, 4], []), (60, 9, [2], [[1, 1, 0, 1], [1, 0, 0, 1], [1, 0, 0, 0], [0, 0, 0, 1]]),
        (60, 10, [5], [[1, 2, 0, 0], [3, 1, 0, 0]]),
        (61, 9, [2], [[1, 1, 0, 1], [1, 0, 1, 1], [1, 0, 0, 0], [1, 0, 0, 1]]),
        (62, 9, [2], [[1, 1, 0, 1], [1, 0, 1, 1], [0, 0, 0, 0], [0, 0, 0, 1]]),
        (63, 10, [2], [[0, 1, 0, 0], [0, 0, 1, 0]]), (70, 11, [2], [[1, 1, 0, 1], [1], [1]]),
        (71, 12, [2], [[1, 1, 1], [1, 1], [1]]), (72, 12, [2], [[1, 0, 1], [1], [1, 0, 1]]),
        (73, 15, [2, 2], [[0, 1], [1, 1]]), (73, 15, [2, 3], [[0, 1], [0, 1], [1, 1, 0, 1], [1, 0, 1, 1]]),
    ]
    certs = [{"kind": k, "nums": n, "data": d, "verdict": 0} for k, n, d in acc]
    certs += [{"kind": k, "nums": n, "data": d, "verdict": code} for code, k, n, d in bad]
    for c in certs:
        if verdict(c["kind"], c["nums"], c["data"]) != c["verdict"]:
            raise RuntimeError(f"unexpected verdict for {c}")
    return certs


def mutate(rng, cert, certs):
    """One random change, of the numbers, of the lists, or of the kind."""
    kind, nums, data = cert["kind"], list(cert["nums"]), copy.deepcopy(cert["data"])
    op = rng.randrange(17)
    if op <= 2:
        i = rng.randrange(len(nums))
        nums[i] = max(0, nums[i] + rng.choice([-2, -1, 1, 2]))
    elif op == 3:
        nums[rng.randrange(len(nums))] = rng.choice([0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 15, 20, 37, 41, 106, 1100, 2003])
    elif op == 4:
        if rng.randrange(2):
            nums.append(rng.randrange(5))
        else:
            nums.pop()
    elif op == 5:
        kind = rng.randrange(19)
    elif op == 6:
        other = rng.choice([c for c in certs if c["kind"] == kind])
        nums = list(other["nums"])
    elif op == 7 and data:
        other = rng.choice([c for c in certs if c["kind"] == kind])
        if other["data"]:
            data[rng.randrange(len(data))] = list(rng.choice(other["data"]))
    elif op == 8 and data:
        data.pop(rng.randrange(len(data)))
    elif op == 9 and data:
        data.append(list(rng.choice(data)))
    elif op == 10 and len(data) > 1:
        i, j = rng.sample(range(len(data)), 2)
        data[i], data[j] = data[j], data[i]
    elif data:
        row = data[rng.randrange(len(data))]
        if op == 11 and row:
            row.pop()
        elif op == 12:
            row.append(rng.randrange(2))
        elif op == 13 and row:
            row[rng.randrange(len(row))] = rng.choice([-1, 0, 1, 2, 3, 31, 1001])
        elif op == 14:
            for i in range(len(row)):
                row[i] = 0
        elif row:
            row[rng.randrange(len(row))] += rng.choice([-1, 1])
    return {"kind": kind, "nums": nums, "data": data}


def build_mutants(certs):
    rng = random.Random(20261228)
    small = [c for c in certs if sum(len(row) for row in c["data"]) <= 70 and c["nums"][0] != 105]
    large = [c for c in certs if c["nums"][0] == 105]
    seen = {json.dumps([c["kind"], c["nums"], c["data"]]) for c in certs}
    pools = {code: [] for code in [0] + list(FAULTS)}
    for step in range(60000):
        base = rng.choice(large if step % 60 == 0 else small)
        m = mutate(rng, base, small)
        key = json.dumps([m["kind"], m["nums"], m["data"]])
        if key in seen:
            continue
        seen.add(key)
        m["verdict"] = verdict(m["kind"], m["nums"], m["data"])
        pools[m["verdict"]].append(m)
    if not all(pools.values()):
        raise RuntimeError(f"faults never hit: {[c for c in pools if not pools[c]]}")
    out = []
    depth = 0
    while len(out) < MUTANTS:
        for code in pools:
            if depth < len(pools[code]) and len(out) < MUTANTS:
                out.append(pools[code][depth])
        depth += 1
    rng.shuffle(out)
    return out


# Files

def lean_list(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"


def lean_row(c):
    data = "[" + ", ".join(lean_list(row) for row in c["data"]) + "]"
    return f"({c['kind']}, {lean_list(c['nums'])}, {data}, {c['verdict']})"


def part_text(i, rows):
    body = ",\n".join("  " + lean_row(r) for r in rows)
    return f"""import FiniteFieldsCyclotomy.Tables

/-! This file is written by `src/verify.py --write`. A row is a kind, the numbers, the lists, and the
verdict code. -/

namespace FiniteFieldsCyclotomy

/-- Part {i} of the compared rows. -/
def rows{i} : List Row := [
{body}]

set_option maxRecDepth 100000 in
theorem parity{i} : rows{i}.all rowOk = true := by decide +kernel

end FiniteFieldsCyclotomy
"""


def phi_text():
    body = ",\n".join("  " + lean_list(cyclotomic(n)) for n in range(1, 106))
    fields = ",\n".join(f"  ({p}, {n}, {lean_list(primitive_polynomial(p, n))})" for p, n in FIELDS)
    return f"""import FiniteFieldsCyclotomy.Soundness

/-! This file is written by `src/verify.py --write`. -/

namespace FiniteFieldsCyclotomy

/-- The coefficients of `Φ_1, …, Φ_105`, constant term first. -/
def phiTable : List (List Int) := [
{body}]

/-- Rows `(p, n, P)`: the class of `x` generates the nonzero elements of `F_p[x] / (P)`, a field with
`p^n` elements. -/
def fieldTable : List (Nat × Nat × List Int) := [
{fields}]

end FiniteFieldsCyclotomy
"""


def write_all():
    certs = build_certificates()
    mutants = build_mutants(certs)
    dump = lambda rows: "[\n" + ",\n".join(json.dumps(r) for r in rows) + "\n]\n"
    (ROOT / "certificates.json").write_text(dump(certs))
    (ROOT / "mutants.json").write_text(dump(mutants))
    (LIB / "TableData.lean").write_text(phi_text())
    (LIB / "Parity").mkdir(exist_ok=True)
    rows = certs + mutants
    for i in range(PARTS):
        (LIB / "Parity" / f"Part{i}.lean").write_text(part_text(i, rows[i::PARTS]))
    print(f"wrote {len(certs)} certificates and {len(mutants)} mutants")


def load_package():
    pack = {
        "certificates": json.loads((ROOT / "certificates.json").read_text()),
        "mutants": json.loads((ROOT / "mutants.json").read_text()),
        "parts": [(LIB / "Parity" / f"Part{i}.lean").read_text() for i in range(PARTS)],
        "tables": (LIB / "TableData.lean").read_text(),
        "verdicts": (ROOT / "lean_verdicts.txt").read_text(),
    }
    return pack


ROW_RE = re.compile(r"^  \((\d+), (\[.*?\]), (\[.*\]), (\d+)\)[,\]]$")


def parse_part(text):
    out = []
    for line in text.splitlines():
        m = ROW_RE.match(line)
        if m:
            out.append((int(m[1]), json.loads(m[2]), json.loads(m[3]), int(m[4])))
    return out


def problems(pack):
    """Everything that is wrong with a package; an empty list means that it is accepted."""
    out = []
    certs, mutants = pack["certificates"], pack["mutants"]
    rows = certs + mutants
    if len(certs) < 120:
        out.append("too few certificates")
    if len(mutants) != MUTANTS:
        out.append("wrong number of mutants")
    keys = {json.dumps([c["kind"], c["nums"], c["data"]]) for c in rows}
    if len(keys) != len(rows):
        out.append("a row occurs twice")
    for i, c in enumerate(rows):
        if verdict(c["kind"], c["nums"], c["data"]) != c["verdict"]:
            out.append(f"row {i}: recomputed verdict differs")
    for group, name in [(certs, "certificates"), (mutants, "mutants")]:
        if {c["verdict"] for c in group} != set(FAULTS) | {0}:
            out.append(f"{name} do not hit every fault")
    striped = [parse_part(t) for t in pack["parts"]]
    for i, got in enumerate(striped):
        want = [(c["kind"], c["nums"], c["data"], c["verdict"]) for c in rows[i::PARTS]]
        if got != want:
            out.append(f"Lean rows of part {i} differ")
    codes = [int(line) for line in pack["verdicts"].split()]
    if codes != [r[3] for part in striped for r in part]:
        out.append("printed Lean verdicts differ")
    lines = [line.strip().rstrip(",") for line in pack["tables"].splitlines()]
    lists = [json.loads(line.replace("]]", "]")) for line in lines if line.startswith("[")]
    if lists != [cyclotomic(n) for n in range(1, 106)]:
        out.append("the table of cyclotomic polynomials differs")
    found = re.findall(r"^  \((\d+), (\d+), (\[.*?\])\)", pack["tables"], re.M)
    fields = [(int(p), int(n), json.loads(f)) for p, n, f in found]
    if [(p, n) for p, n, _ in fields] != FIELDS:
        out.append("the table of fields has the wrong sizes")
    for p, n, f in fields:
        if len(f) != n + 1 or not is_irreducible(f, p) or element_order([0, 1], f, p, p ** n - 1) != p ** n - 1:
            out.append(f"field row {p}^{n} is wrong")
    return out


def tampered(pack):
    """Changed copies of the package. Each one must be refused."""
    def with_change(change):
        new = copy.deepcopy(pack)
        change(new)
        return new

    def flip_verdict(q):
        q["certificates"][0]["verdict"] = 11

    def change_mutant(q):
        row = next(m for m in q["mutants"] if m["verdict"] == 0 and m["kind"] == 7)
        row["nums"][2] += 1

    def drop_mutant(q):
        q["mutants"].pop()

    def repeat_certificate(q):
        q["certificates"][1] = copy.deepcopy(q["certificates"][0])

    def change_lean_row(q):
        q["parts"][3] = re.sub(r", 0\),$", ", 2),", q["parts"][3], count=1, flags=re.M)

    def swap_lean_rows(q):
        lines = q["parts"][5].splitlines()
        first = next(i for i, line in enumerate(lines) if ROW_RE.match(line))
        lines[first], lines[first + 1] = lines[first + 1], lines[first]
        q["parts"][5] = "\n".join(lines)

    def change_printed(q):
        lines = q["verdicts"].splitlines()
        lines[10] = str(int(lines[10]) + 1)
        q["verdicts"] = "\n".join(lines)

    def change_phi(q):
        q["tables"] = q["tables"].replace("-2", "-1", 1)

    def change_field(q):
        q["tables"] = q["tables"].replace("(2, 2, [1, 1, 1])", "(2, 2, [1, 0, 1])")

    def hide_fault(q):
        q["certificates"] = [c for c in q["certificates"] if c["verdict"] != 73]

    changes = [flip_verdict, change_mutant, drop_mutant, repeat_certificate, change_lean_row, swap_lean_rows,
               change_printed, change_phi, change_field, hide_fault]
    return [(c.__name__, with_change(c)) for c in changes]


# Small cases of the theorems by other methods

def small_cases():
    report = []

    total = 0
    for p, n in [(2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 1), (3, 2), (3, 3), (3, 4),
                 (5, 1), (5, 2), (5, 3), (7, 2), (11, 2)]:
        found = len(irreducibles(p, n))
        if found != necklaces(p, n) or n * found != sum(mobius(n // d) * p ** d for d in divisors(n)):
            raise RuntimeError("count of irreducible polynomials")
        total += found
    report.append(f"irreducible polynomials listed and counted for 17 pairs p, n: {total}")

    fixed = 0
    for p, n in [(2, 4), (2, 6), (3, 4), (5, 3)]:
        f = primitive_polynomial(p, n)
        elems = [trim([code // p ** i % p for i in range(n)]) for code in range(p ** n)]
        for k in range(1, 9):
            if sum(1 for a in elems if power(a, p ** k, f, p) == a) != p ** gcd(k, n):
                raise RuntimeError("fixed field of a Frobenius power")
            fixed += 1
    report.append(f"fixed fields of Frobenius powers with p^gcd(k, n) elements: {fixed}")

    pairs = 0
    for n in range(2, 121):
        f = cyclotomic(n)
        k = next(i for i in range(1, len(f)) if f[i])
        if f[0] != 1 or abs(f[k]) != 1 or len(f) - 1 != totient(n) or f[-1] != 1:
            raise RuntimeError("lowest terms of a cyclotomic polynomial")
        for q in range(2, 21):
            if value(f, q) < q + 1:
                raise RuntimeError("lower bound")
            pairs += 1
    report.append(f"pairs n, q with 2 <= n <= 120, 2 <= q <= 20 and Phi_n(q) >= q + 1: {pairs}")

    first = next(n for n in range(1, 121) if any(abs(c) > 1 for c in cyclotomic(n)))
    where = [k for k, c in enumerate(cyclotomic(first)) if c == -2]
    report.append(f"first cyclotomic polynomial with a coefficient outside -1, 0, 1: n = {first}, -2 at {where}")

    split = 0
    for n in range(1, 25):
        for a in range(2, 13):
            for r in factor(value(cyclotomic(n), a)):
                if n % r:
                    if (r - 1) % n:
                        raise RuntimeError("prime divisor of a cyclotomic value")
                    split += 1
    report.append(f"prime divisors r of Phi_n(a) with r = 1 modulo n, for n <= 24 and a <= 12: {split}")

    solutions = 0
    for q in [2, 3, 4, 5, 7, 8, 9]:
        for n in range(2, 13):
            top = q ** n - 1
            parts = {top // (q ** d - 1) for d in divisors(n) if d < n}
            reach = {0}
            if top <= 70000:
                sums = bytearray(top + 1)
                sums[0] = 1
                for part in parts:
                    for s in range(part, top + 1):
                        sums[s] |= sums[s - part]
                solutions += sums[top - (q - 1)]
                reach.add(1)
    report.append(f"solutions of the class equation with n >= 2 found by search: {solutions}")
    if solutions:
        raise RuntimeError("class equation")

    mats = [[code >> i & 1 for i in range(4)] for code in range(16)]
    units = [m for m in mats if (m[0] * m[3] - m[1] * m[2]) % 2]
    noncommuting = sum(1 for a in mats for b in mats if mat_mul(2, a, b) != mat_mul(2, b, a))
    zero_pairs = sum(1 for a in mats for b in mats if any(a) and any(b) and not any(mat_mul(2, a, b)))
    report.append(f"2 x 2 matrices modulo 2: {len(mats)} elements, {len(units)} units, "
                  f"{noncommuting} pairs that do not commute, {zero_pairs} pairs of nonzero matrices with product 0")

    tested = 0
    for p, n in [(2, 5), (3, 4)]:
        for code in range(p ** n):
            f = [code // p ** i % p for i in range(n)] + [1]
            squares = any(divide(f, mul(g, g, p), p)[1] == [] for d in range(1, n // 2 + 1) for g in irreducibles(p, d))
            if (poly_gcd(f, derivative(f, p), p) == [1]) == squares:
                raise RuntimeError("separability")
            tested += 1
    report.append(f"monic polynomials for which gcd(f, f') = 1 agrees with having no repeated factor: {tested}")
    return report


def main():
    if sys.argv[1:] == ["--write"]:
        write_all()
        return 0
    pack = load_package()
    bad = problems(pack)
    for line in bad[:20]:
        print("PROBLEM:", line)
    if bad:
        return 1
    certs, mutants = pack["certificates"], pack["mutants"]
    good = sum(1 for c in certs if c["verdict"] == 0)
    still = sum(1 for m in mutants if m["verdict"] == 0)
    print(f"stored certificates: {len(certs)} ({good} accepted, {len(certs) - good} tampered and refused "
          "with the expected code)")
    print(f"random mutants: {len(mutants)} ({len(mutants) - still} refused, {still} still true)")
    rows = len(certs) + len(mutants)
    print(f"Lean kernel and Python agree on {rows} of {rows} verdicts, fault codes included")
    print(f"fault codes hit by the mutants: {len({m['verdict'] for m in mutants} - {0})} of {len(FAULTS)}")
    for code, name in FAULTS.items():
        print(f"   {code:2d} {name}: {sum(1 for m in mutants if m['verdict'] == code)}")
    for line in small_cases():
        print(line)
    refused = 0
    for name, changed in tampered(pack):
        if not problems(changed):
            print("PROBLEM: tampered package accepted:", name)
            return 1
        refused += 1
    print(f"tampered packages refused: {refused}")
    print("all checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
