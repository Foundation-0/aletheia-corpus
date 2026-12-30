"""Exact Landau Tier-1 certificate data (integer/rational only, no floats).

Mirrors the Lean K-10 definitions: line (A, B, D) from atoms, quadratic
Q(x) = (A Ld - Ln D) x^2 + 2 Ln D x + (B Ld - Ln D), rational x-knots near sqrt of the
r-switch points, and the homogeneous endpoint checks.
"""
import json
import os
import sys
from fractions import Fraction as F
from math import isqrt

HERE = os.path.dirname(os.path.abspath(__file__))
WIT = os.path.join(HERE, '..', '..', 'meta01_universal_positivity_dual', 'witnesses.json')
LN, LD = 3448812211044, 10 ** 11
TWO50 = 2 ** 50
TWO100 = 2 ** 100


def u(d, j):
    return ((j + 1) * (d + 1 - j)) ** 2


def h(d, k):
    return sum(u(d, j) * u(d, j + k) for j in range(d + 1 - k))


def cheb_w(X, w, d):
    a, b = w, w * X
    out = []
    for _ in range(d + 1):
        out.append(a)
        a, b = b, 2 * X * b - TWO100 * a
    return out


def moments(d, atoms):
    m = [0] * (d + 1)
    for X, w in atoms:
        for k, v in enumerate(cheb_w(X, w, d)):
            m[k] += v
    return m


def line(seg):
    """(A, B, D) with alpha = A / D = 1 - M1, beta = B / D = -M0."""
    if seg is None:
        return (1, 0, 1)
    d, C, atoms = seg['d'], seg['cap'], seg['atoms']
    sw = sum(w for _, w in atoms)
    swx = sum(w * X for X, w in atoms)
    h0, h1 = h(d, 0), h(d, 1)
    D = C * h0 * TWO50
    return (D - h1 * swx, -h0 * TWO50 * sw, D)


def caps_ok(seg):
    d, C, atoms = seg['d'], seg['cap'], seg['atoms']
    m = moments(d, atoms)
    h0 = h(d, 0)
    for k in range(2, d + 1):
        if not h(d, k) * m[k] <= C * h0 * TWO50 ** k:
            return False
    return True


def quad(A, B, D):
    return (A * LD - LN * D, 2 * LN * D, B * LD - LN * D)


def qhom(P, n, m):
    return P[0] * n * n + P[1] * n * m + P[2] * m * m


def sqrt_frac(q, bits=96):
    """Floor-rounded rational approximation of sqrt(q) with denominator 2^bits."""
    s = 2 ** bits
    return F(isqrt(q.numerator * s * s // q.denominator), s)


def build():
    with open(WIT) as fh:
        W = json.load(fh)
    segs = W['dual']['segments']
    switch = W['targets']['switch']
    lines = [line(c) for _, c in segs]
    act = [lines[k] for k in switch]
    knots = [F(1)]
    for (A1, B1, D1), (A2, B2, D2) in zip(act, act[1:]):
        a1, b1, a2, b2 = F(A1, D1), F(B1, D1), F(A2, D2), F(B2, D2)
        r = (b1 - b2) / (a2 - a1)
        knots.append(sqrt_frac(r))
    last = sqrt_frac(F(2)) + F(1, 2 ** 96)
    if not last * last >= 2:
        raise SystemExit('last knot below sqrt 2')
    knots.append(last)
    return W, segs, switch, lines, act, knots


def main():
    W, segs, switch, lines, act, knots = build()
    ok = True
    for j, (A, B, D) in enumerate(act):
        P = quad(A, B, D)
        lo, hi = knots[j], knots[j + 1]
        ql = qhom(P, lo.numerator, lo.denominator)
        qh = qhom(P, hi.numerator, hi.denominator)
        good = P[0] <= 0 and D > 0 and lo < hi and ql >= 0 and qh >= 0
        ok &= good
        mql = F(ql, lo.denominator ** 2 * D * LD)
        mqh = F(qh, hi.denominator ** 2 * D * LD)
        print(f'seg {j} line {switch[j]} ok={good} margin_lo={float(mql):.3e} margin_hi={float(mqh):.3e} bits(A,B,D)=({A.bit_length()},{B.bit_length()},{D.bit_length()})')
    print('all segments ok:', ok)
    for i, (_, c) in enumerate(segs):
        if c is not None and i in switch:
            print('caps line', i, 'd', c['d'], caps_ok(c))


if __name__ == '__main__':
    sys.exit(main())
