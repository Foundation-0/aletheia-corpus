"""Finite-strip pole bounds in G3.  See G3-NEAR-POLES.md."""

import mpmath as mp
from mpmath import iv


def _least(x, y):
    return iv.mpf(min(x.a, y.a))


def _greatest(x, y):
    return iv.mpf(max(x.b, y.b))


def _require(test, message):
    if not test:
        raise ArithmeticError(message)


def strip_curvature():
    # Uniform in r, including boxes where an upper bound on kappa
    # alone would be smaller than the bound on r*kappa.
    return iv.mpf('1.23')


def phase_drift(G, u_max, delta):
    return _greatest(iv.mpf(1), G['K_D2'] * u_max ** 2 - 1) * delta


def valley_coefficients(G, tb, U, ct_min, delta):
    """Axial inverse and post-hit Fourier bounds for |D| = 1. See G3-VALLEY.md."""
    _require(ct_min.a >= 36 and tb.a > 0 and tb.b < 3 and U.a > 0
             and U.b < iv.mpf('0.43').a and 0 <= delta.a and delta.b < 1,
             'small-radius valley parameters')
    drift = phase_drift(G, U, delta)
    _require(drift.b < 1 and (2 * U * (1 + drift)).b < 1, 'unique first hit')
    dw = (1 + delta) / (2 * ct_min)
    a_lo = G['te_lo'] * (1 - dw) / (1 + dw) ** 2
    a_hi = G['te_hi'] * (1 + dw) / (1 - dw) ** 2
    ell = G['te_hi'] * tb * U ** 2
    E = iv.pi ** 2 * (1 - delta) ** 2 / (a_hi * tb)
    _require(a_lo.a > 0 and ell.b < 1 and ell.b < E.a, 'axial saddle separation')
    b2 = (1 - delta) ** 2 - a_hi * tb * ell / iv.pi ** 2
    _require(b2.a > 0, 'axial inverse')
    b = iv.sqrt(b2)
    B = 1 / (1 + delta) - 2 * a_hi * tb / (iv.pi ** 2 * b * (1 - delta + b))
    _require(B.a > 0, 'positive valley coefficient')
    return B, b, ell, E, a_lo


def inner_vertical(G, ct_min):
    # For E < 8*ct/ct_min.  Large first modes are budgeted separately.
    a = 8 / (2 * iv.pi * ct_min * iv.mpf('6.9'))
    return G['te_hi'] * iv.mpf(2) ** a / (1 - a) ** 2


class Outer:
    """Bound either sign of y at |x| >= u0.  J is a lower bound on |D|."""

    def __init__(self, G, J, lo, hi, delta, q, prod, ct):
        self.lo = lo
        self.hi = hi
        self.J = J
        self.A = 1 + phase_drift(G, hi, delta) / J
        self.b1 = G['te_hi'] / (iv.pi * q)
        self.b2 = strip_curvature() / (4 * iv.pi ** 2 * ct * q)
        self.cubic = iv.pi * G['K_D2'] * delta / J ** 3
        self.cross = iv.mpf('0.21')
        effective = G['c_re5'] - iv.pi * G['C_D0'] * G['K_D2'] * iv.mpf('0.45')
        _require(effective.a > mp.mpf('0.83'), 'outer radial coefficient')
        self.c1 = J ** 3 * self.A / (effective * prod)
        self.c2 = strip_curvature() * J ** 2 / (4 * iv.pi ** 2 * effective * ct ** 2)

    def phase(self, E):
        v = self.c1 * E + self.c2 * E ** 2
        t = self.J * self.lo
        b = v / (t + iv.sqrt(t ** 2 + v))
        correction = iv.mpf(min((self.cubic * v).b,
                                (self.cross * self.b1 * E / self.J).b))
        return ((2 * iv.pi * self.A + correction) * b
                + self.b1 * (self.hi + b / self.J) * E + self.b2 * E ** 2)

    def lower(self, distance):
        _require(distance.a > 0, 'nonpositive pole distance')
        lo, hi = mp.mpf(0), mp.mpf(1)
        while self.phase(iv.mpf(hi)).b < distance.a:
            hi *= 2
        for _ in range(30):
            mid = (lo + hi) / 2
            if self.phase(iv.mpf(mid)).b < distance.a:
                lo = mid
            else:
                hi = mid
        result = iv.mpf(lo)
        _require(result.a > 0 and self.phase(result).b < distance.a, 'outer height')
        return result

    def tail_rate(self, E):
        s = iv.sqrt(self.c1 / E + self.c2)
        a = ((2 * iv.pi * self.A * s + self.b1 * self.hi) / E
             + (1 + self.cross) * self.b1 * s / self.J + self.b2)
        return iv.sqrt(2 * iv.pi / a)


def higher(G, J, lo, hi, delta, q, prod, ct):
    """Log budget including any returning or tall first inward poles."""
    def cost(E):
        return -iv.log(1 - iv.exp(-E))

    outer = Outer(G, J, lo, hi, delta, q, prod, ct)
    T = strip_curvature()
    rate = iv.pi ** 2 * q / (T * hi)
    _require(rate.a > 3, 'inner rate')
    total = 2 * cost(rate) / (1 - iv.exp(-2 * rate))
    H = outer.A
    if hi.b >= (1 / (2 * J * H)).a:
        # Deep terms through ceil(J*H*hi), followed by the even progression.
        b = 1 / (2 * J * H)
        deep = G['c_rein'] * prod * (2 * lo * b - b ** 2) / (J * H)
        _require(deep.a > 1, 'deep exponent')
        if J.a > 1:
            multiplicity = J * H * hi + 1
        else:
            _require((H * hi).b < 1, 'deep count')
            multiplicity = iv.mpf(1)
        total += 2 * multiplicity * cost(deep) + 2 * cost(2 * rate) / (1 - iv.exp(-2 * rate))

    # At most two first inward poles, one for each sign of x.
    low = 1 - phase_drift(G, hi, delta) / J
    _require(low.a > 0, 'return slope')
    ret = 4 * iv.pi ** 2 * J * low * q / T
    total += 2 * cost(_least(iv.mpf(8), ret))

    # Each side of x and each direction in height can contribute once.
    for m in range(1, 16):
        E = outer.lower(2 * iv.pi * m)
        total += 4 * cost(E)
    a = outer.tail_rate(E)
    t = a * iv.sqrt(15)
    _require(t.a > 5, 'outer tail')
    return total + 4 * iv.mpf('1.01') * 2 / a ** 2 * (t + 1) * iv.exp(-t)
