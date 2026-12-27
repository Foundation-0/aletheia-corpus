"""Accumulate the same rational row bounds with shared integer denominators."""
from fractions import Fraction as Q
import cdqi_1m_eval_hardware as hw
from cdqi_1m_protocol import require


def common(xs):
    den = max(x.denominator for x in xs)
    require(all(den % x.denominator == 0 for x in xs), "non-dyadic input")
    return [x.numerator * (den // x.denominator) for x in xs], den


def row_bounds(row, amplitudes, radius_sq, gains):
    k = len(row)
    w, u = common(row)
    a, v = common(amplitudes)
    g, z = common(gains)
    require(k == len(a) == len(g) and min(a) >= 0 and radius_sq >= 0, "wire dimension")
    terms = [abs(x) * y for x, y in zip(w, a)]
    l1 = Q(sum(terms), u*v) + k * hw.HALF
    single = Q(max(terms), u*v) + hw.HALF
    lhs = radius_sq * Q(sum((x*y)**2 for x, y in zip(w, g)), (u*z)**2)
    return l1, single, lhs, l1 < hw.LIMIT and single < hw.LIMIT, lhs < (hw.LIMIT - k*hw.HALF)**2


def ane(model):
    original = hw.row_bounds
    def checked(row, a, r, g):
        out = row_bounds(row, a, r, g)
        if id(a) != checked.previous:
            require(out == original(row, a, r, g), "row parity")
            checked.previous = id(a)
        return out
    checked.previous = None
    hw.row_bounds = checked
    try:
        return hw.ane(model)
    finally:
        hw.row_bounds = original
