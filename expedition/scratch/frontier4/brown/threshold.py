"""Rational certificate for the sharp threshold in THRESHOLD.md."""

from fractions import Fraction as Q
from math import comb


# Increasing powers of x. On the upper arc w=x+iy, y²=x(1-x),
# A=|a|², B=|b|², C=Re(a), E=Im(a)/y (by continuous extension).
A = (1, 0, -2, 26, -55, 31)
B = (16, 0, 8, -64, 65)
C = (1, 0, -1, 13, -28, 16)
E = (0, 0, 5, -20, 16)
# First r, last r (None for infinity), left endpoint in hundredths.
BANDS = ((41, 43, 45), (44, 61, 42), (62, None, 34))


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def bounds(p, i):
    """Bernstein hull on [i/100, (i+1)/100] via a homogeneous substitution."""
    n = len(p) - 1
    # Expand 100^n (1+t)^n p((i+(i+1)t)/(100(1+t))).
    coeff = [0] * (n + 1)
    for j, c in enumerate(p):
        for k in range(j + 1):
            term = c * 100**(n-j) * comb(j, k) * i**(j-k) * (i+1)**k
            for h in range(n - j + 1):
                coeff[k+h] += term * comb(n-j, h)
    values = [Q(v, 100**n * comb(n, k)) for k, v in enumerate(coeff)]
    return min(values), max(values)


def verify(bands=BANDS):
    require(type(bands) is tuple, "expected reusable ranges")
    start = 41
    for first, last, left in bands:
        require(type(first) is int and type(left) is int
                and (last is None or type(last) is int), "noninteger range")
        require(first == start, "gap or overlap")
        require(last is None or first <= last, "empty range")
        require(0 < left < 48, "invalid endpoint")
        start = None if last is None else last + 1
    require(start is None, "missing infinite tail")

    t = Q(1, 12)
    require(41 * (t - t**3 / 3) > Q(22, 7) + Q(1, 4), "phase constant")
    counts = [0, 0, 0, 0]
    for i in range(100):
        a, upper_a = bounds(A, i)
        b, upper_b = bounds(B, i)
        c, upper_c = bounds(C, i)
        e, upper_e = bounds(E, i)
        require(a > 0 and b > 0 and c > 0, "positive lower bounds")
        require(upper_a**40 < 1600 * b, "exclusion through 40")
        counts[0] += 1
        if 48 <= i < 70:
            require(-Q(9, 20) * upper_e > t * upper_c, "negative phase")
            counts[1] += 1
        for first, last, left in bands:
            if i < left:
                # y <= 1/2. Nonnegative Im(a) needs no quantitative bound.
                require(e >= 0 or (last is not None and -last * e < 6 * c),
                        "positive phase")
                counts[2] += 1
            elif i < 48:
                require(a > Q((first + 1)**2, first**2), "growth ratio")
                require(a**first > first**2 * upper_b, "positive log modulus")
                counts[3] += 1
    return tuple(counts)


if __name__ == "__main__":
    print("Threshold 41. Cell checks (exclusion, right, left, middle):", verify())
