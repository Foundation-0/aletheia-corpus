"""Finite checks for INERT.md. All inequalities use integers or rationals."""

from fractions import Fraction as F
from math import gcd, isqrt, prod


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


pell = [0, 1]
for _ in range(202):
    pell.append(2 * pell[-1] + pell[-2])
B = [0]
for r in range(1, 101):
    value = pell[2*r+1]**2 - 1
    require(value == pell[2*r] * pell[2*r+2] and value % 8 == 0, "Pell product")
    B.append(value // 8)


def common(l, j):
    g = gcd(B[l], B[j])
    indices = [gcd(a, b) for a in (l, l+1) for b in (j, j+1)]
    require(32*g == prod(pell[2*i] for i in indices), "common divisor")
    return g


def exclude(l, j, p, n):
    require(p*p == 8*n+1 and common(l, j) % n == 0, "candidate")
    z2 = 1 + 8*p*p*(B[l]//n)*(B[j]//n)
    require(isqrt(z2)**2 != z2, (l, j, p))


def small():
    counts = []
    for l in range(1, 5):
        m = 16*B[l]+1
        a2 = F(100*m+143, 400*(m-1))
        b = F(27*m, 128*(m-1))
        u = 432 * F(100*m+143, 100*m)**2  # c_1 squared
        v = F(32*m*m, 27*(m*m-1))
        require(u*v*v < m*m, "Rickert growth")
        rows = pairs = 0
        for p in range(3, isqrt(8*B[l]+1)+1, 2):
            n = (p*p-1)//8
            if B[l] % n:
                continue
            rows += 1
            rhs = (F("3.08")*b*p*p)**2 * a2 * u
            k = next(i for i in range(1, 100)
                     if F(m)**(2*i-4) > rhs*(u*v*v)**i)
            cutoff = F("1.54")**2 * a2 * p*p * u**k * m**(2*k+1)
            require(8*B[-1] > cutoff, "Pell table too short")
            for j in range(l+1, len(B)):
                if 8*B[j] < cutoff and B[j] % n == 0:
                    exclude(l, j, p, n)
                    pairs += 1
        counts.append((rows, pairs))
    print("small l (parameters, admissible pairs)", counts)
    require(counts == [(2, 154), (5, 135), (10, 196), (4, 98)], "small cases")


def separated():
    require(F("0.9999999") * 4096 > 5*6**2, "index range")
    require(2048*F(200000, 512**2)*F("0.9999999")**4 > F("1562.4") > 6**4,
            "Zone 2 exponent")
    require(192 < F("0.9999999") * 2048, "large l")
    require(5*F("0.004144") + F("4.2427") < 2*F("2.23")
            and F("2.23")**2 < 5, "new J_1 endpoint")
    left2 = F("0.250001")**2 * F("8.00000001") * 5 / 64**2
    right2 = F("12.000002")**2 / 128
    require(left2 * 180 < F(1, 9), "I_0 left")
    require(right2**2 * F(9, 2048) / 5**2 < F(1, 8)**4, "h >= 3")
    require(29*105 < B[5] and left2 < F(1, 16)
            and right2 * 29 / 5**4 < F(1, 16), "h = 2")
    rows = 0
    for l in range(5, 25):
        for j in range(l+2, 3*l):
            g = common(l, j)
            require((8*g+1)*g*g < (180*B[l])**2, (l, j))
            rows += 1
    print("separated index pairs", rows)


def consecutive():
    require(pell[12] == 13860 and pell[18] == 2744210, "Pell endpoints")
    require(F(14*533, pell[12]) + 36**2//9 < 145, "upper H")
    x = F(53000, pell[18])**2
    y = F(533, pell[18])
    require(14*y + 288*x + (y+16*x)**2/9 < 1, "large l")
    counts = []
    for l in range(5, 8):
        g = common(l, l+1)
        count = 0
        for p in range(3, 650, 2):
            n = (p*p-1)//8
            if g % n == 0:
                exclude(l, l+1, p, n)
                count += 1
        counts.append(count)
    require(counts == [8, 2, 3], "consecutive cases")
    print("consecutive candidates", counts)


if __name__ == "__main__":
    small()
    separated()
    consecutive()
