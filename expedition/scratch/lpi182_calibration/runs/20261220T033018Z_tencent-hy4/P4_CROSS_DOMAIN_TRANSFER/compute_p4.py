Q0 = lambda a, b: a*a + b*b
Q1 = lambda a, b: a*a - a*b + b*b

def counts(Q, m):
    n = 0
    e = 0
    R = 2*int(m**0.5) + 4
    for a in range(-R, R+1):
        for b in range(-R, R+1):
            v = Q(a, b)
            if v <= m:
                n += 1
            if v == m:
                e += 1
    return n, e

ms = [1, 4, 7, 12, 13]
print("m N0 N1 r0 r1 r1%6")
for m in ms:
    n0, e0 = counts(Q0, m)
    n1, e1 = counts(Q1, m)
    print(m, n0, n1, e0, e1, e1 % 6 if e1 else "-")

bad = []
for m in range(1, 1001):
    _, e1 = counts(Q1, m)
    if e1 and e1 % 6:
        bad.append((m, e1))
print("bad divisibility:", bad[:10])

# Bernstein degree-4 coefficients via elevation from power basis
c = [3, -6, 4, 0, 0]  # p_1(y) = 4y^2 - 6y + 3
from math import comb
from fractions import Fraction
n = 4
b = [sum(Fraction(c[k]) * Fraction(comb(i, k), comb(n, k)) for k in range(i+1)) for i in range(n+1)]
print("bernstein deg4:", b)
