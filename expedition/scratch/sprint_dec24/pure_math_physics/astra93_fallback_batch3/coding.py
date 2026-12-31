"""Exact Johnson scheme certificate and 2-adic coefficient tests."""
from fractions import Fraction as F
from math import comb


def check(ok, message):
    if not ok:
        raise ValueError(message)


def choose(n, i):
    return comb(n, i) if 0 <= i <= n else 0


def e(s, j):
    return sum((-1)**i * choose(j, i) * choose(11-j, s-i) * choose(16-j, s-i)
               for i in range(s+1))


Y = [0, F(1768, 95), F(15232, 95), F(16016, 19), F(56875, 19),
     F(141960, 19), F(248768, 19), F(289432, 19), F(180895, 19), 0, 0, 16744]


def pair_count(s):
    return sum(choose(11-s, i)*choose(s, 8-i)*choose(11-i, 8) for i in range(9))


def coefficients():
    # cross term averaged over a disjoint second test set
    f = [F(comb(11-j, 8-j)*comb(19-j, 3)*(comb(27, j)-choose(27, j-1)), comb(27, 11))
         for j in range(9)]
    g = [x*F((-1)**j*comb(8, j), comb(19, j)) for j, x in enumerate(f)]
    for s in range(12):
        check(sum(f[j]*e(s, j) for j in range(9)) == e(s, 0)*choose(11-s, 8), 'single')
        check(sum(g[j]*e(s, j) for j in range(9))*comb(19, 8) == e(s, 0)*pair_count(s), 'pair')
    return f, g


def eliminate():
    f, g = coefficients()
    check(sum(Y) == 66078 and min(Y) >= 0, 'dual total')
    for s in range(3, 12):
        check(e(s, 0)+sum(Y[j]*e(s, j) for j in range(1, 12)) == 0, 'dual row')
    c = comb(27, 8)
    check(f[0] == g[0] == F(165**2, c), 'mean')
    for t, expected in [(F(0), 65756), (F(19, 68), 65719)]:
        h = max((f[j]+t*g[j])/Y[j] for j in range(1, 9))
        if t:
            check(h == F(800, 86411), 'combined multiplier')

        def gap(m):
            a, b = 165*m % c, 330*m % c
            return (1-t)*a*(c-a) + t*b*(c-b)/2 - h*c*m*(66079-m)

        check(gap(expected) <= 0, 'cut boundary')
        minimum = min((gap(m), m) for m in range(expected+1, 66080))
        check(minimum[0] > 0, 'failed exclusion')
        print('t', t, 'bound', expected, 'minimum positive gap', minimum[0], 'at', minimum[1])


def valuation(x):
    check(x != 0, 'zero coefficient')
    return (x & -x).bit_length()-1


def stripes():
    tested = 0
    for n in range(2, 129, 2):
        r = valuation(n)
        for a in range(1, min(n+1, 1 << r)):
            for k in range(a, n+1):
                if a % 2 == k % 2 == 0:
                    continue
                delta = 1+valuation(a)+valuation(k)-r
                if delta == 0:
                    continue
                z = sum((-1)**j * comb(a, j)*choose(n-a, k-j) for j in range(a+1))
                check(valuation(z) == valuation(comb(n, k))+min(0, delta), (n, a, k))
                tested += 1
    print('valuation checks', tested)


if __name__ == '__main__':
    eliminate()
    stripes()
