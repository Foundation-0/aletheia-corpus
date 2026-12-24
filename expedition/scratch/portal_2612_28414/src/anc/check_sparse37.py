"""Exact endpoint substitution for sparse layers, 3 <= r <= 7.

fhat and Uhat are the functions f-hat and U-hat of Lemma "Chord variant of
the two-prefix estimate" (Section 12)."""
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Please run without -O.")


def budget(n, r):
    if n == 3:
        return max(2-r/2, (28-r)/69)
    return max(2-2*r/(n+1), 2*r/((n+1)*(n+2)))


def gaps(n, r, x, z, lam, c, t):
    h = sum(max(0, 1-i*x) for i in range(1, 1 + (1 // x)))
    P = max(0, h+1-r/2)
    H, A0 = r+c, r-1+x
    Q = (1+z)*(budget(n, r)-P)

    def fhat(A, b):
        return (b-z*A/2)**2 / (2*A)

    def Uhat(A):
        return z*(x-P) + fhat(lam*A, x+lam*h-P)

    MH = z*(x-P) + fhat(H, 1+c-P) + H*t*t/2 - (t-z/2)*(1+c-x)
    M0 = z*(x-P) + fhat(A0, x-P)
    return [Q-2*Uhat(H), Q-Uhat(r-1), Q-Uhat(A0)-M0, Q-Uhat(H)-MH]


def run():
    for n in range(3, 7):
        rs = (F(n), F(220, 67) if n == 3 else n+F(2, n+3), F(n+1))
        rows = (['8/23 3/8 1/8 3/2 3/7', '3/8 3/7 2/7 6/5 2/5']
                if n == 3 else
                [f'2/{n+3} 1/3 1/6 4/3 3/10', '1/3 3/7 1/3 3/5 1/5'])
        rows.append('3/7 1/2 3/7 1/2 1/6')
        for row in rows:
            a, b, lam, c, t = map(F, row.split())
            assert 0 < lam <= a
            out = [gaps(n, r, x, z, lam, c, t)
                   for r, x, z in product(rs, (a, b), (F(0), F(1, 10)))]
            d = min(map(min, out))
            assert isinstance(d, F) and d >= F(1, 400)
            print(n, row, "minimum gap", d)


if __name__ == "__main__":
    run()
