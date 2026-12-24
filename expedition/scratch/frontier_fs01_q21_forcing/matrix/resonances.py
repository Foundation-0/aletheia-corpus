from fractions import Fraction
from math import comb


def weight(k):
    return Fraction(comb(2*k, k), 4**k)


def regular(p, k):
    q = 4**(p-1)-1
    first = (weight(p*k)/weight(k)-1)/k if k else sum(Fraction((-q)**j, j) for j in range(1, 9))
    return first + p*sum(weight(p*k+d)/((p*k+d)*weight(k)) for d in range(1, p))


for prime, digit in [(5, 1), (7, 2)]:
    w = (prime-1)//2
    difference = sum((-1)**(w-i)*comb(w, i)*regular(prime, i) for i in range(w+1))
    modulus = prime**7
    observed = difference.numerator * pow(difference.denominator, -1, modulus) % modulus
    if observed != digit*prime**6:
        raise ValueError((prime, digit, observed))
    print(prime, w, observed, digit)
