"""Two-coordinate periodic states, suborder correction and double-cover signs."""
from itertools import product, permutations
from math import gcd


def check(ok, what):
    if not ok:
        raise ValueError(what)


def sign(a, b, m):
    # Twice (a+b beta) is u + b sqrt(m^2+4).
    u = 2*a+m*b
    if u*b >= 0:
        return (u+b > 0)-(u+b < 0)
    return (1 if u > 0 else -1)*(1 if u*u > (m*m+4)*b*b else -1)


def domain(a, b, m, q):
    # Real coordinate x, conjugate y. Lower edge of y jumps at x=beta-m.
    if sign(a, b, m) < 0 or sign(a-q, b, m) >= 0:
        return False
    high = int(sign(a+m*q, b-q, m) >= 0)
    return sign(a+b*m-q, -b, m) < 0 and sign(a+b*m-high*q, q-b, m) > 0


def clocks():
    tests = 0
    for m, q in product(range(1, 7), range(1, 21)):
        states = {(a, b) for b in range(-2*q, 2*q+1)
                  for a in range(-m*b-abs(b), -m*b+abs(b)+q+1) if domain(a, b, m, q)}
        check(len(states) == len({(a % q, b % q) for a, b in states}) == q*q, 'domain')
        step = {}
        for a, b in states:
            u, v = b, a+m*b
            while sign(u-q, v, m) >= 0:
                u -= q
            step[a, b] = (u, v)
        check(set(step.values()) == states, 'state permutation')
        x, y = 1, 0
        perm = {z: z for z in states}
        for n in range(1, 25):
            x, y = y, x+m*y
            g = gcd(x-1, y)
            det = abs((x-1)**2+m*(x-1)*y-y*y)
            check(det % g == 0, 'Smith division')
            perm = {z: step[w] for z, w in perm.items()}
            fixed = {z for z, w in perm.items() if z == w}
            check(len(fixed) == gcd(g, q)*gcd(det//g, q), 'all fixed points')
            check(sum(b == 0 for a, b in fixed) == gcd(g, q), 'rational section')
            tests += 1
    print('clock triples', tests)


def order(m, q):
    a, b = 1, 0
    for n in range(1, q*q+1):
        a, b = b, (a+m*b) % q
        if (a, b) == (1, 0):
            return n
    raise ValueError('missing period')


def fib(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a+b
    return a


def suborders():
    tests = 0
    for h, q in product(range(1, 22, 2), range(2, 101)):
        m, index = 2*fib(h-1)+fib(h), fib(h)
        p = order(1, q)
        d = p//gcd(p, h)
        coeff = fib(h*d)
        check(coeff % q == 0, 'ambient order')
        check(order(m, q) == d*(index//gcd(index, coeff//q)), (h, q))
        tests += 1
    print('suborder tests', tests)


def covers():
    # The normalized 3 by 3 binary sign matrices have four free bits.
    count = 0
    for a, b, c, d in product(range(2), repeat=4):
        s = ((0, 0, 0), (0, a, b), (0, c, d))
        triple = any(all((x[i] ^ y[j]) == (s[i][j] ^ int(j != p[i]))
                         for i in range(3) for j in range(3))
                     for p in permutations(range(3))
                     for x in product(range(2), repeat=3)
                     for y in product(range(2), repeat=3))
        check(triple == bool((a*d-b*c) % 2), 'switching')
        count += triple
    print('rank-two patterns', count)


if __name__ == '__main__':
    clocks()
    suborders()
    covers()
