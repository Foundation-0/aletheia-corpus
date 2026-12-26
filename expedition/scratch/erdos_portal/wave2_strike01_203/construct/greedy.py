"""Improve one prime at a time in the periodic covering problem."""

from math import gcd


def cycle(base, prime):
    powers = {1: 0}
    x = base
    while x != 1:
        powers[x] = len(powers)
        x = x * base % prime
    return powers


def rows(prime, target, D):
    masks = {}
    x = 1
    for k in range(D):
        masks[x] = masks.get(x, 0) | (1 << k)
        x = x * 2 % prime
    inv = pow(3, -1, prime)
    lines = []
    for _ in range(D):
        lines.append(masks.get(target, 0))
        target = target * inv % prime
    return lines


def gains(prime, available, D):
    """Count the uncovered points in every coset of the given prime's kernel."""
    powers = cycle(2, prime)
    a = len(powers)
    c = len(cycle(3, prime))
    b = c // gcd(a, c)
    # 3^b = 2^offset, so a column shift aligns rows b apart.
    offset = powers[pow(3, b, prime)]
    full = (1 << D) - 1
    ruler = full // ((1 << a) - 1)
    for r in range(b):
        planes = []
        for j, row in enumerate(available[r::b]):
            s = offset * j % a
            carry = (row << s & full) | (row >> (D - s))
            for bit, plane in enumerate(planes):
                if not carry:
                    break
                planes[bit] ^= carry
                carry &= plane
            if carry:
                planes.append(carry)
        for x, k in powers.items():
            count = sum(((ruler << k) & plane).bit_count() << j
                        for j, plane in enumerate(planes))
            yield count, x * pow(3, r, prime) % prime


def improve(primes, m, D):
    targets = {p: -pow(m, -1, p) % p for p in primes}
    full = (1 << D) - 1
    while True:
        suffix = [[0] * D]
        for p in reversed(primes):
            suffix.append([x | y for x, y in
                           zip(suffix[-1], rows(p, targets[p], D))])
        print('covered', sum(v.bit_count() for v in suffix[-1]), flush=True)
        suffix.pop()
        prefix = [0] * D
        changed = False
        for p in primes:
            free = [full ^ (x | y) for x, y in zip(prefix, suffix.pop())]
            scores = list(gains(p, free, D))
            gain, target = max(scores)
            print(p,len(scores),gain, sum(s==gain for s,t in scores))
            current = next(v for v, t in scores if t == targets[p])
            if gain > current:
                print('change', p, targets[p], target, gain - current)
                targets[p] = target
                changed = True
            prefix = [x | y for x, y in zip(prefix, rows(p, targets[p], D))]
        if not changed:
            break
    m = 1
    period = 6
    for p in primes:
        residue = -pow(targets[p], -1, p)
        m += period * ((residue - m) * pow(period, -1, p) % p)
        period *= p
    return m


if __name__ == '__main__':
    start = 442309846495132437086437459092361272713231375021608599717068653579
    primes = [5, 7, 11, 13, 17, 19, 29, 31, 37, 41, 43, 61, 71, 73, 97, 113,
              127, 181, 211, 241, 281, 337, 421, 577, 631, 673, 1009, 2017,
              2521, 3361, 13441]
    print(improve(primes, start, 5040))
