"""Exact return test using independent cycle detection and rational numerators."""
from itertools import product
from collections import Counter

def rotate(x, j):
    j %= len(x)
    return x[-j:] + x[:-j]

def step(x):
    a, b, c = rotate(x, 1), rotate(x, -1), rotate(x, -2)
    return tuple(l-v+s + max(v-l, 0) - max(s-r, 0)
                 for l, v, r, s in zip(a, x, b, c))

def first_cycle(x):
    seen = {}
    while x not in seen:
        seen[x] = len(seen)
        x = step(x)
    return x, len(seen) - seen[x]

def check(x):
    z, period = first_cycle(x)
    y, ok, varied = z, False, False
    d = len(y)
    for k in range(1, d//2+1):
        y = step(y)
        varied |= sum(i*i for i in y) != sum(i*i for i in z)
        if 3*k >= d and y in (rotate(z, k), rotate(z, -2*k)):
            ok = True
    assert ok
    return period, varied

for d in range(3, 9):
    periods, varied = Counter(), 0
    for v in product(range(3), repeat=d):
        x = tuple(d*i-sum(v)+1 for i in v)  # common denominator d
        p, diff = check(x)
        periods[p] += 1
        varied += diff
    assert max(periods) == (3,4,10,6,21,24)[d-3]
    assert (varied > 0) == (d > 3)
    z = (-5, 1) + (0,)*(d-3) + (5,)
    for sign in (-1,1):
        check((z[0]*101+sign, z[1]*101-sign) + tuple(101*i for i in z[2:]))
        x = z
        for t in range(1, 129):
            x = tuple(101*f+sign*(v-l) for f,v,l in zip(step(x),x,rotate(x,1)))
            assert sum(x) == 101**t and any(i % 101 for i in x)
    print(d, sorted(periods.items()), "varying squared norm", varied)
