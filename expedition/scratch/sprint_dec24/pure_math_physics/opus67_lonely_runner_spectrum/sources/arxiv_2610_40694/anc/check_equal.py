# check_equal.py -- Proposition 20.3(c).
# equal7_160.txt and equal8_88.txt are the outputs of
#     ./brutelevel 7 160 p 2 641 4480   (p = 0, 1)      and      ./brutelevel 8 88 p 2 353 2816   (p = 0, 1),
# sorted.  They list the primitive sets of n speeds bounded by M with ML < 1/n + 1/(4nM).  A value of ML above
# 1/n is a fraction with denominator at most 2M, so it is at least 1/n + 1/(2nM), and the lists are exactly the
# primitive sets with ML <= 1/n.  This script recomputes every ML exactly (corner lemma, integer arithmetic),
# checks the counts and checks that every set contains three distinct elements a, b, a+b.
import sys
from math import gcd
from functools import reduce
def ML(v):                       # returns (p, q) with ML = p/q in lowest terms
    bp, bq = 0, 1
    for i, a in enumerate(v):
        for b in v[i:]:
            q = a + b
            for m in range(1, q // 2 + 1):
                d = min(min((x * m) % q, q - (x * m) % q) for x in v)
                if d * bq > bp * q: bp, bq = d, q
    g = gcd(bp, bq); return bp // g, bq // g
def schur(v):
    s = set(v); return any(a + b in s for i, a in enumerate(v) for b in v[i + 1:])
CASES = [(7, 'equal7_160.txt', 160, (2728, 49)), (8, 'equal8_88.txt', 88, (1539, 50))]
ok = True
for n, fn, M, exp in CASES:
    sets = []
    for line in open(fn):
        p = line.split()
        if not p or p[0] != 'NT': continue
        v = tuple(int(a) for a in p[1:1 + n]); a, b = p[2 + n].split('/'); sets.append((v, int(a), int(b)))
    good = len(set(v for v, a, b in sets)) == len(sets)
    below = 0; free = []
    for v, a, b in sets:
        p, q = ML(v)
        good &= (p, q) == (a // gcd(a, b), b // gcd(a, b)) and n * p <= q and max(v) <= M and reduce(gcd, v) == 1 and list(v) == sorted(set(v))
        below += n * p < q
        if not schur(v): free.append(v)
    good &= (len(sets), below) == exp and not free
    print('n=%d up to %d: %d primitive sets with ML <= 1/n, %d of them with ML < 1/n, without a,b,a+b: %s   %s'
          % (n, M, len(sets), below, free if free else 'none', 'OK' if good else 'MISMATCH'))
    ok &= good
print('ALL OK' if ok else 'FAILED'); sys.exit(0 if ok else 1)
