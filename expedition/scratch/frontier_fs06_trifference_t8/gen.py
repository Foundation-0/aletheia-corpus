"""Reconstruct the second certificate on standard output using integer and rational arithmetic."""

import json
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, factorial, isqrt


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)
def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s -= b


@lru_cache(None)
def space(n):
    words = list(product(range(3), repeat=n))
    rows = [
        [sum(1 << i for i, w in enumerate(words) if w[j] == a) for a in range(3)]
        for j in range(n)
    ]
    return words, rows


@lru_cache(80000)
def good(n, x, y):
    """Bit set of words forming a rainbow somewhere with this pair."""
    W, R = space(n)
    m = 0
    for i, (a, b) in enumerate(zip(W[x], W[y])):
        if a != b:
            m |= R[i][3 - a - b]
    return m


def norm(L, n):
    """Reduce only by column permutations and independent symbol permutations."""
    W, R = space(n)
    cols = list(zip(*(W[i] for i in L)))

    def visit(a, js):
        if not js:
            return tuple(sorted(a))
        best = None
        for j in js:
            b = cols[j]
            groups = sorted(
                [tuple(sorted(x for x, y in zip(a, b) if y == i)) for i in range(3)],
                key=lambda t: (len(t), t),
            )
            key = tuple((len(t), t) for t in groups)
            if best is None or key < best:
                best = key
                choices = []
            if key == best:
                choices.append(j)
        val = None
        for j in choices:
            b = cols[j]
            sig = [
                (
                    sum(y == i for y in b),
                    tuple(sorted(x for x, y in zip(a, b) if y == i)),
                )
                for i in range(3)
            ]
            for p in permutations(range(3)):
                if sig[p[0]] <= sig[p[1]] <= sig[p[2]]:
                    perm = (p.index(0), p.index(1), p.index(2))
                    c = tuple(3 * x + perm[y] for x, y in zip(a, b))
                    z = visit(c, tuple(i for i in js if i != j))
                    if val is None or z < val:
                        val = z
        return val

    return visit((0,) * len(L), tuple(range(n)))


def split(B, n, k, allowed=None):
    """Cut complementary splits once. Intersect possible suffixes within each part."""
    r = len(B)
    if r < 2 * k:
        return
    T = [[good(n, x, y) for y in B] for x in B]

    def gen(A, D, i, U):
        if i == r:
            yield A, D, U
            return
        for l, h in [(A, D), (D, A)]:
            if len(l) >= (r - k):
                continue
            u = U
            for j in l:
                u &= T[i][j]
                if not u:
                    break
            if u.bit_count() >= k:
                if l is A:
                    yield from gen(A + (i,), D, i + 1, u)
                else:
                    yield from gen(A, D + (i,), i + 1, u)

    yield from gen((0,), (), 1, (1 << 3**n) - 1 if allowed is None else allowed)


def base():
    s = set()
    for m in range(4, 7):
        for J in combinations(range(1, 27), m - 1):
            B = (0,) + J
            if all((good(3, i, j) >> l) & 1 for i, j, l in combinations(B, 3)):
                s.add(norm(B, 3))
    return sorted(s)


def compat(B, n):
    N = {}

    def near(i):
        if i not in N:
            mask = (1 << 3**n) - 1
            for j in B:
                mask &= good(n, i, j)
            N[i] = mask
        return N[i]

    return near


def extend(G, n, m):
    out = set()
    W, R = space(n)
    for B in G:
        k = m - len(B)
        if k <= 0 or 2 * k > len(B):
            continue
        near = compat(B, n)

        def add(J, U):
            if len(J) == k:
                yield J
                return
            while U.bit_count() >= k - len(J):
                b = U & -U
                U -= b
                i = b.bit_length() - 1
                if len(J) + 1 == k:
                    yield J + (i,)
                    continue
                V = U & near(i)
                for j in J:
                    V &= good(n, i, j)
                if V.bit_count() >= k - len(J) - 1:
                    yield from add(J + (i,), V)

        allowed = (1 << 3**n) - 1
        if n == 6 and m == 15 and k == 5:
            # All columns in the completed code must have sizes 5,5,5.
            # Forbid any letter whose class is already full.
            for row in R:
                for t in row:
                    size = sum((t >> x) & 1 for x in B)
                    if size > 5:
                        allowed = 0
                    elif size == 5:
                        allowed &= ~t
            if not allowed:
                continue
        for A, D, S in split(B, n, k, allowed):
            for J in add((), S):
                L = (
                    tuple(B[i] for i in A)
                    + tuple(B[i] + 3**n for i in D)
                    + tuple(i + 2 * 3**n for i in J)
                )
                match = sorted((len(A), len(D), k))

                # Choose a smallest class globally at length six, size ten,
                # and at length seven, size fifteen. Otherwise maximise the profile.
                def admissible(row):
                    f = sorted(sum((t >> (x % 3**n)) & 1 for x in L) for t in row)
                    if n == 5 and m == 10:
                        return f >= match
                    return f[0] >= k if n == 6 and m == 15 else f <= match

                if all(map(admissible, R)):
                    out.add(norm(L, n + 1))
    return sorted(out)


import time
t=time.monotonic()
def show(n,G):
    print(n, len(G), time.monotonic()-t,flush=True)
    open(str(n)+'.txt','w').writelines(' '.join(map(str,B))+'\n' for B in G)
three=base()
show(3,three)
four=sum((extend(three,3,m) for m in range(5,10)),[])
show(4,four)
five=sum((extend(four,4,m) for m in range(7,11)),[])
show(5,five)
for m in (13,12,11,10):
    show(600+m,extend(five,5,m))
