"""Exact values of F_c(n) for small n (Section 15, Table 10 of the paper).

F_c(n) is the largest size of a set A of distinct integers in [1, floor(cn)]
such that no subset of A sums to n.  It is computed by an exact branch and
bound: candidates x = m, m-1, ..., 1 are taken or skipped; the set R of subset
sums <= n of the chosen elements is kept as a bitmask; x may be taken only if
n - x is not in R.  The bound used to prune: an available x <= current
candidate is one with n - x not in R, and of two available x, y with x + y = n
at most one can be taken, so  |chosen| + (#available) - (#available pairs)
bounds every completion.  Each optimum found is re-verified independently
(all subset sums recomputed from scratch), and for n <= 24 the value is also
compared with exhaustive search over all subsets of [1, floor(cn)].

Gamma_n(c) is computed from the closed formula (Theorem 1.1 and Table 1),
using the staircase function of check_sharp_sets.py, which is copied here.
Standard library only; run with  python3 -I check_values.py  (about two minutes)
"""
if not __debug__:
    raise RuntimeError("run without -O: the checks use assert")
from fractions import Fraction as Fr
from math import floor
from itertools import combinations
import sys
sys.setrecursionlimit(10000)

# ---- Gamma_n(c), as in check_sharp_sets.py ----
def P(m, d):
    return sum((d - Fr(j, m - 1) for j in range(m) if d - Fr(j, m - 1) > 0), Fr(0)) / m
ROWS6 = [
    (Fr(1,4),Fr(2,7),Fr(79,280),Fr(1,20)), (Fr(2,7),Fr(3,10),Fr(921,3080),Fr(3,56)),
    (Fr(3,10),Fr(1,3),Fr(67,220),Fr(3,55)), (Fr(1,3),Fr(2,5),Fr(23,60),Fr(1,12)),
    (Fr(2,5),Fr(3,7),Fr(59,140),Fr(1,10)), (Fr(3,7),Fr(1,2),Fr(37,84),Fr(3,28))]
def S(d):
    for e, f, D, B in ROWS6:
        if e <= d <= f: return B + max(Fr(0), d - D)
    m = floor(1 / d)
    if Fr(1, m + 1) == d: m -= 1
    B = Fr(1, (m + 1) * (m + 2))
    return B + max(Fr(0), d - Fr(1, m + 1) - B)
def g(n):
    k = 1
    while n % k == 0: k += 1
    return k
def p(n):
    q = 2
    while n % q == 0 or any(q % r == 0 for r in range(2, q)): q += 1
    return q
def Gamma(n, c):
    d = min(c, 1 - c)
    return max(Fr(0), c - Fr(1, 2)) + max(S(d), d / g(n), P(p(n), d))

# ---- exact F_c(n) ----
def F(n, m):
    m = min(m, n - 1)
    full = (1 << (n + 1)) - 1
    best = [0, []]
    cur = []
    def dfs(x, R):
        if len(cur) > best[0]: best[0], best[1] = len(cur), list(cur)
        if x < 1: return
        ub = 0
        for y in range(x, 0, -1):
            if not (R >> (n - y)) & 1:
                ub += 1
                z = n - y
                if 1 <= z < y and not (R >> (n - z)) & 1: ub -= 1
        if len(cur) + ub <= best[0]: return
        if not (R >> (n - x)) & 1:
            cur.append(x); dfs(x - 1, (R | (R << x)) & full); cur.pop()
        dfs(x - 1, R)
    dfs(m, 1)
    return best[0], best[1]

def sums_avoid(A, n):
    R = 1
    for a in A: R |= R << a
    return not (R >> n) & 1

def brute(n, m):
    m = min(m, n - 1)
    for k in range(m, -1, -1):
        if any(sums_avoid(T, n) for T in combinations(range(1, m + 1), k)): return k
    return 0

CS = [Fr(1, 3), Fr(1, 2), Fr(2, 3), Fr(3, 4)]
NMAX = {Fr(1, 3): 100, Fr(1, 2): 100, Fr(2, 3): 66, Fr(3, 4): 56}
SHOW = list(range(41, 57))

def T(n, m):
    """Size of the largest A in [1, m] with sum(A) < n, i.e. of {1, ..., k}."""
    s = k = 0
    for x in range(1, m + 1):
        if s + x > n - 1: break
        s += x; k += 1
    return k

def main():
    table, half, ext = {}, {}, {}
    for c in CS:
        lo, hi, nfloor = None, None, 0
        for n in range(1, NMAX[c] + 1):
            m = floor(c * n)
            v, A = F(n, m)
            assert len(set(A)) == len(A) == v and all(1 <= a <= m for a in A) and sums_avoid(A, n)
            if n <= 24: assert brute(n, m) == v, (c, n)
            assert v >= T(n, m)
            G = n * Gamma(n, c)
            if not v >= floor(G): raise SystemExit('F < floor(n Gamma) at c=%s n=%d' % (c, n))
            if v == floor(G): nfloor += 1
            ex = v - G
            ext.setdefault(ex, []).append((c, n)) if c != Fr(1, 3) else None
            lo = min(lo, (ex, n)) if lo else (ex, n)
            hi = max(hi, (ex, n)) if hi else (ex, n)
            if c == Fr(1, 3) and n % 2 == 0 and v != T(n, m):
                raise SystemExit('c = 1/3, even n = %d: F differs from the trivial bound' % n)
            if c == Fr(1, 2): half[n] = v
            if n in SHOW: table[(c, n)] = (v, G)
        print('c = %s, 1 <= n <= %d: min (F - n Gamma) = %s at n = %d;'
              ' max (F - n Gamma) = %s at n = %d; F = floor(n Gamma) for %d values of n'
              % (c, NMAX[c], lo[0], lo[1], hi[0], hi[1], nfloor))
    print('F >= floor(n Gamma) for all c and n above')
    print('c = 1/3: F = min(T(n), floor(n/3)) (T(n) = largest k with k(k+1)/2 < n) for every even n <= 100; the minimum is floor(n/3) only for n = 2, 4, 8')
    assert [n for n in range(2, 101, 2) if T(n, n // 3) != T(n, n)] == [2, 4, 8]
    t = [n for n in range(1, 401) if T(n, n // 3) >= Fr(n, 12)]
    print('T(n) >= n/12 for n <= 400 exactly when n <= %d; for n > 288, T(n) < sqrt(2n) < n/12' % max(t))
    if max(t) != 264: raise SystemExit('crossover differs from the text')
    glo, ghi = min(ext), max(ext)
    print('c in {1/2, 2/3, 3/4}: %s <= F - n Gamma <= %s; lower value at %s, upper at %s'
          % (glo, ghi, ['c=%s n=%d' % x for x in ext[glo]], ['c=%s n=%d' % x for x in ext[ghi]]))
    if (glo, ghi) != (Fr(-7, 8), Fr(13, 5)) or ext[ghi] != [(Fr(3, 4), 48)] \
            or ext[glo] != [(Fr(3, 4), n) for n in (21, 29, 37, 45, 53)]:
        raise SystemExit('range differs from the text')
    for n in range(4, 101, 2):
        a = -(-(n - 2) // 3)
        assert n // 2 - a + 1 == -(-n // 6) + 1
        A = list(range(a, n // 2 + 1))
        assert sums_avoid(A, n) and len(A) == -(-n // 6) + 1
    exc = [n for n in range(2, 101, 2) if half[n] != -(-n // 6) + 1]
    print('c = 1/2, even n <= 100 with F != ceil(n/6) + 1:', exc, '; F_{1/2}(30) =', half[30])
    if max(exc) != 30 or half[30] != 7: raise SystemExit('closed form for c = 1/2 differs from the text')
    print()
    print('n   ' + '   '.join('c=%s: F, n*Gamma' % c for c in CS[1:]))
    for n in SHOW:
        print('%-3d ' % n + '   '.join(('%2d, %-9s' % (table[(c, n)][0], table[(c, n)][1])) if (c, n) in table else '   --       ' for c in CS[1:]))
    print('\nall checks passed')

if __name__ == '__main__':
    main()
