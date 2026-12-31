#!/usr/bin/env python3
"""Independent exact checks of the tables and the closed-form arithmetic in Supplements A, B and C.

This script was written for the merged paper.  It does not reproduce the searches of the
supplements.  It recomputes, in exact integer and rational arithmetic, every table entry and
every numerical consequence that can be checked without those searches.  Prints ALL OK at the end.
"""
from fractions import Fraction as F
from math import gcd, comb, isqrt
from itertools import combinations
from functools import reduce

E7 = [((1, 2, 3, 4, 5, 7, 12), '1/8', '1/8', True), ((1, 2, 3, 4, 5, 7, 18), '3/23', '4/23', True), ((1, 2, 3, 4, 5, 7, 24), '4/29', '5/29', True), ((1, 2, 5, 6, 7, 8, 39), '3/22', '5/22', False), ((1, 3, 4, 5, 6, 7, 11), '2/15', '7/15', True), ((1, 3, 4, 5, 6, 9, 28), '4/29', '4/29', True), ((1, 3, 4, 5, 7, 11, 12), '2/15', '7/15', False), ((1, 3, 4, 5, 7, 11, 18), '2/15', '7/15', False), ((1, 3, 4, 5, 7, 11, 24), '2/15', '7/15', False), ((1, 3, 4, 5, 7, 11, 30), '5/37', '6/37', False), ((1, 3, 4, 5, 7, 11, 36), '6/43', '7/43', False), ((1, 3, 4, 5, 7, 13, 18), '3/23', '4/23', False), ((1, 3, 4, 5, 7, 24, 71), '11/78', '35/78', False), ((1, 3, 4, 5, 13, 14, 18), '2/15', '2/15', False), ((1, 4, 5, 6, 7, 10, 11), '2/15', '7/15', True), ((1, 4, 5, 6, 7, 11, 13), '1/8', '1/8', True), ((1, 4, 5, 6, 7, 11, 16), '2/15', '7/15', True), ((1, 4, 5, 6, 7, 11, 23), '4/29', '9/29', True), ((1, 4, 5, 6, 7, 11, 26), '2/15', '7/15', True), ((1, 4, 5, 6, 7, 11, 29), '5/36', '11/36', True), ((1, 4, 5, 6, 7, 11, 39), '2/15', '7/15', True), ((1, 4, 5, 6, 7, 11, 52), '4/29', '9/29', True), ((1, 4, 5, 6, 7, 11, 65), '10/71', '22/71', True), ((1, 5, 6, 11, 16, 17, 112), '16/113', '16/113', True), ((2, 6, 7, 8, 10, 13, 14), '2/15', '4/15', False), ((2, 7, 9, 11, 12, 13, 20), '4/29', '6/29', True), ((2, 7, 9, 11, 13, 20, 54), '9/65', '11/65', True)]
E8 = [((1, 2, 3, 4, 5, 7, 18, 40), '5/41', '5/41'), ((1, 2, 3, 4, 5, 7, 18, 80), '10/81', '10/81'), ((1, 2, 5, 6, 7, 8, 11, 13), '2/17', '6/17'), ((1, 3, 4, 5, 6, 7, 11, 32), '4/33', '4/33'), ((1, 3, 4, 5, 7, 11, 12, 32), '4/33', '4/33'), ((1, 3, 4, 5, 7, 11, 13, 24), '3/25', '3/25'), ((1, 3, 4, 5, 7, 11, 18, 32), '4/33', '4/33'), ((1, 3, 4, 5, 7, 11, 24, 62), '9/73', '34/73'), ((1, 3, 4, 5, 7, 11, 30, 56), '7/57', '7/57'), ((1, 3, 4, 5, 7, 13, 18, 40), '5/41', '5/41'), ((1, 3, 4, 5, 7, 13, 24, 29), '3/25', '3/25'), ((1, 4, 5, 6, 7, 10, 11, 32), '4/33', '4/33'), ((1, 4, 5, 6, 7, 11, 23, 32), '4/33', '4/33'), ((1, 4, 5, 6, 7, 11, 26, 32), '4/33', '4/33'), ((1, 4, 5, 6, 7, 11, 32, 36), '4/33', '4/33'), ((1, 5, 6, 7, 8, 11, 13, 19), '3/25', '12/25'), ((1, 5, 6, 7, 8, 11, 13, 21), '2/17', '6/17')]
W1 = [167, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 263, 271, 277, 283, 317, 709]
W2 = [257, 269, 281, 293, 307, 311, 313, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701]
SHAPES = [(1, 2), (1, 13), (2, 13), (3, 13), (4, 13), (5, 13), (6, 13), (7, 13), (8, 13), (9, 13), (10, 13), (12, 13), (1, 3), (2, 3), (11, 14), (1, 4), (3, 4), (1, 15), (2, 15), (8, 15), (1, 5), (2, 5), (3, 5), (4, 5), (1, 16), (1, 6), (5, 6), (1, 17), (2, 17), (5, 17), (6, 17), (8, 17), (9, 17), (15, 17), (16, 17), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (6, 7), (5, 18), (13, 18), (1, 8), (3, 8), (5, 8), (7, 8), (13, 19), (1, 9), (2, 9), (4, 9), (5, 9), (7, 9), (8, 9), (8, 23), (1, 10), (3, 10), (7, 10), (9, 10), (5, 24), (7, 24), (1, 11), (2, 11), (5, 11), (6, 11), (7, 11), (8, 11), (9, 11), (10, 11), (1, 25), (1, 12), (5, 12), (7, 12), (11, 12)]

def dist(x):
    y = x - (x.numerator // x.denominator)
    return min(y, 1 - y)

def ML(V):
    """Exact loneliness: a maximizer lies among the times k/(a+b), a, b in V (corner lemma)."""
    best = F(0)
    for a in V:
        for b in V:
            for k in range((a + b) // 2 + 1):
                t = F(k, a + b)
                m = min(dist(v * t) for v in V)
                if m > best:
                    best = m
    return best

def frac(s):
    p, q = s.split('/')
    return F(int(p), int(q))

def schur(V):
    S = set(V)
    return [(x, y) for x, y in combinations(sorted(V), 2) if x + y in S]

def hk(V, k):
    return min(F(max(A), reduce(gcd, A)) for A in combinations(V, k))

def has_root(V):
    S = set(V); M = max(V)
    for A in range(-M, M + 1):
        for B in range(-3 * M, 3 * M + 1):
            R = {abs(A), abs(B), abs(A + B), abs(2 * A + B), abs(3 * A + B), abs(3 * A + 2 * B)}
            if len(R) == 6 and 0 not in R and R <= S:
                return True
    return False

def is_prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))

ok = True
def check(name, cond):
    global ok
    print(('ok   ' if cond else 'FAIL ') + name)
    ok = ok and bool(cond)

# ---- Table A1 (Section A8) and Table C1: values, attaining times, marks
check('E7 has 27 rows and E8 has 17 rows', len(E7) == 27 and len(E8) == 17)
check('E7 values and attaining times', all(ML(V) == frac(m) == min(dist(frac(t) * v) for v in V) for V, m, t, _ in E7))
check('E8 values and attaining times', all(ML(V) == frac(m) == min(dist(frac(t) * v) for v in V) for V, m, t in E8))
check('E7 rows primitive with ML < 1/7', all(reduce(gcd, V) == 1 and frac(m) < F(1, 7) for V, m, t, _ in E7))
check('E8 rows primitive with ML < 1/8', all(reduce(gcd, V) == 1 and frac(m) < F(1, 8) for V, m, t in E8))
marks = [V for V, m, t, s in E7 if s]
check('17 marked rows, and a row is marked exactly when it contains a set R(A,B) (Theorem A2.1)',
      len(marks) == 17 and all(has_root(V) == s for V, m, t, s in E7))
check('[7] contains the root sextuple R(1,2) = {1,2,3,4,5,7}', has_root((1, 2, 3, 4, 5, 6, 7)))
check('h_4 <= 26 on E7 and h_5 <= 24 on E8 (Theorem A1.1)', all(hk(V, 4) <= 26 for V, *_ in E7) and all(hk(V, 5) <= 24 for V, *_ in E8))
check('each row of E7 has five entries at most 24 (Corollary A6.3)', all(sorted(V)[4] <= 24 for V, *_ in E7))
# ---- spectrum (Corollaries A1.3, C1.2)
seq = lambda x: (1 - 7 * x) != 0 and (x / (1 - 7 * x)).denominator == 1 and x / (1 - 7 * x) >= 1
off = sorted(frac(m) for V, m, t, _ in E7 if not seq(frac(m)))
check('values of E7 off s/(7s+1): 3/23 twice, 5/37, 9/65', off == sorted([F(3, 23), F(3, 23), F(5, 37), F(9, 65)]))
seq8 = lambda x: (x / (1 - 8 * x)).denominator == 1
check('all values of E8 are of the form s/(8s+1)', all(seq8(frac(m)) for V, m, t in E8))
check('ML(1,...,6,7s) = s/(7s+1) for s <= 12', all(ML((1, 2, 3, 4, 5, 6, 7 * s)) == F(s, 7 * s + 1) for s in range(1, 13)))
# ---- Schur triples (Section C1, Corollaries A1.3 and B3.2)
cnt = {V: len(schur(V)) for V, *_ in E7}
check('every row of E7 has at least three Schur triples, exactly three only for (1,3,4,5,7,24,71)',
      min(cnt.values()) == 3 and [V for V in cnt if cnt[V] == 3] == [(1, 3, 4, 5, 7, 24, 71)])
check('every row of E8 contains a Schur triple', all(schur(V) for V, *_ in E8))
check('every row of E7 contains a triple of height at most 12 (Theorem C5.1)', all(hk(V, 3) <= 12 for V, *_ in E7))
# ---- gaps (Theorem A5.1, Proposition A5.2, Corollary B10.1)
big = [V for V, *_ in E7 if sorted(V)[6] >= 6 * sorted(V)[5]]
check('only (1,5,6,11,16,17,112) has v7 >= 6 v6, value 16/113', big == [(1, 5, 6, 11, 16, 17, 112)] and ML(big[0]) == F(16, 113))
check('v6 < 5 v5 on E7 and largest speed 112', all(sorted(V)[5] < 5 * sorted(V)[4] for V, *_ in E7) and max(max(V) for V, *_ in E7) == 112)
check('v6 + v7 <= 224 on E7', max(sum(sorted(V)[5:]) for V, *_ in E7) <= 224)
# ---- counting (Proposition B6.1, Corollary C1.2)
def N7(H): return H // 7 + sum(1 for V, *_ in E7 if max(V) <= H)
def D7(H): return sum(H // (7 * s) for s in range(1, H // 7 + 1)) + sum(H // max(V) for V, *_ in E7)
check('H = 328: 46 regular sets, 73 primitive sets, 586 with dilates', 328 // 7 == 46 and N7(328) == 73 and D7(328) == 586)
check('heights 257..328 add 137 sets, of which 10 primitive', D7(328) - D7(256) == 137 and N7(328) - N7(256) == 10)
check('heights 329..400 add 149 sets, of which 11 primitive; totals 84 and 735', D7(400) - D7(328) == 149 and N7(400) - N7(328) == 11 and N7(400) == 84 and D7(400) == 735)
check('N7(H) = floor(H/7) + 27 from H = 112 on', N7(111) == 111 // 7 + 26 and N7(112) == 112 // 7 + 27)
# ---- Table C2 and the counting step of Theorem C3.1
check('Table C2: 21 + 67 distinct primes, total weight 155', len(W1) == 21 and len(W2) == 67 and len(set(W1 + W2)) == 88 and all(map(is_prime, W1 + W2)) and len(W1) + 2 * len(W2) == 155)
check('167 * 179 = 29893, the two smallest primes of the table', sorted(W1 + W2)[:2] == [167, 179] and 167 * 179 == 29893)
check('4 * C(7,3) = 140 signed sums, and 155 - 7 * 2 = 141 > 140', 4 * comb(7, 3) == 140 and 155 - 14 == 141)
check('sqrt(3) * 6000 < 29893', 3 * 6000 ** 2 < 29893 ** 2)
# ---- Table C3 and the count in Theorem C5.1
check('Table C3: 74 pairs, a < b coprime, b <= 25', len(SHAPES) == 74 == len(set(SHAPES)) and all(a < b <= 25 and gcd(a, b) == 1 for a, b in SHAPES))
tri12 = [T for T in combinations(range(1, 13), 3) if reduce(gcd, T) == 1]
common = [T for T in tri12 if (T[0], T[1]) in set(SHAPES) and T[2] == T[0] + T[1]]
check('196 primitive triples in [12], 22 in common with the shapes, 248 in all', len(tri12) == 196 and len(common) == 22 and 196 + 74 - 22 == 248)
check('(a,b) with b >= 3: Q >= 26 and 6000/sqrt(26) < 1177', min(a * a + b * b + (a + b) ** 2 for a in range(1, 3) for b in range(3, 4) if a < b) == 26 and 6000 ** 2 < 26 * 1177 ** 2)
P21 = [1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1879, 1901, 2003]
check('the 21 primes of Theorem C4.1 are primes above 1177 with pairwise products above 6000', all(map(is_prime, P21)) and min(P21) > 1177 and P21[0] * P21[1] > 6000)
# ---- closed-form arithmetic
v = [F(3, 77)] * 3 + [F(15, 154), F(1, 6), F(1, 3)]
check('Theorem A6.1: reciprocal product 140612164/45 and denominator bound 4419013', 1 / reduce(lambda x, y: x * y, v) == F(140612164, 45) and isqrt(2 * 140612164 ** 2 // 45 ** 2) == 4419013)
g = [F(4, 25), F(2, 11), F(1, 5), F(1, 4), F(1, 3), F(1, 2)]
b = [2 * (x - F(1, 7)) for x in g]
check('Theorem A6.1: the vector meets the prefix bounds 2(g_j - 1/7) and is nondecreasing', all(sum(v[:j + 1]) >= b[j] for j in range(6)) and v == sorted(v))
check('Corollary A3.4: floor(sqrt(2) * 26796875/8) = 4737063', isqrt(2 * 26796875 ** 2 // 64) == 4737063)
check('Corollary A3.4: differences 6/175, 6/175, 8/175, 1/10, 1/6, 1/3', [F(6, 175), F(6, 175), F(8, 175), F(1, 10), F(1, 6), F(1, 3)] == [2 * (F(4, 25) - F(1, 7))] * 2 + [2 * (F(1, 5) - F(1, 7)) - 2 * F(6, 175), 2 * (F(1, 4) - F(1, 5)), 2 * (F(1, 3) - F(1, 4)), 2 * (F(1, 2) - F(1, 3))])
check('Corollary B10.1: 463/450, v7 <= 11830, v7 <= 5915 and q <= 16806',
      1 + F(1, 36) + F(1, 900) == F(463, 450) and isqrt(12000 ** 2 * 450 // 463) == 11830 and isqrt(6000 ** 2 * 450 // 463) == 5915
      and isqrt(51 * 12000 ** 2 // 26) == 16806 and (1 + F(25, 26)) == F(51, 26))
check('Proposition B8.1: 4(19/81) + 3(10/71)^2 < 1 and 5(3/17) + 3(2/15)^2 < 1', 4 * F(19, 81) + 3 * F(10, 71) ** 2 < 1 and 5 * F(3, 17) + 3 * F(2, 15) ** 2 < 1)
check('Theorem B2.1 and B3.1: the displayed fractions are below 34860^2, 10863^2 and 15904^2',
      F(8713202129754161834716796875, 7170347468731601943) < 34860 ** 2 and F(2403039912109375, 20365344) < 10863 ** 2
      and F(10325562122344970703125, 40824480836736) < 15904 ** 2)
check('Theorem B9.1: 20782341041925574714982400/1367657 < 3898150815^2', F(20782341041925574714982400, 1367657) < 3898150815 ** 2)
check('Theorem B9.1: twice the displayed bound is below Q^2, Q = 13588', 2 * F(20908080050000000000000000000000000000000, 226489151698076075877408437060607) < 13588 ** 2)
QA = 1292960
dA = [F(1, 4 * QA), F(1, 28) - F(1, 4 * QA), F(1, 21), F(1, 15), F(1, 10), F(1, 6), F(1, 3)]
check('Corollary A6.2: reciprocal product 10616253014384640000/1292953 < 8210857637041',
      1 / reduce(lambda x, y: x * y, dA) == F(10616253014384640000, 1292953) < 8210857637041)
check('Corollary A3.4: reciprocal product of the differences is 26796875/8',
      1 / reduce(lambda x, y: x * y, [F(6, 175), F(6, 175), F(8, 175), F(1, 10), F(1, 6), F(1, 3)]) == F(26796875, 8))
# ---- Theorem B7.1: the kernel table
def eta(K, m):
    p = [comb(j + m, m) * comb(K - j + m, m) for j in range(K + 1)]
    d = [0] * m + p + [0] * m
    for _ in range(m):
        d = [d[i + 1] - d[i] for i in range(len(d) - 1)]
    return F(9, 2) ** (2 * m) * F(sum(x * x for x in d), 4 ** m * sum(x * x for x in p))
rho = lambda h: F(2, 5) ** h * F(2 ** h, comb(2 * h, h))
check('Theorem B7.1: eta(24,3) < 0.01678 and eta(32,4) < 0.00266', eta(24, 3) < F(1678, 100000) and eta(32, 4) < F(266, 100000))
check('Theorem B7.1: 2 eta + 3(2/7 + 1/(Q+1)) < 1 for (K,m,Q) = (24,3,27), (32,4,21)',
      all(2 * eta(K, m) + 3 * (F(2, 7) + F(1, Q + 1)) < 1 for K, m, Q in ((24, 3, 27), (32, 4, 21))))
check('Theorem B7.1: eta + rho_h + 3(2/7 + 1/(Q\'+1)) < 1 for (K,m,h,Q\') = (24,3,4,24), (32,4,5,21)',
      all(eta(K, m) + rho(h) + 3 * (F(2, 7) + F(1, Q + 1)) < 1 for K, m, h, Q in ((24, 3, 4, 24), (32, 4, 5, 21))))
check('Theorem B7.2: 40 nonzero coefficient pairs up to sign in the box, C(36,2) = 630', len({max((a, b), (-a, -b)) for a in range(-4, 5) for b in range(-4, 5) if (a, b) != (0, 0)}) == 40 and comb(36, 2) == 630)
print('ALL OK' if ok else 'SOME CHECK FAILED')
