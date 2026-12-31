#!/usr/bin/env python3
"""ORACLE DEV: exhaustive exact certification of the B1 §3bis t_i formula
    (S^3)_{ii} = (n-1)(n-2) - 4*t_i,  t_i = # negative triangles through i,
over ALL labeled Seidel matrices n=4 (64) and n=5 (1024), and ALL 1024 switching
class representatives at n=6 — pure int, zero float, fail-closed.
Also re-certifies the parent identity (S^3)_{ii} = 2*sum_{j<k!=i} S_ij S_jk S_ki
and the mod-4 corollary (S^3)_{ii} ≡ (n-1)(n-2) (mod 4), plus the n=75 arithmetic
5402 - 4*t_i ≡ 2 (mod 4)."""
import sys
from itertools import combinations


def fail(msg):
    raise ValueError(msg)


def seidel_matrices(n):
    """all labeled Seidel matrices: 0 diag, ±1 off-diag (upper triangle free)."""
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    m = len(pairs)
    for mask in range(1 << m):
        S = [[0] * n for _ in range(n)]
        for idx, (i, j) in enumerate(pairs):
            v = 1 if (mask >> idx) & 1 else -1
            S[i][j] = v
            S[j][i] = v
        yield S


def switching_class_reps(n):
    """one representative per switching class: fix row 0 to all +1 (gauge), enumerate rest."""
    # switching by D=diag(d_0..d_{n-1}), d_i=±1: S -> D S D. Gauge-fix d_0=1 and
    # use switches to normalize S_{0j}=+1 for all j; remaining freedom: switches
    # with d_0=1 and d_j = S_{0j}... standard: reps = matrices with first row +1.
    pairs = [(i, j) for i in range(1, n) for j in range(i + 1, n)]
    m = len(pairs)
    for mask in range(1 << m):
        S = [[0] * n for _ in range(n)]
        for j in range(1, n):
            S[0][j] = 1
            S[j][0] = 1
        for idx, (i, j) in enumerate(pairs):
            v = 1 if (mask >> idx) & 1 else -1
            S[i][j] = v
            S[j][i] = v
        yield S


def cube_diag(S, i):
    n = len(S)
    total = 0
    for j in range(n):
        if j == i:
            continue
        for k in range(n):
            if k == i or k == j:
                continue
            total += S[i][j] * S[j][k] * S[k][i]
    return total


def triangle_sum_and_ti(S, i):
    """sum of triangle products over unordered {j,k} and t_i = # negative ones."""
    n = len(S)
    tot = 0
    t_i = 0
    cnt = 0
    for j, k in combinations([x for x in range(n) if x != i], 2):
        p = S[i][j] * S[j][k] * S[k][i]
        tot += p
        cnt += 1
        if p < 0:
            t_i += 1
    return tot, t_i, cnt


def check_family(name, gen, n):
    count = 0
    for S in gen:
        count += 1
        for i in range(n):
            c = cube_diag(S, i)
            tot, t_i, cnt = triangle_sum_and_ti(S, i)
            if cnt != (n - 1) * (n - 2) // 2:
                fail("%s n=%d i=%d: triangle count %d wrong" % (name, n, i, cnt))
            if c != 2 * tot:
                fail("%s n=%d i=%d: (S^3)_ii=%d != 2*trianglesum=%d" % (name, n, i, c, 2 * tot))
            expect = (n - 1) * (n - 2) - 4 * t_i
            if c != expect:
                fail("%s n=%d i=%d: t_i formula FAIL: (S^3)_ii=%d, (n-1)(n-2)-4t_i=%d (t_i=%d)"
                     % (name, n, i, c, expect, t_i))
            if (c - (n - 1) * (n - 2)) % 4 != 0:
                fail("%s n=%d i=%d: mod-4 corollary FAIL: %d" % (name, n, i, c))
    print("ok %s: n=%d, %d matrices x %d diagonal entries — t_i formula + parent identity + mod-4 corollary ALL EXACT"
          % (name, n, count, n))
    return count


def main():
    c4 = check_family("all labeled", seidel_matrices(4), 4)
    if c4 != 64:
        fail("n=4 labeled count %d != 64" % c4)
    c5 = check_family("all labeled", seidel_matrices(5), 5)
    if c5 != 1024:
        fail("n=5 labeled count %d != 1024" % c5)
    c6 = check_family("class reps (first row +1)", switching_class_reps(6), 6)
    if c6 != 1024:
        fail("n=6 class-rep count %d != 1024" % c6)
    # n=75 arithmetic from the doc: (S^3)_ii = 74*73 - 4 t_i = 5402 - 4 t_i ≡ 2 (mod 4)
    base = 74 * 73
    if base != 5402:
        fail("74*73 = %d != 5402" % base)
    for t_i in range(0, 2701):
        v = base - 4 * t_i
        if v % 4 != 2:
            fail("n=75 residue wrong at t_i=%d: %d mod 4 = %d" % (t_i, v, v % 4))
    print("ok n=75 arithmetic: (S^3)_ii = 5402 - 4*t_i ≡ 2 (mod 4) for all t_i; mod-8 residue = 2 - 4*(t_i mod 2) ∈ {2, 6}")
    print("T_I FORMULA CERTIFICATION PASS")


main()
