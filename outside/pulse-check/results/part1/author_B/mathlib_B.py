"""Recompute author B: generic exact tools for B05-B10 (no instance data here).
Importable by the scripts that run in the same folder via runpy-free exec of this file.
Run alone: python3 -I -B mathlib_B.py   (runs small self-checks on textbook inputs)"""
import math
from fractions import Fraction

F = Fraction


def congruence_inertia(M):
    """Inertia (n_plus, n_minus, n_zero) of a symmetric Fraction matrix by congruence
    diagonalisation (LDL^T with 1x1 pivots; when all remaining diagonal entries are zero
    but an off-diagonal is not, add row/col j to row/col i)."""
    n = len(M)
    A = [[F(x) for x in row] for row in M]
    d = []
    active = list(range(n))
    while active:
        piv = None
        for i in active:
            if A[i][i] != 0:
                piv = i
                break
        if piv is None:
            found = None
            for i in active:
                for j in active:
                    if i != j and A[i][j] != 0:
                        found = (i, j)
                        break
                if found:
                    break
            if found is None:
                d.extend([F(0)] * len(active))
                break
            i, j = found
            # congruence: row_i += row_j, col_i += col_j
            for k in range(n):
                A[i][k] += A[j][k]
            for k in range(n):
                A[k][i] += A[k][j]
            continue
        p = A[piv][piv]
        d.append(p)
        for r in active:
            if r == piv:
                continue
            f = A[r][piv] / p
            if f != 0:
                for c in range(n):
                    A[r][c] -= f * A[piv][c]
                for c in range(n):
                    A[c][r] -= f * A[c][piv]
        active.remove(piv)
    return (sum(1 for x in d if x > 0), sum(1 for x in d if x < 0), sum(1 for x in d if x == 0))


def matmul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(m)) for j in range(p)] for i in range(n)]


def charpoly_fl(M):
    """Faddeev-LeVerrier: coefficients c_n=1, c_{n-1}, ..., c_0 of det(tI - M), highest first."""
    n = len(M)
    A = [[F(x) for x in row] for row in M]
    I = [[F(int(i == j)) for j in range(n)] for i in range(n)]
    c = [F(1)]
    Mk = [[F(0)] * n for _ in range(n)]
    for k in range(1, n + 1):
        # Mk = A*Mk_prev + c_{n-k+1} * I
        Mk = [[sum(A[i][l] * Mk[l][j] for l in range(n)) + c[-1] * I[i][j] for j in range(n)] for i in range(n)]
        AM = matmul(A, Mk)
        ck = -sum(AM[i][i] for i in range(n)) / k
        c.append(ck)
    return c


def sign_variations(coeffs):
    s = [x for x in coeffs if x != 0]
    return sum(1 for a, b in zip(s, s[1:]) if (a > 0) != (b > 0))


def inertia_from_charpoly(c):
    """For real-rooted polynomials (symmetric matrices): Descartes counts are exact."""
    n = len(c) - 1
    z = 0
    while z < n and c[n - z] == 0:
        z += 1
    pos = sign_variations(c)
    cneg = [x * (-1) ** (n - i) for i, x in enumerate(c)]
    neg = sign_variations(cneg)
    return (pos, neg, z)


def floor_f32_search(x):
    """Largest binary32 value <= x (x > 0 Fraction), exponent found by search, subnormals included."""
    x = F(x)
    if x <= 0:
        return None
    e = -149
    while F(2) ** (e + 1) <= x:
        e += 1
    # now 2^e <= x < 2^(e+1) or e == -149 (x below min normal range handled by ulp)
    if F(2) ** e > x:
        return F(0)
    ee = max(e, -126)
    ulp = F(2) ** (ee - 23)
    return (x // ulp) * ulp


def floor_f32_sig(x):
    """Same function through the 24-bit significand by integer arithmetic on numerator/denominator."""
    x = F(x)
    n, d = x.numerator, x.denominator
    if n <= 0:
        return None
    e = n.bit_length() - d.bit_length()
    # adjust so that 2^e <= n/d < 2^(e+1)
    if e >= 0:
        lhs, rhs = n, d << e
    else:
        lhs, rhs = n << (-e), d
    if lhs < rhs:
        e -= 1
    ee = max(e, -126)
    s = 23 - ee
    if s >= 0:
        m = (n << s) // d
        return F(m, 1 << s)
    m = n // (d << (-s))
    return F(m << (-s), 1)


def sigma3(m):
    return sum(k ** 3 for k in range(1, m + 1) if m % k == 0)


if __name__ == "__main__":
    out = []
    out.append(congruence_inertia([[2, 0], [0, 0]]) == (1, 0, 1))
    out.append(congruence_inertia([[0, 1], [1, 0]]) == (1, 1, 0))
    M = [[2, -1, -1], [-1, 2, -1], [-1, -1, 2]]
    out.append(congruence_inertia(M) == (2, 0, 1))
    out.append(inertia_from_charpoly(charpoly_fl(M)) == (2, 0, 1))
    out.append(floor_f32_search(F(1, 10)) == floor_f32_sig(F(1, 10)))
    out.append(floor_f32_search(F(2) ** -149) == F(1, 2 ** 149))
    out.append(floor_f32_sig(F(2) ** -149) == F(1, 2 ** 149))
    print("selfcheck", out)
