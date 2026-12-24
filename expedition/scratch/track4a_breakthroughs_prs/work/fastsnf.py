"""Exact modular Smith normal form (stdlib ints only)."""
from __future__ import annotations
import math


def _req(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(f"VERIFICATION_FAILED: {msg}")


def bareiss_rank_minor(mat):
    """Fraction-free echelon form. Returns (rank, |a nonzero rank x rank minor|)."""
    a = [row[:] for row in mat]
    nr = len(a)
    nc = len(a[0]) if nr else 0
    prev = 1
    r = 0
    for col in range(nc):
        piv = -1
        for i in range(r, nr):
            if a[i][col] != 0:
                piv = i
                break
        if piv < 0:
            continue
        a[r], a[piv] = a[piv], a[r]
        p = a[r][col]
        rowr = a[r]
        for i in range(r + 1, nr):
            ri = a[i]
            f = ri[col]
            for j in range(col + 1, nc):
                num = ri[j] * p - f * rowr[j]
                q, rem = divmod(num, prev)
                _req(rem == 0, "Bareiss division not exact")
                ri[j] = q
            ri[col] = 0
        prev = p
        r += 1
        if r == nr:
            break
    return r, abs(prev) if r else 1


def _sym(x: int, m: int) -> int:
    x %= m
    return x - m if 2 * x > m else x


def snf_invariants(mat):
    """Nonzero invariant factors d_1 | d_2 | ... | d_r of an integer matrix (exact)."""
    if not mat or not mat[0]:
        return []
    r, minor = bareiss_rank_minor(mat)
    if r == 0:
        return []
    m = 2 * minor
    a = [[_sym(x, m) for x in row] for row in mat]
    nr, nc = len(a), len(a[0])
    diag = []
    k = 0
    while k < nr and k < nc:
        best, bi, bj = 0, -1, -1
        for i in range(k, nr):
            row = a[i]
            for j in range(k, nc):
                v = row[j]
                if v and (best == 0 or abs(v) < best):
                    best, bi, bj = abs(v), i, j
            if best == 1:
                break
        if best == 0:
            break
        a[k], a[bi] = a[bi], a[k]
        if bj != k:
            for row in a:
                row[k], row[bj] = row[bj], row[k]
        while True:
            changed = False
            pk = a[k]
            for i in range(k + 1, nr):
                ri = a[i]
                if ri[k]:
                    q = ri[k] // pk[k]
                    for j in range(k, nc):
                        ri[j] = _sym(ri[j] - q * pk[j], m)
                    if ri[k]:
                        a[k], a[i] = a[i], a[k]
                        changed = True
                        break
            if changed:
                continue
            pk = a[k]
            for j in range(k + 1, nc):
                if pk[j]:
                    q = pk[j] // pk[k]
                    for i in range(k, nr):
                        a[i][j] = _sym(a[i][j] - q * a[i][k], m)
                    if pk[j]:
                        for i in range(k, nr):
                            a[i][k], a[i][j] = a[i][j], a[i][k]
                        changed = True
                        break
            if not changed:
                break
        diag.append(math.gcd(a[k][k], m))
        k += 1
    # Smith-ify the diagonal: (x, y) -> (gcd, lcm) until the divisibility chain holds.
    for i in range(len(diag)):
        for j in range(i + 1, len(diag)):
            g = math.gcd(diag[i], diag[j])
            l = diag[i] // g * diag[j]
            diag[i], diag[j] = g, l
    # Entries equal to m are the free part (every true invariant factor divides minor = m/2).
    diag = [d for d in diag if d != m]
    _req(len(diag) == r, f"modular SNF found {len(diag)} invariant factors, rank is {r}")
    prod = 1
    for d in diag:
        prod *= d
    _req(minor % prod == 0, "product of invariant factors must divide the chosen minor")
    return diag
