#!/usr/bin/env python3
"""SNF spot-check and F2 kernel bases for dilation-advection."""
from fractions import Fraction

def check(cond, msg):
    if not cond:
        raise SystemExit(msg)

def valuation2(n):
    k = 0
    while n % 2 == 0:
        n //= 2
        k += 1
    return k, n

def cycle_lengths(t):
    seen = [False] * t
    lens = []
    for s in range(t):
        if seen[s]:
            continue
        x = s
        L = 0
        while not seen[x]:
            seen[x] = True
            x = (2 * x) % t
            L += 1
        lens.append(L)
    return lens

def predicted(n, a, c):
    k, t = valuation2(n)
    prod = 1
    for L in cycle_lengths(t):
        prod *= (a ** L) + ((-1) ** (L - 1)) * (c ** L)
    if k >= 1:
        prod = -(a ** (n - t)) * prod
    return prod

def mat(n, a, c):
    M = [[0] * n for _ in range(n)]
    for i in range(n):
        M[i][(i + 1) % n] += a
        M[i][(2 * i) % n] += c
    return M

def det(A):
    n = len(A)
    M = [[Fraction(x) for x in row] for row in A]
    sign = 1
    for col in range(n):
        piv = None
        for i in range(col, n):
            if M[i][col] != 0:
                piv = i
                break
        if piv is None:
            return 0
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            sign = -sign
        for i in range(col + 1, n):
            if M[i][col] == 0:
                continue
            f = M[i][col] / M[col][col]
            for j in range(col, n):
                M[i][j] -= f * M[col][j]
    d = Fraction(sign)
    for i in range(n):
        d *= M[i][i]
    check(d.denominator == 1, "nonintegral det")
    return int(d)

def f2_kernel_basis(n):
    # rows of Φ over F2: (Φu)_i = u_{i+1}+u_{2i}
    A = [[0] * n for _ in range(n)]
    for i in range(n):
        A[i][(i + 1) % n] ^= 1
        A[i][(2 * i) % n] ^= 1
    # RREF kernel
    M = [row[:] for row in A]
    where = [-1] * n
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, n):
            if M[i][c]:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        for i in range(n):
            if i != r and M[i][c]:
                M[i] = [M[i][j] ^ M[r][j] for j in range(n)]
        where[c] = r
        r += 1
    free = [c for c in range(n) if where[c] < 0]
    basis = []
    for f in free:
        v = [0] * n
        v[f] = 1
        for c in range(n):
            if where[c] >= 0:
                v[c] = M[where[c]][f]
        basis.append(v)
    return basis

def snf_diag(A):
    """Return invariant factors (positive), omitting trailing structural zeros? include zeros as 0."""
    M = [row[:] for row in A]
    n = len(M)
    m = len(M[0])

    def rowswap(i, j):
        M[i], M[j] = M[j], M[i]

    def colswap(i, j):
        for r in range(n):
            M[r][i], M[r][j] = M[r][j], M[r][i]

    def rowmul_sign(i):
        for j in range(m):
            M[i][j] = -M[i][j]

    r = 0
    while r < n and r < m:
        # move a nonzero to pivot; choose smallest abs to help termination
        guard = 0
        while guard < 10000:
            guard += 1
            piv = None
            best = None
            for i in range(r, n):
                for j in range(r, m):
                    if M[i][j] != 0 and (best is None or abs(M[i][j]) < best):
                        best = abs(M[i][j])
                        piv = (i, j)
            if piv is None:
                return [abs(M[i][i]) for i in range(r)]  # nothing more; earlier pivots done? 
            i0, j0 = piv
            if (i0, j0) != (r, r):
                if i0 != r:
                    rowswap(r, i0)
                if j0 != r:
                    colswap(r, j0)
            if M[r][r] < 0:
                rowmul_sign(r)
            pivv = M[r][r]
            changed = False
            for i in range(r + 1, n):
                if M[i][r] % pivv != 0 or (M[i][r] != 0 and abs(M[i][r]) < pivv):
                    # make remainder via subtraction then if still nonzero swap
                    q = M[i][r] // pivv
                    if q:
                        for j in range(m):
                            M[i][j] -= q * M[r][j]
                        changed = True
                    if M[i][r] != 0:
                        rowswap(r, i)
                        changed = True
                        break
            else:
                for j in range(r + 1, m):
                    if M[r][j] % pivv != 0 or (M[r][j] != 0 and abs(M[r][j]) < pivv):
                        q = M[r][j] // pivv
                        if q:
                            for i in range(n):
                                M[i][j] -= q * M[i][r]
                            changed = True
                        if M[r][j] != 0:
                            colswap(r, j)
                            changed = True
                            break
                else:
                    # check whole remaining submatrix divisibility
                    bad = False
                    for i in range(r + 1, n):
                        for j in range(r + 1, m):
                            if M[i][j] % pivv != 0:
                                for jj in range(m):
                                    M[r][jj] += M[i][jj]
                                bad = True
                                changed = True
                                break
                        if bad:
                            break
                    if not bad and not changed:
                        # zero out row and column fully (should already)
                        for i in range(r + 1, n):
                            check(M[i][r] % pivv == 0, "row elim")
                            q = M[i][r] // pivv
                            if q:
                                for j in range(m):
                                    M[i][j] -= q * M[r][j]
                            check(M[i][r] == 0, "row not cleared")
                        for j in range(r + 1, m):
                            q = M[r][j] // pivv
                            if q:
                                for i in range(n):
                                    M[i][j] -= q * M[i][r]
                            check(M[r][j] == 0, "col not cleared")
                        break
            if guard > 5000 and changed:
                pass
        check(guard < 10000, "snf guard %s" % n)
        r += 1
    diag = []
    for i in range(min(n, m)):
        diag.append(abs(M[i][i]))
    # drop trailing zeros from the returned torsion list? keep all
    return diag

def main():
    # formula audit
    bad = 0
    for n in range(1, 49):
        for a, c in [(1, 1), (2, 1), (1, -1), (3, 2), (0, 1), (-2, 3), (1, 0), (4, -1)]:
            d = det(mat(n, a, c))
            p = predicted(n, a, c)
            if d != p:
                bad += 1
                if bad < 15:
                    print("MISMATCH", n, a, c, d, p)
    print("formula mismatches", bad)

    print("--- F2 nullity vs c(t) ---")
    badk = 0
    for n in range(1, 65):
        k, t = valuation2(n)
        basis = f2_kernel_basis(n)
        cyc = len(cycle_lengths(t))
        if len(basis) != cyc:
            badk += 1
            print("KER", n, "nullity", len(basis), "c(t)", cyc)
    print("kernel mismatches", badk)

    print("--- SNF when all cycle lengths odd ---")
    for n in range(1, 25):
        k, t = valuation2(n)
        lens = cycle_lengths(t)
        if any(L % 2 == 0 for L in lens):
            continue
        d = det(mat(n, 1, 1))
        diag = snf_diag(mat(n, 1, 1))
        print(n, "det", d, "snf", diag, "cycles", lens)

if __name__ == "__main__":
    main()
