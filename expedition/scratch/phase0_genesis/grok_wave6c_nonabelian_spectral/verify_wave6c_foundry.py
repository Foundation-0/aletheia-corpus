#!/usr/bin/env python3
"""Affine-hook sandpile certificate. Wave-6C foundry.

Exact integer arithmetic only. Failures raise AssertionError by hand, so
python -O and python without -O take the same path. No bare assert.
"""

P_MAX = 47


def fail(msg):
    raise AssertionError(msg)


def egcd(a, b):
    x0, x1, y0, y1 = 1, 0, 0, 1
    aa, bb = a, b
    while bb:
        q = aa // bb
        aa, bb = bb, aa - q * bb
        x0, x1 = x1, x0 - q * x1
        y0, y1 = y1, y0 - q * y1
    if aa < 0:
        aa, x0, y0 = -aa, -x0, -y0
    return aa, x0, y0


def repair(diag):
    diag = [d for d in diag if d]
    diag.sort()
    changed = True
    guard = 0
    while changed:
        changed = False
        guard += 1
        if guard > 20000:
            fail("repair")
        for i in range(len(diag) - 1):
            a, b = diag[i], diag[i + 1]
            if a and b % a == 0:
                continue
            g = egcd(a, b)[0]
            diag[i] = g
            diag[i + 1] = (a // g) * b
            changed = True
            break
    return diag


def snf_matrix(A):
    n = len(A)
    A = [row[:] for row in A]
    diag = []
    r = 0
    while r < n:
        guard = 0
        while True:
            guard += 1
            if guard > 8000:
                fail("snf")
            piv = None
            best = None
            for i in range(r, n):
                row = A[i]
                for j in range(r, n):
                    v = row[j]
                    if v and (best is None or abs(v) < best):
                        best = abs(v)
                        piv = (i, j)
            if piv is None:
                return repair(diag)
            i, j = piv
            if i != r:
                A[r], A[i] = A[i], A[r]
            if j != r:
                for row in A:
                    row[r], row[j] = row[j], row[r]
            if A[r][r] < 0:
                rr = A[r]
                for j2 in range(n):
                    rr[j2] = -rr[j2]
            pivv = A[r][r]
            progressed = False
            for i2 in range(r + 1, n):
                v = A[i2][r]
                if v and v % pivv:
                    g, s, t = egcd(pivv, v)
                    rr, cc = pivv, v
                    for j2 in range(n):
                        x, y = A[r][j2], A[i2][j2]
                        A[r][j2] = s * x + t * y
                        A[i2][j2] = -(cc // g) * x + (rr // g) * y
                    progressed = True
                    break
            if progressed:
                continue
            for j2 in range(r + 1, n):
                v = A[r][j2]
                if v and v % pivv:
                    g, s, t = egcd(pivv, v)
                    rr, cc = pivv, v
                    for i2 in range(n):
                        x, y = A[i2][r], A[i2][j2]
                        A[i2][r] = s * x + t * y
                        A[i2][j2] = -(cc // g) * x + (rr // g) * y
                    progressed = True
                    break
            if progressed:
                continue
            pivv = A[r][r]
            for i2 in range(r + 1, n):
                q = A[i2][r] // pivv
                if q:
                    for j2 in range(n):
                        A[i2][j2] -= q * A[r][j2]
            for j2 in range(r + 1, n):
                q = A[r][j2] // pivv
                if q:
                    for i2 in range(n):
                        A[i2][j2] -= q * A[i2][r]
            diag.append(pivv)
            r += 1
            break
    return repair(diag)


def primes_upto(n):
    sieve = [True] * (n + 1)
    sieve[0] = False
    sieve[1] = False
    i = 2
    while i * i <= n:
        if sieve[i]:
            for j in range(i * i, n + 1, i):
                sieve[j] = False
        i += 1
    return [i for i in range(n + 1) if sieve[i]]


def mul_order(a, n):
    x = a % n
    o = 1
    while x != 1:
        x = (x * a) % n
        o += 1
        if o > n:
            fail("order")
    return o


def phi(n):
    c = 0
    for k in range(1, n + 1):
        if egcd(k, n)[0] == 1:
            c += 1
    return c


def laplacian(n, images):
    A = [[0] * n for _ in range(n)]
    for i in range(n):
        ts = images(i)
        A[i][i] += len(ts)
        for t in ts:
            A[i][t] -= 1
    return snf_matrix(A)


def hook(n, a, b, c):
    """Out-Laplacian of x |-> x+b and x |-> a*x+c on Z/nZ."""
    return laplacian(n, lambda i, a=a, b=b, c=c, n=n: [
        (i + b) % n, (a * i + c) % n
    ])


def parts(diag):
    nz = [d for d in diag if d]
    non1 = [d for d in nz if d != 1]
    pr = 1
    for d in nz:
        pr *= d
    ev = 0
    for d in non1:
        if d % 2 == 0:
            ev += 1
    return non1, pr, len(nz), ev


def lyndon(p):
    return ((1 << p) - 2) // p


def require_prime_field(primes):
    units = 0
    primitive_hits = 0
    proper_hits = 0
    for p in primes:
        kappa = lyndon(p)
        if ((1 << p) - 2) % p != 0:
            fail("lyndon divisibility")
        if kappa % 4 != 2:
            fail("lyndon mod 4")
        least = None
        for a in range(1, p):
            units += 1
            order = mul_order(a, p)
            non1, pr, nnz, ev = parts(hook(p, a, 1, 0))
            if nnz != p - 1:
                fail("corank")
            if a == 1:
                if order != 1 or non1 or pr != 1 or ev != 0:
                    fail("identity linear part")
                continue
            m = (p - 1) // order
            if ev != m:
                fail("two-rank")
            if order == p - 1:
                primitive_hits += 1
                if least is None:
                    least = a
                if non1 != [kappa] or pr != kappa:
                    fail("primitive sandpile")
            else:
                proper_hits += 1
                if len(non1) < 2:
                    fail("non-cyclic boundary")
                if pr == kappa and len(non1) == 1:
                    fail("false lyndon")
        if least is None:
            fail("no primitive root")
        for b in range(1, p):
            non1, pr, nnz, ev = parts(hook(p, least, b, 0))
            if non1 != [kappa] or nnz != p - 1:
                fail("translation length")
        for c in range(p):
            non1, pr, nnz, ev = parts(hook(p, least, 1, c))
            if non1 != [kappa] or nnz != p - 1:
                fail("affine translate")
        # proper linear part, translated: 2-rank stays the index
        proper = 2 if mul_order(2, p) != p - 1 else None
        if proper is None:
            for a in range(2, p):
                if mul_order(a, p) not in (1, p - 1):
                    proper = a
                    break
        if proper is not None:
            order = mul_order(proper, p)
            base = parts(hook(p, proper, 1, 0))
            moved = parts(hook(p, proper, 1, 1))
            if base[3] != (p - 1) // order or moved[0] != base[0]:
                fail("proper translate")
    return units, primitive_hits, proper_hits


def require_dropped():
    # Composite unit generator: 2 generates (Z/9Z)* and the sandpile splits.
    if mul_order(2, 9) != phi(9):
        fail("n=9 generator")
    non1, pr, nnz, ev = parts(hook(9, 2, 1, 0))
    if non1 != [2, 24] or pr != 48 or nnz != 8 or ev != 2:
        fail("n=9 sandpile")
    if ((1 << 9) - 2) % 9 == 0:
        fail("n=9 lyndon")
    # Two translations, linear part 1. Cyclic of the wrong order.
    trans = laplacian(5, lambda i: [(i + 1) % 5, (i + 2) % 5])
    non1, pr, nnz, ev = parts(trans)
    if non1 != [11] or pr != 11 or nnz != 4 or ev != 0:
        fail("circulant")
    if pr == lyndon(5):
        fail("circulant collided with lyndon")
    # Orientation: close the p=5, a=2 hook under inverses.
    sym = laplacian(5, lambda i: [(i + 1) % 5, (i - 1) % 5, (2 * i) % 5, (3 * i) % 5])
    non1, pr, nnz, ev = parts(sym)
    if non1 != [57] or pr != 57 or nnz != 4:
        fail("symmetrized")
    # Bare defect I - P - D, not the out-Laplacian.
    raw = [[0] * 5 for _ in range(5)]
    for i in range(5):
        raw[i][i] += 1
        raw[i][(i + 1) % 5] -= 1
        raw[i][(2 * i) % 5] -= 1
    non1, pr, nnz, ev = parts(snf_matrix(raw))
    if non1 != [4] or pr != 4 or nnz != 5:
        fail("raw defect")
    # Dilation removed: directed cycle.
    cycle = laplacian(5, lambda i: [(i + 1) % 5])
    non1, pr, nnz, ev = parts(cycle)
    if non1 or pr != 1 or nnz != 4:
        fail("cycle")
    # Non-primitive dilation on a prime field.
    non1, pr, nnz, ev = parts(hook(7, 2, 1, 0))
    if mul_order(2, 7) != 3 or non1 != [2, 8] or pr != 16 or ev != 2:
        fail("p=7 a=2")
    if pr == lyndon(7):
        fail("p=7 lyndon collision")
    # Identity linear part is the looped cycle, already checked as a==1.
    return True


def main():
    primes = [p for p in primes_upto(P_MAX) if p > 2]
    units, primitive_hits, proper_hits = require_prime_field(primes)
    require_dropped()
    print("WAVE6C_FOUNDRY")
    print("candidate AFFINE_HOOK")
    print(
        "theorem_A_cyclic_lyndon PASS primes=%d units=%d primitive=%d"
        % (len(primes), units, primitive_hits)
    )
    print("theorem_B_two_rank PASS proper=%d" % proper_hits)
    print("translation_stability PASS")
    print("dropped_hypotheses PASS")
    print("retired_isolated_quad HS_N0_WITHDRAWN")
    print("status PASS")


if __name__ == "__main__":
    main()
