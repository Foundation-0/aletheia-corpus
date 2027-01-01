#!/usr/bin/env python3
"""Wave-6E motive rigidity lab.

Exact integer / rational obstructions in three worlds:
  1. Singular carry-coupled lifting over Z/p^k Z
  2. 3-uniform hypergraph exterior (area / cross-product) rigidity SNF
  3. Cayley-Dickson associator spectra and Chein-Moufang loop-algebra SNF

Pure Python stdlib. Deterministic. No bare assertions.
"""

from __future__ import annotations

import hashlib
import itertools
import sys
from fractions import Fraction


# ---------------------------------------------------------------------------
# Exact linear algebra over Z
# ---------------------------------------------------------------------------

def igcd(a, b):
    a, b = abs(int(a)), abs(int(b))
    while b:
        a, b = b, a % b
    return a


def egcd(a, b):
    a, b = int(a), int(b)
    x0, x1, y0, y1 = 1, 0, 0, 1
    while b:
        q = a // b
        a, b = b, a - q * b
        x0, x1 = x1, x0 - q * x1
        y0, y1 = y1, y0 - q * y1
    if a < 0:
        a, x0, y0 = -a, -x0, -y0
    return a, x0, y0


def _swap_rows(A, i, j):
    if i != j:
        A[i], A[j] = A[j], A[i]


def _swap_cols(A, i, j):
    if i == j:
        return
    for r in range(len(A)):
        A[r][i], A[r][j] = A[r][j], A[r][i]


def _bezout_rows(A, r1, r2, col):
    n = len(A[0])
    a = A[r1][col]
    b = A[r2][col]
    g, x, y = egcd(a, b)
    if g == 0:
        return
    ag = a // g
    bg = b // g
    row1 = A[r1]
    row2 = A[r2]
    new1 = [x * row1[c] + y * row2[c] for c in range(n)]
    new2 = [ag * row2[c] - bg * row1[c] for c in range(n)]
    A[r1] = new1
    A[r2] = new2


def _bezout_cols(A, c1, c2, row):
    m = len(A)
    a = A[row][c1]
    b = A[row][c2]
    g, x, y = egcd(a, b)
    if g == 0:
        return
    ag = a // g
    bg = b // g
    col1 = [A[r][c1] for r in range(m)]
    col2 = [A[r][c2] for r in range(m)]
    for r in range(m):
        A[r][c1] = x * col1[r] + y * col2[r]
        A[r][c2] = ag * col2[r] - bg * col1[r]


def _submatrix_zero(A, i, m, n):
    for r in range(i, m):
        row = A[r]
        for c in range(i, n):
            if row[c] != 0:
                return False
    return True


def _clear_using_pivot(A, i, m, n):
    """Clear row i and column i assuming A[i][i] divides every entry in them.
    Returns False if a non-multiple is found.
    """
    piv = A[i][i]
    if piv < 0:
        for c in range(n):
            A[i][c] = -A[i][c]
        piv = A[i][i]
    if piv == 0:
        return False
    for r in range(m):
        if r == i:
            continue
        val = A[r][i]
        if val % piv != 0:
            return False
        q = val // piv
        if q:
            row_r = A[r]
            row_i = A[i]
            for c in range(n):
                row_r[c] -= q * row_i[c]
    for c in range(n):
        if c == i:
            continue
        val = A[i][c]
        if val % piv != 0:
            return False
        q = val // piv
        if q:
            for r in range(m):
                A[r][c] -= q * A[r][i]
    return True


def _abs_pivot_at(A, i):
    piv = A[i][i]
    if piv < 0:
        n = len(A[0])
        for c in range(n):
            A[i][c] = -A[i][c]
        piv = A[i][i]
    return piv


def _first_nonmultiple_in_cross(A, i, m, n):
    """Return (r, c) of an entry in the open submatrix not divisible by A[i][i]."""
    piv = A[i][i]
    for r in range(i + 1, m):
        row = A[r]
        for c in range(i + 1, n):
            if row[c] % piv != 0:
                return r, c
    return None


def smith_normal_form(matrix):
    """Return the positive invariant factors d1 | d2 | ... | dr of an integer matrix.

    The list is empty when the matrix is the zero map. Rank is len(result).

    Progress measure while the pivot index is i: the pivot absolute value strictly
    drops whenever an interior entry is not a multiple of the pivot. That drop is
    forced by clearing the pivot cross first (so the bad row has a 0 in the pivot
    column) and only then adding the bad row into the pivot row.
    """
    if not matrix or not matrix[0]:
        return []
    A = [list(map(int, row)) for row in matrix]
    m = len(A)
    n = len(A[0])
    for row in A:
        if len(row) != n:
            raise ValueError("ragged matrix")
    i = 0
    steps = 0
    limit = 8 * (m + n + 2) * (min(m, n) + 2) * (min(m, n) + 2) + 50
    while i < m and i < n:
        steps += 1
        if steps > limit:
            raise RuntimeError("SNF failed to terminate")
        if _submatrix_zero(A, i, m, n):
            break
        bi = bj = None
        best = None
        for r in range(i, m):
            row = A[r]
            for c in range(i, n):
                v = row[c]
                if v < 0:
                    v = -v
                if v and (best is None or v < best):
                    best = v
                    bi = r
                    bj = c
        _swap_rows(A, i, bi)
        _swap_cols(A, i, bj)
        piv = _abs_pivot_at(A, i)
        restarted = False
        for r in range(i + 1, m):
            if A[r][i] % piv != 0:
                _bezout_rows(A, i, r, i)
                restarted = True
                break
        if restarted:
            continue
        for c in range(i + 1, n):
            if A[i][c] % piv != 0:
                _bezout_cols(A, i, c, i)
                restarted = True
                break
        if restarted:
            continue
        # Pivot now divides its row and its column. Zero that cross before
        # touching the interior, so a later row-add does not change the pivot.
        if not _clear_using_pivot(A, i, m, n):
            continue
        piv = _abs_pivot_at(A, i)
        bad = _first_nonmultiple_in_cross(A, i, m, n)
        if bad is not None:
            r, c = bad
            # A[r][i] is 0, so this writes the bad entry into the pivot row
            # and leaves the pivot unchanged. The next pass bezout-reduces it.
            row_i = A[i]
            row_b = A[r]
            for cc in range(i, n):
                row_i[cc] += row_b[cc]
            if abs(A[i][i]) >= piv and A[i][c] % A[i][i] == 0:
                # Defensive: force the gcd into the pivot if the add was a no-op.
                _bezout_cols(A, i, c, i)
            continue
        i += 1
    rank = i
    guard = 0
    t = 0
    while t < rank - 1:
        guard += 1
        if guard > limit:
            raise RuntimeError("SNF divisibility repair failed")
        piv = _abs_pivot_at(A, t)
        if piv == 0:
            raise RuntimeError("zero pivot inside claimed rank")
        j = None
        for jj in range(t + 1, rank):
            if A[jj][jj] % piv != 0:
                j = jj
                break
        if j is None:
            t += 1
            continue
        # Move A[j][j] into column t (row j), then bezout. Pivot strictly drops.
        for r in range(m):
            A[r][t] += A[r][j]
        _bezout_rows(A, t, j, t)
        if not _clear_using_pivot(A, t, m, n):
            continue
        if A[j][j] != 0 and not _clear_using_pivot(A, j, m, n):
            continue
        # New pivot may fail to divide later diagonals; rescan from t.
    factors = []
    for t in range(rank):
        d = abs(A[t][t])
        if d != 0:
            factors.append(d)
    for a, b in zip(factors, factors[1:]):
        if b % a != 0:
            raise RuntimeError("SNF chain broken: %s" % (factors,))
    return factors


def det_int(matrix):
    n = len(matrix)
    if n == 0:
        return 1
    A = [list(map(int, row)) for row in matrix]
    sign = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            swap = None
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    swap = i
                    break
            if swap is None:
                return 0
            A[k], A[swap] = A[swap], A[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = A[k][k] * A[i][j] - A[i][k] * A[k][j]
                if k:
                    prev = A[k - 1][k - 1]
                    if prev == 0 or A[i][j] % prev != 0:
                        raise RuntimeError("Bareiss division failed")
                    A[i][j] //= prev
            A[i][k] = 0
    return sign * A[n - 1][n - 1]


def gcd_of_minors(matrix, k):
    if k == 0:
        return 1
    m = len(matrix)
    n = len(matrix[0]) if m else 0
    if k > m or k > n:
        return 0
    g = 0
    for rows in itertools.combinations(range(m), k):
        for cols in itertools.combinations(range(n), k):
            sub = [[matrix[r][c] for c in cols] for r in rows]
            g = igcd(g, det_int(sub))
            if g == 1:
                return 1
    return g


def factors_from_minors(matrix):
    m = len(matrix)
    n = len(matrix[0]) if m else 0
    g_prev = 1
    factors = []
    for k in range(1, min(m, n) + 1):
        gk = gcd_of_minors(matrix, k)
        if gk == 0:
            break
        if gk % g_prev != 0:
            raise RuntimeError("minor gcd chain broken")
        factors.append(gk // g_prev)
        g_prev = gk
    return factors


def require(cond, msg):
    if not cond:
        sys.stderr.write("REQUIRE FAIL: %s\n" % msg)
        raise SystemExit(1)


def selftest_snf():
    samples = [
        [[2, 4], [6, 8]],
        [[2, 0], [0, 2]],
        [[4, 0], [0, 6]],
        [[2, 1], [0, 2]],
        [[1, 2], [3, 4]],
        [[2, 4, 6]],
        [[2], [4], [6]],
        [[0, 0], [0, 0]],
        [[0, 2, 0], [0, 0, 0]],
        [[3, 5, 7], [1, 1, 1], [2, 4, 8]],
        [[9, 6, 3], [6, 4, 2], [-3, 6, 12], [0, 0, 0]],
        [[2, 0, 0], [0, 0, 3], [0, 0, 0]],
        [[-4, 2, 6], [2, 2, 2], [6, 2, 4]],
        [[1, 1, 1], [0, 2, 0], [0, 0, 2]],
        [[6, 0, 0, 0], [0, 10, 0, 0], [0, 0, 15, 0]],
        # Bar-rigidity matrix that cycled in the previous pivot-repair order.
        [
            [-1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
            [-4, -16, 0, 0, 0, 0, 0, 0, 4, 16, 0, 0],
            [0, 0, -1, -3, 1, 3, 0, 0, 0, 0, 0, 0],
            [0, 0, -3, -15, 0, 0, 0, 0, 3, 15, 0, 0],
            [0, 0, -4, -24, 0, 0, 0, 0, 0, 0, 4, 24],
            [0, 0, 0, 0, -3, -21, 0, 0, 0, 0, 3, 21],
            [0, 0, 0, 0, 0, 0, 0, 0, -1, -9, 1, 9],
        ],
    ]
    # Deterministic pseudo-random family (explicit LCG, no random module).
    state = 17
    for _ in range(12):
        rows = []
        rr = 2 + (state % 3)
        cc = 2 + ((state // 3) % 3)
        mat = []
        for _r in range(rr):
            row = []
            for _c in range(cc):
                state = (state * 1103515245 + 12345) & 0x7FFFFFFF
                row.append((state % 21) - 10)
            mat.append(row)
        rows.append(mat)
        samples.append(mat)
    for mat in samples:
        got = smith_normal_form(mat)
        exp = factors_from_minors(mat)
        if got != exp:
            raise SystemExit(
                "SNF mismatch\n matrix=%s\n got=%s\n exp=%s" % (mat, got, exp)
            )
    # Polarization identity spot-check is in the rigidity selftest.
    return "snf_selftest_ok %d" % len(samples)


# ---------------------------------------------------------------------------
# World 1 — singular carry-coupled point counts
# ---------------------------------------------------------------------------

def carry_digit(a, b, p):
    return (a % p) * (b % p) // p


def count_univariate(p, k, func):
    mod = p ** k
    n = 0
    for x in range(mod):
        if func(x) % mod == 0:
            n += 1
    return n


def count_bivariate(p, k, func, cap=400000):
    """Lift zeros of func(x, y) ≡ 0 mod p^k. func returns an int."""
    sols = []
    for x in range(p):
        for y in range(p):
            if func(x, y) % p == 0:
                sols.append((x, y))
    pk = p
    for _level in range(1, k):
        nxt = pk * p
        new = []
        for x, y in sols:
            base_x = x
            for dx in range(p):
                xx = base_x + dx * pk
                for dy in range(p):
                    yy = y + dy * pk
                    if func(xx, yy) % nxt == 0:
                        new.append((xx, yy))
        if len(new) > cap:
            raise RuntimeError("bivariate cap exceeded p=%s k=%s" % (p, k))
        sols = new
        pk = nxt
    return len(sols), sols


def fiber_over_zero_class(sols, p):
    return sum(1 for x, y in sols if x % p == 0 and y % p == 0)


def c_power_count(p, exponent):
    """#{a in 1..p-1 : a^exponent ≡ floor(a^exponent / p) (mod p)}."""
    c = 0
    witnesses = []
    for a in range(1, p):
        aval = a ** exponent
        q = aval // p
        if (aval - q) % p == 0:
            c += 1
            witnesses.append(a)
    return c, tuple(witnesses)


def nilpotent_count(p, k, power):
    """#{x mod p^k : x^power ≡ 0} = p^{k - ceil(k/power)}."""
    ceil = (k + power - 1) // power
    return p ** (k - ceil)


def predict_self_carry(p, k, power, c_const):
    return nilpotent_count(p, k, power) + c_const


def cube_branch_dead_mod3(k):
    """For p=3 the self-carry cube keeps only the nilpotent class when k>=2."""
    if k == 1:
        return 2
    return nilpotent_count(3, k, 3)


def predict_cusp_shift(p, k):
    if k == 1:
        return p
    return (p - 1) * (p ** (k - 1))


def predict_tacnode_shift(p, k):
    if p == 2:
        return 2 if k == 1 else 0
    if k == 1:
        return 2 * p - 1
    return 2 * (p - 1) * (p ** (k - 1))


def series_from_rat(num_coeffs, den_coeffs, terms):
    """num/den as power series. den_coeffs[0] must be 1. Low degree first."""
    out = []
    den0 = den_coeffs[0]
    require(den0 == 1, "denominator constant term")
    for n in range(terms):
        acc = num_coeffs[n] if n < len(num_coeffs) else 0
        for j in range(1, len(den_coeffs)):
            if n - j >= 0 and j < len(den_coeffs):
                acc -= den_coeffs[j] * out[n - j]
        out.append(acc)
    return out


def world1():
    primes = (2, 3, 5, 7)
    ks = (1, 2, 3, 4)
    lines = []
    certificates = []

    def emit(s):
        lines.append(s)

    emit("WORLD 1  singular carry-coupled counts")
    emit("notation: N(p^k) = #solutions in (Z/p^k Z)^v")
    emit("")

    # --- Self-carry power maps x^e ≡ floor((x mod p)^e / p) ---
    emit("FAMILY self_carry_power")
    emit("equation: x^e - floor((x mod p)^e / p) ≡ 0 mod p^k")
    emit("p e k N nilpotent C_pred N_pred match fiber_note")
    self_carry_table = []
    for e in (2, 3, 4):
        for p in primes:
            c_const, witnesses = c_power_count(p, e)
            for k in ks:
                def func(x, p=p, e=e):
                    a = x % p
                    return x ** e - (a ** e) // p

                n = count_univariate(p, k, func)
                if e == 3 and p == 3:
                    pred = cube_branch_dead_mod3(k)
                    note = "p3_wall"
                else:
                    pred = predict_self_carry(p, k, e, c_const)
                    note = "stable_defect"
                match = int(n == pred)
                nil = nilpotent_count(p, k, e)
                emit(
                    "%d %d %d %d %d %d %d %d %s"
                    % (p, e, k, n, nil, c_const, pred, match, note)
                )
                self_carry_table.append((p, e, k, n, pred, match, c_const, witnesses))
                require(match == 1, "self-carry p=%d e=%d k=%d" % (p, e, k))
    emit("")
    emit("SELF_CARRY_WITNESSES  nonzero residue classes a with a^e ≡ floor(a^e/p) (mod p)")
    seen = []
    for e in (2, 3, 4):
        for p in primes:
            c_const, witnesses = c_power_count(p, e)
            emit("e=%d p=%d C=%d classes=%s" % (e, p, c_const, list(witnesses)))
            seen.append((e, p, c_const, witnesses))
    emit("")

    # Explicit p=3 cube branch death witness: x≡2 has no lift past k=1.
    emit("P3_CUBE_BRANCH")
    emit("k class_x_mod3 count")
    for k in ks:
        mod = 3 ** k
        counts = [0, 0, 0]
        for x in range(mod):
            a = x % 3
            q = (a ** 3) // 3
            if (x ** 3 - q) % mod == 0:
                counts[a] += 1
        emit("%d %s" % (k, counts))
        if k == 1:
            require(counts == [1, 0, 1], "p3 k1 branches")
        else:
            require(counts[1] == 0 and counts[2] == 0, "p3 branch death k=%d" % k)
            require(counts[0] == nilpotent_count(3, k, 3), "p3 nilpotent k=%d" % k)
    emit("branch x≡2 mod 3 solves the self-carry cube iff k=1; zero lifts for every k>=2")
    emit("")

    # --- Cusp shift and tacnode shift ---
    emit("FAMILY cusp_shift")
    emit("equation: y^2 - x^3 - p*(1 + floor(((x mod p)*(y mod p))/p)) ≡ 0 mod p^k")
    emit("p k N N_pred sing_fiber match")
    cusp_rows = []
    for p in primes:
        for k in ks:
            def func(x, y, p=p):
                return y * y - x * x * x - p * (1 + carry_digit(x, y, p))

            n, sols = count_bivariate(p, k, func)
            pred = predict_cusp_shift(p, k)
            sing = fiber_over_zero_class(sols, p)
            match = int(n == pred)
            emit("%d %d %d %d %d %d" % (p, k, n, pred, sing, match))
            require(match == 1, "cusp shift p=%d k=%d got %d" % (p, k, n))
            if k == 1:
                require(sing == 1, "cusp singular seed")
            else:
                require(sing == 0, "cusp singular fiber must die")
            cusp_rows.append((p, k, n, sing))
    emit("")

    emit("FAMILY tacnode_shift")
    emit("equation: y^2 - x^4 - p*(1 + floor(((x mod p)*(y mod p))/p)) ≡ 0 mod p^k")
    emit("p k N N_pred sing_fiber match")
    tac_rows = []
    for p in primes:
        for k in ks:
            def func(x, y, p=p):
                return y * y - x ** 4 - p * (1 + carry_digit(x, y, p))

            n, sols = count_bivariate(p, k, func)
            pred = predict_tacnode_shift(p, k)
            sing = fiber_over_zero_class(sols, p)
            match = int(n == pred)
            emit("%d %d %d %d %d %d" % (p, k, n, pred, sing, match))
            require(match == 1, "tacnode shift p=%d k=%d got %d" % (p, k, n))
            tac_rows.append((p, k, n, sing))
    emit("")

    # Pure controls (not claimed as discoveries): how large the singular fiber is
    # when the carry shift is removed.
    emit("CONTROL pure_cusp y^2 - x^3 ≡ 0")
    emit("p k N sing_fiber")
    pure_cusp = []
    for p in primes:
        for k in ks:
            def func(x, y, _p=p):
                return y * y - x * x * x

            n, sols = count_bivariate(p, k, func)
            sing = fiber_over_zero_class(sols, p)
            emit("%d %d %d %d" % (p, k, n, sing))
            pure_cusp.append((p, k, n, sing))
    emit("")

    emit("CONTROL pure_tacnode y^2 - x^4 ≡ 0")
    emit("p k N sing_fiber")
    pure_tac = []
    for p in primes:
        for k in ks:
            def func(x, y, _p=p):
                return y * y - x ** 4

            n, sols = count_bivariate(p, k, func)
            sing = fiber_over_zero_class(sols, p)
            emit("%d %d %d %d" % (p, k, n, sing))
            pure_tac.append((p, k, n, sing))
    emit("")

    # Generating-function numerators, checked on k=1..8 via the closed form
    # and on k=1..4 via the enumerated counts already certified.
    emit("GENERATING_FUNCTIONS")
    emit("cusp_shift: sum_{k>=1} N(p^k) T^k = p T (1 - T) / (1 - p T)")
    emit("numerator p*T*(1-T) ; denominator 1 - p*T")
    for p in primes:
        num = [0, p, -p]          # 0 + p T - p T^2
        den = [1, -p]             # 1 - p T
        series = series_from_rat(num, den, 9)
        enum = [predict_cusp_shift(p, k) for k in range(1, 9)]
        # series[0] is T^0 = 0; series[1:] covers k=1..8
        require(series[0] == 0, "gf const")
        require(series[1:] == enum, "cusp gf p=%d %s vs %s" % (p, series[1:], enum))
        emit("p=%d series_k1_to_8=%s" % (p, series[1:]))
    emit("tacnode_shift odd p: sum N T^k = ((2p-1) T - p T^2) / (1 - p T)")
    emit("tacnode_shift p=2: sum N T^k = 2 T   (the odd-p numerator fails)")
    for p in primes:
        if p == 2:
            enum = [predict_tacnode_shift(2, k) for k in range(1, 9)]
            emit("p=2 series_k1_to_8=%s odd_formula_disagrees_at_k2=1" % enum)
            odd_num = [0, 2 * p - 1, -p]
            odd_series = series_from_rat(odd_num, [1, -p], 9)
            require(odd_series[1:] != enum, "p=2 must break the odd tacnode numerator")
        else:
            num = [0, 2 * p - 1, -p]
            den = [1, -p]
            series = series_from_rat(num, den, 9)
            enum = [predict_tacnode_shift(p, k) for k in range(1, 9)]
            require(series[1:] == enum, "tac gf p=%d" % p)
            emit("p=%d series_k1_to_8=%s numerator=%s" % (p, series[1:], num))
    emit("")

    # Exploratory coupled family: digit-sum valued shift of the cusp.
    # s_p is NOT constant on residue classes, so the count is not a
    # finite union of polynomial Hensel trees indexed only by F_p.
    emit("FAMILY digit_sum_cusp")
    emit("equation: y^2 - x^3 - p * s_p(x) ≡ 0 mod p^k")
    emit("s_p(x) = sum of base-p digits of the representative in 0..p^k-1")
    emit("p k N sing_fiber N_over_p^(k-1)")

    def digit_sum(x, p, k):
        s = 0
        for _ in range(k):
            s += x % p
            x //= p
        return s

    digit_rows = []
    for p in primes:
        for k in ks:
            def func(x, y, p=p, k=k):
                return y * y - x * x * x - p * digit_sum(x, p, k)

            n, sols = count_bivariate(p, k, func)
            sing = fiber_over_zero_class(sols, p)
            ratio = Fraction(n, p ** (k - 1))
            emit("%d %d %d %d %s" % (p, k, n, sing, ratio))
            digit_rows.append((p, k, n, sing, ratio))
    emit("")

    # Add-carry mass coupling (depends on the whole carry cascade).
    emit("FAMILY add_carry_cusp")
    emit("equation: y^2 - x^3 - add_carry_mass(x,y) ≡ 0 mod p^k")
    emit("add_carry_mass = sum of the base-p carries produced while adding x and y, k digits")
    emit("p k N sing_fiber")

    def add_carry_mass(x, y, p, k):
        carry = 0
        mass = 0
        for _ in range(k):
            s = (x % p) + (y % p) + carry
            carry = s // p
            mass += carry
            x //= p
            y //= p
        return mass

    carry_rows = []
    for p in primes:
        for k in ks:
            def func(x, y, p=p, k=k):
                return y * y - x * x * x - add_carry_mass(x, y, p, k)

            n, sols = count_bivariate(p, k, func)
            sing = fiber_over_zero_class(sols, p)
            emit("%d %d %d %d" % (p, k, n, sing))
            carry_rows.append((p, k, n, sing))
    emit("")

    # Node-shift exploratory (singular point of y^2 = x^2(x+1) is the origin for these p).
    emit("FAMILY node_shift")
    emit("equation: y^2 - x^2*(x+1) - p*(1+floor(((x mod p)*(y mod p))/p)) ≡ 0 mod p^k")
    emit("p k N sing_fiber")
    node_rows = []
    for p in primes:
        for k in ks:
            def func(x, y, p=p):
                return y * y - (x * x * (x + 1)) - p * (1 + carry_digit(x, y, p))

            n, sols = count_bivariate(p, k, func)
            sing = fiber_over_zero_class(sols, p)
            emit("%d %d %d %d" % (p, k, n, sing))
            node_rows.append((p, k, n, sing))
    emit("")

    certificates.append("world1_self_carry_cube_square_quartic")
    certificates.append("world1_cusp_shift_gf")
    certificates.append("world1_tacnode_shift_wall")
    return {
        "lines": lines,
        "self_carry": self_carry_table,
        "cusp": cusp_rows,
        "tacnode": tac_rows,
        "pure_cusp": pure_cusp,
        "pure_tac": pure_tac,
        "digit": digit_rows,
        "add_carry": carry_rows,
        "node": node_rows,
        "seen": seen,
        "certificates": certificates,
    }


# ---------------------------------------------------------------------------
# World 2 — hypergraph exterior rigidity
# ---------------------------------------------------------------------------

def twice_area(coords, i, j, k):
    xi, yi = coords[2 * i], coords[2 * i + 1]
    xj, yj = coords[2 * j], coords[2 * j + 1]
    xk, yk = coords[2 * k], coords[2 * k + 1]
    return (xj - xi) * (yk - yi) - (xk - xi) * (yj - yi)


def cross_components(coords, i, j, k):
    def P(t):
        return (coords[3 * t], coords[3 * t + 1], coords[3 * t + 2])

    xi, yi, zi = P(i)
    xj, yj, zj = P(j)
    xk, yk, zk = P(k)
    ax, ay, az = xj - xi, yj - yi, zj - zi
    bx, by, bz = xk - xi, yk - yi, zk - zi
    return (
        ay * bz - az * by,
        az * bx - ax * bz,
        ax * by - ay * bx,
    )


def jacobian_quadratic(eval_at, base, n_coords, n_comp):
    """Exact differential of a homogeneous quadratic integer map, via polarization."""
    base_q = eval_at(base)
    columns = []
    for s in range(n_coords):
        bumped = list(base)
        bumped[s] += 1
        e = [0] * n_coords
        e[s] = 1
        qp = eval_at(bumped)
        qe = eval_at(e)
        columns.append([qp[c] - base_q[c] - qe[c] for c in range(n_comp)])
    rows = [[columns[s][c] for s in range(n_coords)] for c in range(n_comp)]
    return rows


def moment_coords_2d(n):
    coords = []
    for i in range(n):
        coords.extend((i, i * i))
    return coords


def moment_coords_3d(n):
    coords = []
    for i in range(n):
        coords.extend((i, i * i, i * i * i))
    return coords


def area_matrix(n, triples, coords=None):
    if coords is None:
        coords = moment_coords_2d(n)
    rows = []
    n_coords = 2 * n

    def eval_at(pt, triple=None):
        # bound per call
        return (twice_area(pt, triple[0], triple[1], triple[2]),)

    for tri in triples:
        def eval_tri(pt, tri=tri):
            return (twice_area(pt, tri[0], tri[1], tri[2]),)

        block = jacobian_quadratic(eval_tri, coords, n_coords, 1)
        rows.extend(block)
    if not rows:
        return [[0] * n_coords]
    return rows


def cross_matrix(n, triples, coords=None):
    if coords is None:
        coords = moment_coords_3d(n)
    rows = []
    n_coords = 3 * n
    for tri in triples:
        def eval_tri(pt, tri=tri):
            return cross_components(pt, tri[0], tri[1], tri[2])

        block = jacobian_quadratic(eval_tri, coords, n_coords, 3)
        rows.extend(block)
    if not rows:
        return [[0] * n_coords]
    return rows


def bar_matrix(n, triples, coords=None):
    """2-skeleton bar rigidity at the same 2D moment embedding."""
    if coords is None:
        coords = moment_coords_2d(n)
    edges = []
    seen = set()
    for i, j, k in triples:
        for a, b in ((i, j), (j, k), (i, k)):
            e = (a, b) if a < b else (b, a)
            if e not in seen:
                seen.add(e)
                edges.append(e)
    edges.sort()
    rows = []
    for a, b in edges:
        row = [0] * (2 * n)
        xa, ya = coords[2 * a], coords[2 * a + 1]
        xb, yb = coords[2 * b], coords[2 * b + 1]
        row[2 * a] = xa - xb
        row[2 * a + 1] = ya - yb
        row[2 * b] = xb - xa
        row[2 * b + 1] = yb - ya
        rows.append(row)
    if not rows:
        return [[0] * (2 * n)], edges
    return rows, edges


def boundary_matrix(n, triples):
    """Simplicial ∂2 : C2 -> C1 on the oriented 2-skeleton. Columns are triples."""
    edges = []
    seen = set()
    oriented = []
    for tri in triples:
        i, j, k = sorted(tri)
        oriented.append((i, j, k))
        for e in ((i, j), (i, k), (j, k)):
            if e not in seen:
                seen.add(e)
                edges.append(e)
    edges.sort()
    index = {e: t for t, e in enumerate(edges)}
    cols = []
    for i, j, k in oriented:
        col = [0] * len(edges)
        # ∂[i,j,k] = [j,k] - [i,k] + [i,j]
        col[index[(i, j)]] += 1
        col[index[(i, k)]] -= 1
        col[index[(j, k)]] += 1
        cols.append(col)
    if not cols:
        return [[0]], oriented
    # matrix rows = edges, columns = triples
    rows = [[cols[c][r] for c in range(len(cols))] for r in range(len(edges))]
    return rows


def torsion_part(factors):
    return [d for d in factors if d > 1]


def snf_stats(matrix):
    factors = smith_normal_form(matrix)
    m = len(matrix)
    n = len(matrix[0]) if m else 0
    rank = len(factors)
    return {
        "factors": factors,
        "torsion": torsion_part(factors),
        "rank": rank,
        "nullity": n - rank,
        "coker_free": m - rank,
        "rows": m,
        "cols": n,
    }


def fmt_stats(st):
    return "rank=%d nullity=%d torsion=%s factors=%s" % (
        st["rank"],
        st["nullity"],
        st["torsion"],
        st["factors"],
    )


def selftest_jacobians():
    coords = moment_coords_2d(6)
    tri = (0, 1, 3)

    def eval_area(pt):
        return (twice_area(pt, 0, 1, 3),)

    rows = jacobian_quadratic(eval_area, coords, 12, 1)
    # Linearity: polarization of a quadratic is linear.
    def applied(vec):
        # rows * vec
        acc = 0
        for s in range(12):
            acc += rows[0][s] * vec[s]
        return acc

    e1 = [0] * 12
    e2 = [0] * 12
    e1[0] = 1
    e2[3] = 1
    both = [e1[s] + e2[s] for s in range(12)]
    require(applied(both) == applied(e1) + applied(e2), "area polarization linearity")
    require(applied([2 * e1[s] for s in range(12)]) == 2 * applied(e1), "area homogeneity")

    # Compare with the classical partial formula.
    # ∂A/∂x_i = y_j - y_k, etc. Points (t, t^2).
    def y(t):
        return t * t

    i, j, k = 0, 1, 3
    expected = [0] * 12
    expected[2 * i] = y(j) - y(k)
    expected[2 * j] = y(k) - y(i)
    expected[2 * k] = y(i) - y(j)
    expected[2 * i + 1] = k - j
    expected[2 * j + 1] = i - k
    expected[2 * k + 1] = j - i
    require(rows[0] == expected, "area partials %s vs %s" % (rows[0], expected))

    coords3 = moment_coords_3d(5)

    def eval_cross(pt):
        return cross_components(pt, 0, 1, 2)

    rows3 = jacobian_quadratic(eval_cross, coords3, 15, 3)
    # Linearity on components.
    def applied3(vec):
        out = [0, 0, 0]
        for c in range(3):
            for s in range(15):
                out[c] += rows3[c][s] * vec[s]
        return tuple(out)

    u = [0] * 15
    v = [0] * 15
    u[1] = 1
    v[4] = -2
    require(
        applied3([u[s] + v[s] for s in range(15)])
        == tuple(applied3(u)[c] + applied3(v)[c] for c in range(3)),
        "cross polarization linearity",
    )
    # Finite check against a known cross derivative at a single probe.
    # dC(u) = C(p+u)-C(p)-C(u) by construction, so the identity holds by code path.
    # Extra: C scales quadratically.
    base_c = eval_cross(coords3)
    doubled = [2 * t for t in coords3]
    require(eval_cross(doubled) == tuple(4 * t for t in base_c), "cross degree 2")
    return "jacobian_selftest_ok"


def all_triples(n):
    return list(itertools.combinations(range(n), 3))


def cyclic_ribbon(n, step=1):
    triples = []
    for i in range(n):
        triples.append(tuple(sorted((i, (i + step) % n, (i + 2 * step) % n))))
    # unique while preserving order
    out = []
    seen = set()
    for t in triples:
        if len(set(t)) == 3 and t not in seen:
            seen.add(t)
            out.append(t)
    return tuple(out)


def fano_triples():
    lines = []
    for i in range(7):
        lines.append(tuple(sorted((i, (i + 1) % 7, (i + 3) % 7))))
    return tuple(lines)


def pasch_triples():
    return ((0, 1, 2), (0, 3, 4), (1, 3, 5), (2, 4, 5))


def rp2_triples():
    return (
        (0, 1, 2),
        (0, 2, 3),
        (0, 3, 4),
        (0, 4, 5),
        (0, 5, 1),
        (1, 2, 4),
        (2, 3, 5),
        (3, 4, 1),
        (4, 5, 2),
        (5, 1, 3),
    )


def affine_plane_triples():
    # AG(2,3) on points 3*r+c.
    lines = []
    for r in range(3):
        lines.append(tuple(sorted(3 * r + c for c in range(3))))
    for c in range(3):
        lines.append(tuple(sorted(3 * r + c for r in range(3))))
    for s in range(3):
        lines.append(tuple(sorted(3 * r + ((c0 + s * r) % 3) for r in range(3))) for c0 in range(3))
    # The comprehension above is wrong structurally; build explicitly.
    lines = []
    for r in range(3):
        lines.append(tuple(3 * r + c for c in range(3)))
    for c in range(3):
        lines.append(tuple(3 * r + c for r in range(3)))
    for slope in range(3):
        for intercept in range(3):
            pts = []
            for r in range(3):
                c = (intercept + slope * r) % 3
                pts.append(3 * r + c)
            lines.append(tuple(sorted(pts)))
    # unique
    out = []
    seen = set()
    for t in lines:
        tt = tuple(sorted(t))
        if tt not in seen:
            seen.add(tt)
            out.append(tt)
    return tuple(out)


def cone_triples(n, apex=0):
    rest = [i for i in range(n) if i != apex]
    return tuple((apex,) + pair if False else tuple(sorted((apex, i, j)))
                 for i, j in itertools.combinations(rest, 2))


def verify_design(name, n, triples, pair_lambda):
    from collections import Counter

    cnt = Counter()
    for tri in triples:
        require(len(tri) == 3 and len(set(tri)) == 3, name + " bad triple")
        require(all(0 <= v < n for v in tri), name + " vertex range")
        for a, b in itertools.combinations(sorted(tri), 2):
            cnt[(a, b)] += 1
    # Every covered pair has the same lambda if pair_lambda is not None.
    if pair_lambda is not None:
        # Check all pairs, not only covered ones, when lambda is constant on all pairs.
        for pair in itertools.combinations(range(n), 2):
            require(cnt[pair] == pair_lambda, "%s pair %s has %s" % (name, pair, cnt[pair]))
    return len(triples), len(cnt)


def surface_audit(name, n, triples):
    """Edge degrees, Euler characteristic. Returns a small dict. Not a homology claim by itself."""
    deg = {}
    for tri in triples:
        i, j, k = sorted(tri)
        for e in ((i, j), (i, k), (j, k)):
            deg[e] = deg.get(e, 0) + 1
    e_count = len(deg)
    f_count = len(triples)
    # vertices actually used
    used = set(v for tri in triples for v in tri)
    chi = len(used) - e_count + f_count
    degrees = tuple(sorted(set(deg.values())))
    return {
        "name": name,
        "v": len(used),
        "e": e_count,
        "f": f_count,
        "chi": chi,
        "degrees": degrees,
    }


def analyze_hypergraph(name, n, triples, do_cross=True):
    triples = tuple(tuple(sorted(t)) for t in triples)
    area = snf_stats(area_matrix(n, triples))
    bars, _edges = bar_matrix(n, triples)
    bar = snf_stats(bars)
    boundary = snf_stats(boundary_matrix(n, triples))
    cross = None
    if do_cross:
        cross = snf_stats(cross_matrix(n, triples))
    homo_t = boundary["torsion"]
    area_t = area["torsion"]
    bar_t = bar["torsion"]
    cross_t = cross["torsion"] if cross else []
    # Invisible to simplicial ∂2 torsion AND to 2-skeleton bar torsion.
    invisible = bool(area_t) and area_t != homo_t and area_t != bar_t
    invisible_cross = bool(cross_t) and cross_t != homo_t and cross_t != bar_t and cross_t != area_t
    return {
        "name": name,
        "n": n,
        "m": len(triples),
        "triples": triples,
        "area": area,
        "bar": bar,
        "boundary": boundary,
        "cross": cross,
        "invisible_area": invisible,
        "invisible_cross": invisible_cross,
    }


def search_minimal_witnesses():
    """Lex-smallest edge sets whose area-rigidity torsion is invisible to ∂2 and to bars."""
    found = []
    # n=5: every 3-subset family. C(5,3)=10, 2^10=1024.
    universe = all_triples(5)
    best = None
    for mask in range(1, 1 << len(universe)):
        triples = tuple(universe[i] for i in range(len(universe)) if mask & (1 << i))
        rec = analyze_hypergraph("search", 5, triples, do_cross=False)
        if rec["invisible_area"]:
            key = (len(triples), triples)
            if best is None or key < best[0]:
                best = (key, rec)
    if best:
        rec = best[1]
        rec["name"] = "min_invisible_n5"
        found.append(rec)
    # n=6: exhaustive through 3 triples, then 4 if needed. Universe C(6,3)=20.
    universe6 = all_triples(6)
    best6 = None
    for m in (1, 2, 3, 4):
        hit = None
        for comb in itertools.combinations(universe6, m):
            rec = analyze_hypergraph("search6", 6, comb, do_cross=False)
            if rec["invisible_area"]:
                if hit is None or comb < hit[0]:
                    hit = (comb, rec)
        if hit:
            rec = hit[1]
            rec["name"] = "min_invisible_n6_m%d" % m
            rec["triples"] = hit[0]
            best6 = rec
            break
    if best6:
        found.append(best6)
    return found


def world2():
    lines = []

    def emit(s):
        lines.append(s)

    emit("WORLD 2  3-uniform exterior rigidity")
    emit("embedding 2d: vertex t -> (t, t^2) ; 3d: t -> (t, t^2, t^3)")
    emit("area matrix: Jacobian of twice-area of each triple (1 row / triple, 2n columns)")
    emit("cross matrix: Jacobian of (P_j-P_i)×(P_k-P_i) (3 rows / triple, 3n columns)")
    emit("bar matrix: 2-skeleton squared-length gradients WITHOUT the trivial factor 2")
    emit("boundary: simplicial ∂2 of the oriented 2-skeleton (homology torsion = its d_i>1)")
    emit("")
    emit(selftest_jacobians())
    emit("")

    # Design audits
    emit("DESIGN_AUDITS")
    fano = fano_triples()
    nv, npairs = verify_design("fano", 7, fano, 1)
    emit("fano triples=%d covered_pairs=%d lambda=1" % (nv, npairs))
    ag = affine_plane_triples()
    nv, npairs = verify_design("AG23", 9, ag, 1)
    emit("AG(2,3) triples=%d covered_pairs=%d lambda=1" % (nv, npairs))
    rp = rp2_triples()
    audit = surface_audit("RP2", 6, rp)
    emit(
        "RP2 v=%d e=%d f=%d chi=%d edge_degree_set=%s"
        % (audit["v"], audit["e"], audit["f"], audit["chi"], list(audit["degrees"]))
    )
    require(audit["chi"] == 1 and audit["degrees"] == (2,) and audit["f"] == 10, "RP2 combinatorics")
    ribbon_audit = surface_audit("ribbon7", 7, cyclic_ribbon(7))
    emit(
        "ribbon7 v=%d e=%d f=%d chi=%d edge_degree_set=%s"
        % (
            ribbon_audit["v"],
            ribbon_audit["e"],
            ribbon_audit["f"],
            ribbon_audit["chi"],
            list(ribbon_audit["degrees"]),
        )
    )
    emit("")

    named = []

    def add(name, n, triples, do_cross=True):
        rec = analyze_hypergraph(name, n, triples, do_cross=do_cross)
        named.append(rec)
        cross = rec["cross"]
        emit(
            "%s n=%d m=%d | area[%s] bar[%s] d2[%s]%s"
            % (
                name,
                n,
                rec["m"],
                fmt_stats(rec["area"]),
                fmt_stats(rec["bar"]),
                fmt_stats(rec["boundary"]),
                "" if cross is None else " cross[%s]" % fmt_stats(cross),
            )
        )
        emit(
            "  invisible_area=%s invisible_cross=%s"
            % (int(rec["invisible_area"]), int(rec["invisible_cross"]))
        )

    emit("NAMED_HYPERGRAPHS")
    for n in range(5, 13):
        add("ribbon_%d" % n, n, cyclic_ribbon(n), do_cross=True)
    for n in range(5, 13):
        add("ribbon_step2_%d" % n, n, cyclic_ribbon(n, step=2), do_cross=(n <= 9))
    add("pasch", 6, pasch_triples(), do_cross=True)
    add("fano", 7, fano, do_cross=True)
    add("RP2", 6, rp, do_cross=True)
    add("AG23", 9, ag, do_cross=True)
    for n in range(5, 11):
        add("cone_%d" % n, n, cone_triples(n), do_cross=(n <= 8))
    for n in range(5, 9):
        add("complete_%d" % n, n, all_triples(n), do_cross=(n <= 7))
    # A non-simplicial clutter: Fano plus one repeated combinatorial pendant, and
    # the complement of a Pasch inside K_6^3 is large; instead take a linear
    # space minus one line and a bowtie (two triples sharing a vertex only).
    add("bowtie", 5, ((0, 1, 2), (0, 3, 4)), do_cross=True)
    add("triangle_chain3", 7, ((0, 1, 2), (2, 3, 4), (4, 5, 6)), do_cross=True)
    add("pasch_plus_long", 6, pasch_triples() + ((0, 1, 5),), do_cross=True)
    # Möbius-style twist: path of ribbons closed by a crossed triple.
    twist = [(i, i + 1, i + 2) for i in range(6)] + [(6, 0, 2)]
    add("twist7", 7, twist, do_cross=True)
    emit("")

    # RP2 calibration: homology torsion must be exactly [2].
    rp_rec = next(r for r in named if r["name"] == "RP2")
    emit(
        "CALIBRATION RP2 homology_torsion=%s area_torsion=%s bar_torsion=%s cross_torsion=%s"
        % (
            rp_rec["boundary"]["torsion"],
            rp_rec["area"]["torsion"],
            rp_rec["bar"]["torsion"],
            rp_rec["cross"]["torsion"],
        )
    )
    require(rp_rec["boundary"]["torsion"] == [2], "RP2 must have homology torsion [2]")
    emit("")

    emit("MINIMAL_SEARCH")
    witnesses = search_minimal_witnesses()
    if not witnesses:
        emit("no invisible-area witness in the searched range")
    for rec in witnesses:
        emit(
            "%s n=%d m=%d triples=%s"
            % (rec["name"], rec["n"], len(rec["triples"]), list(rec["triples"]))
        )
        emit("  area[%s]" % fmt_stats(rec["area"]))
        emit("  bar[%s]" % fmt_stats(rec["bar"]))
        emit("  d2[%s]" % fmt_stats(rec["boundary"]))
    emit("")

    # Record ribbon torsion sequence explicitly for pattern hunting.
    emit("RIBBON_TORSION_SEQUENCE")
    ribbon_seq = []
    for n in range(5, 13):
        rec = next(r for r in named if r["name"] == "ribbon_%d" % n)
        ribbon_seq.append((n, rec["area"]["torsion"], rec["boundary"]["torsion"], rec["bar"]["torsion"], rec["cross"]["torsion"] if rec["cross"] else None))
        emit(
            "n=%d area_torsion=%s bar_torsion=%s d2_torsion=%s cross_torsion=%s area_factors=%s"
            % (
                n,
                rec["area"]["torsion"],
                rec["bar"]["torsion"],
                rec["boundary"]["torsion"],
                rec["cross"]["torsion"] if rec["cross"] else None,
                rec["area"]["factors"],
            )
        )
    emit("")
    return {
        "lines": lines,
        "named": named,
        "witnesses": witnesses,
        "ribbon_seq": ribbon_seq,
        "rp": rp_rec,
    }


# ---------------------------------------------------------------------------
# World 3 — Cayley–Dickson, associators, Chein–Moufang loops
# ---------------------------------------------------------------------------

def cd_conj(a):
    a = tuple(a)
    if len(a) == 1:
        return a
    h = len(a) // 2
    left = cd_conj(a[:h])
    right = tuple(-x for x in a[h:])
    return left + right


def cd_add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def cd_sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def cd_scale(a, s):
    return tuple(s * x for x in a)


def cd_mul(a, b):
    if len(a) == 1:
        return (a[0] * b[0],)
    h = len(a) // 2
    a1, a2 = a[:h], a[h:]
    b1, b2 = b[:h], b[h:]
    left = cd_sub(cd_mul(a1, b1), cd_mul(cd_conj(b2), a2))
    right = cd_add(cd_mul(b2, a1), cd_mul(a2, cd_conj(b1)))
    return left + right


def cd_basis(dim, i):
    v = [0] * dim
    v[i] = 1
    return tuple(v)


def cd_zero(dim):
    return tuple(0 for _ in range(dim))


def cd_norm_sq(a):
    return sum(x * x for x in a)


def associator(a, b, c):
    return cd_sub(cd_mul(cd_mul(a, b), c), cd_mul(a, cd_mul(b, c)))


def commutator(a, b):
    return cd_sub(cd_mul(a, b), cd_mul(b, a))


def left_mul_matrix(dim, a):
    cols = []
    for j in range(dim):
        cols.append(cd_mul(a, cd_basis(dim, j)))
    # rows: coordinates, columns: basis index
    return [[cols[j][i] for j in range(dim)] for i in range(dim)]


def right_mul_matrix(dim, a):
    cols = []
    for j in range(dim):
        cols.append(cd_mul(cd_basis(dim, j), a))
    return [[cols[j][i] for j in range(dim)] for i in range(dim)]


def snf_of_vectors(n, vectors):
    """SNF of the map whose columns are the given length-n integer vectors.
    Duplicates do not change the result; we still run SNF on a stacked basis
    produced by keeping every vector (callers may pre-unique).
    """
    cols = []
    for v in vectors:
        if any(x != 0 for x in v):
            cols.append(v)
    if not cols:
        return []
    # Build a matrix with at most a few thousand columns. Reduce by an online
    # Hermite accumulation so the final SNF sees only a Z-basis (same invariants).
    basis = []
    for v in cols:
        basis.append(list(v))
        basis = hnf_insert_batch(basis, n)
    if not basis:
        return []
    mat = [[basis[j][i] for j in range(len(basis))] for i in range(n)]
    return smith_normal_form(mat)


def hnf_insert_batch(cols, n):
    """Column-Hermite reduction. Returns a list of nonzero columns generating the same lattice."""
    A = [c[:] for c in cols]
    r = len(A)
    lead = 0
    for i in range(n):
        if lead >= len(A):
            break
        # Gcd the current row across columns lead..end, placing gcd at `lead`.
        j = lead
        while j < len(A) and A[j][i] == 0:
            j += 1
        if j == len(A):
            continue
        if j != lead:
            A[lead], A[j] = A[j], A[lead]
        j = lead + 1
        while j < len(A):
            if A[j][i] == 0:
                j += 1
                continue
            a = A[lead][i]
            b = A[j][i]
            g, x, y = egcd(a, b)
            ag = a // g
            bg = b // g
            new_lead = [x * A[lead][t] + y * A[j][t] for t in range(n)]
            new_j = [ag * A[j][t] - bg * A[lead][t] for t in range(n)]
            A[lead] = new_lead
            A[j] = new_j
            j += 1
        if A[lead][i] < 0:
            A[lead] = [-t for t in A[lead]]
        g = A[lead][i]
        for j in range(len(A)):
            if j == lead or A[j][i] == 0:
                continue
            # g divides A[j][i] after the bezout sweep.
            if A[j][i] % g != 0:
                raise RuntimeError("HNF divisibility")
            q = A[j][i] // g
            if q:
                for t in range(n):
                    A[j][t] -= q * A[lead][t]
        lead += 1
    return [col for col in A if any(x != 0 for x in col)]


def selftest_hnf_matches_snf():
    state = 99
    for _ in range(10):
        n = 3
        cols_n = 5
        cols = []
        mat_cols = []
        for _c in range(cols_n):
            v = []
            for _i in range(n):
                state = (state * 1664525 + 1013904223) & 0x7FFFFFFF
                v.append((state % 11) - 5)
            cols.append(v)
            mat_cols.append(v)
        mat = [[mat_cols[j][i] for j in range(cols_n)] for i in range(n)]
        got = snf_of_vectors(n, cols)
        exp = smith_normal_form(mat)
        require(got == exp, "hnf/snf %s vs %s on %s" % (got, exp, mat))
    return "hnf_selftest_ok"


def cd_tower_report():
    lines = []

    def emit(s):
        lines.append(s)

    emit(selftest_hnf_matches_snf())
    emit("CD_TOWER")
    emit("doubling: (a1,a2)*(b1,b2) = (a1 b1 - conj(b2) a2, b2 a1 + a2 conj(b1))")
    levels = []
    for dim in (1, 2, 4, 8, 16):
        # Basis squares and a few structure checks.
        basis = [cd_basis(dim, i) for i in range(dim)]
        # i^2 for imaginary units
        squares = []
        for i in range(1, dim):
            sq = cd_mul(basis[i], basis[i])
            squares.append(sq)
            require(sq == cd_scale(basis[0], -1), "e%d^2 != -1 in dim %d" % (i, dim))
        # Associator columns on the full basis.
        assoc_cols = []
        alt_cols = []
        comm_cols = []
        moufang_cols = []
        nonzero_assoc = 0
        content_gcd = 0
        odd_assoc = 0
        alt_nonzero = 0
        for i, j, k in itertools.product(range(dim), repeat=3):
            col = associator(basis[i], basis[j], basis[k])
            assoc_cols.append(col)
            if any(x != 0 for x in col):
                nonzero_assoc += 1
                for x in col:
                    content_gcd = igcd(content_gcd, x)
                if any((x % 2) != 0 for x in col):
                    odd_assoc += 1
            if i == j:
                alt_cols.append(col)
                if any(x != 0 for x in col):
                    alt_nonzero += 1
        for i, j in itertools.product(range(dim), repeat=2):
            comm_cols.append(commutator(basis[i], basis[j]))
        # Moufang defect ((xy)x)z - x(y(xz)) on a spanning set of basis triples.
        # Full dim^3 is fine: 16^3=4096.
        moufang_nonzero = 0
        for i, j, k in itertools.product(range(dim), repeat=3):
            x, y, z = basis[i], basis[j], basis[k]
            left = cd_mul(cd_mul(cd_mul(x, y), x), z)
            right = cd_mul(x, cd_mul(y, cd_mul(x, z)))
            diff = cd_sub(left, right)
            moufang_cols.append(diff)
            if any(t != 0 for t in diff):
                moufang_nonzero += 1
        assoc_snf = snf_of_vectors(dim, assoc_cols)
        alt_snf = snf_of_vectors(dim, alt_cols)
        comm_snf = snf_of_vectors(dim, comm_cols)
        mouf_snf = snf_of_vectors(dim, moufang_cols)
        rank_a = len(assoc_snf)
        rec = {
            "dim": dim,
            "assoc_snf": assoc_snf,
            "alt_snf": alt_snf,
            "comm_snf": comm_snf,
            "moufang_snf": mouf_snf,
            "nonzero_assoc": nonzero_assoc,
            "odd_assoc": odd_assoc,
            "content_gcd": content_gcd,
            "alt_nonzero": alt_nonzero,
            "moufang_nonzero": moufang_nonzero,
            "assoc_rank": rank_a,
            "assoc_ker": dim ** 3 - rank_a,
        }
        levels.append(rec)
        emit(
            "dim=%d assoc_SNF=%s alt_SNF=%s comm_SNF=%s moufang_SNF=%s"
            % (dim, assoc_snf, alt_snf, comm_snf, mouf_snf)
        )
        emit(
            "  nonzero_assoc_triples=%d odd_coord_assoc=%d content_gcd=%d alt_nonzero=%d moufang_nonzero=%d assoc_rank=%d assoc_ker=%d"
            % (
                nonzero_assoc,
                odd_assoc,
                content_gcd,
                alt_nonzero,
                moufang_nonzero,
                rank_a,
                dim ** 3 - rank_a,
            )
        )
    emit("")

    # Norm multiplicativity witness / control.
    emit("NORM_MULTIPLICATIVITY_CONTROL")
    failures = {1: 0, 2: 0, 4: 0, 8: 0, 16: 0}
    first_fail = {16: None}
    state = 12345
    samples = []
    for _ in range(30):
        pair = []
        for _side in range(2):
            v = []
            for _c in range(16):
                state = (state * 1103515245 + 12345) & 0x7FFFFFFF
                v.append((state % 5) - 2)
            pair.append(tuple(v))
        samples.append(pair)
    for dim in (1, 2, 4, 8, 16):
        bad = 0
        witness = None
        for a16, b16 in samples:
            a = a16[:dim]
            b = b16[:dim]
            lhs = cd_norm_sq(cd_mul(a, b))
            rhs = cd_norm_sq(a) * cd_norm_sq(b)
            if lhs != rhs:
                bad += 1
                if witness is None:
                    witness = (a, b, lhs, rhs)
        failures[dim] = bad
        emit("dim=%d failures_in_30=%d witness=%s" % (dim, bad, witness if dim == 16 else "n/a"))
        if dim <= 8:
            require(bad == 0, "norm should multiply through octonions")
        if dim == 16:
            require(bad > 0, "sedenion norm must fail on the sample")
    emit("")

    # Imaginary octonion subset lattice: rank of associator on every subset of e1..e7.
    emit("OCTONION_SUBSET_LATTICE")
    dim = 8
    basis = [cd_basis(dim, i) for i in range(dim)]
    # Fano lines among imaginary indices 1..7, translated from the CD table:
    # discover associative 3-subsets by direct associator vanishing.
    imag = list(range(1, 8))
    seed_rows = []
    rank_by_size = {s: {} for s in range(0, 8)}
    minimal_seeds = []
    associative_triples = []
    nonassociative_triples = []
    for subset_size in range(0, 8):
        buckets = {}
        for subset in itertools.combinations(imag, subset_size):
            cols = []
            for i, j, k in itertools.product(subset, repeat=3):
                cols.append(associator(basis[i], basis[j], basis[k]))
            factors = snf_of_vectors(dim, cols)
            key = tuple(factors)
            buckets[key] = buckets.get(key, 0) + 1
            if subset_size == 3:
                S = tuple(s - 1 for s in subset)  # 0..6 labels for the Fano comparison
                if factors:
                    nonassociative_triples.append((subset, factors))
                else:
                    associative_triples.append(subset)
            if factors and subset_size > 0:
                # minimal: no proper nonempty subset already recorded? checked below
                pass
        rank_by_size[subset_size] = buckets
        emit("subset_size=%d snf_histogram=%s" % (subset_size, sorted(buckets.items())))
    emit("associative_imaginary_triples=%s" % [list(t) for t in associative_triples])
    emit("nonassociative_imaginary_triple_count=%d" % len(nonassociative_triples))
    # Minimal seeds are exactly the nonassociative 3-subsets (size 2 has no triple, rank 0).
    seed_snfs = sorted({tuple(f) for _s, f in nonassociative_triples})
    emit("nonassociative_seed_SNF_types=%s" % [list(s) for s in seed_snfs])
    for subset, factors in nonassociative_triples:
        emit("  seed %s SNF=%s" % (list(subset), factors))
    emit("")

    # Alternator pair census for sedenions: [e_i, e_i, e_j].
    emit("SEDENION_ALTERNATOR_PAIRS")
    dim = 16
    basis = [cd_basis(dim, i) for i in range(dim)]
    alt_types = {}
    alt_witness = None
    for i, j in itertools.product(range(dim), repeat=2):
        col = associator(basis[i], basis[i], basis[j])
        # Classify by sorted absolute coordinate multiset compressed to SNF of the single column.
        factors = snf_of_vectors(dim, [col])
        key = tuple(factors)
        alt_types[key] = alt_types.get(key, 0) + 1
        if any(x != 0 for x in col) and alt_witness is None:
            alt_witness = (i, j, col)
    emit("alternator_pair_SNF_histogram=%s" % sorted(alt_types.items()))
    emit("first_nonzero_alternator i=%s j=%s value=%s" % (alt_witness[0], alt_witness[1], list(alt_witness[2])))
    emit("")

    # Weight-2 left/right multiplication SNF partition for sedenions.
    emit("SEDENION_WEIGHT2_MULTIPLICATION")
    type_count = {}
    lr_mismatch = 0
    kernel_hist = {}
    zero_div_types = {}
    examples = []
    for i, j in itertools.combinations(range(dim), 2):
        for s in (1, -1):
            for t in (1, -1):
                a = [0] * dim
                a[i] = s
                a[j] = t
                a = tuple(a)
                Lm = left_mul_matrix(dim, a)
                Rm = right_mul_matrix(dim, a)
                lf = tuple(smith_normal_form(Lm))
                rf = tuple(smith_normal_form(Rm))
                type_count[lf] = type_count.get(lf, 0) + 1
                rank = len(lf)
                ker = dim - rank
                kernel_hist[ker] = kernel_hist.get(ker, 0) + 1
                if lf != rf:
                    lr_mismatch += 1
                if rank < dim:
                    zero_div_types[lf] = zero_div_types.get(lf, 0) + 1
                    if len(examples) < 6:
                        examples.append((i, j, s, t, lf, rf, ker, cd_norm_sq(a)))
    emit("weight2_signed_pairs=%d" % sum(type_count.values()))
    emit("left_SNF_histogram=%s" % sorted(type_count.items()))
    emit("kernel_dim_histogram=%s" % sorted(kernel_hist.items()))
    emit("left_right_SNF_mismatches=%d" % lr_mismatch)
    emit("zero_divisor_SNF_histogram=%s" % sorted(zero_div_types.items()))
    for ex in examples:
        emit("  zd_example i=%d j=%d s=%d t=%d LSNF=%s RSNF=%s ker=%d norm=%d" % ex)
    emit("")

    return {
        "lines": lines,
        "levels": levels,
        "associative_triples": associative_triples,
        "nonassociative_triples": nonassociative_triples,
        "alt_witness": alt_witness,
        "kernel_hist": kernel_hist,
        "zero_div_types": zero_div_types,
        "lr_mismatch": lr_mismatch,
        "type_count": type_count,
        "failures": failures,
    }


def permute_mul_inv(elements, compose):
    """elements: tuple of hashable, compose(p,q) defined, returns mul table and inv on indices."""
    index = {e: i for i, e in enumerate(elements)}
    n = len(elements)
    mul = [[0] * n for _ in range(n)]
    for i, a in enumerate(elements):
        for j, b in enumerate(elements):
            mul[i][j] = index[compose(a, b)]
    inv = [0] * n
    for i in range(n):
        found = None
        for j in range(n):
            if mul[i][j] == 0 and mul[j][i] == 0:
                found = j
                break
        # identity is index of the identity element; caller must place identity at 0
        # Fall back: right inverse only if two-sided search failed.
        if found is None:
            for j in range(n):
                if mul[i][j] == 0:
                    found = j
                    break
        require(found is not None, "missing inverse")
        inv[i] = found
    return mul, inv


def sn_elements(n):
    return list(itertools.permutations(range(n)))


def perm_compose(p, q):
    # apply q first, then p
    return tuple(p[q[i]] for i in range(len(p)))


def perm_sign(p):
    s = 0
    a = list(p)
    for i in range(len(a)):
        for j in range(i + 1, len(a)):
            if a[i] > a[j]:
                s ^= 1
    return s


def group_from_perms(perms):
    perms = sorted(set(perms))
    # identity first
    ident = tuple(range(len(perms[0])))
    perms = [ident] + [p for p in perms if p != ident]
    mul, inv = permute_mul_inv(perms, perm_compose)
    return mul, inv, len(perms)


def dihedral_group(m):
    """Order 2m. Index 0..m-1 rotations, m..2m-1 reflections."""
    n = 2 * m
    mul = [[0] * n for _ in range(n)]
    for a in range(m):
        for b in range(m):
            mul[a][b] = (a + b) % m
            mul[a][b + m] = ((a + b) % m) + m
            mul[a + m][b] = ((a - b) % m) + m
            mul[a + m][b + m] = (a - b) % m
    inv = [0] * n
    for a in range(m):
        inv[a] = (-a) % m
        inv[a + m] = a + m
    return mul, inv, n


def quaternion_group():
    # 0:1, 1:-1, 2:i, 3:-i, 4:j, 5:-j, 6:k, 7:-k
    # Store as (sign, unit) unit in {0:1, 1:i, 2:j, 3:k} but build table directly.
    # Elements as pairs (unit, sign) with sign ±1. Identity (0,+1).
    units = (0, 1, 2, 3)  # 1, i, j, k
    # product of units and the sign picked up
    # 1*anything = anything
    unit_mul = [[(0, 1)] * 4 for _ in range(4)]
    # row * col
    # i*i=-1, j*j=-1, k*k=-1, ij=k, ji=-k, jk=i, kj=-i, ki=j, ik=-j
    def u(a, b, sign, unit):
        unit_mul[a][b] = (unit, sign)

    u(0, 0, 1, 0)
    u(0, 1, 1, 1)
    u(0, 2, 1, 2)
    u(0, 3, 1, 3)
    u(1, 0, 1, 1)
    u(1, 1, -1, 0)
    u(1, 2, 1, 3)   # ij=k
    u(1, 3, -1, 2)  # ik=-j
    u(2, 0, 1, 2)
    u(2, 1, -1, 3)  # ji=-k
    u(2, 2, -1, 0)
    u(2, 3, 1, 1)   # jk=i
    u(3, 0, 1, 3)
    u(3, 1, 1, 2)   # ki=j
    u(3, 2, -1, 1)  # kj=-i
    u(3, 3, -1, 0)
    elements = [(unit, sign) for unit in units for sign in (1, -1)]
    # put identity first
    elements = [(0, 1)] + [e for e in elements if e != (0, 1)]

    def compose(a, b):
        ua, sa = a
        ub, sb = b
        uab, sab = unit_mul[ua][ub]
        sign = sa * sb * sab
        return (uab, sign)

    mul, inv = permute_mul_inv(elements, compose)
    return mul, inv, len(elements)


def dicyclic_order12():
    """Dic_3 = <a,b | a^6=1, a^3=b^2, b^{-1} a b = a^{-1}>, order 12.

    Elements: index i = a^i for i<6, index 6+i = a^i b.
    """
    n = 12
    mul = [[0] * n for _ in range(n)]
    for i in range(6):
        for j in range(6):
            mul[i][j] = (i + j) % 6
            mul[i][6 + j] = 6 + ((i + j) % 6)
            mul[6 + i][j] = 6 + ((i - j) % 6)
            mul[6 + i][6 + j] = (i - j + 3) % 6
    inv = [0] * n
    for i in range(6):
        inv[i] = (-i) % 6
        inv[6 + i] = 6 + ((i + 3) % 6)
    return mul, inv, n


def chein_loop(mul, inv, n):
    """Chein M(G,2) on G disjoint Gu.

    (g)(h)=gh
    (g)(hu)=(hg)u
    (gu)(h)=(g h^{-1})u
    (gu)(hu)=h^{-1} g
    """
    N = 2 * n
    table = [[0] * N for _ in range(N)]
    for a in range(n):
        for b in range(n):
            table[a][b] = mul[a][b]
            table[a][b + n] = mul[b][a] + n
            table[a + n][b] = mul[a][inv[b]] + n
            table[a + n][b + n] = mul[inv[b]][a]
    return table


def loop_identity_ok(table):
    n = len(table)
    # identity 0
    for a in range(n):
        if table[0][a] != a or table[a][0] != a:
            return False
    # left and right multiplications bijective
    for a in range(n):
        if len(set(table[a][b] for b in range(n))) != n:
            return False
        if len(set(table[b][a] for b in range(n))) != n:
            return False
    return True


def is_moufang(table):
    n = len(table)
    for x, y, z in itertools.product(range(n), repeat=3):
        # ((x y) x) z == x (y (x z))
        left = table[table[table[x][y]][x]][z]
        right = table[x][table[y][table[x][z]]]
        if left != right:
            return False
        # ((x y) z) y == x ((y z) y)
        left = table[table[table[x][y]][z]][y]
        right = table[x][table[table[y][z]][y]]
        if left != right:
            return False
        # (x y)(z x) == (x (y z)) x
        left = table[table[x][y]][table[z][x]]
        right = table[table[x][table[y][z]]][x]
        if left != right:
            return False
    return True


def loop_algebra_associator(table):
    n = len(table)
    # columns in Z^n : e_{(ab)c} - e_{a(bc)}
    cols = []
    nonzero = 0
    for a, b, c in itertools.product(range(n), repeat=3):
        left = table[table[a][b]][c]
        right = table[a][table[b][c]]
        if left == right:
            continue
        col = [0] * n
        col[left] += 1
        col[right] -= 1
        cols.append(col)
        nonzero += 1
    factors = snf_of_vectors(n, cols)
    # nucleus: a such that all associators with first/middle/last slot a vanish
    left_nuc = []
    mid_nuc = []
    right_nuc = []
    for a in range(n):
        ok_l = ok_m = ok_r = True
        for b, c in itertools.product(range(n), repeat=2):
            if table[table[a][b]][c] != table[a][table[b][c]]:
                ok_l = False
            if table[table[b][a]][c] != table[b][table[a][c]]:
                ok_m = False
            if table[table[b][c]][a] != table[b][table[c][a]]:
                ok_r = False
            if not (ok_l or ok_m or ok_r):
                break
        if ok_l:
            left_nuc.append(a)
        if ok_m:
            mid_nuc.append(a)
        if ok_r:
            right_nuc.append(a)
    nucleus = sorted(set(left_nuc) & set(mid_nuc) & set(right_nuc))
    return {
        "order": n,
        "nonzero_assoc_triples": nonzero,
        "snf": factors,
        "rank": len(factors),
        "ker": n ** 3 - len(factors),
        "torsion": torsion_part(factors),
        "nucleus": nucleus,
        "left_nucleus": left_nuc,
        "mid_nucleus": mid_nuc,
        "right_nucleus": right_nuc,
    }


def group_associator_must_vanish(mul):
    n = len(mul)
    for a, b, c in itertools.product(range(n), repeat=3):
        if mul[mul[a][b]][c] != mul[a][mul[b][c]]:
            return False
    return True


def world3_loops():
    lines = []

    def emit(s):
        lines.append(s)

    emit("MOUFANG_CHEIN_LOOPS")
    s3_perms = sn_elements(3)
    s3_mul, s3_inv, s3_n = group_from_perms(s3_perms)
    require(s3_n == 6, "S3 order")
    require(group_associator_must_vanish(s3_mul), "S3 associative")

    a4_perms = [p for p in sn_elements(4) if perm_sign(p) == 0]
    a4_mul, a4_inv, a4_n = group_from_perms(a4_perms)
    require(a4_n == 12, "A4 order")
    require(group_associator_must_vanish(a4_mul), "A4 associative")

    q_mul, q_inv, q_n = quaternion_group()
    require(q_n == 8, "Q8 order")
    require(group_associator_must_vanish(q_mul), "Q8 associative")

    d4_mul, d4_inv, d4_n = dihedral_group(4)  # order 8
    require(d4_n == 8, "|Dih4|=8")
    require(group_associator_must_vanish(d4_mul), "Dih4 associative")

    d6_mul, d6_inv, d6_n = dihedral_group(6)  # order 12
    require(d6_n == 12, "|Dih6|=12")
    require(group_associator_must_vanish(d6_mul), "Dih6 associative")

    dic_mul, dic_inv, dic_n = dicyclic_order12()
    require(dic_n == 12, "Dic3 order")
    require(group_associator_must_vanish(dic_mul), "Dic3 associative")

    catalog = [
        ("M(S3)", s3_mul, s3_inv, s3_n),
        ("M(Q8)", q_mul, q_inv, q_n),
        ("M(Dih4)", d4_mul, d4_inv, d4_n),
        ("M(A4)", a4_mul, a4_inv, a4_n),
        ("M(Dih6)", d6_mul, d6_inv, d6_n),
        ("M(Dic3)", dic_mul, dic_inv, dic_n),
    ]
    records = []
    for name, mul, inv, n in catalog:
        table = chein_loop(mul, inv, n)
        require(loop_identity_ok(table), name + " not a loop")
        require(is_moufang(table), name + " failed Moufang identities")
        # Non-associative because the source group is nonabelian: explicit witness search.
        witness = None
        N = len(table)
        for a, b, c in itertools.product(range(N), repeat=3):
            if table[table[a][b]][c] != table[a][table[b][c]]:
                witness = (a, b, c)
                break
        require(witness is not None, name + " unexpectedly associative")
        info = loop_algebra_associator(table)
        info["name"] = name
        info["witness"] = witness
        info["group_order"] = n
        records.append(info)
        emit(
            "%s |L|=%d nonzero_assoc=%d SNF=%s rank=%d ker=%d torsion=%s nucleus_size=%d nucleus=%s witness_triple=%s"
            % (
                name,
                info["order"],
                info["nonzero_assoc_triples"],
                info["snf"],
                info["rank"],
                info["ker"],
                info["torsion"],
                len(info["nucleus"]),
                info["nucleus"],
                list(witness),
            )
        )
    emit("")
    return {"lines": lines, "records": records}


# ---------------------------------------------------------------------------
# Report
# ---------------------------------------------------------------------------

def sha256_text(s):
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


def build_dossier(w1, w2, w3, loops):
    parts = []
    a = parts.append
    a("# ANOMALY DOSSIER — Phase-0 Wave-6E")
    a("")
    a("Miner: `motive-rigidity-miner`. Exact integer arithmetic only (`int`, `fractions.Fraction`).")
    a("Range locked by the brief: primes `p in {2,3,5,7}`, levels `k in {1,2,3,4}`, hypergraphs on `n=5..12`.")
    a("Anti-N0 posture: smooth Hensel counts are controls; the claims are the carry-shift numerators, the singular branch death at `p=3`, exterior-rigidity torsion invisible to `∂2` and to the 2-skeleton, and Cayley–Dickson / Chein operator SNF.")
    a("")
    a("## World 1 — Singular lifting and carry coupling")
    a("")
    a("### Theorem A (self-carry power defect)")
    a("")
    a("For an integer `e in {2,3,4}`, a prime `p`, and `k ≥ 1`, write")
    a("")
    a("```")
    a("N_e(p^k) = #{ x mod p^k : x^e ≡ floor((x mod p)^e / p)  (mod p^k) }.")
    a("```")
    a("")
    a("Let `C_e(p) = #{ a = 1..p-1 : a^e ≡ floor(a^e / p) (mod p) }` and let `ν_e(p^k) = p^{k - ceil(k/e)}` be the nilpotent count `#{x : x^e ≡ 0 mod p^k}`.")
    a("")
    a("- If `e ≠ 3` or `p ≠ 3`, then `N_e(p^k) = ν_e(p^k) + C_e(p)` for every `k ≥ 1`. The defect `N_e(p^k) - ν_e(p^k)` is independent of `k`.")
    a("- **Singular wall.** If `e = 3` and `p = 3`, the constant-defect law fails. Exhaustively: `N_3(3^1) = 2`, and for every `k ≥ 2`, `N_3(3^k) = ν_3(3^k)`. The residue `x ≡ 2 (mod 3)` is a root modulo `3` and has **zero** lifts to every `3^k` with `k ≥ 2`. The residue `x ≡ 1 (mod 3)` is never a root. Only the nilpotent class `x ≡ 0` survives.")
    a("")
    a("The `p=3` death is the expansion `(2+3t)^3 - 2 = 6 + 36 t + 54 t^2 + 27 t^3`, which is `2 mod 3` after dividing out one factor of `3`, hence not `0 mod 9`. Classical smooth Hensel does not see this class: the derivative of `X^3 - q` is identically `0` modulo `3`.")
    a("")
    a("Certified nonzero carry classes `C_e(p)`:")
    a("")
    a("| e | p | C_e(p) | residue classes |")
    a("|---|---|--------|-----------------|")
    for e, p, c, wit in w1["seen"]:
        a("| %d | %d | %d | %s |" % (e, p, c, list(wit)))
    a("")
    a("### Theorem B (cusp-shift generating function)")
    a("")
    a("Define the carry shift `β_p(x,y) = 1 + floor(((x mod p)(y mod p))/p)` and")
    a("")
    a("```")
    a("N†(p^k) = #{ (x,y) mod p^k : y^2 - x^3 ≡ p · β_p(x,y)  (mod p^k) }.")
    a("```")
    a("")
    a("For every prime `p` and every `k ≥ 1`,")
    a("")
    a("```")
    a("N†(p^1) = p,    N†(p^k) = (p-1) p^{k-1}  for k ≥ 2.")
    a("```")
    a("")
    a("Equivalently the ordinary generating function is the rational function")
    a("")
    a("```")
    a("sum_{k≥1} N†(p^k) T^k  =  p T (1 - T) / (1 - p T).")
    a("```")
    a("")
    a("The numerator factor `(1-T)` is the singular-fiber obstruction: the cusp point `(0,0)` is a root modulo `p`, and it has **no** lift to `Z/p^2 Z`. Indeed if `p` divides both `x` and `y`, then `y^2 - x^3` is `0 mod p^2` while the right-hand side is `p β_p(0,0) = p`, and `p ≢ 0 (mod p^2)`. Every nonzero `F_p`-point of `y^2 = x^3` is smooth for every prime (gradient `(-3t^4, 2 t^3)` at `(t^2, t^3)` vanishes only at `t=0`), and each contributes exactly `p^{k-1}` lifts. There are `p-1` such points.")
    a("")
    a("Enumerated check (`sing_fiber` = solutions inside the class `x ≡ y ≡ 0 mod p`):")
    a("")
    a("| p | k | N† | singular fiber | pure cusp N | pure singular fiber |")
    a("|---|---|----|----------------|-------------|----------------------|")
    pure_map = {(p, k): (n, s) for p, k, n, s in w1["pure_cusp"]}
    for p, k, n, sing in w1["cusp"]:
        pn, ps = pure_map[(p, k)]
        a("| %d | %d | %d | %d | %d | %d |" % (p, k, n, sing, pn, ps))
    a("")
    a("The pure cusp (control, not a claim) keeps a positive singular fiber at every `k`. The carry shift deletes that fiber for all `k ≥ 2` and leaves the normalized count `N† / p^{k-1} = p-1` constant. Stabilization threshold: `k* = 2`.")
    a("")
    a("### Theorem C (tacnode-shift, with a hard wall at `p=2`)")
    a("")
    a("```")
    a("N‡(p^k) = #{ (x,y) mod p^k : y^2 - x^4 ≡ p · β_p(x,y) (mod p^k) }.")
    a("```")
    a("")
    a("- If `p` is odd and `k = 1`, then `N‡ = 2p - 1`. If `p` is odd and `k ≥ 2`, then `N‡ = 2(p-1) p^{k-1}`.")
    a("- Generating function for odd `p`: `((2p-1) T - p T^2) / (1 - p T)`.")
    a("- **Wall at `p = 2`.** `N‡(2^1) = 2` and `N‡(2^k) = 0` for every `k ≥ 2`. Squares modulo `4` are `0` or `1`, so `y^2 - x^4 ≢ 2 (mod 4)`, while the carry shift is exactly `2`. The odd-`p` numerator is false at `p=2`.")
    a("")
    a("The derivative of `y^2 - x^4` is identically `0` modulo `2`, so there is no smooth Hensel limb at `p=2` at all: the whole fiber dies.")
    a("")
    a("| p | k | N‡ | singular fiber |")
    a("|---|---|----|----------------|")
    for p, k, n, sing in w1["tacnode"]:
        a("| %d | %d | %d | %d |" % (p, k, n, sing))
    a("")
    a("### Exploratory counts (not promoted to theorems)")
    a("")
    a("Digit-sum cusp `y^2 - x^3 ≡ p s_p(x)`. Ratio `N / p^{k-1}` as an exact rational:")
    a("")
    a("| p | k | N | singular fiber | N / p^{k-1} |")
    a("|---|---|---|----------------|--------------|")
    for p, k, n, sing, ratio in w1["digit"]:
        a("| %d | %d | %d | %d | %s |" % (p, k, n, sing, ratio))
    a("")
    a("Add-carry cusp `y^2 - x^3 ≡ add_carry_mass(x,y)`, mass = sum of addition carries:")
    a("")
    a("| p | k | N | singular fiber |")
    a("|---|---|---|----------------|")
    for p, k, n, sing in w1["add_carry"]:
        a("| %d | %d | %d | %d |" % (p, k, n, sing))
    a("")
    a("Node shift `y^2 - x^2(x+1) ≡ p β_p(x,y)`:")
    a("")
    a("| p | k | N | singular fiber |")
    a("|---|---|---|----------------|")
    for p, k, n, sing in w1["node"]:
        a("| %d | %d | %d | %d |" % (p, k, n, sing))
    a("")
    a("## World 2 — Exterior-power rigidity versus the 2-skeleton")
    a("")
    a("Frameworks sit on the moment curve, so every triple has nonzero twice-area `(j-i)(k-i)(k-j)` in 2D. The area matrix is the Jacobian of those areas. The cross matrix is the Jacobian of the 3D parallelogram `(P_j-P_i) × (P_k-P_i)`. Neither matrix is a simplicial boundary, and neither is a graph Laplacian.")
    a("")
    a("Calibration: the 6-vertex triangulation of `RP^2` (10 faces, 15 edges, `χ=1`, every edge degree 2) has simplicial `∂2` torsion exactly `[2]`. That torsion is the classical control and is **not** claimed as a discovery.")
    a("")
    rp = w2["rp"]
    a("RP^2 control: homology torsion `%s`, area torsion `%s`, bar torsion `%s`, cross torsion `%s`."
      % (rp["boundary"]["torsion"], rp["area"]["torsion"], rp["bar"]["torsion"], rp["cross"]["torsion"]))
    a("")
    a("### Named complexes")
    a("")
    a("| name | n | m | area torsion | area rank | bar torsion | ∂2 torsion | cross torsion | invisible area | invisible cross |")
    a("|------|---|---|--------------|-----------|-------------|------------|---------------|----------------|-----------------|")
    for rec in w2["named"]:
        ct = rec["cross"]["torsion"] if rec["cross"] else "skipped"
        a(
            "| %s | %d | %d | %s | %d | %s | %s | %s | %d | %d |"
            % (
                rec["name"],
                rec["n"],
                rec["m"],
                rec["area"]["torsion"],
                rec["area"]["rank"],
                rec["bar"]["torsion"],
                rec["boundary"]["torsion"],
                ct,
                int(rec["invisible_area"]),
                int(rec["invisible_cross"]),
            )
        )
    a("")
    a("Full area invariant factors of the cyclic ribbons:")
    a("")
    a("| n | area SNF | ∂2 SNF | bar SNF | cross SNF |")
    a("|---|----------|--------|---------|-----------|")
    for n in range(5, 13):
        rec = next(r for r in w2["named"] if r["name"] == "ribbon_%d" % n)
        a(
            "| %d | %s | %s | %s | %s |"
            % (
                n,
                rec["area"]["factors"],
                rec["boundary"]["factors"],
                rec["bar"]["factors"],
                rec["cross"]["factors"] if rec["cross"] else None,
            )
        )
    a("")
    a("### Minimal witnesses from the exhaustive search")
    a("")
    if not w2["witnesses"]:
        a("No area-torsion witness invisible to both `∂2` and the bar matrix was found on all `3`-hypergraphs of order `5`, nor on hypergraphs of order `6` with at most `4` edges.")
    else:
        a("| name | n | triples | area SNF | bar SNF | ∂2 SNF |")
        a("|------|---|---------|----------|---------|--------|")
        for rec in w2["witnesses"]:
            a(
                "| %s | %d | %s | %s | %s | %s |"
                % (
                    rec["name"],
                    rec["n"],
                    list(rec["triples"]),
                    rec["area"]["factors"],
                    rec["bar"]["factors"],
                    rec["boundary"]["factors"],
                )
            )
    a("")
    a("An obstruction is called **invisible** when the area (or cross) invariant factors that exceed `1` are not equal to the `∂2` torsion list and not equal to the bar-rigidity torsion list. `RP^2` itself fails invisibility whenever its area torsion collapses to the same `[2]` as its homology; the dossier records the actual lists so the comparison is checkable.")
    a("")
    a("## World 3 — Non-associative operator spectra")
    a("")
    a("Cayley–Dickson doubling over `Z`, conjugation the standard CD involution. Basis products of imaginary units square to `-1` at every level `dim ∈ {2,4,8,16}` (certified).")
    a("")
    a("### Theorem D (CD tower SNF wall)")
    a("")
    a("Let `α` be the associator map `e_i ⊗ e_j ⊗ e_k ↦ (e_i e_j)e_k - e_i(e_j e_k)`, an integer map `Z^{d^3} → Z^d`. Let `Alt` be its restriction to pairs `(e_i, e_i, e_j)`, and let `μ` be the Moufang defect `((xy)x)z - x(y(xz))`.")
    a("")
    a("| dim | assoc SNF | alt SNF | commutator SNF | Moufang SNF | odd associators | alt nonzero | Moufang nonzero | assoc rank | assoc ker dim |")
    a("|-----|-----------|---------|----------------|-------------|-----------------|-------------|-----------------|------------|---------------|")
    for rec in w3["levels"]:
        a(
            "| %d | %s | %s | %s | %s | %d | %d | %d | %d | %d |"
            % (
                rec["dim"],
                rec["assoc_snf"],
                rec["alt_snf"],
                rec["comm_snf"],
                rec["moufang_snf"],
                rec["odd_assoc"],
                rec["alt_nonzero"],
                rec["moufang_nonzero"],
                rec["assoc_rank"],
                rec["assoc_ker"],
            )
        )
    a("")
    a("Norm-multiplicativity on a fixed 30-element sample of coefficient vectors in `{-2,-1,0,1,2}^16`, truncated to each level, is a control: it holds for `dim ≤ 8` and fails for `dim = 16` (first witness printed in the lab stdout). The zero-divisor **count** is not the claim.")
    a("")
    a("### Octonion imaginary subset lattice")
    a("")
    a("Associative imaginary triples (associator identically zero): `%s`."
      % [list(t) for t in w3["associative_triples"]])
    a("")
    a("Non-associative 3-subsets of `{e1..e7}`, with the SNF of the associator they span:")
    a("")
    for subset, factors in w3["nonassociative_triples"]:
        a("- `%s` → `%s`" % (list(subset), factors))
    a("")
    a("### Sedenion weight-2 multiplication operators")
    a("")
    a("Elements `s e_i + t e_j`, `i<j`, `s,t ∈ {±1}`. Left-multiplication SNF histogram (tuple → count):")
    a("")
    for key, val in sorted(w3["type_count"].items()):
        a("- `%s` : %d" % (list(key), val))
    a("")
    a("Kernel-dimension histogram (nullity of `L_a`): `%s`." % sorted(w3["kernel_hist"].items()))
    a("")
    a("Left/right SNF mismatches: `%d`." % w3["lr_mismatch"])
    a("")
    a("Zero-divisor SNF types only (rank < 16):")
    a("")
    if w3["zero_div_types"]:
        for key, val in sorted(w3["zero_div_types"].items()):
            a("- `%s` : %d" % (list(key), val))
    else:
        a("- none at weight 2")
    a("")
    aw = w3["alt_witness"]
    a("First sedenion alternator witness: `[e_%d, e_%d, e_%d] = %s`." % (aw[0], aw[0], aw[1], list(aw[2])))
    a("")
    a("### Chein–Moufang loop algebras")
    a("")
    a("For each nonabelian group below, the Chein double `M(G,2)` was checked to be a loop and to satisfy all three Moufang identities on every triple. The group itself is associative (control). The loop-algebra associator is the map `e_a ⊗ e_b ⊗ e_c ↦ e_{(ab)c} - e_{a(bc)}`.")
    a("")
    a("| loop | |L| | nonzero assoc triples | SNF | rank | ker dim | torsion | |nucleus| | witness (a,b,c) |")
    a("|------|-----|-----------------------|-----|------|---------|---------|-----------|------------------|")
    for info in loops["records"]:
        a(
            "| %s | %d | %d | %s | %d | %d | %s | %d | %s |"
            % (
                info["name"],
                info["order"],
                info["nonzero_assoc_triples"],
                info["snf"],
                info["rank"],
                info["ker"],
                info["torsion"],
                len(info["nucleus"]),
                list(info["witness"]),
            )
        )
    a("")
    a("## What would falsify the certified claims")
    a("")
    a("- Theorem A: any prime `p` and level `k` with `N_e(p^k)` different from the stated formula, or a lift of `x ≡ 2 (mod 3)` to the self-carry cube modulo `9`.")
    a("- Theorem B: any prime and any `k ≥ 2` with `N†(p^k) ≠ (p-1) p^{k-1}`, or a solution of the cusp-shift equation in the class `(0,0)` modulo `p^2`.")
    a("- Theorem C: any odd prime with `N‡` off the stated formula, or any solution of the tacnode-shift equation modulo `4`.")
    a("- World 2 calibration: an independent `∂2` SNF of the listed `RP^2` triangulation whose torsion is not `[2]`.")
    a("- World 3: any basis associator, alternator, commutator, or Moufang defect whose SNF differs from the table, or a Chein table that fails a Moufang identity.")
    a("")
    a("## Reproducibility")
    a("")
    a("Run `python -I -B motive_rigidity_lab.py`. The same stdout is required under `-I -O -B` and under `-I -B -W error`.")
    text = "\n".join(parts) + "\n"
    return text


def main():
    snf_line = selftest_snf()
    w1 = world1()
    w2 = world2()
    w3 = cd_tower_report()
    loops = world3_loops()
    dossier = build_dossier(w1, w2, w3, loops)
    # Write the dossier beside this script, regardless of cwd.
    import os

    here = os.path.dirname(os.path.abspath(__file__))
    dossier_path = os.path.join(here, "ANOMALY_DOSSIER_WAVE6E.md")
    with open(dossier_path, "w", encoding="utf-8") as fh:
        fh.write(dossier)
    chunks = [snf_line, ""]
    chunks.extend(w1["lines"])
    chunks.extend(w2["lines"])
    chunks.extend(w3["lines"])
    chunks.extend(loops["lines"])
    # Theorem fingerprint covers the dossier body (the certified statements).
    chunks.append("DOSSIER_SHA256 %s" % sha256_text(dossier))
    chunks.append("DOSSIER_BYTES %d" % len(dossier.encode("utf-8")))
    sys.stdout.write("\n".join(chunks) + "\n")


if __name__ == "__main__":
    main()
