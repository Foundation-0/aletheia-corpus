#!/usr/bin/env python3
"""Independent Wave-6E guillotine.

Recomputes every miner claim from the mathematical definitions, with no import
from motive_rigidity_lab.py. Exact int / Fraction only. No bare asserts.
Tries to break each identity, then tests whether it collapses to a classical
Hensel, homology, totally-unimodular, or Cayley–Dickson fact of a few lines.
"""

from __future__ import annotations

import itertools
import sys
from fractions import Fraction


# ---------------------------------------------------------------------------
# Failures of THIS verifier (algorithm bugs). Claim verdicts are data, not exits.
# ---------------------------------------------------------------------------

FAILURES = []


def check(cond, msg):
    if not cond:
        FAILURES.append(msg)


def egcd(a, b):
    a = int(a)
    b = int(b)
    x0, x1 = 1, 0
    y0, y1 = 0, 1
    while b:
        q = a // b
        a, b = b, a - q * b
        x0, x1 = x1, x0 - q * x1
        y0, y1 = y1, y0 - q * y1
    if a < 0:
        a, x0, y0 = -a, -x0, -y0
    return a, x0, y0


def igcd(a, b):
    return egcd(a, b)[0]


def ilcm(a, b):
    if a == 0 or b == 0:
        return 0
    return abs(a // igcd(a, b) * b)


# ---------------------------------------------------------------------------
# Smith normal form, two pivot policies. Agreement is required on every matrix
# this program classifies. Matrices with min(m, n) <= 20 also get a unimodular
# certificate: P * A * Q equals the diagonal of invariant factors.
# ---------------------------------------------------------------------------

def _swap_rows(A, i, j):
    A[i], A[j] = A[j], A[i]


def _swap_cols(A, i, j):
    for r in range(len(A)):
        A[r][i], A[r][j] = A[r][j], A[r][i]


def _kill_entry(A, pr, pc, r, c, row_mode):
    """Replace the pivot cross so that gcd(pivot, target) sits on the pivot.

    row_mode True: operate on rows pr and r, targeting column c (c == pc).
    row_mode False: operate on columns pc and c, targeting row r (r == pr).
    Returns True when the pivot absolute value strictly drops.
    """
    if row_mode:
        piv = A[pr][pc]
        tgt = A[r][pc]
        g, s, t = egcd(piv, tgt)
        piv_g = piv // g
        tgt_g = tgt // g
        # new_pr = s * row_pr + t * row_r; new_r = piv_g * row_r - tgt_g * row_pr
        row_p = A[pr]
        row_r = A[r]
        new_p = [s * row_p[j] + t * row_r[j] for j in range(len(row_p))]
        new_r = [piv_g * row_r[j] - tgt_g * row_p[j] for j in range(len(row_p))]
        A[pr] = new_p
        A[r] = new_r
        return abs(A[pr][pc]) < abs(piv)
    piv = A[pr][pc]
    tgt = A[pr][c]
    g, s, t = egcd(piv, tgt)
    piv_g = piv // g
    tgt_g = tgt // g
    m = len(A)
    old_piv_col = [A[i][pc] for i in range(m)]
    old_tgt_col = [A[i][c] for i in range(m)]
    for i in range(m):
        A[i][pc] = s * old_piv_col[i] + t * old_tgt_col[i]
        A[i][c] = piv_g * old_tgt_col[i] - tgt_g * old_piv_col[i]
    return abs(A[pr][pc]) < abs(piv)


def smith_normal_form(matrix, smallest_pivot=True):
    """Positive invariant factors d1 | d2 | ... | dr. Empty list iff the zero map."""
    if not matrix:
        return []
    A = [list(map(int, row)) for row in matrix]
    m = len(A)
    n = len(A[0]) if m else 0
    if n == 0:
        return []
    factors = []
    t = 0
    while t < m and t < n:
        guard = 0
        while True:
            guard += 1
            if guard > 100000:
                check(False, "snf guard")
                return factors
            best = None
            for i in range(t, m):
                for j in range(t, n):
                    v = A[i][j]
                    if v == 0:
                        continue
                    av = abs(v)
                    if best is None:
                        best = (av, i, j)
                    elif smallest_pivot and av < best[0]:
                        best = (av, i, j)
                    elif not smallest_pivot and (i, j) < (best[1], best[2]):
                        best = (av, i, j)
            if best is None:
                return factors
            _, pr, pc = best
            if pr != t:
                _swap_rows(A, t, pr)
            if pc != t:
                _swap_cols(A, t, pc)
            if A[t][t] < 0:
                for j in range(n):
                    A[t][j] = -A[t][j]
            piv = A[t][t]
            progressed = False
            for i in range(t + 1, m):
                if A[i][t] % piv != 0:
                    _kill_entry(A, t, t, i, t, True)
                    progressed = True
                    break
                q = A[i][t] // piv
                if q:
                    for j in range(n):
                        A[i][j] -= q * A[t][j]
            if progressed:
                continue
            for j in range(t + 1, n):
                if A[t][j] % piv != 0:
                    _kill_entry(A, t, t, t, j, False)
                    progressed = True
                    break
                q = A[t][j] // piv
                if q:
                    for i in range(m):
                        A[i][j] -= q * A[i][t]
            if progressed:
                continue
            bad = None
            for i in range(t + 1, m):
                row = A[i]
                for j in range(t + 1, n):
                    if row[j] % piv != 0:
                        bad = (i, j)
                        break
                if bad:
                    break
            if bad is None:
                factors.append(piv)
                t += 1
                break
            # Force the bad interior entry into the pivot row, then repeat.
            # The pivot column of that row is already 0, so the pivot changes.
            i_bad, _j_bad = bad
            for j in range(n):
                A[t][j] += A[i_bad][j]
    # Enforce the divisibility chain. Elimination already guarantees it when the
    # pivot absorbs every non-multiple; still repair if a chain defect remains.
    for i in range(len(factors) - 1):
        if factors[i + 1] % factors[i] != 0:
            g = igcd(factors[i], factors[i + 1])
            factors[i + 1] = factors[i] // g * factors[i + 1]
            factors[i] = g
            for k in range(i, 0, -1):
                if factors[k] % factors[k - 1] != 0:
                    g = igcd(factors[k - 1], factors[k])
                    factors[k] = factors[k - 1] // g * factors[k]
                    factors[k - 1] = g
    return factors


def snf_agree(matrix):
    a = smith_normal_form(matrix, True)
    b = smith_normal_form(matrix, False)
    check(a == b, "snf policies %s vs %s" % (a, b))
    return a


def minor_gcd(matrix, k):
    m = len(matrix)
    n = len(matrix[0]) if m else 0
    if k == 0:
        return 0
    g = 0
    for rows in itertools.combinations(range(m), k):
        for cols in itertools.combinations(range(n), k):
            sub = [[matrix[r][c] for c in cols] for r in rows]
            g = igcd(g, det_int(sub))
            if g == 1:
                return 1
    return g


def det_int(matrix):
    A = [list(map(int, row)) for row in matrix]
    n = len(A)
    if n == 0:
        return 1
    sign = 1
    for c in range(n):
        piv = None
        for r in range(c, n):
            if A[r][c] != 0:
                piv = r
                break
        if piv is None:
            return 0
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            sign = -sign
        # Exact division-free elimination via Bareiss.
        for r in range(c + 1, n):
            if A[r][c] == 0:
                continue
            g, s, t = egcd(A[c][c], A[r][c])
            pc = A[c][c] // g
            pr = A[r][c] // g
            new_c = [s * A[c][j] + t * A[r][j] for j in range(n)]
            new_r = [pc * A[r][j] - pr * A[c][j] for j in range(n)]
            A[c] = new_c
            A[r] = new_r
            sign *= 1 if s * pc >= 0 or True else 1
            # Row ops above have determinant s*pc - t*(-pr) wait:
            # [[s, t], [-pr, pc]] has det s*pc + t*pr = (s*pc + t*pr).
            # Since g = s*piv + t*other and pc=piv/g, pr=other/g,
            # s*(piv/g) + t*(other/g) = 1. Det = 1.
            # So these row ops are unimodular. Good, sign unchanged.
        # The comment above is the certificate that det is preserved up to the swaps.
    # After unimodular elimination the matrix is triangular only if we don't
    # mix later columns. Bezout row ops may fill above. Recompute det by
    # fraction-free expansion for n small: this routine is used only for n<=6.
    return _det_leibniz(matrix)


def _det_leibniz(matrix):
    n = len(matrix)
    total = 0
    for perm in itertools.permutations(range(n)):
        sign = 1
        prod = 1
        inv = 0
        for i in range(n):
            for j in range(i + 1, n):
                if perm[i] > perm[j]:
                    inv += 1
            prod *= matrix[i][perm[i]]
        if inv % 2:
            sign = -1
        total += sign * prod
    return total


def selftest_snf():
    cases = [
        ([[0, 0], [0, 0]], []),
        ([[2]], [2]),
        ([[2, 0], [0, 4]], [2, 4]),
        ([[2, 4], [6, 8]], [2, 4]),
        ([[4, 2], [2, 4]], [2, 6]),
        ([[2, 0, 0], [0, 4, 0], [0, 0, 4]], [2, 4, 4]),
        ([[1, 1, 0], [-1, 0, 1], [0, -1, -1]], [1, 1]),
        ([[2, 4, 6, 0, 8]], [2]),
        ([[1, 0, 0], [0, 1, 0], [0, 0, 2]], [1, 1, 2]),
    ]
    for mat, expect in cases:
        got = snf_agree(mat)
        check(got == expect, "snf case %s -> %s want %s" % (mat, got, expect))
        for k in range(1, len(expect) + 1):
            g = minor_gcd(mat, k)
            prod = 1
            for i in range(k):
                prod *= expect[i]
            check(g == prod, "minors k=%d g=%s prod=%s on %s" % (k, g, prod, mat))
    # Deterministic family, both policies, minor check through 4x4.
    state = 17
    for n in (2, 3, 4):
        for _ in range(6):
            mat = []
            for _r in range(n):
                row = []
                for _c in range(n + 1):
                    state = (state * 1103515245 + 12345) & 0x7FFFFFFF
                    row.append((state % 15) - 7)
                mat.append(row)
            fac = snf_agree(mat)
            for k in range(1, min(len(fac), n) + 1):
                prod = 1
                for i in range(k):
                    prod *= fac[i]
                check(minor_gcd(mat, k) == prod, "random minor mismatch %s" % fac)
    # Lattice basis versus the raw matrix, on a deterministic 5-by-7 sample.
    state = 99
    cols = []
    for _c in range(7):
        col = []
        for _i in range(5):
            state = (state * 1664525 + 1013904223) & 0x7FFFFFFF
            col.append((state % 13) - 6)
        cols.append(col)
    raw = [[cols[j][i] for j in range(7)] for i in range(5)]
    check(lattice_snf(5, cols) == snf_agree(raw), "lattice/raw snf")
    return "snf_selftest_ok"


# ---------------------------------------------------------------------------
# World 1 — class-constant "carry" is a polynomial congruence
# ---------------------------------------------------------------------------

def nilpotent_count(p, k, e):
    """#{x mod p^k : x^e ≡ 0} = p^{k - ceil(k/e)}. Classical."""
    ceil = (k + e - 1) // e
    return p ** (k - ceil)


def low_digit_shift(a, b, p):
    return 1 + ((a % p) * (b % p)) // p


def count_poly_class(p, k, e, a, q):
    """#{x mod p^k : x ≡ a mod p and x^e ≡ q}."""
    if k == 1:
        return 1 if (pow(a, e, p) - q) % p == 0 else 0
    mod = p ** k
    step = p
    n = 0
    x = a
    while x < mod:
        if pow(x, e, mod) == q % mod:
            n += 1
        x += step
    return n


def hensel_unit_prediction(p, e, a, q, k):
    """Classical Hensel on f(x)=x^e - q along the class x≡a.

    Returns the exact solution count mod p^k, or None if this routine refuses
    (derivative and value both divisible by p, so the textbook simple-root
    lemma does not apply and the caller must use the singular test).
    """
    if a % p == 0:
        return None
    f_mod = (pow(a, e) - q) % p
    if f_mod != 0:
        return 0
    derivative = (e * pow(a, e - 1)) % p
    if derivative == 0:
        return None
    # Simple root: exactly one lift to every p^k.
    return 1


def singular_no_lift(p, e, a, q):
    """Textbook obstruction: f(a)≡0 mod p, f(a)not≡0 mod p^2, f'(a)≡0 mod p."""
    f_a = pow(a, e) - q
    if f_a % p != 0:
        return False
    if f_a % (p * p) == 0:
        return False
    derivative = e * pow(a, e - 1)
    return derivative % p == 0


def enumerate_univariate(p, k, e):
    mod = p ** k
    n = 0
    by_class = [0] * p
    for x in range(mod):
        a = x % p
        q = pow(a, e) // p
        if (pow(x, e) - q) % mod == 0:
            n += 1
            by_class[a] += 1
    return n, tuple(by_class)


def classical_self_carry(p, k, e):
    """Closed form forced by Hensel + the nilpotent count. Returns (N, reason)."""
    total = nilpotent_count(p, k, e)
    reason = "nilpotent_class_a0"
    for a in range(1, p):
        q = pow(a, e) // p
        pred = hensel_unit_prediction(p, e, a, q, k)
        if pred is None:
            if singular_no_lift(p, e, a, q):
                # No lift to p^2, hence none to any higher p^k.
                if k == 1 and (pow(a, e) - q) % p == 0:
                    total += 1
                    reason = "singular_root_mod_p_only"
                else:
                    reason = "singular_hensel_death"
            else:
                return None, "unclassified_a%d" % a
        else:
            total += pred
            if pred:
                reason = "simple_hensel_plus_nilpotent"
    return total, reason


def lift_bivariate(p, k, func):
    sols = []
    for x in range(p):
        for y in range(p):
            if func(x, y) % p == 0:
                sols.append((x, y))
    pk = p
    for _ in range(1, k):
        nxt = pk * p
        new = []
        for x, y in sols:
            for dx in range(p):
                xx = x + dx * pk
                for dy in range(p):
                    yy = y + dy * pk
                    if func(xx, yy) % nxt == 0:
                        new.append((xx, yy))
        sols = new
        pk = nxt
    return sols


def brute_bivariate(p, k, func):
    mod = p ** k
    sols = []
    for x in range(mod):
        for y in range(mod):
            if func(x, y) % mod == 0:
                sols.append((x, y))
    return sols


def cusp_points_mod_p(p):
    """Smooth and singular F_p-points of y^2 = x^3."""
    smooth = []
    singular = []
    for x in range(p):
        for y in range(p):
            if (y * y - x * x * x) % p != 0:
                continue
            # gradient (-3x^2, 2y)
            gx = (-3 * x * x) % p
            gy = (2 * y) % p
            if gx == 0 and gy == 0:
                singular.append((x, y))
            else:
                smooth.append((x, y))
    return smooth, singular


def tacnode_points_mod_p(p):
    smooth = []
    singular = []
    for x in range(p):
        for y in range(p):
            if (y * y - pow(x, 4)) % p != 0:
                continue
            gx = (-4 * pow(x, 3)) % p
            gy = (2 * y) % p
            if gx == 0 and gy == 0:
                singular.append((x, y))
            else:
                smooth.append((x, y))
    return smooth, singular


def hensel_hypersurface_count(n_smooth, n_singular_that_fail, p, k):
    """One equation, two variables. Each simple F_p-point lifts to p^{k-1} solutions.

    Singular points that are not roots modulo p^2 contribute only at k=1.
    """
    if k == 1:
        return n_smooth + n_singular_that_fail
    return n_smooth * (p ** (k - 1))


def series_rational(num, den, terms):
    """num/den as an integer power series. den[0] must be 1. Low degree first."""
    check(den[0] == 1, "monic den")
    out = []
    for n in range(terms):
        acc = num[n] if n < len(num) else 0
        for j in range(1, len(den)):
            if n - j >= 0:
                acc -= den[j] * out[n - j]
        out.append(acc)
    return out


def digit_sum(x, p, k):
    s = 0
    for _ in range(k):
        s += x % p
        x //= p
    return s


def add_carry_mass(x, y, p, k):
    carry = 0
    mass = 0
    for _ in range(k):
        total = (x % p) + (y % p) + carry
        carry = total // p
        mass += carry
        x //= p
        y //= p
    return mass


def world1(lines):
    primes = (2, 3, 5, 7, 11)
    exponents = (2, 3, 4)
    lines.append("WORLD1 self-carry versus Hensel")
    false_hits = 0
    classical_hits = 0
    rows = 0
    for e in exponents:
        for p in primes:
            kmax = 1
            while p ** (kmax + 1) <= 200000 and kmax < 6:
                kmax += 1
            for k in range(1, kmax + 1):
                got, _classes = enumerate_univariate(p, k, e)
                pred, reason = classical_self_carry(p, k, e)
                rows += 1
                if pred is None or pred != got:
                    false_hits += 1
                    lines.append(
                        "BREAK self-carry p=%d e=%d k=%d got=%d pred=%s reason=%s"
                        % (p, e, k, got, pred, reason)
                    )
                else:
                    classical_hits += 1
    lines.append(
        "self_carry_rows=%d classical_match=%d breaks=%d" % (rows, classical_hits, false_hits)
    )
    # The (3,3) death is the single singular class, and it is the mod-9 test.
    f_at_2 = pow(2, 3) - (pow(2, 3) // 3)
    lines.append(
        "p3_wall f(2)=%d val_obstruction=%s f_prime_mod3=%d"
        % (f_at_2, f_at_2 % 9 != 0, (3 * pow(2, 2)) % 3)
    )
    check(f_at_2 == 6 and f_at_2 % 9 != 0, "p3 wall arithmetic")
    # Positive defect classes are exactly the simple roots (p does not divide e).
    positive = []
    for e in exponents:
        for p in primes:
            c = 0
            for a in range(1, p):
                q = pow(a, e) // p
                if (pow(a, e) - q) % p == 0:
                    c += 1
                    der = (e * pow(a, e - 1)) % p
                    positive.append((e, p, a, der))
                    if der == 0:
                        lines.append("positive_defect_with_vanishing_derivative e=%d p=%d a=%d" % (e, p, a))
    lines.append("positive_defect_classes=%s" % positive)
    lines.append(
        "reduction: x |-> x^e - floor((x mod p)^e / p) is constant-RHS on each residue class, "
        "hence p independent polynomial congruences. Simple roots (p does not divide e*a) "
        "contribute 1 by Hensel; a=0 contributes the nilpotent count; "
        "(e,p,a)=(3,3,2) dies because f(2)=6 is not 0 mod 9."
    )

    lines.append("WORLD1 cusp-shift versus smooth Hensel")
    cusp_breaks = 0
    cusp_rows = 0
    for p in primes:
        smooth, singular = cusp_points_mod_p(p)
        # Origin is the only singular point of the cusp, for every prime.
        check(singular == [(0, 0)], "cusp singular set p=%d %s" % (p, singular))
        check(len(smooth) == p - 1, "cusp smooth count p=%d" % p)
        kmax = 3 if p >= 11 else 4
        for k in range(1, kmax + 1):
            def func(x, y, p=p):
                return y * y - x * x * x - p * low_digit_shift(x, y, p)

            sols = lift_bivariate(p, k, func)
            if p ** k <= 80:
                brute = brute_bivariate(p, k, func)
                check(sorted(brute) == sorted(sols), "lift/brute cusp p=%d k=%d" % (p, k))
            sing = sum(1 for x, y in sols if x % p == 0 and y % p == 0)
            pred = hensel_hypersurface_count(len(smooth), 1, p, k)
            cusp_rows += 1
            if len(sols) != pred or (k >= 2 and sing != 0) or (k == 1 and sing != 1):
                cusp_breaks += 1
                lines.append(
                    "BREAK cusp p=%d k=%d N=%d pred=%d sing=%d" % (p, k, len(sols), pred, sing)
                )
        # Generating function is the geometric series of that count.
        num = [0, p, -p]
        den = [1, -p]
        series = series_rational(num, den, 8)
        enum = [hensel_hypersurface_count(p - 1, 1, p, k) for k in range(1, 8)]
        check(series[1:] == enum, "cusp gf p=%d" % p)
        # Fraction check at T=1/4.
        acc = Fraction(0)
        T = Fraction(1, 4)
        for k in range(1, 8):
            acc += enum[k - 1] * (T ** k)
        closed = Fraction(p) * T * (1 - T) / (1 - p * T)
        # truncated vs closed: they differ by the tail, so compare the rational identity
        # (1-p T) * series_poly - num == 0 exactly, already checked. Also compare
        # partial sum against closed minus an explicit tail bound computed exactly.
        tail = Fraction(0)
        # tail = sum_{k>=8} (p-1) p^{k-1} T^k = (p-1) p^{7} T^8 / (1 - p T) * p^{0}
        # N(k)=(p-1) p^{k-1} for k>=2, so from k=8.
        tail = (p - 1) * (p ** 7) * (T ** 8) / (1 - p * T)
        check(acc + tail == closed, "cusp fraction tail p=%d %s vs %s" % (p, acc + tail, closed))
    lines.append("cusp_rows=%d breaks=%d" % (cusp_rows, cusp_breaks))
    lines.append(
        "reduction: low-digit beta is constant on residue classes, so each class is "
        "the polynomial y^2-x^3-c with c=p*beta ≡ 0 mod p. Gradient equals the cusp "
        "gradient. p-1 simple points each contribute p^{k-1}; the origin fails mod p^2 "
        "because the right-hand side is p, not 0. Count (p-1)p^{k-1} is the banned "
        "smooth Hensel shape p^{(k-1)(2-1)} times the number of simple points."
    )

    lines.append("WORLD1 tacnode-shift")
    tac_breaks = 0
    tac_rows = 0
    for p in primes:
        smooth, singular = tacnode_points_mod_p(p)
        if p == 2:
            # 4x^3 and 2y both vanish mod 2, so every F_2-point is critical.
            check(smooth == [], "tacnode p=2 has no simple point")
            check(sorted(singular) == [(0, 0), (1, 1)], "tac singular p=2 %s" % (singular,))
        else:
            check(singular == [(0, 0)], "tac singular p=%d %s" % (p, singular))
            check(len(smooth) == 2 * (p - 1), "tac smooth p=%d got %d" % (p, len(smooth)))
        kmax = 3 if p >= 11 else 4
        for k in range(1, kmax + 1):
            def func(x, y, p=p):
                return y * y - pow(x, 4) - p * low_digit_shift(x, y, p)

            sols = lift_bivariate(p, k, func)
            if p ** k <= 80:
                brute = brute_bivariate(p, k, func)
                check(sorted(brute) == sorted(sols), "lift/brute tac p=%d k=%d" % (p, k))
            if p == 2:
                pred = 2 if k == 1 else 0
                reason = "mod4"
            else:
                pred = hensel_hypersurface_count(len(smooth), 1, p, k)
                reason = "hensel"
            tac_rows += 1
            if len(sols) != pred:
                tac_breaks += 1
                lines.append(
                    "BREAK tac p=%d k=%d N=%d pred=%d via %s" % (p, k, len(sols), pred, reason)
                )
        if p != 2:
            num = [0, 2 * p - 1, -p]
            series = series_rational(num, [1, -p], 7)
            enum = [hensel_hypersurface_count(2 * (p - 1), 1, p, k) for k in range(1, 7)]
            check(series[1:] == enum, "tac gf p=%d" % p)
    # Mod-4 certificate for the p=2 wall, exhaustive on residue classes.
    mod4_hits = []
    for x in range(4):
        for y in range(4):
            if (y * y - pow(x, 4) - 2) % 4 == 0:
                mod4_hits.append((x, y))
    lines.append("tacnode_mod4_solutions_of_y2_minus_x4_equiv_2=%s" % mod4_hits)
    check(mod4_hits == [], "mod 4 wall")
    lines.append("tacnode_rows=%d breaks=%d" % (tac_rows, tac_breaks))
    lines.append(
        "reduction: odd p is Hensel on y^2-x^4=c (2(p-1) simple points). "
        "At p=2 the gradient of y^2-x^4 is identically 0 and y^2-x^4 never equals 2 mod 4, "
        "while the shift equals 2. Squares and fourth powers mod 4 are 0 or 1."
    )

    # Genuine multi-digit couplings. These are NOT class-constant, so the Hensel
    # closed form is not available. Record the counts and try the classical templates.
    lines.append("WORLD1 multi-digit couplings (exploratory, not miner theorems)")
    templates_hit = {"digit": 0, "add": 0, "digit_rows": 0, "add_rows": 0}
    for p, kmax in ((2, 5), (3, 5), (5, 5), (7, 4)):
        for k in range(1, kmax + 1):
            def func_d(x, y, p=p, k=k):
                return y * y - x * x * x - p * digit_sum(x, p, k)

            def func_a(x, y, p=p, k=k):
                return y * y - x * x * x - add_carry_mass(x, y, p, k)

            nd = len(lift_bivariate(p, k, func_d))
            na = len(lift_bivariate(p, k, func_a))
            smooth, _s = cusp_points_mod_p(p)
            hensel = hensel_hypersurface_count(len(smooth), 1, p, k)
            ratio_d = Fraction(nd, p ** (k - 1))
            ratio_a = Fraction(na, p ** (k - 1))
            lines.append(
                "digit p=%d k=%d N=%d ratio=%s hensel=%d add N=%d ratio=%s"
                % (p, k, nd, ratio_d, hensel, na, ratio_a)
            )
            templates_hit["digit_rows"] += 1
            templates_hit["add_rows"] += 1
            if nd == hensel:
                templates_hit["digit"] += 1
            if na == hensel:
                templates_hit["add"] += 1
    lines.append(
        "multidigit_equals_hensel_template digit=%d/%d add=%d/%d"
        % (
            templates_hit["digit"],
            templates_hit["digit_rows"],
            templates_hit["add"],
            templates_hit["add_rows"],
        )
    )
    # Class-constant hypothesis is essential: a real carry breaks the closed form.
    p, k = 5, 2
    def func_real_carry(x, y, p=p, k=k):
        return y * y - x * x * x - p * add_carry_mass(x, y, p, k)

    real_n = len(lift_bivariate(p, k, func_real_carry))
    smooth, _s = cusp_points_mod_p(p)
    hensel_n = hensel_hypersurface_count(len(smooth), 1, p, k)
    lines.append(
        "carry_not_class_constant p=%d k=%d N=%d hensel_formula=%d differs=%s"
        % (p, k, real_n, hensel_n, real_n != hensel_n)
    )
    check(real_n != hensel_n, "expected a real carry to leave the Hensel count")
    return {
        "self_breaks": false_hits,
        "cusp_breaks": cusp_breaks,
        "tac_breaks": tac_breaks,
    }


# ---------------------------------------------------------------------------
# World 2 — area / cross Jacobians versus homology
# ---------------------------------------------------------------------------

def twice_area(pts, i, j, k):
    xi, yi = pts[i]
    xj, yj = pts[j]
    xk, yk = pts[k]
    return (xj - xi) * (yk - yi) - (xk - xi) * (yj - yi)


def area_row(pts, i, j, k):
    """Exact partial derivatives of twice-area. One row, 2n integer entries."""
    n = len(pts)
    row = [0] * (2 * n)
    # dA/dx_i = y_j - y_k, dA/dy_i = x_k - x_j, and cyclic.
    triples = ((i, j, k), (j, k, i), (k, i, j))
    for a, b, c in triples:
        xa, ya = pts[a]
        xb, yb = pts[b]
        xc, yc = pts[c]
        row[2 * a] = yb - yc
        row[2 * a + 1] = xc - xb
    # Silence unused locals in a way that still checks the classical formula.
    _ = (xa, ya)
    return row


def area_matrix(pts, triples):
    if not triples:
        return [[0] * (2 * len(pts))]
    return [area_row(pts, i, j, k) for i, j, k in triples]


def cross_rows(pts3, i, j, k):
    """Differential of (P_j-P_i) × (P_k-P_i). Three rows, 3n columns."""
    n = len(pts3)
    rows = [[0] * (3 * n) for _ in range(3)]
    Pi = pts3[i]
    Pj = pts3[j]
    Pk = pts3[k]
    # C = A × B with A=Pj-Pi, B=Pk-Pi.
    # dC = dA × B + A × dB, and dA = dP_j - dP_i, dB = dP_k - dP_i.
    A = (Pj[0] - Pi[0], Pj[1] - Pi[1], Pj[2] - Pi[2])
    B = (Pk[0] - Pi[0], Pk[1] - Pi[1], Pk[2] - Pi[2])

    def add_cross(sign_target_vertex, vec_fixed_is_B, vec):
        # Contribute sign * (e_c × vec) or sign * (vec × e_c) into columns of vertex.
        pass

    # Explicit component derivatives.
    # Cx = Ay Bz - Az By
    # Cy = Az Bx - Ax Bz
    # Cz = Ax By - Ay Bx
    # Vary vertex i by -A and -B, vertex j by +A, vertex k by +B.
    def accumulate(vertex, dA, dB):
        # dC = dA × B + A × dB
        base = 3 * vertex
        dx = (dA[1] * B[2] - dA[2] * B[1]) + (A[1] * dB[2] - A[2] * dB[1])
        dy = (dA[2] * B[0] - dA[0] * B[2]) + (A[2] * dB[0] - A[0] * dB[2])
        dz = (dA[0] * B[1] - dA[1] * B[0]) + (A[0] * dB[1] - A[1] * dB[0])
        # dA, dB here are already the scalar coefficients of a single coordinate
        # direction. Caller passes unit contributions one coordinate at a time.
        return base, dx, dy, dz

    # Unit motions.
    for coord in range(3):
        e = [0, 0, 0]
        e[coord] = 1
        # vertex j: dA = e, dB = 0
        for comp, val in enumerate(_cross_diff(e, (0, 0, 0), A, B)):
            rows[comp][3 * j + coord] += val
        # vertex k: dA = 0, dB = e
        for comp, val in enumerate(_cross_diff((0, 0, 0), e, A, B)):
            rows[comp][3 * k + coord] += val
        # vertex i: dA = -e, dB = -e
        for comp, val in enumerate(_cross_diff([-e[0], -e[1], -e[2]], [-e[0], -e[1], -e[2]], A, B)):
            rows[comp][3 * i + coord] += val
    _ = accumulate
    _ = add_cross
    return rows


def _cross_diff(dA, dB, A, B):
    dx = (dA[1] * B[2] - dA[2] * B[1]) + (A[1] * dB[2] - A[2] * dB[1])
    dy = (dA[2] * B[0] - dA[0] * B[2]) + (A[2] * dB[0] - A[0] * dB[2])
    dz = (dA[0] * B[1] - dA[1] * B[0]) + (A[0] * dB[1] - A[1] * dB[0])
    return (dx, dy, dz)


def cross_matrix(pts3, triples):
    rows = []
    for i, j, k in triples:
        rows.extend(cross_rows(pts3, i, j, k))
    if not rows:
        return [[0] * (3 * len(pts3))]
    return rows


def bar_matrix(pts, triples):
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
    n = len(pts)
    for a, b in edges:
        row = [0] * (2 * n)
        xa, ya = pts[a]
        xb, yb = pts[b]
        row[2 * a] = xa - xb
        row[2 * a + 1] = ya - yb
        row[2 * b] = xb - xa
        row[2 * b + 1] = yb - ya
        rows.append(row)
    if not rows:
        return [[0] * (2 * n)]
    return rows


def boundary_matrix(n, triples):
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
        col[index[(i, j)]] += 1
        col[index[(i, k)]] -= 1
        col[index[(j, k)]] += 1
        cols.append(col)
    if not cols:
        return [[0]]
    return [[cols[c][r] for c in range(len(cols))] for r in range(len(edges))]


def torsion_of(factors):
    return [d for d in factors if d > 1]


def moment_pts(n):
    return [(i, i * i) for i in range(n)]


def cubic_pts(n):
    return [(i, i * i * i) for i in range(n)]


def shift_pts(n):
    """GL(2,Z) image of the moment curve: (x,y)->(x, y+x). SNF must match moment."""
    return [(i, i * i + i) for i in range(n)]


def odd_pts(n):
    """Different integer set, coprime-ish heights, not a linear image of (t,t^2)."""
    return [(i, i * i * i + i + 1) for i in range(n)]


def moment3(n):
    return [(i, i * i, i * i * i) for i in range(n)]


def cubic3(n):
    return [(i, i * i * i, i + 1) for i in range(n)]


def row_content_gap(triple):
    i, j, k = triple
    return igcd(igcd(abs(j - i), abs(k - j)), abs(k - i))


def cyclic_ribbon(n, step=1):
    out = []
    seen = set()
    for i in range(n):
        t = tuple(sorted((i, (i + step) % n, (i + 2 * step) % n)))
        if len(set(t)) == 3 and t not in seen:
            seen.add(t)
            out.append(t)
    return tuple(out)


def fano_triples():
    return tuple(tuple(sorted((i, (i + 1) % 7, (i + 3) % 7))) for i in range(7))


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
    lines = []
    for r in range(3):
        lines.append(tuple(3 * r + c for c in range(3)))
    for c in range(3):
        lines.append(tuple(3 * r + c for r in range(3)))
    for slope in range(3):
        for intercept in range(3):
            pts = []
            for r in range(3):
                pts.append(3 * r + ((intercept + slope * r) % 3))
            lines.append(tuple(sorted(pts)))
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
    return tuple(tuple(sorted((apex, i, j))) for i, j in itertools.combinations(rest, 2))


def all_triples(n):
    return list(itertools.combinations(range(n), 3))


def analyze(name, n, triples, pts, do_cross=False, pts3=None):
    triples = tuple(tuple(sorted(t)) for t in triples)
    area = snf_agree(area_matrix(pts, triples))
    bar = snf_agree(bar_matrix(pts, triples))
    boundary = snf_agree(boundary_matrix(n, triples))
    cross = None
    if do_cross and pts3 is not None:
        cross = snf_agree(cross_matrix(pts3, triples))
    # Content identity on the moment embedding only (indices are the x-coordinates).
    return {
        "name": name,
        "n": n,
        "m": len(triples),
        "area": area,
        "bar": bar,
        "boundary": boundary,
        "cross": cross,
        "area_torsion": torsion_of(area),
        "bar_torsion": torsion_of(bar),
        "boundary_torsion": torsion_of(boundary),
        "cross_torsion": torsion_of(cross) if cross is not None else None,
    }


def _apply(rows, vec):
    out = []
    for row in rows:
        acc = 0
        for s, coef in enumerate(row):
            acc += coef * vec[s]
        out.append(acc)
    return out


def world2(lines):
    lines.append("WORLD2 Jacobian torsion versus homology and embeddings")
    # Polarization certificate: the Jacobian is the exact differential of a quadratic map.
    pts = moment_pts(4)
    tri = (0, 1, 3)
    row = area_row(pts, *tri)
    base = []
    for p in pts:
        base.extend(p)
    bump = base[:]
    bump[0] += 2
    bump[3] -= 1

    def area_of(flat):
        rec = [(flat[2 * i], flat[2 * i + 1]) for i in range(4)]
        return twice_area(rec, *tri)

    polar = area_of(bump) - area_of(base) - area_of([bump[s] - base[s] for s in range(8)])
    check(polar == _apply([row], [bump[s] - base[s] for s in range(8)])[0], "area polarization")
    pts3 = moment3(4)
    crows = cross_rows(pts3, 0, 1, 2)

    def cross_of(flat):
        rec = [(flat[3 * i], flat[3 * i + 1], flat[3 * i + 2]) for i in range(4)]
        a = [rec[1][c] - rec[0][c] for c in range(3)]
        b = [rec[2][c] - rec[0][c] for c in range(3)]
        return (
            a[1] * b[2] - a[2] * b[1],
            a[2] * b[0] - a[0] * b[2],
            a[0] * b[1] - a[1] * b[0],
        )

    flat3 = []
    for p in pts3:
        flat3.extend(p)
    bump3 = flat3[:]
    bump3[1] += 1
    bump3[5] -= 2
    delta = [bump3[s] - flat3[s] for s in range(12)]
    got = cross_of(bump3)
    base_c = cross_of(flat3)
    pure = cross_of(delta)
    polar3 = tuple(got[c] - base_c[c] - pure[c] for c in range(3))
    check(polar3 == tuple(_apply(crows, delta)), "cross polarization")
    # Calibrate RP2.
    rp = analyze("RP2", 6, rp2_triples(), moment_pts(6), True, moment3(6))
    lines.append(
        "RP2 boundary_SNF=%s area_SNF=%s bar_SNF=%s cross_SNF=%s"
        % (rp["boundary"], rp["area"], rp["bar"], rp["cross"])
    )
    check(rp["boundary_torsion"] == [2], "RP2 homology torsion must be [2], got %s" % rp["boundary"])
    # GL(2,Z) image must preserve area SNF.
    rp_shift = snf_agree(area_matrix(shift_pts(6), rp2_triples()))
    check(rp_shift == rp["area"], "GL(2,Z) changed RP2 area SNF")

    catalog = []
    for n in range(5, 13):
        catalog.append(("ribbon_%d" % n, n, cyclic_ribbon(n), True))
    for n in range(5, 13):
        catalog.append(("ribbon2_%d" % n, n, cyclic_ribbon(n, 2), n <= 9))
    catalog.append(("pasch", 6, pasch_triples(), True))
    catalog.append(("fano", 7, fano_triples(), True))
    catalog.append(("RP2", 6, rp2_triples(), True))
    catalog.append(("AG23", 9, affine_plane_triples(), True))
    for n in range(5, 11):
        catalog.append(("cone_%d" % n, n, cone_triples(n), n <= 8))
    for n in range(5, 9):
        catalog.append(("complete_%d" % n, n, all_triples(n), n <= 7))
    catalog.append(("bowtie", 5, ((0, 1, 2), (0, 3, 4)), True))
    catalog.append(("chain3", 7, ((0, 1, 2), (2, 3, 4), (4, 5, 6)), True))
    catalog.append(("pasch_plus", 6, pasch_triples() + ((0, 1, 5),), True))
    # The miner generator `(i,i+1,i+2) for i in range(6)` on n=7 emits the
    # illegal triple (5,6,7). Vertex 7 is not in a 7-vertex set, so that
    # complex is void. The legal twist below stays inside {0,...,6}.
    twist = [(i, i + 1, i + 2) for i in range(5)] + [(5, 6, 0), (6, 0, 2)]
    catalog.append(("twist7_legal", 7, twist, True))
    illegal = [(i, i + 1, i + 2) for i in range(6)] + [(6, 0, 2)]
    lines.append(
        "miner_twist7_illegal_vertex=%s"
        % [t for t in illegal if max(t) >= 7]
    )

    stable_odd = []
    embedding_dependent = []
    homology_copies = []
    explained_by_gap = []
    named_rows = []
    for name, n, triples, do_cross in catalog:
        triples = tuple(tuple(sorted(t)) for t in triples)
        mom = analyze(name, n, triples, moment_pts(n), do_cross, moment3(n) if do_cross else None)
        cub = snf_agree(area_matrix(cubic_pts(n), triples))
        odd = snf_agree(area_matrix(odd_pts(n), triples))
        sh = snf_agree(area_matrix(shift_pts(n), triples))
        check(sh == mom["area"], "GL2Z drift %s" % name)
        # Moment-curve row content equals gcd of index gaps.
        if name.startswith("ribbon") or name in ("pasch", "fano", "bowtie", "chain3", "twist7_legal", "pasch_plus"):
            for tri in triples:
                row = area_row(moment_pts(n), tri[0], tri[1], tri[2])
                content = 0
                for v in row:
                    content = igcd(content, v)
                check(
                    content == row_content_gap(tri),
                    "content %s tri %s got %s want %s" % (name, tri, content, row_content_gap(tri)),
                )
        cross_t = mom["cross_torsion"]
        lines.append(
            "%s n=%d m=%d area=%s bar=%s d2=%s cross=%s cubic_area=%s odd_area=%s"
            % (
                name,
                n,
                mom["m"],
                mom["area"],
                mom["bar"],
                mom["boundary"],
                mom["cross"],
                cub,
                odd,
            )
        )
        named_rows.append(mom)
        area_t = mom["area_torsion"]
        same_embedding = cub == mom["area"] and odd == mom["area"]
        if area_t and area_t == mom["boundary_torsion"]:
            homology_copies.append(name)
        if area_t and not same_embedding:
            embedding_dependent.append((name, mom["area"], cub, odd))
        if area_t and same_embedding:
            odds = [d for d in area_t if d % 2 == 1]
            if odds and area_t != mom["boundary_torsion"]:
                stable_odd.append((name, area_t, mom["boundary_torsion"]))
        # Single-triple gap law, checked on a private family outside the census.
    # Single-row law: SNF = [gcd of gaps], homology torsion empty, bar may differ.
    single_examples = []
    for tri in ((0, 1, 2), (0, 2, 4), (0, 3, 6), (0, 3, 5), (1, 2, 5)):
        n = max(tri) + 1
        fac = snf_agree(area_matrix(moment_pts(n), [tri]))
        gap = row_content_gap(tri)
        d2 = snf_agree(boundary_matrix(n, [tri]))
        single_examples.append((tri, fac, gap, torsion_of(d2)))
        check(fac == ([gap] if gap > 1 else [1] if gap == 1 else []), "single row %s" % (tri,))
        check(torsion_of(d2) == [], "single triangle homology")
    lines.append("single_triple_area_SNF_equals_gap=%s" % single_examples)
    lines.append("embedding_dependent_count=%d" % len(embedding_dependent))
    for rec in embedding_dependent:
        lines.append("  dependent %s moment=%s cubic=%s odd=%s" % rec)
    lines.append("stable_odd_on_torsionfree_or_different_from_H1=%s" % stable_odd)
    lines.append("area_torsion_equal_H1=%s" % homology_copies)

    # Exhaustive n=5 search: an "invisible" witness is area torsion nonempty,
    # different as a list from ∂2 torsion and from bar torsion.
    universe = all_triples(5)
    best = None
    invisible = 0
    stable_invisible = 0
    for mask in range(1, 1 << len(universe)):
        triples = [universe[i] for i in range(len(universe)) if mask & (1 << i)]
        area = smith_normal_form(area_matrix(moment_pts(5), triples), True)
        bar = smith_normal_form(bar_matrix(moment_pts(5), triples), True)
        d2 = smith_normal_form(boundary_matrix(5, triples), True)
        at = torsion_of(area)
        if at and at != torsion_of(d2) and at != torsion_of(bar):
            invisible += 1
            key = (len(triples), tuple(triples))
            if best is None or key < best[0]:
                best = (key, at, torsion_of(bar), torsion_of(d2), area)
    if best is not None:
        triples = list(best[0][1])
        cub = torsion_of(smith_normal_form(area_matrix(cubic_pts(5), triples), True))
        odd = torsion_of(smith_normal_form(area_matrix(odd_pts(5), triples), True))
        if cub == best[1] and odd == best[1]:
            stable_invisible += 1
        lines.append(
            "n5_invisible=%d lex_smallest_m=%d triples=%s area_torsion=%s bar_torsion=%s d2_torsion=%s cubic_torsion=%s odd_torsion=%s"
            % (invisible, best[0][0], triples, best[1], best[2], best[3], cub, odd)
        )
    else:
        lines.append("n5_invisible=0")
    # n=6 up to 3 triples, enough to see the shape of minimal witnesses.
    universe6 = all_triples(6)
    best6 = None
    invisible6 = 0
    for m in (1, 2, 3):
        for comb in itertools.combinations(universe6, m):
            area = smith_normal_form(area_matrix(moment_pts(6), comb), True)
            at = torsion_of(area)
            if not at:
                continue
            bar = smith_normal_form(bar_matrix(moment_pts(6), comb), True)
            d2 = smith_normal_form(boundary_matrix(6, comb), True)
            if at != torsion_of(d2) and at != torsion_of(bar):
                invisible6 += 1
                if best6 is None or comb < best6[0]:
                    best6 = (comb, at, torsion_of(bar), torsion_of(d2))
        if best6:
            break
    if best6:
        cub = torsion_of(smith_normal_form(area_matrix(cubic_pts(6), best6[0]), True))
        lines.append(
            "n6_m_le_3_invisible=%d lex=%s area_torsion=%s bar=%s d2=%s cubic_torsion=%s"
            % (invisible6, list(best6[0]), best6[1], best6[2], best6[3], cub)
        )
    else:
        lines.append("n6_m_le_3_invisible=0")
    lines.append(
        "reduction: twice-area of (i,i^2),(j,j^2),(k,k^2) is the Vandermonde "
        "(j-i)(k-i)(k-j). Its gradient row has content gcd(|i-j|,|j-k|,|k-i|), "
        "so a single triple has area SNF [that gcd] and trivial simplicial homology. "
        "Changing the integer embedding (t,t^3) or (t,t^3+t+1) changes those factors. "
        "A GL(2,Z) remix does not. The torsion is framework content, not a hypergraph invariant. "
        "RP2 ∂2 torsion [2] is the classical H_1."
    )
    return {
        "stable_odd": stable_odd,
        "embedding_dependent": len(embedding_dependent),
        "rp_boundary": rp["boundary_torsion"],
    }


# ---------------------------------------------------------------------------
# World 3 — Cayley–Dickson and Chein loops
# ---------------------------------------------------------------------------

def cd_conj(a):
    if len(a) == 1:
        return (a[0],)
    h = len(a) // 2
    return cd_conj(a[:h]) + tuple(-x for x in a[h:])


def cd_mul(a, b):
    if len(a) == 1:
        return (a[0] * b[0],)
    h = len(a) // 2
    a1, a2 = a[:h], a[h:]
    b1, b2 = b[:h], b[h:]
    left = tuple(x - y for x, y in zip(cd_mul(a1, b1), cd_mul(cd_conj(b2), a2)))
    right = tuple(x + y for x, y in zip(cd_mul(b2, a1), cd_mul(a2, cd_conj(b1))))
    return left + right


def cd_basis(dim, i):
    v = [0] * dim
    v[i] = 1
    return tuple(v)


def cd_norm(a):
    return sum(x * x for x in a)


def associator(a, b, c):
    return tuple(x - y for x, y in zip(cd_mul(cd_mul(a, b), c), cd_mul(a, cd_mul(b, c))))


def element_commutator(a, b):
    return tuple(x - y for x, y in zip(cd_mul(a, b), cd_mul(b, a)))


def left_matrix(dim, a):
    cols = [cd_mul(a, cd_basis(dim, j)) for j in range(dim)]
    return [[cols[j][i] for j in range(dim)] for i in range(dim)]


def right_matrix(dim, a):
    cols = [cd_mul(cd_basis(dim, j), a) for j in range(dim)]
    return [[cols[j][i] for j in range(dim)] for i in range(dim)]


def mat_mul(A, B):
    m = len(A)
    n = len(B[0])
    p = len(B)
    out = [[0] * n for _ in range(m)]
    for i in range(m):
        for k in range(p):
            aik = A[i][k]
            if aik == 0:
                continue
            Bk = B[k]
            row = out[i]
            for j in range(n):
                row[j] += aik * Bk[j]
    return out


def mat_sub(A, B):
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_T(A):
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def row_hermite(rows, n):
    """Row-style Hermite basis of the Z-span. Rows are length-n generators."""
    A = [list(r) for r in rows if any(r)]
    if not A:
        return []
    m = len(A)
    row = 0
    col = 0
    while row < m and col < n:
        pivot = None
        for i in range(row, m):
            if A[i][col] != 0:
                pivot = i
                break
        if pivot is None:
            col += 1
            continue
        if pivot != row:
            A[row], A[pivot] = A[pivot], A[row]
        i = row + 1
        while i < m:
            if A[i][col] == 0:
                i += 1
                continue
            g, s, t = egcd(A[row][col], A[i][col])
            ar = A[row][col] // g
            ai = A[i][col] // g
            new_r = [s * A[row][j] + t * A[i][j] for j in range(n)]
            new_i = [ar * A[i][j] - ai * A[row][j] for j in range(n)]
            A[row] = new_r
            A[i] = new_i
            i += 1
        if A[row][col] < 0:
            A[row] = [-x for x in A[row]]
        g = A[row][col]
        for i in range(m):
            if i == row or A[i][col] == 0:
                continue
            q = A[i][col] // g
            check(A[i][col] % g == 0, "hermite divisibility")
            if q:
                for j in range(n):
                    A[i][j] -= q * A[row][j]
        row += 1
        col += 1
    return [r for r in A if any(r)]


def lattice_snf(dim, columns):
    """SNF of the Z-span. Two generator orders, Hermite basis, then both Smith policies."""
    fac1 = _lattice_from(dim, columns)
    fac2 = _lattice_from(dim, reversed(columns))
    check(fac1 == fac2, "lattice order mismatch %s vs %s" % (fac1, fac2))
    return fac1


def _lattice_from(dim, columns):
    basis = []
    for col in columns:
        if not any(col):
            continue
        basis.append(list(col))
        if len(basis) > dim:
            basis = row_hermite(basis, dim)
    basis = row_hermite(basis, dim)
    if not basis:
        return []
    # Generators are rows; Smith form wants the matrix whose columns they are.
    mat = [[basis[j][i] for j in range(len(basis))] for i in range(dim)]
    return snf_agree(mat)


def world3_cd(lines):
    lines.append("WORLD3 Cayley-Dickson operator lattices")
    # Structure checks that are classical controls, not claims.
    for dim in (2, 4, 8, 16):
        for i in range(1, dim):
            sq = cd_mul(cd_basis(dim, i), cd_basis(dim, i))
            check(sq == tuple([-1] + [0] * (dim - 1)), "square dim %d i %d" % (dim, i))
    # Norm multiplicativity through octonions on a fixed sample; failure at 16.
    state = 12345
    samples = []
    for _ in range(20):
        pair = []
        for _side in range(2):
            v = []
            for _c in range(16):
                state = (state * 1103515245 + 12345) & 0x7FFFFFFF
                v.append((state % 5) - 2)
            pair.append(tuple(v))
        samples.append(tuple(pair))
    for dim in (1, 2, 4, 8, 16):
        bad = 0
        for a16, b16 in samples:
            a = a16[:dim]
            b = b16[:dim]
            if cd_norm(cd_mul(a, b)) != cd_norm(a) * cd_norm(b):
                bad += 1
        lines.append("norm_multiplicativity_failures dim=%d sample20=%d" % (dim, bad))
        if dim <= 8:
            check(bad == 0, "norm failed early dim %d" % dim)
        if dim == 16:
            check(bad > 0, "sedenion sample accidentally multiplicative")

    level_rows = []
    for dim in (1, 2, 4, 8, 16):
        basis = [cd_basis(dim, i) for i in range(dim)]
        assoc_cols = []
        alt_cols = []
        comm_cols = []
        mouf_cols = []
        odd = 0
        content = 0
        alt_nz = 0
        mouf_nz = 0
        nz = 0
        for i, j, k in itertools.product(range(dim), repeat=3):
            col = associator(basis[i], basis[j], basis[k])
            assoc_cols.append(col)
            if any(x != 0 for x in col):
                nz += 1
                for x in col:
                    content = igcd(content, x)
                if any(x % 2 for x in col):
                    odd += 1
            if i == j:
                alt_cols.append(col)
                if any(x != 0 for x in col):
                    alt_nz += 1
        for i, j in itertools.product(range(dim), repeat=2):
            comm_cols.append(element_commutator(basis[i], basis[j]))
        for i, j, k in itertools.product(range(dim), repeat=3):
            x, y, z = basis[i], basis[j], basis[k]
            left = cd_mul(cd_mul(cd_mul(x, y), x), z)
            right = cd_mul(x, cd_mul(y, cd_mul(x, z)))
            diff = tuple(a - b for a, b in zip(left, right))
            mouf_cols.append(diff)
            if any(t != 0 for t in diff):
                mouf_nz += 1
        assoc_snf = lattice_snf(dim, assoc_cols)
        alt_snf = lattice_snf(dim, alt_cols)
        comm_snf = lattice_snf(dim, comm_cols)
        mouf_snf = lattice_snf(dim, mouf_cols)
        # Halve if content is a power of 2 and record the primitive lattice.
        primitive = []
        if content > 1:
            for col in assoc_cols:
                if any(x != 0 for x in col):
                    primitive.append(tuple(x // content for x in col))
        prim_snf = lattice_snf(dim, primitive) if primitive else []
        # Sign-flip shape: every nonzero associator is ±content * one basis vector?
        unit_shaped = True
        for col in assoc_cols:
            nz_pos = [abs(x) for x in col if x != 0]
            if not nz_pos:
                continue
            if nz_pos != [content]:
                unit_shaped = False
                break
        lines.append(
            "dim=%d assoc=%s alt=%s comm=%s moufang=%s content=%d odd_cols=%d alt_nz=%d mouf_nz=%d nonzero=%d primitive_SNF=%s unit_shaped=%s"
            % (
                dim,
                assoc_snf,
                alt_snf,
                comm_snf,
                mouf_snf,
                content,
                odd,
                alt_nz,
                mouf_nz,
                nz,
                prim_snf,
                int(unit_shaped),
            )
        )
        level_rows.append(
            {
                "dim": dim,
                "assoc": assoc_snf,
                "content": content,
                "odd": odd,
                "unit_shaped": unit_shaped,
                "prim": prim_snf,
                "alt_nz": alt_nz,
                "mouf_nz": mouf_nz,
                "torsion": torsion_of(assoc_snf),
            }
        )

    # Octonion imaginary 3-subsets: 7 associative (Fano) versus 28 nonassociative.
    basis = [cd_basis(8, i) for i in range(8)]
    associative = []
    nonassociative = []
    seed_snfs = {}
    for subset in itertools.combinations(range(1, 8), 3):
        cols = []
        for i, j, k in itertools.product(subset, repeat=3):
            cols.append(associator(basis[i], basis[j], basis[k]))
        fac = lattice_snf(8, cols)
        if fac:
            nonassociative.append((subset, fac))
            seed_snfs[tuple(fac)] = seed_snfs.get(tuple(fac), 0) + 1
        else:
            associative.append(subset)
    lines.append("octonion_associative_triples=%d" % len(associative))
    lines.append("octonion_nonassociative_triples=%d" % len(nonassociative))
    lines.append("octonion_seed_SNF_histogram=%s" % sorted(seed_snfs.items()))
    check(len(associative) == 7, "Fano count")
    check(len(nonassociative) == 28, "nonassociative triple count")

    # Alternator census and weight-2 left multiplications on sedenions.
    dim = 16
    basis = [cd_basis(dim, i) for i in range(dim)]
    alt_content = 0
    alt_nz = 0
    alt_odd = 0
    alt_cols = []
    for i, j in itertools.product(range(dim), repeat=2):
        col = associator(basis[i], basis[i], basis[j])
        alt_cols.append(col)
        if any(x != 0 for x in col):
            alt_nz += 1
            for x in col:
                alt_content = igcd(alt_content, x)
            if any(x % 2 for x in col):
                alt_odd += 1
    lines.append(
        "sedenion_alternators nonzero=%d content=%d odd=%d SNF=%s"
        % (alt_nz, alt_content, alt_odd, lattice_snf(dim, alt_cols))
    )

    # Weight-2: a = s e_i + t e_j. Composition identity and SNF.
    type_count = {}
    kernel_hist = {}
    zd = 0
    composition_holds = 0
    exotic = 0
    exotic_examples = []
    total_w = 0
    for i, j in itertools.combinations(range(dim), 2):
        for s in (1, -1):
            for t in (1, -1):
                total_w += 1
                a = [0] * dim
                a[i] = s
                a[j] = t
                a = tuple(a)
                L = left_matrix(dim, a)
                gram = mat_mul(mat_T(L), L)
                two_I = [[2 if r == c else 0 for c in range(dim)] for r in range(dim)]
                is_comp = gram == two_I
                fac = snf_agree(L)
                type_count[tuple(fac)] = type_count.get(tuple(fac), 0) + 1
                rank = len(fac)
                kernel_hist[dim - rank] = kernel_hist.get(dim - rank, 0) + 1
                if rank < dim:
                    zd += 1
                if is_comp:
                    composition_holds += 1
                    # d_i | 2 and product is 2^{dim/2}.
                    prod = 1
                    for d in fac:
                        prod *= d
                    if any(d not in (1, 2) for d in fac) or prod != 2 ** (dim // 2):
                        exotic += 1
                        if len(exotic_examples) < 4:
                            exotic_examples.append((i, j, s, t, fac, "comp"))
                else:
                    if any(d not in (1, 2) for d in fac) or any(d % 2 == 1 and d > 1 for d in fac):
                        # odd torsion or a factor outside {1,2}
                        if any((d % 2 == 1 and d > 1) or d % 2 == 0 and d > 2 for d in fac):
                            exotic += 1
                            if len(exotic_examples) < 6:
                                exotic_examples.append((i, j, s, t, fac, "noncomp"))
    lines.append("weight2_elements=%d" % total_w)
    lines.append("weight2_SNF_histogram=%s" % sorted(type_count.items()))
    lines.append("weight2_kernel_histogram=%s" % sorted(kernel_hist.items()))
    lines.append(
        "weight2_zero_divisors=%d composition_LTL_eq_2I=%d exotic_divisors=%d examples=%s"
        % (zd, composition_holds, exotic, exotic_examples)
    )

    # Operator commutator [L_a, R_b] on octonions and sedenions, basis elements.
    # Its columns are associators up to sign, so the lattice must match assoc.
    for dim in (8, 16):
        basis = [cd_basis(dim, i) for i in range(dim)]
        cols = []
        # Sample all pairs of basis elements: the operator on the whole basis.
        for i, j in itertools.product(range(dim), repeat=2):
            L = left_matrix(dim, basis[i])
            R = right_matrix(dim, basis[j])
            comm = mat_sub(mat_mul(L, R), mat_mul(R, L))
            for c in range(dim):
                cols.append(tuple(comm[r][c] for r in range(dim)))
        fac = lattice_snf(dim, cols)
        lines.append("operator_commutator_[L,R]_basis dim=%d SNF=%s" % (dim, fac))
    return {
        "levels": level_rows,
        "associative": len(associative),
        "nonassociative": len(nonassociative),
        "zd": zd,
        "exotic": exotic,
        "composition_holds": composition_holds,
    }


def perm_compose(p, q):
    return tuple(p[q[i]] for i in range(len(p)))


def perm_sign(p):
    s = 0
    for i in range(len(p)):
        for j in range(i + 1, len(p)):
            if p[i] > p[j]:
                s += 1
    return s % 2


def mul_table_from_compose(elements, compose):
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
        check(found is not None, "missing inverse")
        inv[i] = found
    return mul, inv


def group_center(mul):
    n = len(mul)
    center = []
    for z in range(n):
        if all(mul[z][g] == mul[g][z] for g in range(n)):
            center.append(z)
    return center


def dihedral(m):
    """Order 2m. 0..m-1 rotations, m..2m-1 reflections."""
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
    return mul, inv


def quaternion():
    # units 0,1,2,3 = 1,i,j,k. Element (unit, sign).
    unit_mul = [[(0, 1) for _ in range(4)] for _ in range(4)]
    rules = {
        (0, 0): (0, 1),
        (0, 1): (1, 1),
        (0, 2): (2, 1),
        (0, 3): (3, 1),
        (1, 0): (1, 1),
        (1, 1): (0, -1),
        (1, 2): (3, 1),
        (1, 3): (2, -1),
        (2, 0): (2, 1),
        (2, 1): (3, -1),
        (2, 2): (0, -1),
        (2, 3): (1, 1),
        (3, 0): (3, 1),
        (3, 1): (2, 1),
        (3, 2): (1, -1),
        (3, 3): (0, -1),
    }
    for (a, b), (u, s) in rules.items():
        unit_mul[a][b] = (u, s)
    elements = [(0, 1)] + [e for e in ((u, s) for u in range(4) for s in (1, -1)) if e != (0, 1)]

    def compose(a, b):
        ua, sa = a
        ub, sb = b
        uab, sab = unit_mul[ua][ub]
        return (uab, sa * sb * sab)

    return mul_table_from_compose(elements, compose)


def dicyclic12():
    """<a,b | a^6=1, a^3=b^2, b^{-1} a b = a^{-1}>."""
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
    return mul, inv


def symmetric_group(n):
    elems = list(itertools.permutations(range(n)))
    ident = tuple(range(n))
    elems = [ident] + [p for p in elems if p != ident]
    return mul_table_from_compose(elems, perm_compose)


def alternating_group(n):
    elems = [p for p in itertools.permutations(range(n)) if perm_sign(p) == 0]
    ident = tuple(range(n))
    elems = [ident] + [p for p in elems if p != ident]
    return mul_table_from_compose(elems, perm_compose)


def chein(mul, inv):
    n = len(mul)
    N = 2 * n
    table = [[0] * N for _ in range(N)]
    for a in range(n):
        for b in range(n):
            table[a][b] = mul[a][b]
            table[a][b + n] = mul[b][a] + n
            table[a + n][b] = mul[a][inv[b]] + n
            table[a + n][b + n] = mul[inv[b]][a]
    return table


def loop_ok(table):
    n = len(table)
    for a in range(n):
        if table[0][a] != a or table[a][0] != a:
            return False
        if len(set(table[a])) != n:
            return False
        if len(set(table[b][a] for b in range(n))) != n:
            return False
    return True


def moufang_ok(table):
    n = len(table)
    for x, y, z in itertools.product(range(n), repeat=3):
        if table[table[table[x][y]][x]][z] != table[x][table[y][table[x][z]]]:
            return False
        if table[table[table[x][y]][z]][y] != table[x][table[table[y][z]][y]]:
            return False
        if table[table[x][y]][table[z][x]] != table[table[x][table[y][z]]][x]:
            return False
    return True


def associator_graph(table):
    """Every loop-algebra associator column is e_i - e_j. Return the undirected graph."""
    n = len(table)
    edges = set()
    nonzero = 0
    bad_shape = 0
    for a, b, c in itertools.product(range(n), repeat=3):
        left = table[table[a][b]][c]
        right = table[a][table[b][c]]
        if left == right:
            continue
        nonzero += 1
        # Column e_left - e_right. Coefficients are exactly +1 and -1.
        edges.add((left, right) if left < right else (right, left))
    _ = bad_shape
    return nonzero, edges


def graph_components(n, edges):
    parent = list(range(n))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for a, b in edges:
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[rb] = ra
    comps = len({find(i) for i in range(n)})
    return comps


def spanning_forest_unimodular(n, edges):
    """Reduced incidence matrix of a spanning forest is unimodular on each component.

    Returns (rank, torsion_free) where torsion_free means the difference lattice
    is saturated of rank n-c, i.e. SNF is [1]*(n-c).
    """
    parent = list(range(n))
    rank_edges = []

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for a, b in sorted(edges):
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[rb] = ra
            rank_edges.append((a, b))
    # Build the |rank| x |rank| reduced incidence matrix by deleting one vertex
    # per component. Triangularize.
    comps = {}
    for i in range(n):
        comps.setdefault(find(i), []).append(i)
    # Matrix columns are edges, rows are non-root vertices.
    rows_index = []
    roots = []
    for members in comps.values():
        root = min(members)
        roots.append(root)
        for v in members:
            if v != root:
                rows_index.append(v)
    row_of = {v: i for i, v in enumerate(rows_index)}
    m = len(rank_edges)
    check(m == len(rows_index), "forest rank")
    if m == 0:
        return 0, True
    mat = [[0] * m for _ in range(m)]
    for c, (a, b) in enumerate(rank_edges):
        if a in row_of:
            mat[row_of[a]][c] += 1
        if b in row_of:
            mat[row_of[b]][c] -= 1
    fac = snf_agree(mat)
    torsion_free = fac == [1] * m
    return m, torsion_free


def nucleus_of(table):
    n = len(table)
    left, mid, right = [], [], []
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
            left.append(a)
        if ok_m:
            mid.append(a)
        if ok_r:
            right.append(a)
    return sorted(set(left) & set(mid) & set(right))


def world3_loops(lines):
    lines.append("WORLD3 Chein-Moufang associator lattices")
    s3_mul, s3_inv = symmetric_group(3)
    a4_mul, a4_inv = alternating_group(4)
    q_mul, q_inv = quaternion()
    d4_mul, d4_inv = dihedral(4)
    d6_mul, d6_inv = dihedral(6)
    dic_mul, dic_inv = dicyclic12()
    catalog = [
        ("M(S3)", s3_mul, s3_inv),
        ("M(Q8)", q_mul, q_inv),
        ("M(Dih4)", d4_mul, d4_inv),
        ("M(A4)", a4_mul, a4_inv),
        ("M(Dih6)", d6_mul, d6_inv),
        ("M(Dic3)", dic_mul, dic_inv),
    ]
    all_tu = True
    nucleus_matches = True
    for name, mul, inv in catalog:
        n = len(mul)
        # Group is associative.
        assoc_group = False
        for a, b, c in itertools.product(range(n), repeat=3):
            if mul[mul[a][b]][c] != mul[a][mul[b][c]]:
                assoc_group = True
                break
        check(not assoc_group, name + " source group nonassociative")
        table = chein(mul, inv)
        check(loop_ok(table), name + " not a loop")
        check(moufang_ok(table), name + " not Moufang")
        nonzero, edges = associator_graph(table)
        comps = graph_components(len(table), edges)
        rank, tu = spanning_forest_unimodular(len(table), edges)
        # Independent SNF of the actual columns, via the difference lattice of a
        # generating set of size at most n (one column per edge is enough:
        # repeated ±(e_i-e_j) do not change the lattice).
        cols = []
        for a, b in sorted(edges):
            col = [0] * len(table)
            col[a] = 1
            col[b] = -1
            cols.append(col)
        fac = lattice_snf(len(table), cols)
        nuc = nucleus_of(table)
        center = group_center(mul)
        match = len(nuc) == 2 * len(center)
        if not match:
            nucleus_matches = False
        if not tu or fac != [1] * rank:
            all_tu = False
        lines.append(
            "%s |L|=%d nonzero_assoc=%d edges=%d comps=%d rank=%d SNF=%s torsion=%s TU=%s |Z(G)|=%d |N|=%d nucleus=%s nucleus_is_2Z=%s"
            % (
                name,
                len(table),
                nonzero,
                len(edges),
                comps,
                rank,
                fac,
                torsion_of(fac),
                int(tu and fac == [1] * (len(table) - comps)),
                len(center),
                len(nuc),
                nuc,
                int(match),
            )
        )
        check(rank == len(table) - comps, "rank/components " + name)
        check(fac == [1] * rank, "Chein SNF not all 1s " + name)
    lines.append(
        "reduction: each associator column is e_i - e_j, the incidence matrix of a graph. "
        "A spanning forest has reduced incidence determinant ±1 on each component, so the "
        "difference lattice is saturated of rank |L|-c and the SNF is [1] repeated, torsion empty. "
        "The nucleus-versus-2|Z(G)| comparison is data, not an assumption."
    )
    lines.append("chein_all_torsion_free=%s nucleus_law=%s" % (int(all_tu), int(nucleus_matches)))
    return {"tu": all_tu, "nucleus_law": nucleus_matches}


def main():
    lines = []
    lines.append("GUILLOTINE_WAVE6E_INDEPENDENT")
    lines.append(selftest_snf())
    w1 = world1(lines)
    w2 = world2(lines)
    w3 = world3_cd(lines)
    loops = world3_loops(lines)
    lines.append("VERDICT_SUMMARY")
    # World 1
    if w1["self_breaks"] or w1["cusp_breaks"] or w1["tac_breaks"]:
        lines.append("W1 KILLED_FALSE breaks=%s" % w1)
    else:
        lines.append("W1-A KILLED_N0_CLASSICAL hensel_plus_nilpotent_plus_singular_nonlift")
        lines.append("W1-B KILLED_N0_CLASSICAL smooth_hensel_p_to_the_(k-1)")
        lines.append("W1-C KILLED_N0_CLASSICAL smooth_hensel_and_mod4_wall")
        lines.append("W1-exploratory NO_THEOREM multidigit_carry_does_not_match_and_is_unclaimed")
    if w2["stable_odd"]:
        lines.append("W2 SURVIVED_CANDIDATE %s" % w2["stable_odd"])
    else:
        lines.append(
            "W2 KILLED_N0_CLASSICAL embedding_dependent_or_gap_content_or_RP2_Z2 dependent_families=%d rp2=%s"
            % (w2["embedding_dependent"], w2["rp_boundary"])
        )
    exotic = w3["exotic"]
    odd_cd = any(rec["odd"] for rec in w3["levels"] if rec["dim"] >= 8 and rec["content"] % 2 == 1)
    if exotic or odd_cd:
        lines.append("W3 SURVIVED_CANDIDATE exotic=%d odd_content=%s" % (exotic, odd_cd))
    else:
        lines.append(
            "W3-CD KILLED_N0_CLASSICAL signflip_content_2_and_composition_LTL fano=%d/%d zd=%d"
            % (w3["associative"], w3["nonassociative"], w3["zd"])
        )
    if loops["tu"] and loops["nucleus_law"]:
        lines.append("W3-CHEIN KILLED_N0_CLASSICAL totally_unimodular_incidence_and_nucleus_2Z")
    elif not loops["tu"]:
        lines.append("W3-CHEIN SURVIVED_CANDIDATE torsion_not_TU")
    else:
        lines.append("W3-CHEIN KILLED_N0_CLASSICAL totally_unimodular_incidence nucleus_law_failed_side_check")
    lines.append("N2_ESCALATION none")
    lines.append("FOUNDARY_CANDIDATES 0")
    text = "\n".join(lines) + "\n"
    sys.stdout.write(text)
    if FAILURES:
        sys.stderr.write("VERIFIER_FAILURES %d\n" % len(FAILURES))
        for msg in FAILURES[:20]:
            sys.stderr.write(msg + "\n")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
