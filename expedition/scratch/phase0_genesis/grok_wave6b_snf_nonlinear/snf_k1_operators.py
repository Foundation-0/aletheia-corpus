#!/usr/bin/env python3
"""Exact integer SNF of the dilation-difference operators L_a and M_{a,b}.

(L_a u)_i = (u_i - u_{a*i}) + (u_{i+1} - u_{i-1})
(M_{a,b} u)_i = (u_{a*i} - u_{b*i}) + (u_{i+1} - u_{i-1})
on Z/nZ, matrices over Z.

The pure shift and the pure dilation are torsion-free controls.
Torsion appears only in the sum. The product of the invariant factors
equals the norm of a cyclotomic cycle defect, divided by n, at odd primes.
"""

from __future__ import annotations

import sys


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise SystemExit("FAIL " + msg)


def egcd_abs(a: int, b: int) -> int:
    while b:
        a, b = b, a % b
    return a if a >= 0 else -a


def snf_diag(mat: list[list[int]]) -> list[int]:
    """Nonzero Smith invariant factors d1 | d2 | ... | dr, positive."""
    m = len(mat)
    n = len(mat[0]) if m else 0
    a = [row[:] for row in mat]
    diag: list[int] = []
    step = 0
    spins = 0
    while step < m and step < n:
        best = None
        for i in range(step, m):
            for j in range(step, n):
                v = a[i][j]
                if v < 0:
                    v = -v
                if v != 0 and (best is None or v < best[0]):
                    best = (v, i, j)
        if best is None:
            break
        _, bi, bj = best
        if bi != step:
            a[step], a[bi] = a[bi], a[step]
        if bj != step:
            for i in range(m):
                a[i][step], a[i][bj] = a[i][bj], a[i][step]
        if a[step][step] < 0:
            for j in range(step, n):
                a[step][j] = -a[step][j]
        while True:
            spins += 1
            if spins > 4_000_000:
                raise SystemExit("SNF spin guard tripped")
            changed = False
            piv = a[step][step]
            for i in range(step + 1, m):
                if a[i][step] != 0:
                    q = a[i][step] // piv
                    for j in range(step, n):
                        a[i][j] -= q * a[step][j]
                    if a[i][step] != 0:
                        a[step], a[i] = a[i], a[step]
                        if a[step][step] < 0:
                            for j in range(step, n):
                                a[step][j] = -a[step][j]
                        changed = True
                        break
            if changed:
                continue
            piv = a[step][step]
            for j in range(step + 1, n):
                if a[step][j] != 0:
                    q = a[step][j] // piv
                    for i in range(step, m):
                        a[i][j] -= q * a[i][step]
                    if a[step][j] != 0:
                        for i in range(m):
                            a[i][step], a[i][j] = a[i][j], a[i][step]
                        if a[step][step] < 0:
                            for jj in range(step, n):
                                a[step][jj] = -a[step][jj]
                        changed = True
                        break
            if changed:
                continue
            piv = a[step][step]
            bad_i = -1
            for i in range(step + 1, m):
                for j in range(step + 1, n):
                    if a[i][j] % piv != 0:
                        bad_i = i
                        break
                if bad_i >= 0:
                    break
            if bad_i >= 0:
                for j in range(step, n):
                    a[step][j] += a[bad_i][j]
                continue
            break
        diag.append(a[step][step] if a[step][step] >= 0 else -a[step][step])
        step += 1
    for i in range(len(diag) - 1):
        if diag[i] == 0 or diag[i + 1] % diag[i] != 0:
            raise SystemExit("SNF divisibility failed %s" % (diag,))
    return diag


def bareiss_det(mat: list[list[int]]) -> int:
    n = len(mat)
    if n == 0:
        return 1
    a = [row[:] for row in mat]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if a[k][k] == 0:
            piv = None
            for i in range(k + 1, n):
                if a[i][k] != 0:
                    piv = i
                    break
            if piv is None:
                return 0
            a[k], a[piv] = a[piv], a[k]
            sign = -sign
        akk = a[k][k]
        for i in range(k + 1, n):
            aik = a[i][k]
            for j in range(k + 1, n):
                a[i][j] = (a[i][j] * akk - aik * a[k][j]) // prev
            a[i][k] = 0
        prev = akk
    return sign * a[n - 1][n - 1]


def rank_mod(mat: list[list[int]], p: int) -> int:
    a = [[x % p for x in row] for row in mat]
    m = len(a)
    n = len(a[0]) if m else 0
    rank = 0
    col = 0
    for r in range(m):
        while col < n:
            piv = None
            for i in range(r, m):
                if a[i][col] % p != 0:
                    piv = i
                    break
            if piv is None:
                col += 1
                continue
            a[r], a[piv] = a[piv], a[r]
            inv = pow(a[r][col], -1, p)
            for j in range(col, n):
                a[r][j] = (a[r][j] * inv) % p
            for i in range(m):
                if i == r:
                    continue
                f = a[i][col]
                if f:
                    for j in range(col, n):
                        a[i][j] = (a[i][j] - f * a[r][j]) % p
            rank += 1
            col += 1
            break
    return rank


def op_L(n: int, alpha: int) -> list[list[int]]:
    m = [[0] * n for _ in range(n)]
    for i in range(n):
        m[i][i] += 1
        m[i][(alpha * i) % n] -= 1
        m[i][(i + 1) % n] += 1
        m[i][(i - 1) % n] -= 1
    return m


def op_M(n: int, a: int, b: int) -> list[list[int]]:
    m = [[0] * n for _ in range(n)]
    for i in range(n):
        m[i][(a * i) % n] += 1
        m[i][(b * i) % n] -= 1
        m[i][(i + 1) % n] += 1
        m[i][(i - 1) % n] -= 1
    return m


def op_shift(n: int) -> list[list[int]]:
    m = [[0] * n for _ in range(n)]
    for i in range(n):
        m[i][(i + 1) % n] += 1
        m[i][(i - 1) % n] -= 1
    return m


def op_dil(n: int, alpha: int) -> list[list[int]]:
    m = [[0] * n for _ in range(n)]
    for i in range(n):
        m[i][i] += 1
        m[i][(alpha * i) % n] -= 1
    return m


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def primes_upto(limit: int) -> list[int]:
    return [p for p in range(2, limit + 1) if is_prime(p)]


def lucas(n: int) -> int:
    if n == 0:
        return 2
    a, b = 2, 1
    if n == 1:
        return 1
    for _ in range(2, n + 1):
        a, b = b, a + b
    return b


def mul_order(a: int, n: int) -> int:
    if egcd_abs(a, n) != 1:
        return 0
    x = a % n
    o = 1
    while x != 1:
        x = (x * a) % n
        o += 1
        if o > n:
            return -1
    return o


def torsion_of(fac: list[int]) -> int:
    t = 1
    for d in fac:
        t *= d
    return t


def nontrivial(fac: list[int]) -> list[int]:
    return [d for d in fac if d > 1]


def content(vec: list[int]) -> int:
    g = 0
    for x in vec:
        g = egcd_abs(g, x)
    return g


def trial_factors(n: int) -> list[int]:
    """Prime factors with multiplicity. n > 0."""
    out: list[int] = []
    x = n
    p = 2
    while p * p <= x:
        while x % p == 0:
            out.append(p)
            x //= p
        p += 1 if p == 2 else 2
    if x > 1:
        out.append(x)
    return out


def poly_mul(a: list[int], b: list[int], p: int) -> list[int]:
    """Multiply in Z[zeta_p], basis 1..zeta^{p-2}, relation zeta^{p-1} = -sum_{i<p-1} zeta^i."""
    d = p - 1
    acc = [0] * (2 * d - 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            if bj:
                acc[i + j] += ai * bj
    out = [0] * d
    for e, c in enumerate(acc):
        if c == 0:
            continue
        e %= p
        if e == p - 1:
            for i in range(d):
                out[i] -= c
        else:
            out[e] += c
    return out


def pow_zeta(k: int, p: int) -> list[int]:
    d = p - 1
    k %= p
    if k == p - 1:
        return [-1] * d
    v = [0] * d
    v[k] = 1
    return v


def alpha_poly(k: int, p: int) -> list[int]:
    """1 + zeta^{-k} - zeta^{k}."""
    d = p - 1
    one = [0] * d
    one[0] = 1
    plus = pow_zeta((-k) % p, p)
    minus = pow_zeta(k % p, p)
    return [one[i] + plus[i] - minus[i] for i in range(d)]


def cycle_defect_data(a: int, p: int) -> tuple[int, int, int, int]:
    """Return (P, c, ord, content of the orbit of 1).

    P = product over <a>-orbits C on F_p^x of (prod_{k in C} alpha_k - 1),
    which lands in Z.
    """
    d = p - 1
    als = [alpha_poly(k, p) for k in range(p)]
    r = mul_order(a, p)
    seen = [False] * p
    acc = None
    content_1 = 0
    c = 0
    for s in range(1, p):
        if seen[s]:
            continue
        pr = [0] * d
        pr[0] = 1
        x = s
        for _ in range(r):
            pr = poly_mul(pr, als[x], p)
            seen[x] = True
            x = (a * x) % p
        pr[0] -= 1
        if s == 1 or content_1 == 0 and c == 0:
            content_1 = content(pr)
        c += 1
        acc = pr if acc is None else poly_mul(acc, pr, p)
    check(acc is not None, "empty cycles")
    vec = acc
    for i in range(1, d):
        check(vec[i] == 0, "cycle product not rational a=%d p=%d" % (a, p))
    return vec[0], c, r, content_1


def record_L(n: int, alpha: int) -> tuple[int, int, list[int]]:
    mat = op_L(n, alpha)
    fac = snf_diag(mat)
    check(len(fac) <= n, "fac longer than n")
    ones = [1] * n
    image = [sum(mat[i][j] * ones[j] for j in range(n)) for i in range(n)]
    check(image == [0] * n, "L misses constants a=%d n=%d" % (alpha, n))
    nul = n - len(fac)
    tors = torsion_of(fac)
    nt = nontrivial(fac)
    if n <= 32:
        for p in (2, 3, 5, 7):
            if p >= n:
                continue
            rp = rank_mod(mat, p)
            predicted = sum(1 for dlt in fac if dlt % p != 0)
            check(rp == predicted, "rank L a=%d n=%d p=%d" % (alpha, n, p))
    return nul, tors, nt


def self_test() -> None:
    check(snf_diag([[2, 0], [0, 4]]) == [2, 4], "snf 2|4")
    check(snf_diag([[2, 4], [2, 6]]) == [2, 2], "snf 2|2")
    check(snf_diag([[1, 1], [0, 2]]) == [1, 2], "snf 1|2")
    check(bareiss_det([[2, 4], [2, 6]]) == 4, "det 4")
    check(lucas(1) == 1 and lucas(5) == 11 and lucas(8) == 47 and lucas(16) == 2207, "lucas")
    check(mul_order(2, 7) == 3 and mul_order(2, 11) == 10 and mul_order(2, 31) == 5, "orders")
    # Jacobsthal divisibility used by the doubling narrative stays integral
    for j in range(0, 40):
        num = (1 << j) - (1 if j % 2 == 0 else -1)
        check(num % 3 == 0, "jacobsthal %d" % j)


def controls() -> None:
    for n in range(3, 25):
        fac_s = snf_diag(op_shift(n))
        check(all(d == 1 for d in fac_s), "shift torsion n=%d %s" % (n, fac_s))
        fac_d = snf_diag(op_dil(n, 2))
        check(all(d == 1 for d in fac_d), "dilation torsion n=%d %s" % (n, fac_d))


def pow2_prediction(k: int) -> int:
    """prod_{j=1}^{k-2} L_{2^j} for k >= 2. Empty product is 1."""
    if k < 2:
        raise SystemExit("bad k")
    prod = 1
    # L_2 = 3, and L_{2m} = L_m^2 - 2 when m is even (m >= 2).
    val = 3
    for _j in range(1, k - 1):
        prod *= val
        val = val * val - 2
    return prod


def foreign_primes(a: int, p: int, nt: list[int], ordr: int) -> list[int]:
    """Primes dividing some invariant factor, outside {p} union primes dividing a^ord-1.

    Aborts the odd part of a factor once it exceeds 10^7, so a huge cofactor is ignored
    rather than mis-labelled. Every returned integer is a certified prime.
    """
    cap = 10_000_000
    found: list[int] = []
    seen: set[int] = set()

    def take(q: int) -> None:
        if q not in seen:
            seen.add(q)
            found.append(q)

    for d in nt:
        x = d
        q = 2
        while q * q <= x and q <= cap:
            while x % q == 0:
                take(q)
                x //= q
            q += 1 if q == 2 else 2
        if x > 1 and x <= cap * cap:
            # x is prime or a product of two primes above the wheel point.
            if x <= cap or is_prime(x):
                take(x)
    base = pow(a, ordr) - 1
    ban = {p}
    y = base
    q = 2
    while q * q <= y and q <= cap:
        while y % q == 0:
            ban.add(q)
            y //= q
        q += 1 if q == 2 else 2
    if y > 1 and (y <= cap or is_prime(y)):
        ban.add(y)
    return [q for q in found if q not in ban]


def flat_shape(nt: list[int], g: int, c: int) -> bool:
    if c <= 0 or g <= 0:
        return False
    if len(nt) != c:
        return False
    for i in range(c - 1):
        if nt[i] != g:
            return False
    prod = 1
    for d in nt:
        prod *= d
    return g ** (c - 1) != 0 and nt[-1] == prod // (g ** (c - 1))


def main() -> None:
    self_test()
    controls()

    # Cache of L records. Keys cover the printed table, the doubling range,
    # the pure 2-power law through 256, and the held-out primes.
    needed: set[tuple[int, int]] = set()
    for n in range(3, 46):
        for alpha in (2, 3, 4):
            needed.add((alpha, n))
    for n in (48, 64, 66, 70, 90, 96, 128, 256):
        needed.add((2, n))
    odd_primes = [p for p in primes_upto(113) if p % 2 == 1]
    held_primes = [127, 131]
    for p in odd_primes + held_primes:
        for alpha in (2, 3, 4):
            if alpha % p != 0:
                needed.add((alpha, p))

    cache: dict[tuple[int, int], tuple[int, int, list[int]]] = {}
    for alpha, n in sorted(needed, key=lambda t: (t[0], t[1])):
        cache[(alpha, n)] = record_L(n, alpha)

    # Product law on odd primes, training through 113, held out at 127 and 131.
    product_hits = 0
    lucas_misses = []
    lucas_split_same_product = []
    foreign_rows = []
    shape_notes = []
    for p in odd_primes + held_primes:
        for alpha in (2, 3, 4):
            if alpha % p == 0:
                continue
            nul, tors, nt = cache[(alpha, p)]
            check(nul == 1, "prime nullity a=%d p=%d nul=%d" % (alpha, p, nul))
            big_p, c, ordr, cont = cycle_defect_data(alpha, p)
            check(big_p == p * tors, "product a=%d p=%d P=%d p*tau=%d" % (alpha, p, big_p, p * tors))
            check(c == (p - 1) // ordr, "cycle count")
            product_hits += 1
            if alpha == 2:
                check((lucas(p) - 1) % p == 0, "Lucas quotient integral p=%d" % p)
                pred = (lucas(p) - 1) // p
                if c == 1:
                    check(tors == pred, "lucas cyclic p=%d" % p)
                    check(nt == [pred] or pred == 1, "lucas shape p=%d %s" % (p, nt))
                else:
                    check(nt and cont == nt[0], "content a=2 p=%d cont=%d nt=%s" % (p, cont, nt))
                    if tors == pred:
                        # Same product as the Lucas quotient, but the group is not cyclic.
                        check(len(nt) > 1, "split prime looked cyclic p=%d" % p)
                        lucas_split_same_product.append((p, pred, c, nt[0], nt[-1]))
                    else:
                        lucas_misses.append((p, pred, tors, c, nt[0], nt[-1]))
                    if c <= 4:
                        check(flat_shape(nt, cont, c), "flat a=2 p=%d c=%d %s" % (p, c, nt))
                    else:
                        check(not flat_shape(nt, cont, c), "nonflat expected p=%d %s" % (p, nt))
            if p <= 47 or (alpha, p) == (4, 17):
                fr = foreign_primes(alpha, p, nt, ordr)
                if fr:
                    foreign_rows.append((alpha, p, ordr, c, nt, fr))
            if (alpha, p) in ((4, 17), (3, 41), (2, 31), (2, 127)):
                shape_notes.append((alpha, p, c, ordr, nt, cont))

    # Doubling law: odd m, tau(L_2, 2m) = L_m * tau(L_2, m). Shape is not multiplied.
    for m in range(3, 46):
        if m % 2 == 0:
            continue
        if (2, m) not in cache or (2, 2 * m) not in cache:
            continue
        pred = lucas(m) * cache[(2, m)][1]
        got = cache[(2, 2 * m)][1]
        check(got == pred, "double m=%d got %d pred %d" % (m, got, pred))

    # Pure powers of two: cyclic of order prod_{j=1}^{k-2} L_{2^j}, k=2..8 (n=4..256).
    for k in range(2, 9):
        n = 1 << k
        nul, tors, nt = cache[(2, n)]
        pred = pow2_prediction(k)
        check(nul == 1, "pow2 nul %d" % n)
        check(tors == pred, "pow2 n=%d tors %d pred %d" % (n, tors, pred))
        if pred == 1:
            check(nt == [], "pow2 trivial shape")
        else:
            check(nt == [pred], "pow2 cyclic n=%d %s" % (n, nt))

    # One explicit shape break for the doubling law (product multiplies, factors do not).
    check(cache[(2, 7)][2] == [2, 2], "shape m=7")
    check(cache[(2, 14)][2] == [2, 58], "shape m=14")
    check(lucas(7) == 29, "L7")
    check(cache[(2, 14)][1] == 29 * cache[(2, 7)][1], "double 7 value")

    # M family, integrity on a short range, constants killed.
    mrecs = []
    for n in range(3, 37):
        for a, b in ((2, 3), (2, 4), (3, 4)):
            mat = op_M(n, a, b)
            fac = snf_diag(mat)
            image = [sum(mat[i][j] for j in range(n)) for i in range(n)]
            check(image == [0] * n, "M constants")
            if n <= 24:
                for p in (2, 3, 5):
                    if p >= n:
                        continue
                    rp = rank_mod(mat, p)
                    predicted = sum(1 for dlt in fac if dlt % p != 0)
                    check(rp == predicted, "rank M n=%d" % n)
            mrecs.append((a, b, n, n - len(fac), torsion_of(fac), nontrivial(fac)))

    # Unchecked closed form past the verified 2-power range.
    # L_64 = L_32^2 - 2, tau(512) = tau(256) * L_64.
    tau256 = cache[(2, 256)][1]
    # L_32 sits inside pow2_prediction(7) / pow2_prediction(6) = L_32.
    l32 = pow2_prediction(7) // pow2_prediction(6)
    check(l32 == lucas(32), "L32")
    l64 = l32 * l32 - 2
    tau512 = tau256 * l64

    print("K1_PRODUCT_HITS %d" % product_hits)
    print("K1_LUCAS_SPLIT_SAME p quot c d1 d_last")
    for row in lucas_split_same_product:
        print("  %d %d %d %d %d" % row)
    print("K1_LUCAS_MISS p lucas_quot tau c d1 d_last")
    for row in lucas_misses:
        print("  %d %d %d %d %d %d" % row)
    print("K1_SHAPE_NOTES a p c ord content nt")
    for alpha, p, c, ordr, nt, cont in shape_notes:
        print("  %d %d %d %d %d %s" % (alpha, p, c, ordr, cont, nt))
    print("K1_FOREIGN a p ord c foreign nt")
    for alpha, p, ordr, c, nt, fr in foreign_rows:
        print("  %d %d %d %d %s %s" % (alpha, p, ordr, c, fr, nt))
    print("K1_POW2")
    for k in range(2, 9):
        n = 1 << k
        print("  n=%d tau=%d" % (n, cache[(2, n)][1]))
    print("K1_PREDICT_UNCHECKED n=512 tau=%d" % tau512)
    print("K1_DOUBLE_SHAPE m=7 nt=%s m=14 nt=%s L7=%d" % (cache[(2, 7)][2], cache[(2, 14)][2], lucas(7)))
    print("K1_HELDOUT")
    for p in held_primes:
        for alpha in (2, 3, 4):
            nul, tors, nt = cache[(alpha, p)]
            print("  L a=%d p=%d nul=%d tau=%d nt=%s" % (alpha, p, nul, tors, nt))
    # primitive-root Lucas values that were checked
    print("K1_LUCAS_CYCLIC")
    for p in odd_primes + held_primes:
        if mul_order(2, p) == p - 1:
            print("  p=%d tau=%d" % (p, cache[(2, p)][1]))
    print("L_TABLE a n nul tau nt")
    for n in range(3, 46):
        for alpha in (2, 3, 4):
            nul, tors, nt = cache[(alpha, n)]
            print("L %d %d %d %d %s" % (alpha, n, nul, tors, nt))
    print("M_TABLE a b n nul tau nt")
    for a, b, n, nul, tors, nt in mrecs:
        print("M %d %d %d %d %d %s" % (a, b, n, nul, tors, nt))
    # paired 2-primary observation at p=31
    print("K1_PAIRED_31 L2 %s M24 %s" % (cache[(2, 31)][2], [rec[5] for rec in mrecs if rec[0] == 2 and rec[1] == 4 and rec[2] == 31][0]))
    print("K1_OK")


if __name__ == "__main__":
    try:
        main()
    except SystemExit as exc:
        if exc.code not in (0, None):
            sys.stderr.write(str(exc) + "\n")
        raise
