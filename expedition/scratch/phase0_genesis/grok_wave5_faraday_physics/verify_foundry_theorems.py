#!/usr/bin/env python3
"""Exact verifier for the dilation-shift theorem and the doubling-equivariant count.

Integer, Fraction, and finite-field arithmetic only. No assert statements.
No floating point.
"""
from __future__ import annotations

from fractions import Fraction


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise SystemExit("FAIL: " + msg)


def egcd(a: int, b: int) -> tuple[int, int, int]:
    if b == 0:
        if a >= 0:
            return a, 1, 0
        return -a, -1, 0
    g, x, y = egcd(b, a % b)
    return g, y, x - (a // b) * y


def v2_odd(n: int) -> tuple[int, int]:
    check(n >= 1, "n >= 1")
    k = 0
    while n % 2 == 0:
        n //= 2
        k += 1
    return k, n


def doubling_cycle_lengths(t: int) -> list[int]:
    """Cycle lengths of y |-> 2y on Z/tZ. t must be odd (the map is then bijective)."""
    check(t >= 1 and t % 2 == 1, "odd t")
    seen = [False] * t
    lens: list[int] = []
    for s in range(t):
        if seen[s]:
            continue
        x = s
        length = 0
        while not seen[x]:
            seen[x] = True
            x = (2 * x) % t
            length += 1
        lens.append(length)
    check(sum(lens) == t, "cycles partition Z/tZ")
    return lens


def term(a: int, c: int, length: int) -> int:
    """a^L + (-1)^{L-1} c^L."""
    if length % 2 == 1:
        return a**length + c**length
    return a**length - c**length


def det_formula(n: int, a: int, c: int) -> int:
    """(-1)^{n-1} a^{n-t} ∏_L (a^L + (-1)^{L-1} c^L), t odd part of n."""
    _k, t = v2_odd(n)
    prod = 1
    for length in doubling_cycle_lengths(t):
        prod *= term(a, c, length)
    sign = -1 if (n % 2 == 0) else 1
    return sign * (a ** (n - t)) * prod


def phi_matrix(n: int, a: int, c: int) -> list[list[int]]:
    """(Φu)_i = a u_{i+1} + c u_{2i} on Z/nZ."""
    m = [[0] * n for _ in range(n)]
    for i in range(n):
        m[i][(i + 1) % n] += a
        m[i][(2 * i) % n] += c
    return m


def shift_matrix(n: int) -> list[list[int]]:
    m = [[0] * n for _ in range(n)]
    for i in range(n):
        m[i][(i + 1) % n] = 1
    return m


def dilation_matrix(n: int) -> list[list[int]]:
    m = [[0] * n for _ in range(n)]
    for i in range(n):
        m[i][(2 * i) % n] += 1
    return m


def mat_mul(a: list[list[int]], b: list[list[int]]) -> list[list[int]]:
    n = len(a)
    p = len(b[0])
    mid = len(b)
    out = [[0] * p for _ in range(n)]
    for i in range(n):
        for k in range(mid):
            aik = a[i][k]
            if aik == 0:
                continue
            row = out[i]
            bk = b[k]
            for j in range(p):
                row[j] += aik * bk[j]
    return out


def mat_add_scaled(a: list[list[int]], b: list[list[int]], s: int) -> list[list[int]]:
    n = len(a)
    return [[a[i][j] + s * b[i][j] for j in range(n)] for i in range(n)]


def det_frac(rows: list[list[int]]) -> int:
    n = len(rows)
    if n == 0:
        return 1
    m = [[Fraction(x) for x in row] for row in rows]
    sign = 1
    for col in range(n):
        piv = None
        for i in range(col, n):
            if m[i][col] != 0:
                piv = i
                break
        if piv is None:
            return 0
        if piv != col:
            m[col], m[piv] = m[piv], m[col]
            sign = -sign
        pivv = m[col][col]
        for i in range(col + 1, n):
            factor = m[i][col] / pivv
            if factor == 0:
                continue
            for j in range(col, n):
                m[i][j] -= factor * m[col][j]
    d = Fraction(sign)
    for i in range(n):
        d *= m[i][i]
    check(d.denominator == 1, "determinant left Q")
    return int(d)


def rank_mod_p(rows: list[list[int]], p: int) -> int:
    n = len(rows)
    if n == 0:
        return 0
    m = [[x % p for x in row] for row in rows]
    rank = 0
    col = 0
    while rank < n and col < n:
        piv = None
        for i in range(rank, n):
            if m[i][col] % p != 0:
                piv = i
                break
        if piv is None:
            col += 1
            continue
        m[rank], m[piv] = m[piv], m[rank]
        inv = pow(m[rank][col], -1, p)
        for j in range(col, n):
            m[rank][j] = (m[rank][j] * inv) % p
        for i in range(n):
            if i != rank and m[i][col] % p != 0:
                factor = m[i][col]
                for j in range(col, n):
                    m[i][j] = (m[i][j] - factor * m[rank][j]) % p
        rank += 1
        col += 1
    return rank


def bad_cycle_count(n: int, a: int, c: int, p: int) -> int:
    _k, t = v2_odd(n)
    count = 0
    for length in doubling_cycle_lengths(t):
        if term(a, c, length) % p == 0:
            count += 1
    return count


def predicted_nullity(n: int, a: int, c: int, p: int) -> int:
    aa = a % p
    cc = c % p
    if aa == 0 and cc == 0:
        return n
    if aa == 0:
        if n % 2 == 0:
            return n // 2
        return 0
    return bad_cycle_count(n, a, c, p)


# ----- Q(sqrt(2)) as pairs of Fractions: p + q*sqrt(2) -----

Q2 = tuple[Fraction, Fraction]


def q2(p: int | Fraction, q: int | Fraction = 0) -> Q2:
    return (Fraction(p), Fraction(q))


def q2_add(u: Q2, v: Q2) -> Q2:
    return (u[0] + v[0], u[1] + v[1])


def q2_sub(u: Q2, v: Q2) -> Q2:
    return (u[0] - v[0], u[1] - v[1])


def q2_mul(u: Q2, v: Q2) -> Q2:
    return (u[0] * v[0] + 2 * u[1] * v[1], u[0] * v[1] + u[1] * v[0])


def q2_neg(u: Q2) -> Q2:
    return (-u[0], -u[1])


def q2_is_zero(u: Q2) -> bool:
    return u[0] == 0 and u[1] == 0


def q2_inv(u: Q2) -> Q2:
    # (p+q√2)^{-1} = (p-q√2)/(p^2-2q^2)
    norm = u[0] * u[0] - 2 * u[1] * u[1]
    check(norm != 0, "Q2 inverse of zero")
    return (u[0] / norm, -u[1] / norm)


def q2_pow_int(u: Q2, exp: int) -> Q2:
    check(exp >= 0, "neg power")
    result: Q2 = (Fraction(1), Fraction(0))
    base = u
    e = exp
    while e:
        if e & 1:
            result = q2_mul(result, base)
        base = q2_mul(base, base)
        e >>= 1
    return result


def det_formula_q2(n: int, a: Q2, c: Q2) -> Q2:
    _k, t = v2_odd(n)
    prod: Q2 = (Fraction(1), Fraction(0))
    for length in doubling_cycle_lengths(t):
        al = q2_pow_int(a, length)
        cl = q2_pow_int(c, length)
        if length % 2 == 1:
            prod = q2_mul(prod, q2_add(al, cl))
        else:
            prod = q2_mul(prod, q2_sub(al, cl))
    sign = -1 if n % 2 == 0 else 1
    power = q2_pow_int(a, n - t)
    out = q2_mul(power, prod)
    if sign < 0:
        out = q2_neg(out)
    return out


def phi_q2(n: int, a: Q2, c: Q2) -> list[list[Q2]]:
    zero: Q2 = (Fraction(0), Fraction(0))
    m = [[zero for _ in range(n)] for _ in range(n)]
    for i in range(n):
        j1 = (i + 1) % n
        j2 = (2 * i) % n
        m[i][j1] = q2_add(m[i][j1], a)
        m[i][j2] = q2_add(m[i][j2], c)
    return m


def det_q2(rows: list[list[Q2]]) -> Q2:
    n = len(rows)
    zero: Q2 = (Fraction(0), Fraction(0))
    one: Q2 = (Fraction(1), Fraction(0))
    m = [row[:] for row in rows]
    sign = 1
    for col in range(n):
        piv = None
        for i in range(col, n):
            if not q2_is_zero(m[i][col]):
                piv = i
                break
        if piv is None:
            return zero
        if piv != col:
            m[col], m[piv] = m[piv], m[col]
            sign = -sign
        pivv = m[col][col]
        inv = q2_inv(pivv)
        for i in range(col + 1, n):
            if q2_is_zero(m[i][col]):
                continue
            factor = q2_mul(m[i][col], inv)
            for j in range(col, n):
                m[i][j] = q2_sub(m[i][j], q2_mul(factor, m[col][j]))
    d = one
    for i in range(n):
        d = q2_mul(d, m[i][i])
    if sign < 0:
        d = q2_neg(d)
    return d


def mat_vec_mod(rows: list[list[int]], v: list[int], p: int) -> list[int]:
    n = len(rows)
    return [sum(rows[i][j] * v[j] for j in range(n)) % p for i in range(n)]


def independent_mod(vecs: list[list[int]], p: int) -> bool:
    if not vecs:
        return True
    n = len(vecs[0])
    m = [row[:] for row in vecs]
    r = 0
    col = 0
    while r < len(m) and col < n:
        piv = None
        for i in range(r, len(m)):
            if m[i][col] % p != 0:
                piv = i
                break
        if piv is None:
            col += 1
            continue
        m[r], m[piv] = m[piv], m[r]
        inv = pow(m[r][col], -1, p)
        for j in range(col, n):
            m[r][j] = (m[r][j] * inv) % p
        for i in range(len(m)):
            if i != r and m[i][col] % p != 0:
                factor = m[i][col]
                for j in range(col, n):
                    m[i][j] = (m[i][j] - factor * m[r][j]) % p
        r += 1
        col += 1
    return r == len(vecs)


def kernel_basis_from_cycles(n: int, a: int, c: int, p: int) -> list[list[int]]:
    """Explicit kernel of aS+cD over F_p when a % p != 0, from the y=i-2 coordinate."""
    check(a % p != 0, "a unit required for this basis")
    _k, t = v2_odd(n)
    k = _k
    rho = (-c * pow(a, -1, p)) % p
    # Cycles of ×2 on H = 2^k Z/nZ, represented as y = 2^k * r, r in Z/tZ.
    seen = [False] * t
    basis: list[list[int]] = []
    for r0 in range(t):
        if seen[r0]:
            continue
        cyc_r = []
        r = r0
        while not seen[r]:
            seen[r] = True
            cyc_r.append(r)
            r = (2 * r) % t
        length = len(cyc_r)
        if term(a, c, length) % p != 0:
            continue
        # w on this cycle: w(z) = rho * w(2z), so w(2z) = rho^{-1} w(z) if rho != 0.
        # If the cycle is bad and a != 0, rho^L = 1, hence rho != 0.
        check(rho % p != 0, "bad cycle with rho 0")
        rho_inv = pow(rho, -1, p)
        w_on_h = {}
        val = 1
        for step, r in enumerate(cyc_r):
            y = (pow(2, k, n) * r) % n
            w_on_h[y] = val
            val = (val * rho_inv) % p
        check(val % p == 1, "cycle did not close")
        w = [0] * n
        for y in range(n):
            img = (pow(2, k, n) * y) % n
            # w(y) = rho^k * w(2^k y)
            w[y] = (pow(rho, k, p) * w_on_h.get(img, 0)) % p
        v = [w[(i - 2) % n] for i in range(n)]
        basis.append(v)
    return basis


# ----- equivariant maps h(f(x)) = sigma(h(x)) -----

def count_equivariant(f: list[int], sigma: list[int], budget: list[int]) -> int:
    """Count h with h(f(x)) = sigma(h(x)). budget[0] is remaining node budget.
    Returns -1 if the budget is exhausted before the search finishes.
    """
    n = len(f)
    m = len(sigma)
    h = [0] * n
    count = [0]
    dead = [False]

    def rec(pos: int) -> None:
        if dead[0]:
            return
        if pos == n:
            count[0] += 1
            return
        req = None
        for i in range(pos):
            if f[i] == pos:
                image = sigma[h[i]]
                if req is None:
                    req = image
                elif req != image:
                    return
        cands = [req] if req is not None else range(m)
        for g in cands:
            budget[0] -= 1
            if budget[0] < 0:
                dead[0] = True
                return
            h[pos] = g
            j = f[pos]
            if j <= pos and h[j] != sigma[g]:
                continue
            rec(pos + 1)

    rec(0)
    if dead[0]:
        return -1
    return count[0]


def doubling_function(n: int) -> list[int]:
    return [(2 * i) % n for i in range(n)]


def fix_iterates(sigma: list[int], steps: int) -> int:
    m = len(sigma)
    count = 0
    for g in range(m):
        x = g
        for _ in range(steps):
            x = sigma[x]
        if x == g:
            count += 1
    return count


def preimage_sizes(sigma: list[int]) -> list[int]:
    m = len(sigma)
    sizes = [0] * m
    for g in range(m):
        sizes[sigma[g]] += 1
    return sizes


def n_k0(sigma: list[int], length: int) -> int:
    return fix_iterates(sigma, length)


def n_k1(sigma: list[int], length: int) -> int:
    """∑_{g: σ^L(g)=g} ∏_{j=0}^{L-1} |σ^{-1}(σ^{j+1}(g))|."""
    sizes = preimage_sizes(sigma)
    m = len(sigma)
    total = 0
    for g in range(m):
        x = g
        ok = True
        images = []
        for _ in range(length):
            x = sigma[x]
            images.append(x)
        if x != g:
            ok = False
        if not ok:
            continue
        prod = 1
        for z in images:
            prod *= sizes[z]
        total += prod
    return total


def model_function(k: int, length: int) -> list[int]:
    """φ(α, j) = (2α mod 2^k, j+1 mod L) on a flat index α + 2^k * j."""
    mod = 1 << k
    n = mod * length
    f = [0] * n
    for a in range(mod):
        for j in range(length):
            na = (2 * a) % mod
            nj = (j + 1) % length
            f[a + mod * j] = na + mod * nj
    return f


def formula_odd(n: int, sigma: list[int]) -> int:
    check(n % 2 == 1, "odd n")
    prod = 1
    for length in doubling_cycle_lengths(n):
        prod *= fix_iterates(sigma, length)
    return prod


def component_product(n: int, sigma: list[int], budget_each: int) -> int:
    k, t = v2_odd(n)
    prod = 1
    for length in doubling_cycle_lengths(t):
        got = count_equivariant(model_function(k, length), sigma, [budget_each])
        if got < 0:
            return -1
        prod *= got
    return prod


# ----- small groups and monoids as squaring maps -----

def mul_perms(elems: list[tuple[int, ...]]) -> tuple[list[list[int]], int]:
    index = {p: i for i, p in enumerate(elems)}
    n = len(elems)
    table = [[0] * n for _ in range(n)]
    for i, a in enumerate(elems):
        for j, b in enumerate(elems):
            table[i][j] = index[tuple(a[b[t]] for t in range(len(a)))]
    ident = index[tuple(range(len(elems[0])))]
    return table, ident


def all_perms(k: int) -> list[tuple[int, ...]]:
    if k == 0:
        return [()]
    out = []
    for p in all_perms(k - 1):
        for i in range(k):
            out.append(p[:i] + (k - 1,) + p[i:])
    return out


def even_perms(k: int) -> list[tuple[int, ...]]:
    def is_even(p: tuple[int, ...]) -> bool:
        inv = 0
        for i in range(len(p)):
            for j in range(i + 1, len(p)):
                if p[i] > p[j]:
                    inv += 1
        return inv % 2 == 0

    return [p for p in all_perms(k) if is_even(p)]


def square_map(table: list[list[int]]) -> list[int]:
    return [table[g][g] for g in range(len(table))]


def q8_table() -> tuple[list[list[int]], int]:
    names = [(0, 0), (1, 0), (0, 1), (1, 1), (0, 2), (1, 2), (0, 3), (1, 3)]
    base = {
        (0, 0): (0, 0),
        (0, 1): (0, 1),
        (0, 2): (0, 2),
        (0, 3): (0, 3),
        (1, 0): (0, 1),
        (1, 1): (1, 0),
        (1, 2): (0, 3),
        (1, 3): (1, 2),
        (2, 0): (0, 2),
        (2, 1): (1, 3),
        (2, 2): (1, 0),
        (2, 3): (0, 1),
        (3, 0): (0, 3),
        (3, 1): (0, 2),
        (3, 2): (1, 1),
        (3, 3): (1, 0),
    }
    idx = {nm: i for i, nm in enumerate(names)}
    n = 8
    table = [[0] * n for _ in range(n)]
    for i, (sa, ua) in enumerate(names):
        for j, (sb, ub) in enumerate(names):
            sg, w = base[(ua, ub)]
            table[i][j] = idx[((sa + sb + sg) % 2, w)]
    return table, 0


def dihedral_table(rotations: int) -> tuple[list[list[int]], int]:
    """Dih with `rotations` rotations, order 2*rotations.
    Elements (i, 0) = r^i, (i, 1) = r^i s.
    """
    elems = [(i, s) for s in (0, 1) for i in range(rotations)]
    idx = {e: k for k, e in enumerate(elems)}

    def mul(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
        i, si = a
        j, sj = b
        if si == 0 and sj == 0:
            return ((i + j) % rotations, 0)
        if si == 0 and sj == 1:
            return ((i + j) % rotations, 1)
        if si == 1 and sj == 0:
            return ((i - j) % rotations, 1)
        return ((i - j) % rotations, 0)

    n = len(elems)
    table = [[0] * n for _ in range(n)]
    for a in elems:
        for b in elems:
            table[idx[a]][idx[b]] = idx[mul(a, b)]
    return table, idx[(0, 0)]


def heisenberg_table(p: int) -> tuple[list[list[int]], int]:
    elems = [(x, y, z) for x in range(p) for y in range(p) for z in range(p)]
    idx = {e: i for i, e in enumerate(elems)}
    n = len(elems)
    table = [[0] * n for _ in range(n)]
    for x, y, z in elems:
        for xp, yp, zp in elems:
            table[idx[(x, y, z)]][idx[(xp, yp, zp)]] = idx[
                ((x + xp) % p, (y + yp) % p, (z + zp + x * yp) % p)
            ]
    return table, idx[(0, 0, 0)]


def cyclic_table(m: int) -> tuple[list[list[int]], int]:
    table = [[(i + j) % m for j in range(m)] for i in range(m)]
    return table, 0


def group_power_eq(table: list[list[int]], ident: int, steps_exp: int, g: int) -> bool:
    """Return whether g^{steps_exp} = e, by repeated multiplication."""
    x = ident
    # compute g^{steps_exp}
    # repeated squaring on the group
    base = g
    e = steps_exp
    acc = ident
    while e:
        if e & 1:
            acc = table[acc][base]
        base = table[base][base]
        e >>= 1
    return acc == x and acc == ident


def count_torsion(table: list[list[int]], ident: int, exponent: int) -> int:
    return sum(1 for g in range(len(table)) if group_power_eq(table, ident, exponent, g))


def monoid_square(mod: int) -> list[int]:
    return [(g * g) % mod for g in range(mod)]


def run_structural() -> None:
    # Φ = S (a I + c S^{-1} D) and the coordinate y = i-2 conjugates S^{-1}D to ×2.
    for n in (1, 2, 3, 4, 5, 6, 8, 9, 15, 16, 21, 27, 32):
        s = shift_matrix(n)
        d = dilation_matrix(n)
        # S^{-1} is the matrix of u_i |-> u_{i-1}, so column i-1.
        sinv = [[0] * n for _ in range(n)]
        for i in range(n):
            sinv[i][(i - 1) % n] = 1
        q = mat_mul(sinv, d)
        for i in range(n):
            for j in range(n):
                expect = 1 if j == (2 * (i - 1)) % n else 0
                check(q[i][j] == expect, f"Q entry n={n}")
        for a, c in ((1, 1), (2, -3), (0, 5), (-4, 4)):
            left = phi_matrix(n, a, c)
            right = mat_mul(s, mat_add_scaled([[a if i == j else 0 for j in range(n)] for i in range(n)], q, c))
            check(left == right, f"factorization n={n} a={a} c={c}")
        # recurrent points of y |-> 2y are exactly the subgroup 2^k Z/nZ
        k, t = v2_odd(n)
        seen = [0] * n
        for start in range(n):
            x = start
            for _ in range(n + 2):
                x = (2 * x) % n
            # now on the recurrent component
            y = x
            for _ in range(n + 2):
                seen[y] = 1
                y = (2 * y) % n
        rec = [i for i in range(n) if seen[i]]
        check(len(rec) == t, f"recurrent size n={n}")
        subgroup = [(pow(2, k, n) * r) % n for r in range(t)]
        check(sorted(rec) == sorted(set(subgroup)), f"recurrent = 2^k Z/n n={n}")


def run_det_integer() -> None:
    # Training residues from the miner sweep, then a holdout list the sweep did not use
    # as a determinant certificate: primes, prime powers, mixed 2-powers.
    training = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 21]
    holdout = [17, 19, 23, 25, 27, 29, 31, 32, 35, 45, 48, 49, 63, 64, 75, 81, 105]
    coeffs = [
        (0, 0),
        (0, 1),
        (0, -1),
        (1, 0),
        (1, 1),
        (1, -1),
        (2, 1),
        (2, -3),
        (-2, 3),
        (3, 2),
        (4, -1),
        (-5, 5),
        (6, 1),
        (1, 7),
        (-3, -3),
    ]
    # Full coefficient grid on moderate n. Large n gets a thinner grid.
    checked = 0
    for n in training + holdout:
        use = coeffs if n <= 32 else [(0, 1), (1, 0), (1, 1), (1, -1), (2, -3), (-4, 5), (3, 1)]
        for a, c in use:
            got = det_frac(phi_matrix(n, a, c))
            pred = det_formula(n, a, c)
            check(got == pred, f"det n={n} a={a} c={c} got={got} pred={pred}")
            checked += 1
    # Composite moduli: the integer identity reduces.
    for n in (9, 16, 27, 32, 45):
        for a, c in ((3, 5), (8, 8), (7, -2), (15, 1)):
            raw = det_formula(n, a, c)
            for mod in (4, 6, 8, 9, 12, 15, 16, 105):
                got = det_frac(phi_matrix(n, a, c))
                check(got % mod == raw % mod, f"mod det n={n} m={mod}")
                checked += 1
    check(checked > 200, "det grid too small")
    print(f"det-integer checks {checked}", flush=True)


def run_det_q2() -> None:
    samples = [
        (q2(0), q2(1)),
        (q2(1), q2(0)),
        (q2(1), q2(1)),
        (q2(1), q2(-1)),
        (q2(1, 1), q2(1, -1)),  # 1+√2, 1-√2
        (q2(0, 1), q2(3)),  # √2, 3
        (q2(2, 1), q2(-1, 3)),
        (q2(-4, 2), q2(4, -2)),
        (q2(3, -1), q2(0, 1)),
    ]
    checked = 0
    for n in (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 16):
        for a, c in samples:
            got = det_q2(phi_q2(n, a, c))
            pred = det_formula_q2(n, a, c)
            check(got == pred, f"Q2 det n={n} got={got} pred={pred}")
            checked += 1
    print(f"det-Qsqrt2 checks {checked}", flush=True)


def run_corank() -> None:
    primes = (2, 3, 5, 7, 11)
    ns = [
        1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16,
        17, 21, 23, 24, 25, 27, 28, 31, 32, 33, 35, 45, 48, 49,
    ]
    checked = 0
    constructed = 0
    for p in primes:
        for n in ns:
            for a in range(p):
                for c in range(p):
                    rows = phi_matrix(n, a, c)
                    nullity = n - rank_mod_p(rows, p)
                    pred = predicted_nullity(n, a, c, p)
                    check(nullity == pred, f"nullity p={p} n={n} a={a} c={c} got={nullity} pred={pred}")
                    checked += 1
                    if a % p != 0 and pred > 0 and n <= 21 and p <= 7:
                        basis = kernel_basis_from_cycles(n, a, c, p)
                        check(len(basis) == pred, f"basis count p={p} n={n}")
                        for v in basis:
                            image = mat_vec_mod(rows, v, p)
                            check(all(x % p == 0 for x in image), f"basis vector not in kernel p={p} n={n}")
                        check(independent_mod(basis, p), f"basis dependent p={p} n={n}")
                        constructed += 1
    # a=0 boundary, explicit support on odd indices
    for p in primes:
        for n in (2, 4, 6, 8, 14, 16, 22, 32):
            rows = phi_matrix(n, 0, 1)
            basis = []
            for i in range(n):
                if i % 2 == 1:
                    v = [0] * n
                    v[i] = 1
                    basis.append(v)
                    image = mat_vec_mod(rows, v, p)
                    check(all(x % p == 0 for x in image), "odd indicator not in kernel")
            check(len(basis) == n // 2, "odd count")
            check(independent_mod(basis, p), "odd indicators dependent")
    print(f"corank checks {checked} explicit bases {constructed}", flush=True)


def run_equivariant() -> None:
    # Arbitrary self-maps, including non-group squaring rules.
    sigmas = {
        "id3": [0, 1, 2],
        "cycle3": [1, 2, 0],
        "const0": [0, 0, 0, 0],
        "uneven5": [0, 0, 1, 2, 1],
        "shift4": [1, 2, 3, 0],
        "mixed6": [1, 0, 2, 5, 4, 3],
        "fiber4": [0, 0, 0, 1],
        "z8sq": monoid_square(8),
        "z9sq": monoid_square(9),
        "z15sq": monoid_square(15),
    }
    # Odd n: product of Fix(σ^L) against an independent search.
    odd_ns = [1, 3, 5, 7, 9, 11, 15, 21]
    odd_checked = 0
    for name, sigma in sigmas.items():
        for n in odd_ns:
            # Skip searches whose free-cycle envelope is huge.
            cycles = doubling_cycle_lengths(n)
            if len(sigma) ** len(cycles) > 400_000:
                continue
            pred = formula_odd(n, sigma)
            got = count_equivariant(doubling_function(n), sigma, [2_000_000])
            check(got >= 0, f"budget exhausted odd {name} n={n}")
            check(got == pred, f"odd hom {name} n={n} got={got} pred={pred}")
            odd_checked += 1
    check(odd_checked >= 40, "too few odd hom checks")

    # k=0 and k=1 closed forms against the model graph.
    closed = 0
    for name, sigma in sigmas.items():
        for length in (1, 2, 3, 4, 5, 6):
            pred0 = n_k0(sigma, length)
            got0 = count_equivariant(model_function(0, length), sigma, [500_000])
            check(got0 == pred0, f"k0 {name} L={length}")
            pred1 = n_k1(sigma, length)
            if len(sigma) ** length > 300_000:
                continue
            got1 = count_equivariant(model_function(1, length), sigma, [2_000_000])
            check(got1 >= 0, f"budget k1 {name} L={length}")
            check(got1 == pred1, f"k1 {name} L={length} got={got1} pred={pred1}")
            closed += 1
    check(closed >= 30, "too few closed-form checks")

    # Factorization through odd-part cycles, including k>=2.
    factor_ns = [2, 4, 6, 8, 10, 12, 14, 18, 20, 24, 28]
    factor_checked = 0
    small_sigmas = ["id3", "cycle3", "const0", "uneven5", "shift4", "fiber4", "mixed6", "z8sq"]
    for name in small_sigmas:
        sigma = sigmas[name]
        for n in factor_ns:
            # Odds are never in the image of ×2, so the search can branch once
            # per odd site. Skip envelopes that cannot finish inside the budget.
            if len(sigma) ** (n // 2) > 80_000:
                continue
            full = count_equivariant(doubling_function(n), sigma, [4_000_000])
            prod = component_product(n, sigma, 2_000_000)
            check(full >= 0 and prod >= 0, f"budget factor {name} n={n}")
            check(full == prod, f"factor {name} n={n} full={full} prod={prod}")
            factor_checked += 1
    check(factor_checked >= 25, "too few factorization checks")
    print(
        f"equivariant odd {odd_checked} closed {closed} factor {factor_checked}",
        flush=True,
    )


def run_group_corollary() -> None:
    """Group squaring is the special case σ(g)=g^2. The fixed-point form
    equals the torsion count |{g: g^{2^L-1}=e}|, and it matches brute search.
    The off-by-one count |{g: g^{2^L-1}=g}| does not.
    """
    groups: dict[str, tuple[list[list[int]], int]] = {
        "C2": cyclic_table(2),
        "C5": cyclic_table(5),
        "C8": cyclic_table(8),
        "C11": cyclic_table(11),
        "S3": mul_perms(all_perms(3)),
        "A4": mul_perms(even_perms(4)),
        "Q8": q8_table(),
        "D5": dihedral_table(5),  # order 10, unseen in the miner sweep
        "D7": dihedral_table(7),  # order 14
        "D4": dihedral_table(4),  # order 8, not Q8
        "Heis3": heisenberg_table(3),
        "Heis5": heisenberg_table(5),
    }
    # Miner training brutes (odd n) that their exponent missed.
    miner_odd_brute = {
        ("S3", 1): 1,
        ("S3", 3): 3,
        ("S3", 5): 3,
        ("S3", 7): 1,
        ("A4", 1): 1,
        ("A4", 3): 9,
        ("A4", 5): 9,
        ("A4", 7): 1,
        ("Q8", 1): 1,
        ("Q8", 3): 1,
        ("Q8", 5): 1,
        ("Q8", 7): 1,
        ("Heis3", 1): 1,
        ("Heis3", 3): 27,
        ("Heis3", 5): 27,
        ("Heis3", 7): 1,
    }
    miner_even_brute = {
        ("S3", 2): 4,
        ("S3", 4): 16,
        ("S3", 6): 72,
        ("A4", 2): 4,
        ("A4", 4): 16,
        ("A4", 6): 96,
        ("Q8", 2): 2,
        ("Q8", 4): 40,
        ("Q8", 6): 8,
        ("Heis3", 2): 1,
        ("Heis3", 4): 1,
        ("Heis3", 6): 27,
    }
    checked = 0
    disagreed = 0
    for name, (table, ident) in groups.items():
        sigma = square_map(table)
        for n, brute in list(miner_odd_brute.items()):
            if n[0] != name:
                continue
            nn = n[1]
            pred = formula_odd(nn, sigma)
            # torsion form
            tor = 1
            for length in doubling_cycle_lengths(nn):
                tor *= count_torsion(table, ident, (1 << length) - 1)
            check(pred == tor, f"torsion vs fix {name} n={nn}")
            check(pred == brute, f"miner brute {name} n={nn} pred={pred} brute={brute}")
            # the shifted exponent used in the training sweep
            wrong = 1
            for length in doubling_cycle_lengths(nn):
                wrong *= count_torsion(table, ident, (1 << length) - 2 if length else 0)
            # 2^L - 2 = (2^L - 1) - 1. For L=1, 2^1-2=0, and g^0=e for every g, so the
            # wrong count multiplies by |G|. That is exactly the miner prediction bug.
            if wrong != brute:
                disagreed += 1
            got = count_equivariant(doubling_function(nn), sigma, [2_000_000])
            check(got == pred, f"group brute {name} n={nn} got={got}")
            checked += 1
        for key, brute in miner_even_brute.items():
            if key[0] != name:
                continue
            nn = key[1]
            got = count_equivariant(doubling_function(nn), sigma, [3_000_000])
            prod = component_product(nn, sigma, 1_000_000)
            check(got == brute, f"even miner {name} n={nn} got={got} brute={brute}")
            check(prod == brute, f"even factor {name} n={nn} prod={prod}")
            if nn == 2 * (nn // 2) and (nn // 2) % 2 == 1:
                # k=1: closed form
                k, t = v2_odd(nn)
                check(k == 1, "expected k=1")
                closed = 1
                for length in doubling_cycle_lengths(t):
                    closed *= n_k1(sigma, length)
                check(closed == brute, f"k1 closed {name} n={nn}")
            checked += 1

    # Unseen groups, odd holdout n, formula vs search.
    unseen_odd = {
        "C11": [1, 3, 5, 11],
        "D5": [1, 3, 5, 9],
        "D7": [1, 3, 5],
        "D4": [1, 3, 5, 7, 9, 15],
        "Heis5": [1, 3, 5],
        "C8": [1, 3, 5, 9, 15],
    }
    for name, ns in unseen_odd.items():
        table, ident = groups[name]
        sigma = square_map(table)
        for n in ns:
            cycles = doubling_cycle_lengths(n)
            if len(sigma) ** len(cycles) > 400_000:
                continue
            pred = formula_odd(n, sigma)
            tor = 1
            for length in cycles:
                tor *= count_torsion(table, ident, (1 << length) - 1)
            check(pred == tor, f"unseen torsion {name} n={n}")
            got = count_equivariant(doubling_function(n), sigma, [2_000_000])
            check(got == pred, f"unseen brute {name} n={n} got={got} pred={pred}")
            checked += 1

    # Unseen even n on a small nonabelian group: D5 order 10, D4 order 8.
    for name, ns in (("D5", [2, 4, 6, 10]), ("D4", [2, 4, 6, 8, 12])):
        sigma = square_map(groups[name][0])
        for n in ns:
            k, t = v2_odd(n)
            cycles = doubling_cycle_lengths(t)
            if len(sigma) ** sum(max(1, length) for length in cycles) > 200_000 and n > 6:
                # still try; the forcing search is much smaller than this envelope
                pass
            full = count_equivariant(doubling_function(n), sigma, [3_000_000])
            prod = component_product(n, sigma, 1_000_000)
            check(full >= 0 and prod >= 0, f"budget unseen even {name} n={n}")
            check(full == prod, f"unseen factor {name} n={n} full={full} prod={prod}")
            checked += 1

    check(disagreed >= 8, "off-by-one exponent never disagreed")
    print(f"group corollary checks {checked} off-by-one disagreements {disagreed}", flush=True)


def run_self_tiny() -> None:
    check(det_frac([[1, 2], [3, 4]]) == -2, "2x2")
    check(det_frac([[2, 0], [0, 3]]) == 6, "diag")
    check(det_frac([[1, 1], [1, 1]]) == 0, "singular")
    check(det_formula(1, 0, 0) == 0, "n1 zero")
    check(det_formula(1, 2, 5) == 7, "n1")
    check(det_formula(2, 1, 1) == -2, "n2")
    check(det_formula(3, 1, 1) == (1 + 1) * (1 - 1), "n3")
    # n=3 cycles L=1,2: (a+c)(a^2-c^2)
    check(det_formula(3, 2, 1) == (2 + 1) * (4 - 1), "n3 coeffs")
    check(doubling_cycle_lengths(1) == [1], "c1")
    check(sorted(doubling_cycle_lengths(7)) == [1, 3, 3], "c7")
    check(sorted(doubling_cycle_lengths(15)) == [1, 2, 4, 4, 4], "c15")
    print("tiny checks ok", flush=True)


def main() -> None:
    run_self_tiny()
    run_structural()
    print("structural ok", flush=True)
    run_det_integer()
    run_det_q2()
    run_corank()
    run_equivariant()
    run_group_corollary()
    print("ALL CHECKS PASSED", flush=True)


if __name__ == "__main__":
    main()
