#!/usr/bin/env python3
"""Independent exact-integer guillotine for the SNF / kink / Euler candidates.

No shared routines with the miner or the foundry. Integer arithmetic only.
No assert statements. Entry point prints a deterministic ledger.
"""

from __future__ import annotations


def fail(msg: str) -> None:
    raise SystemExit("FAIL " + msg)


def gcd(a: int, b: int) -> int:
    while b:
        a, b = b, a % b
    return a if a >= 0 else -a


def egcd(a: int, b: int) -> tuple[int, int, int]:
    x0, x1 = 1, 0
    y0, y1 = 0, 1
    while b:
        q = a // b
        a, b = b, a - q * b
        x0, x1 = x1, x0 - q * x1
        y0, y1 = y1, y0 - q * y1
    if a < 0:
        return -a, -x0, -y0
    return a, x0, y0


def matmul(a: list[list[int]], b: list[list[int]]) -> list[list[int]]:
    m = len(a)
    k = len(b)
    n = len(b[0]) if k else 0
    c = [[0] * n for _ in range(m)]
    for i in range(m):
        ai = a[i]
        ci = c[i]
        for t in range(k):
            ait = ai[t]
            if ait == 0:
                continue
            bt = b[t]
            for j in range(n):
                ci[j] += ait * bt[j]
    return c


def rank_mod(mat: list[list[int]], p: int) -> int:
    a = [[x % p for x in row] for row in mat]
    m = len(a)
    n = len(a[0])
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
            if piv != r:
                a[r], a[piv] = a[piv], a[r]
            inv = pow(a[r][col], -1, p)
            rr = a[r]
            for j in range(col, n):
                rr[j] = (rr[j] * inv) % p
            for i in range(m):
                if i == r:
                    continue
                f = a[i][col]
                if f:
                    ri = a[i]
                    for j in range(col, n):
                        ri[j] = (ri[j] - f * rr[j]) % p
            rank += 1
            col += 1
            break
    return rank


def snf(mat: list[list[int]]) -> list[int]:
    """Nonzero Smith factors, certified by P * A * Q = diagonal."""
    orig = [row[:] for row in mat]
    m = len(mat)
    n = len(mat[0])
    a = [row[:] for row in mat]
    p_left = [[1 if i == j else 0 for j in range(m)] for i in range(m)]
    q_right = [[1 if i == j else 0 for j in range(n)] for i in range(n)]

    def row_swap(i: int, j: int) -> None:
        if i != j:
            a[i], a[j] = a[j], a[i]
            p_left[i], p_left[j] = p_left[j], p_left[i]

    def col_swap(i: int, j: int) -> None:
        if i == j:
            return
        for r in range(m):
            a[r][i], a[r][j] = a[r][j], a[r][i]
        for r in range(n):
            q_right[r][i], q_right[r][j] = q_right[r][j], q_right[r][i]

    def row_add(i: int, j: int, q: int) -> None:
        if q == 0:
            return
        ai, aj = a[i], a[j]
        for c in range(n):
            ai[c] += q * aj[c]
        pi, pj = p_left[i], p_left[j]
        for c in range(m):
            pi[c] += q * pj[c]

    def col_add(i: int, j: int, q: int) -> None:
        if q == 0:
            return
        for r in range(m):
            a[r][i] += q * a[r][j]
        for r in range(n):
            q_right[r][i] += q * q_right[r][j]

    def row_neg(i: int) -> None:
        for c in range(n):
            a[i][c] = -a[i][c]
        for c in range(m):
            p_left[i][c] = -p_left[i][c]

    def bezout_rows(i: int, j: int) -> None:
        pivot = a[i][i]
        entry = a[j][i]
        g, x, y = egcd(pivot, entry)
        eg = entry // g
        pg = pivot // g
        new_i = [x * a[i][c] + y * a[j][c] for c in range(n)]
        new_j = [-eg * a[i][c] + pg * a[j][c] for c in range(n)]
        a[i] = new_i
        a[j] = new_j
        np_i = [x * p_left[i][c] + y * p_left[j][c] for c in range(m)]
        np_j = [-eg * p_left[i][c] + pg * p_left[j][c] for c in range(m)]
        p_left[i] = np_i
        p_left[j] = np_j

    def bezout_cols(i: int, j: int) -> None:
        pivot = a[i][i]
        entry = a[i][j]
        g, x, y = egcd(pivot, entry)
        eg = entry // g
        pg = pivot // g
        old_i = [a[r][i] for r in range(m)]
        old_j = [a[r][j] for r in range(m)]
        for r in range(m):
            a[r][i] = x * old_i[r] + y * old_j[r]
            a[r][j] = -eg * old_i[r] + pg * old_j[r]
        old_qi = [q_right[r][i] for r in range(n)]
        old_qj = [q_right[r][j] for r in range(n)]
        for r in range(n):
            q_right[r][i] = x * old_qi[r] + y * old_qj[r]
            q_right[r][j] = -eg * old_qi[r] + pg * old_qj[r]

    k = 0
    spins = 0
    while k < m and k < n:
        best = None
        piv = None
        for i in range(k, m):
            row = a[i]
            for j in range(k, n):
                v = row[j]
                if v < 0:
                    v = -v
                if v and (best is None or v < best):
                    best = v
                    piv = (i, j)
        if piv is None:
            break
        row_swap(k, piv[0])
        col_swap(k, piv[1])
        if a[k][k] < 0:
            row_neg(k)
        guard = 0
        while guard < 8 * (m + n + 2):
            guard += 1
            spins += 1
            if spins > 2000000:
                fail("snf spin")
            moved = False
            for i in range(k + 1, m):
                if a[i][k] % a[k][k] != 0:
                    bezout_rows(k, i)
                    if a[k][k] < 0:
                        row_neg(k)
                    moved = True
                    break
            if moved:
                continue
            for j in range(k + 1, n):
                if a[k][j] % a[k][k] != 0:
                    bezout_cols(k, j)
                    if a[k][k] < 0:
                        row_neg(k)
                    moved = True
                    break
            if moved:
                continue
            pk = a[k][k]
            for i in range(k + 1, m):
                q = a[i][k] // pk
                row_add(i, k, -q)
            for j in range(k + 1, n):
                q = a[k][j] // pk
                col_add(j, k, -q)
            bad = -1
            for i in range(k + 1, m):
                row = a[i]
                for j in range(k + 1, n):
                    if row[j] % pk != 0:
                        bad = i
                        break
                if bad >= 0:
                    break
            if bad >= 0:
                row_add(k, bad, 1)
                continue
            break
        else:
            fail("snf guard")
        if a[k][k] < 0:
            row_neg(k)
        k += 1
    fac: list[int] = []
    for i in range(min(m, n)):
        d = a[i][i]
        if d == 0:
            break
        if d < 0:
            d = -d
        fac.append(d)
    for i in range(len(fac) - 1):
        if fac[i] == 0 or fac[i + 1] % fac[i] != 0:
            fail("divisibility %s" % fac)
    prod = matmul(matmul(p_left, orig), q_right)
    for i in range(m):
        for j in range(n):
            if prod[i][j] != a[i][j]:
                fail("certificate")
    for p in (2, 3, 5, 7):
        got = rank_mod(orig, p)
        pred = 0
        for d in fac:
            if d % p != 0:
                pred += 1
        if got != pred:
            fail("rank mod %d" % p)
    return fac


def torsion(fac: list[int]) -> int:
    t = 1
    for d in fac:
        t *= d
    return t


def nontrivial(fac: list[int]) -> list[int]:
    return [d for d in fac if d > 1]


def op_l(n: int, alpha: int) -> list[list[int]]:
    mat = [[0] * n for _ in range(n)]
    for i in range(n):
        mat[i][i] += 1
        mat[i][(alpha * i) % n] -= 1
        mat[i][(i + 1) % n] += 1
        mat[i][(i - 1) % n] -= 1
    return mat


def op_d(n: int) -> list[list[int]]:
    mat = [[0] * n for _ in range(n)]
    for i in range(n):
        mat[i][(i + 1) % n] += 1
        mat[i][(i - 1) % n] -= 1
    return mat


def op_is(n: int, alpha: int) -> list[list[int]]:
    mat = [[0] * n for _ in range(n)]
    for i in range(n):
        mat[i][i] += 1
        mat[i][(alpha * i) % n] -= 1
    return mat


def lucas(n: int) -> int:
    if n == 0:
        return 2
    if n == 1:
        return 1
    a, b = 2, 1
    for _ in range(2, n + 1):
        a, b = b, a + b
    return b


def mersenne_pow2(k: int) -> int:
    """Miner product: 1 at k=2, then accumulate (2^j-1) for j=2..k-1."""
    if k < 2:
        fail("mersenne range")
    if k == 2:
        return 1
    running = 1
    j = 2
    while j <= k - 1:
        running *= (1 << j) - 1
        j += 1
    return running


def lucas_pow2(k: int) -> int:
    """prod_{j=1}^{k-2} L_{2^j}, empty product 1."""
    running = 1
    j = 1
    while j <= k - 2:
        running *= lucas(1 << j)
        j += 1
    return running


def symbol_poly(n: int) -> list[int]:
    """prod_{k=1}^{n-1} (1 + x^k - x^{-k}) in Z[x]/(x^n-1)."""
    acc = [0] * n
    acc[0] = 1
    for k in range(1, n):
        factor = [0] * n
        factor[0] += 1
        factor[k] += 1
        factor[(n - k) % n] -= 1
        nxt = [0] * n
        for i in range(n):
            if acc[i] == 0:
                continue
            ai = acc[i]
            for j in range(n):
                if factor[j] == 0:
                    continue
                nxt[(i + j) % n] += ai * factor[j]
        acc = nxt
    return acc


def poly_trim(p: list[int]) -> list[int]:
    d = len(p) - 1
    while d > 0 and p[d] == 0:
        d -= 1
    return p[: d + 1]


def poly_divmod(a: list[int], b: list[int]) -> list[int] | None:
    a = poly_trim(a)
    b = poly_trim(b)
    db = len(b) - 1
    if b[db] == 0:
        return None
    q = [0] * max(1, len(a) - len(b) + 1)
    while len(a) - 1 >= db and not (len(a) == 1 and a[0] == 0):
        da = len(a) - 1
        if a[da] % b[db] != 0:
            return None
        coef = a[da] // b[db]
        shift = da - db
        q[shift] += coef
        for i in range(db + 1):
            a[i + shift] -= coef * b[i]
        a = poly_trim(a)
    if not (len(a) == 1 and a[0] == 0):
        return None
    return q


def cyclotomic(n: int, cache: dict[int, list[int]]) -> list[int]:
    hit = cache.get(n)
    if hit is not None:
        return hit
    num = [0] * (n + 1)
    num[n] = 1
    num[0] = -1
    ds = []
    d = 1
    while d * d <= n:
        if n % d == 0:
            ds.append(d)
            if d * d != n:
                ds.append(n // d)
        d += 1
    for dd in sorted(ds):
        if dd < n:
            quo = poly_divmod(num, cyclotomic(dd, cache))
            if quo is None:
                fail("cyclotomic %d" % n)
            num = quo
    cache[n] = num
    return num


def phi_euler(k: int) -> int:
    r = k
    x = k
    p = 2
    while p * p <= x:
        if x % p == 0:
            r = r // p * (p - 1)
            while x % p == 0:
                x //= p
        p += 1 if p == 2 else 2
    if x > 1:
        r = r // x * (x - 1)
    return r


def mul_order(a: int, n: int) -> int:
    if gcd(a, n) != 1:
        return 0
    x = a % n
    o = 1
    limit = phi_euler(n)
    while x != 1:
        x = (x * (a % n)) % n
        o += 1
        if o > limit:
            return -1
    return o


def is_primroot(a: int, n: int) -> bool:
    return n > 1 and gcd(a, n) == 1 and mul_order(a, n) == phi_euler(n)


def mobius(k: int) -> int:
    mu = 1
    p = 2
    kk = k
    while p * p <= kk:
        if kk % p == 0:
            kk //= p
            if kk % p == 0:
                return 0
            mu = -mu
        p += 1 if p == 2 else 2
    if kk > 1:
        mu = -mu
    return mu


def divisors(k: int) -> list[int]:
    out = []
    d = 1
    while d * d <= k:
        if k % d == 0:
            out.append(d)
            if d * d != k:
                out.append(k // d)
        d += 1
    out.sort()
    return out


def q_lucas(d: int) -> int:
    num = 1
    den = 1
    for e in divisors(d):
        m = mobius(d // e)
        if m > 0:
            num *= lucas(e) ** m
        elif m < 0:
            den *= lucas(e) ** (-m)
    if den == 0 or num % den != 0:
        fail("Q")
    return num // den


def layer_pred(n: int) -> int:
    prod = 1
    for d in divisors(n):
        if d > 1:
            prod *= q_lucas(d) - 1
    if prod % n != 0:
        fail("layer div")
    return prod // n


def self_test_snf() -> None:
    cases = (
        ([[2, 0], [0, 4]], [2, 4]),
        ([[2, 4], [2, 6]], [2, 2]),
        ([[1, 1], [0, 2]], [1, 2]),
        ([[4, 0, 0], [0, 6, 0], [0, 0, 0]], [2, 12]),
        ([[6, 0], [0, 15]], [3, 30]),
    )
    for mat, expect in cases:
        got = snf(mat)
        if got != expect:
            fail("self snf")


def require_l(n: int, alpha: int) -> list[int]:
    mat = op_l(n, alpha)
    fac = snf(mat)
    image = []
    for row in mat:
        s = 0
        for v in row:
            s += v
        image.append(s)
    if any(v != 0 for v in image):
        fail("constants %d %d" % (n, alpha))
    return fac


def kink(a: int, b: int, k: int) -> tuple[int, int]:
    return b, abs(k * a - b)


def odd_part(n: int) -> int:
    n = abs(n)
    while n and (n & 1) == 0:
        n >>= 1
    return n


def charge_parity(a: int, b: int) -> int:
    spins = 0
    while True:
        spins += 1
        if spins > 100000:
            fail("charge")
        if a == b:
            return a
        if (a & 1) and (b & 1):
            return -1
        if (a & 1) == 0 and (b & 1) == 0:
            inner = charge_parity(a >> 1, b >> 1)
            if inner < 0:
                return -1
            return inner << 1
        a, b = b, abs((a << 1) - b)


def oracle_k2(a: int, b: int, k: int) -> tuple[str, int]:
    x, y = a, b
    seen: dict[tuple[int, int], int] = {}
    for t in range(4000):
        if k == 2 and x == y:
            return ("FIX", x)
        key = (x, y)
        prev = seen.get(key)
        if prev is not None:
            return ("PER", t - prev)
        seen[key] = t
        if x > 10**12 or y > 10**12:
            return ("GRO", -1)
        x, y = kink(x, y, k)
    return ("UNK", -1)


def lyap_holds(k: int, a: int, b: int) -> bool:
    if k < 3 or a < 0 or b < 0:
        return False
    n0 = k * a + b
    if a == 0 and b == 0:
        return kink(a, b, k) == (0, 0)
    if b <= k * a:
        gap = (k - 2) * b
        n1 = k * b + (k * a - b)
        if n1 - n0 != gap:
            return False
        if b == 0:
            x2, y2 = kink(b, k * a, k)
            return k * x2 + y2 > n0
        return gap > 0
    gap2 = k * (b - 2 * a)
    n1b = (k + 1) * b - k * a
    if n1b - n0 != gap2:
        return False
    if a == 0:
        return gap2 > 0
    return b > 2 * a and gap2 > 0


def stress_step(u: list[int]) -> list[int]:
    n = len(u)
    out = [0] * n
    for i in range(n):
        dil = u[i] - u[(i * 2) % n]
        left = u[(i - 1) % n] - u[i]
        e = dil // 2 if dil > 0 else 0
        f = left // 2 if left > 0 else 0
        out[i] = u[i] - e + f
    return out


def stress_pair(n: int) -> tuple[list[int], list[int]]:
    a = [-2] * n
    b = [-2] * n
    a[0] = 2
    b[0] = 2
    if n >= 2:
        a[1] = 1
        b[1] = 0
    if n >= 3:
        a[2] = -1
        b[2] = 0
    if n >= 4:
        a[3] = -1
        b[3] = -1
    return a, b


def cross(i: tuple[int, int], j: tuple[int, int]) -> int:
    return i[0] * j[1] - i[1] * j[0]


def wrapped_jac(n: int, i: tuple[int, int], j: tuple[int, int], k: tuple[int, int]) -> int:
    jk = ((j[0] + k[0]) % n, (j[1] + k[1]) % n)
    ki = ((k[0] + i[0]) % n, (k[1] + i[1]) % n)
    ij = ((i[0] + j[0]) % n, (i[1] + j[1]) % n)
    return (
        cross(j, k) * cross(i, jk)
        + cross(k, i) * cross(j, ki)
        + cross(i, j) * cross(k, ij)
    )


def mode_gcd(n: int, m1: int, m2: int) -> int:
    g = 0
    for i1 in range(n):
        for i2 in range(n):
            c = i1 * ((m2 - i2) % n) - i2 * ((m1 - i1) % n)
            if c < 0:
                c = -c
            if c:
                g = c if g == 0 else gcd(g, c)
                if g == 1:
                    return 1
    return g


def mode_formula(n: int, m1: int, m2: int) -> int:
    if m1 % n == n - 1 and m2 % n == n - 1:
        return n - 1
    return gcd(gcd(m1, m2), n)


def poly_jac_zero() -> bool:
    def mul(p: dict[int, int], q: dict[int, int]) -> dict[int, int]:
        r: dict[int, int] = {}
        for a, ca in p.items():
            for b, cb in q.items():
                key = a + b
                r[key] = r.get(key, 0) + ca * cb
        return {kk: vv for kk, vv in r.items() if vv}

    def add(p: dict[int, int], q: dict[int, int], s: int = 1) -> dict[int, int]:
        r = dict(p)
        for kk, vv in q.items():
            r[kk] = r.get(kk, 0) + s * vv
            if r[kk] == 0:
                del r[kk]
        return r

    def var(i: int) -> dict[int, int]:
        return {1 << (3 * i): 1}

    def cpl(u: tuple[dict[int, int], dict[int, int]], v: tuple[dict[int, int], dict[int, int]]) -> dict[int, int]:
        return add(mul(u[0], v[1]), mul(u[1], v[0]), -1)

    def vadd(u, v):
        return (add(u[0], v[0]), add(u[1], v[1]))

    i = (var(0), var(1))
    j = (var(2), var(3))
    k = (var(4), var(5))
    total: dict[int, int] = {}
    total = add(total, mul(cpl(j, k), cpl(i, vadd(j, k))))
    total = add(total, mul(cpl(k, i), cpl(j, vadd(k, i))))
    total = add(total, mul(cpl(i, j), cpl(k, vadd(i, j))))
    return total == {}


def audit_k1() -> tuple[int, int]:
    self_test_snf()
    positive = 0
    negative = 0
    # Group-ring symbol minus the Lucas value is 0 at every primitive root.
    sym_ok = 0
    phi_cache = {1: [-1, 1]}
    for n in (5, 7, 8, 9, 15, 16, 25, 32):
        acc = symbol_poly(n)
        target = lucas(n) if n % 2 == 1 else lucas(n) - 2
        diff = acc[:]
        diff[0] -= target
        if poly_divmod(diff, cyclotomic(n, phi_cache)) is None:
            fail("symbol %d" % n)
        sym_ok += 1
    print("SYMBOL_OK %d" % sym_ok)
    positive += 1

    # Unrestricted Lucas ratio dies at the first even unit that is not a root.
    fac = require_l(5, 4)
    if torsion(fac) != 1 or nontrivial(fac) != []:
        fail("ce5")
    if (lucas(5) - 1) // 5 != 2:
        fail("lucas5")
    print("CE_K1_UNRESTRICTED 5 4 1 2")
    negative += 1

    # Product can match while the group is not cyclic.
    fac = require_l(7, 2)
    if torsion(fac) != 4 or nontrivial(fac) != [2, 2]:
        fail("ce7 %s" % nontrivial(fac))
    if not is_primroot(3, 7):
        fail("root3")
    fac3 = require_l(7, 3)
    if torsion(fac3) != 4 or nontrivial(fac3) != [4]:
        fail("prim7")
    print("CE_K1_CYCLICITY 7 2 2 2")
    print("PRIM_MATCH 7 3 4")
    negative += 1
    positive += 1

    # Nonstandard primitive roots stay on the Lucas value; a non-root leaves it.
    if not is_primroot(6, 11) or not is_primroot(7, 11):
        fail("roots11")
    for alpha in (2, 6, 7):
        fac = require_l(11, alpha)
        if torsion(fac) != 18 or nontrivial(fac) != [18]:
            fail("prim11 %d" % alpha)
    fac = require_l(17, 2)
    if torsion(fac) != 200 or nontrivial(fac) != [10, 20]:
        fail("ce17 %s" % nontrivial(fac))
    if (lucas(17) - 1) // 17 != 210:
        fail("lucas17")
    if is_primroot(2, 17):
        fail("2 root 17")
    fac = require_l(17, 3)
    if torsion(fac) != 210 or nontrivial(fac) != [210]:
        fail("prim17")
    print("CE_K1_PRIMROOT_DROP 17 2 200 210")
    print("PRIM_MATCH 11 6 18")
    negative += 1
    positive += 1

    # Layer product matches, cyclicity at p^2 / p^3 does not.
    if layer_pred(9) != 6 or layer_pred(25) != 6100 or layer_pred(27) != 11556:
        fail("layer pred")
    fac = require_l(25, 2)
    if torsion(fac) != 6100 or nontrivial(fac) != [2, 3050]:
        fail("split25 %s" % nontrivial(fac))
    fac = require_l(27, 2)
    if torsion(fac) != 11556 or nontrivial(fac) != [6, 1926]:
        fail("split27 %s" % nontrivial(fac))
    fac = require_l(25, 4)
    if torsion(fac) != 3001 or nontrivial(fac) != [3001]:
        fail("open25 %s" % nontrivial(fac))
    print("LAYER_SPLIT 25 6100 2 3050")
    print("LAYER_SPLIT 27 11556 6 1926")
    print("OPEN_TORSION 25 4 3001")
    positive += 1

    # Mersenne product dies at 2^5; the Lucas-power repair matches through 2^6.
    pow_match = 0
    for k, expect in ((2, 1), (3, 3), (4, 21), (5, 987), (6, 2178309)):
        n = 1 << k
        fac = require_l(n, 2)
        tor = torsion(fac)
        mer = mersenne_pow2(k)
        luc = lucas_pow2(k)
        if tor != expect or luc != expect:
            fail("pow %d %d %d" % (n, tor, luc))
        if k == 5 and mer != 315:
            fail("mersenne const")
        if k >= 5 and mer == tor:
            fail("mersenne should differ")
        if k < 5 and mer != tor:
            fail("small mersenne")
        pow_match += 1
        nt = nontrivial(fac)
        print("POW2 n=%d tors=%d mersenne=%d lucas=%d nt=%d" % (n, tor, mer, luc, len(nt)))
    if pow_match != 5:
        fail("pow count")
    print("CE_K1_POW2 32 987 315")
    positive += 1
    negative += 1

    # Doubling multiplies by L_m, including composite odd m and p^2, p^3.
    doubles = 0
    for m in (7, 15, 25, 35):
        left = torsion(require_l(m, 2))
        right = torsion(require_l(2 * m, 2))
        pred = lucas(m) * left
        if right != pred:
            fail("double %d" % m)
        doubles += 1
        print("DOUBLE m=%d tau=%d L=%d tau2=%d" % (m, left, lucas(m), right))
    positive += 1

    # Controls: each summand alone is torsion-free on the torture sample.
    for n in (9, 12, 15, 16, 25, 27, 32):
        if nontrivial(snf(op_d(n))):
            fail("D torsion %d" % n)
        if nontrivial(snf(op_is(n, 2))):
            fail("IS torsion %d" % n)
    print("CONTROLS_TORSION_FREE 7")
    positive += 1
    return positive, negative


def audit_k2() -> tuple[int, int]:
    positive = 0
    negative = 0
    seen = 0
    for a in range(0, 81):
        for b in range(0, 81):
            kind, info = oracle_k2(a, b, 2)
            ch = charge_parity(a, b)
            if kind == "FIX":
                if ch != info:
                    fail("charge %d %d" % (a, b))
                g = gcd(a, b)
                if g == 0:
                    if info != 0:
                        fail("zero charge")
                else:
                    q = info // g
                    if info % g != 0 or q <= 0 or (q & (q - 1)) != 0:
                        fail("ratio %d %d" % (a, b))
            elif kind == "GRO":
                if ch != -1:
                    fail("grow %d %d" % (a, b))
            else:
                fail("period %d %d %s" % (a, b, kind))
            g0 = odd_part(gcd(a, b))
            x, y = kink(a, b, 2)
            if odd_part(gcd(x, y)) != g0:
                fail("odd part")
            seen += 1
    print("K2_BOX %d" % seen)
    positive += 1

    # det of the two linear branches
    det_plus = 0 * (-1) - 1 * 2
    det_minus = 0 * 1 - 1 * (-2)
    if det_plus != -2 or det_minus != 2:
        fail("det")
    print("K2_DET -2 2")

    lyap_n = 0
    for k in (3, 4, 5, 6, 9):
        for a in range(0, 41):
            for b in range(0, 41):
                if not lyap_holds(k, a, b):
                    fail("lyap %d %d %d" % (k, a, b))
                lyap_n += 1
    for k, a, b in ((3, 10**18, 1), (5, 0, 10**12), (8, 2**40, 0), (12, 2**20, 2**20)):
        if not lyap_holds(k, a, b):
            fail("lyap huge")
        lyap_n += 1
    # Second iterate lands in the nonnegative quadrant, so cycles cannot hide in negatives.
    neg_escape = 0
    for a in range(-12, 13):
        for b in range(-12, 13):
            x, y = kink(a, b, 3)
            x2, y2 = kink(x, y, 3)
            if x2 < 0 or y2 < 0:
                fail("second iterate sign")
            neg_escape += 1
    if kink(1, 1, 3) == (1, 1):
        fail("diagonal fixed for k=3")
    print("K2_LYAP %d %d" % (lyap_n, neg_escape))
    positive += 1

    broken = []
    held = []
    for n in (4, 5, 6, 7, 8, 9, 12, 15, 16, 18, 20, 21, 24, 25, 27, 30, 32, 35, 36):
        a, b = stress_pair(n)
        a2 = stress_step(a)
        b2 = stress_step(b)
        if a2 == b and b2 == a and a != b:
            held.append(n)
        else:
            broken.append(n)
    if broken != [4]:
        fail("stress breaks %s" % broken)
    if 4 in held or len(held) != 18:
        fail("stress held")
    a4, b4 = stress_pair(4)
    sb4 = stress_step(b4)
    if sb4 != [2, 1, 0, -1]:
        fail("stress image %s" % sb4)
    ramp = [7, 6, 4, 3, 3, 2, 1]
    ramp2 = stress_step(ramp)
    if sum(ramp) != 26 or sum(ramp2) != 25 or stress_step(ramp2) != ramp:
        fail("ramp")
    print("CE_STRESS 4 2 1 0 -1")
    print("STRESS_OK %d" % len(held))
    print("STRESS_SUM 26 25")
    positive += 1
    negative += 1
    return positive, negative


def audit_k3() -> tuple[int, int]:
    positive = 0
    negative = 0
    if not poly_jac_zero():
        fail("poly jac")
    print("JAC_POLY 0")
    positive += 1
    wit_ok = 0
    for n in range(3, 41):
        if wrapped_jac(n, (1, 0), (0, 1), (n - 1, 1)) != -n:
            fail("witness %d" % n)
        wit_ok += 1
    if wrapped_jac(2, (1, 0), (0, 1), (1, 1)) != 0:
        fail("witness2")
    print("WITNESS_OK %d" % wit_ok)

    got00 = mode_gcd(2, 0, 0)
    pred00 = mode_formula(2, 0, 0)
    if got00 != 0 or pred00 != 2:
        fail("mode ce %d %d" % (got00, pred00))
    print("CE_K3_MODE 2 0 0 0 2")
    negative += 1

    ns = (3, 4, 5, 8, 9, 12, 15, 16, 18, 20, 21, 24, 25, 27, 30, 32, 35, 36)
    ok_n = 0
    for n in ns:
        for m1 in range(n):
            for m2 in range(n):
                if mode_gcd(n, m1, m2) != mode_formula(n, m1, m2):
                    fail("mode %d %d %d" % (n, m1, m2))
        ok_n += 1
    print("K3_MODE_OK %d" % ok_n)
    positive += 1

    # Center order is the product of gcd(i1,i2,n). Prime iff that product equals n.
    for n, expect_eq in ((5, 1), (4, 0), (9, 0), (25, 0), (27, 0), (35, 0)):
        prod = 1
        for i1 in range(n):
            for i2 in range(n):
                prod *= gcd(gcd(i1, i2), n)
        eq = 1 if prod == n else 0
        if eq != expect_eq:
            fail("center %d %d" % (n, prod))
        if n == 5:
            if prod != 5 or (n - 1) * prod != 20:
                fail("ab")
            print("CE_K3_ABELIAN 5 5 20")
            negative += 1
    positive += 1
    return positive, negative


def main() -> int:
    p1, n1 = audit_k1()
    p2, n2 = audit_k2()
    p3, n3 = audit_k3()
    positive = p1 + p2 + p3
    negative = n1 + n2 + n3
    print("POSITIVE %d" % positive)
    print("NEGATIVE %d" % negative)
    print("SURVIVED_N2 0")
    print("R4_VERIFIER_OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
