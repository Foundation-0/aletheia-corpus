#!/usr/bin/env python3
"""Targeted corners from the foundry board post.

FD-A on a commutative ring that is not a domain.
FD-A2 over F2 at a high power of 2.
FD-B for a self-map with unequal fibers at k >= 2.

int and fractions.Fraction only. No assert. No floats.
"""

from fractions import Fraction


def die(msg):
    raise SystemExit(msg)


def require(cond, msg):
    if not cond:
        die(msg)


def odd_part(n):
    k = 0
    t = n
    while t % 2 == 0:
        t //= 2
        k += 1
    return k, t


def cycle_lengths(t):
    seen = [False] * t
    out = []
    for s in range(t):
        if seen[s]:
            continue
        x = s
        length = 0
        while not seen[x]:
            seen[x] = True
            x = (2 * x) % t
            length += 1
        out.append(length)
    return out


def formula(n, a, c):
    _k, t = odd_part(n)
    prod = 1
    for length in cycle_lengths(t):
        sign = 1 if length % 2 == 1 else -1
        prod *= a**length + sign * (c**length)
    sign_n = -1 if n % 2 == 0 else 1
    return sign_n * (a ** (n - t)) * prod


def det_integer(rows):
    n = len(rows)
    m = [[Fraction(int(x)) for x in row] for row in rows]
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
        pivot = m[col][col]
        for i in range(col + 1, n):
            if m[i][col] == 0:
                continue
            factor = m[i][col] / pivot
            for j in range(col, n):
                m[i][j] -= factor * m[col][j]
    out = Fraction(sign, 1)
    for i in range(n):
        out *= m[i][i]
    require(out.denominator == 1, "det left Q")
    return int(out)


def phi(n, a, c):
    rows = [[0] * n for _ in range(n)]
    for i in range(n):
        rows[i][(i + 1) % n] += a
        rows[i][(2 * i) % n] += c
    return rows


def leibniz_mod(n, a, c, mod):
    """Determinant inside Z/mod Z, Leibniz definition. mod may be composite."""
    # Heap's algorithm on the column permutation.
    perm = list(range(n))
    sign = 1
    total = 0

    def accumulate():
        nonlocal total
        prod = sign % mod
        for i in range(n):
            col = perm[i]
            entry = 0
            if col == (i + 1) % n:
                entry += a
            if col == (2 * i) % n:
                entry += c
            prod = (prod * (entry % mod)) % mod
        total = (total + prod) % mod

    accumulate()
    cstack = [0] * n
    i = 0
    while i < n:
        if cstack[i] < i:
            if i % 2 == 0:
                perm[0], perm[i] = perm[i], perm[0]
            else:
                perm[cstack[i]], perm[i] = perm[i], perm[cstack[i]]
            sign = -sign
            accumulate()
            cstack[i] += 1
            i = 0
        else:
            cstack[i] = 0
            i += 1
    return total % mod


class Dual:
    """a + b*eps over Z/mod Z, eps^2 = 0. Not a domain when mod > 1."""

    def __init__(self, a, b, mod):
        self.a = a % mod
        self.b = b % mod
        self.mod = mod

    def __add__(self, o):
        return Dual(self.a + o.a, self.b + o.b, self.mod)

    def __mul__(self, o):
        return Dual(self.a * o.a, self.a * o.b + self.b * o.a, self.mod)

    def __neg__(self):
        return Dual(-self.a, -self.b, self.mod)

    def __eq__(self, o):
        return self.a == o.a and self.b == o.b and self.mod == o.mod

    def __repr__(self):
        return "%d+%d*eps mod %d" % (self.a, self.b, self.mod)


def dual_pow(base, exp):
    out = Dual(1, 0, base.mod)
    for _ in range(exp):
        out = out * base
    return out


def formula_dual(n, a, c):
    _k, t = odd_part(n)
    prod = Dual(1, 0, a.mod)
    for length in cycle_lengths(t):
        sign = 1 if length % 2 == 1 else -1
        term = dual_pow(a, length)
        cpow = dual_pow(c, length)
        if sign == 1:
            term = term + cpow
        else:
            term = term + (-cpow)
        prod = prod * term
    mono = Dual(1, 0, a.mod)
    for _ in range(n - t):
        mono = mono * a
    if n % 2 == 0:
        mono = -mono
    return mono * prod


def leibniz_dual(n, a, c):
    perm = list(range(n))
    sign = 1
    total = Dual(0, 0, a.mod)
    one = Dual(1, 0, a.mod)

    def accumulate():
        nonlocal total
        prod = one if sign == 1 else -one
        for i in range(n):
            col = perm[i]
            entry = Dual(0, 0, a.mod)
            if col == (i + 1) % n:
                entry = entry + a
            if col == (2 * i) % n:
                entry = entry + c
            prod = prod * entry
        total = total + prod

    accumulate()
    cstack = [0] * n
    i = 0
    while i < n:
        if cstack[i] < i:
            if i % 2 == 0:
                perm[0], perm[i] = perm[i], perm[0]
            else:
                perm[cstack[i]], perm[i] = perm[i], perm[cstack[i]]
            sign = -sign
            accumulate()
            cstack[i] += 1
            i = 0
        else:
            cstack[i] = 0
            i += 1
    return total


def f2_nullity(n, a, c):
    rows = [0] * n
    for i in range(n):
        rows[i] |= (a & 1) << ((i + 1) % n)
        rows[i] |= (c & 1) << ((2 * i) % n)
        # bits in a python int, column 0 is the low bit
    rank = 0
    col = 0
    row = 0
    while row < n and col < n:
        mask = 1 << col
        piv = None
        for i in range(row, n):
            if rows[i] & mask:
                piv = i
                break
        if piv is None:
            col += 1
            continue
        rows[row], rows[piv] = rows[piv], rows[row]
        for i in range(n):
            if i != row and (rows[i] & mask):
                rows[i] ^= rows[row]
        rank += 1
        row += 1
        col += 1
    return n - rank


def predict_nullity(n, a, c):
    if a % 2 == 0 and c % 2 == 0:
        return n
    if a % 2 == 0:
        return 0 if n % 2 else n // 2
    _k, t = odd_part(n)
    count = 0
    for length in cycle_lengths(t):
        sign = 1 if length % 2 == 1 else -1
        weight = (pow(a, length, 2) + sign * pow(c, length, 2)) % 2
        if weight == 0:
            count += 1
    return count


def brute_equiv(n, images):
    m = len(images)
    h = [0] * n
    count = [0]

    def rec(i):
        if i == n:
            count[0] += 1
            return
        for v in range(m):
            h[i] = v
            ok = True
            for x in range(i + 1):
                y = (2 * x) % n
                if y <= i and images[h[x]] != h[y]:
                    ok = False
                    break
            if ok:
                rec(i + 1)

    rec(0)
    return count[0]


def model_count(k, length, images):
    mod = 1 << k
    slots = mod * length
    h = [0] * slots
    count = [0]
    m = len(images)

    def rec(i):
        if i == slots:
            count[0] += 1
            return
        for v in range(m):
            h[i] = v
            ok = True
            upto = i + 1
            for p in range(upto):
                pa = p // length
                pj = p % length
                ip = ((2 * pa) % mod) * length + ((pj + 1) % length)
                if ip < upto and images[h[p]] != h[ip]:
                    ok = False
                    break
            if ok:
                rec(i + 1)

    rec(0)
    return count[0]


def predicted_product(n, images):
    k, t = odd_part(n)
    prod = 1
    for length in cycle_lengths(t):
        prod *= model_count(k, length, images)
    return prod


def attack_non_domain():
    print("=== FD-A non-domain ===", flush=True)
    fails = []
    moduli = (4, 6, 8, 9, 12, 15, 16, 24, 36, 105)
    coeff_pairs = (
        (0, 0), (0, 1), (1, 0), (2, 2), (2, 4), (3, 3), (3, 6),
        (4, 2), (4, 6), (6, 3), (6, 10), (8, 4), (9, 6), (15, 21),
    )
    for mod in moduli:
        for n in range(1, 9):
            for a, c in coeff_pairs:
                got = leibniz_mod(n, a, c, mod)
                want = formula(n, a, c) % mod
                if got != want:
                    fails.append(("leibniz", mod, n, a, c, got, want))
                    if len(fails) > 6:
                        return fails
    # larger n: integer determinant reduced into the ring
    for mod in (8, 16, 12, 36, 105):
        for n in (9, 10, 12, 15, 16, 21, 24, 27, 32):
            for a, c in ((2, 2), (2, 6), (4, 4), (3, 9), (6, 10), (0, 4), (8, 12)):
                got = det_integer(phi(n, a, c)) % mod
                want = formula(n, a, c) % mod
                if got != want:
                    fails.append(("reduce", mod, n, a, c, got, want))
                    if len(fails) > 6:
                        return fails
    # dual numbers over Z/8Z and Z/4Z, Leibniz inside the ring
    for mod in (4, 8):
        samples = (
            (Dual(2, 1, mod), Dual(2, 3, mod)),
            (Dual(2, 0, mod), Dual(4, 1, mod)),
            (Dual(0, 1, mod), Dual(0, 1, mod)),
            (Dual(4, 2, mod), Dual(6, 1, mod)),
            (Dual(3, 5, mod), Dual(1, 7, mod)),
        )
        for n in range(1, 8):
            for a, c in samples:
                if leibniz_dual(n, a, c) != formula_dual(n, a, c):
                    fails.append(("dual", mod, n, a, c))
                    if len(fails) > 6:
                        return fails
    print("non-domain mismatches", len(fails), flush=True)
    return fails


def attack_f2_powers():
    print("=== FD-A2 char 2 high 2-powers ===", flush=True)
    fails = []
    ns = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512]
    # also a mixed high power: 2^7 * 3 = 384, 2^6 * 5 = 320, 2^8 * 1 already in list
    ns += [320, 384]
    for n in ns:
        for a in (0, 1):
            for c in (0, 1):
                got = f2_nullity(n, a, c)
                want = predict_nullity(n, a, c)
                status = "OK" if got == want else "FAIL"
                if n >= 128 or got != want:
                    print("n=%d a=%d c=%d nul=%d pred=%d %s" % (n, a, c, got, want, status), flush=True)
                if got != want:
                    fails.append((n, a, c, got, want))
    print("f2 mismatches", len(fails), flush=True)
    return fails


def attack_unequal_fibers():
    print("=== FD-B unequal fibers k>=2 ===", flush=True)
    # images: unequal preimage sizes
    sigmas = {
        "const3": [0, 0, 0],          # fibers 3,0,0
        "wedge": [0, 0, 1],           # fibers 2,1,0
        "tail": [0, 0, 0, 2],         # 0 has 2, 2 has 1, 1 and 3 have 0
        "two_const": [0, 0],          # both to 0
        "swap_extra": [1, 0, 0],      # 0 has two preimages, 1 has one
    }
    jobs = []
    # k>=2 means v2(n)>=2
    for name, images in sigmas.items():
        m = len(images)
        for n in (4, 8, 12, 16, 20, 24):
            if odd_part(n)[0] < 2:
                continue
            if m**n > 2_000_000 and n > 12:
                continue
            k, t = odd_part(n)
            lens = cycle_lengths(t)
            if any(m ** ((1 << k) * L) > 2_000_000 for L in lens):
                continue
            jobs.append((name, images, n))
    fails = []
    for name, images, n in jobs:
        brute = brute_equiv(n, images)
        pred = predicted_product(n, images)
        k, t = odd_part(n)
        print(
            "%s n=%d k=%d t=%d brute=%d product=%d %s"
            % (name, n, k, t, brute, pred, "OK" if brute == pred else "FAIL"),
            flush=True,
        )
        if brute != pred:
            fails.append((name, n, brute, pred))
    print("fiber mismatches", len(fails), flush=True)
    return fails


def main():
    nd = attack_non_domain()
    f2 = attack_f2_powers()
    fb = attack_unequal_fibers()
    require(nd == [], "non-domain failures %s" % (nd,))
    require(f2 == [], "f2 failures %s" % (f2,))
    require(fb == [], "fiber failures %s" % (fb,))
    print("corners-held")


if __name__ == "__main__":
    main()
