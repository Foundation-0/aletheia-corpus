#!/usr/bin/env python3
"""R4 certificate for the wave-5 guillotine.

Recomputes every identity and counterexample recorded in GUILLOTINE_VERDICTS_WAVE5.md.
int and fractions.Fraction only. No assert. No float division.
"""

from fractions import Fraction


def die(msg):
    raise SystemExit(msg)


def require(cond, msg):
    if not cond:
        die(msg)


def det_frac(rows):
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
    require(out.denominator == 1, "non-integral det")
    return int(out)


def phi(n, a, c):
    rows = [[0] * n for _ in range(n)]
    for i in range(n):
        rows[i][(i + 1) % n] += a
        rows[i][(2 * i) % n] += c
    return rows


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


def det_foundry(n, a, c):
    _k, t = odd_part(n)
    prod = 1
    for length in cycle_lengths(t):
        sign = 1 if length % 2 == 1 else -1
        prod *= a**length + sign * (c**length)
    sign_n = -1 if (n % 2 == 0) else 1
    return sign_n * (a ** (n - t)) * prod


class Z2:
    def __init__(self, x, y):
        self.x = Fraction(x)
        self.y = Fraction(y)

    def __add__(self, o):
        return Z2(self.x + o.x, self.y + o.y)

    def __sub__(self, o):
        return Z2(self.x - o.x, self.y - o.y)

    def __neg__(self):
        return Z2(-self.x, -self.y)

    def __mul__(self, o):
        return Z2(self.x * o.x + 2 * self.y * o.y, self.x * o.y + self.y * o.x)

    def zero(self):
        return self.x == 0 and self.y == 0

    def inv(self):
        norm = self.x * self.x - 2 * self.y * self.y
        require(norm != 0, "singular Q(sqrt2)")
        return Z2(self.x / norm, -self.y / norm)

    def __eq__(self, o):
        return isinstance(o, Z2) and self.x == o.x and self.y == o.y


def det_z2(n, a, c):
    z = Z2(0, 0)
    rows = [[z for _ in range(n)] for _ in range(n)]
    for i in range(n):
        j = (i + 1) % n
        rows[i][j] = rows[i][j] + a
        j2 = (2 * i) % n
        rows[i][j2] = rows[i][j2] + c
    sign = 1
    for col in range(n):
        piv = None
        for i in range(col, n):
            if not rows[i][col].zero():
                piv = i
                break
        if piv is None:
            return Z2(0, 0)
        if piv != col:
            rows[col], rows[piv] = rows[piv], rows[col]
            sign = -sign
        inv_p = rows[col][col].inv()
        for i in range(col + 1, n):
            if rows[i][col].zero():
                continue
            factor = rows[i][col] * inv_p
            for j in range(col, n):
                rows[i][j] = rows[i][j] - factor * rows[col][j]
    out = Z2(sign, 0)
    for i in range(n):
        out = out * rows[i][i]
    return out


def formula_z2(n, a, c):
    _k, t = odd_part(n)
    prod = Z2(1, 0)
    for length in cycle_lengths(t):
        acc_a = Z2(1, 0)
        acc_c = Z2(1, 0)
        for _ in range(length):
            acc_a = acc_a * a
            acc_c = acc_c * c
        sign = 1 if length % 2 == 1 else -1
        term = acc_a + (acc_c if sign == 1 else -acc_c)
        prod = prod * term
    acc = Z2(1, 0)
    for _ in range(n - t):
        acc = acc * a
    sign_n = Z2(-1 if n % 2 == 0 else 1, 0)
    return sign_n * acc * prod


def rank_mod(rows, p):
    n = len(rows)
    m = [[x % p for x in row] for row in rows]
    rank = 0
    col = 0
    row = 0
    while row < n and col < n:
        piv = None
        for i in range(row, n):
            if m[i][col] % p:
                piv = i
                break
        if piv is None:
            col += 1
            continue
        m[row], m[piv] = m[piv], m[row]
        inv = pow(m[row][col], -1, p)
        for j in range(col, n):
            m[row][j] = (m[row][j] * inv) % p
        for i in range(n):
            if i != row and m[i][col] % p:
                f = m[i][col]
                for j in range(col, n):
                    m[i][j] = (m[i][j] - f * m[row][j]) % p
        rank += 1
        row += 1
        col += 1
    return rank


def kernel_prediction(n, a, c, p):
    if a % p == 0 and c % p == 0:
        return n
    if a % p == 0:
        return 0 if n % 2 else n // 2
    _k, t = odd_part(n)
    count = 0
    for length in cycle_lengths(t):
        sign = 1 if length % 2 == 1 else -1
        weight = (pow(a, length, p) + sign * pow(c, length, p)) % p
        if weight == 0:
            count += 1
    return count


def s3():
    elems = [(0, 1, 2)]
    seen = {elems[0]}
    frontier = [elems[0]]
    while frontier:
        cur = list(frontier.pop())
        for i, j in ((0, 1), (1, 2)):
            nxt = cur[:]
            nxt[i], nxt[j] = nxt[j], nxt[i]
            tup = tuple(nxt)
            if tup not in seen:
                seen.add(tup)
                frontier.append(tup)
                elems.append(tup)
    index = {p: i for i, p in enumerate(elems)}
    table = [[0] * 6 for _ in range(6)]
    for i, left in enumerate(elems):
        for j, right in enumerate(elems):
            table[i][j] = index[tuple(left[right[t]] for t in range(3))]
    ident = index[(0, 1, 2)]
    return table, ident


def count_idempotent(table, ident):
    n = len(table)
    count = 0
    for g in range(n):
        if table[g][g] == g:
            count += 1
    require(count == 1 and table[ident][ident] == ident, "group idempotents")
    return count


def brute_square_fields(table, n):
    size = len(table)
    assign = [0] * n
    count = [0]

    def rec(pos):
        if pos == n:
            count[0] += 1
            return
        for g in range(size):
            assign[pos] = g
            good = True
            for i in range(pos + 1):
                j = (2 * i) % n
                if j <= pos and assign[j] != table[assign[i]][assign[i]]:
                    good = False
                    break
            if good:
                rec(pos + 1)

    rec(0)
    return count[0]


def median3(a, b, c):
    if a > b:
        a, b = b, a
    if b > c:
        b, c = c, b
    if a > b:
        a, b = b, a
    return b


def med_step(u):
    n = len(u)
    return [median3(u[i], u[(2 * i) % n], u[(i + 1) % n]) for i in range(n)]


def shell_step(s):
    L = len(s)
    v = [0] * L
    v[0] = s[0] + s[1] // 2
    for k in range(1, L - 1):
        v[k] = (s[k] - s[k] // 2) + s[k + 1] // 2
    v[L - 1] = s[L - 1] - s[L - 1] // 2
    return v


def ring_step(u):
    n = len(u)
    inv2 = pow(2, -1, n)
    delta = [0] * n
    for i in range(n):
        gap = u[i] - u[(2 * i) % n]
        if gap > 0:
            delta[i] = gap // 2
    parent_delta = [delta[(i * inv2) % n] for i in range(n)]
    return [u[i] - delta[i] + parent_delta[i] for i in range(n)]


def tetra_order2_count(table, ident):
    n = len(table)
    inv = [0] * n
    for g in range(n):
        for h in range(n):
            if table[g][h] == ident:
                inv[g] = h
                break
    order2 = [g for g in range(n) if table[g][g] == ident]
    S = set(order2)
    count = 0
    for g12 in range(n):
        if g12 not in S:
            continue
        for g13 in range(n):
            if g13 not in S:
                continue
            for g23 in range(n):
                if g23 not in S:
                    continue
                h123 = table[table[g12][g23]][inv[g13]]
                if h123 in S:
                    count += 1
    return len(S), count


def model_N(k, length, images):
    mod = 1 << k
    m = len(images)
    slots = mod * length
    h = [0] * slots
    count = [0]

    def rec(i):
        if i == slots:
            count[0] += 1
            return
        for v in range(m):
            h[i] = v
            ok = True
            for p in range(i + 1):
                pa = p // length
                pj = p % length
                ip = ((2 * pa) % mod) * length + ((pj + 1) % length)
                if ip <= i and images[h[p]] != h[ip]:
                    ok = False
                    break
            if ok:
                rec(i + 1)

    rec(0)
    return count[0]


def brute_unary(n, images):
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


def preimage_N_k1(length, images):
    m = len(images)
    pre = [0] * m
    for src, img in enumerate(images):
        pre[img] += 1
    total = 0
    for g0 in range(m):
        x = g0
        for _ in range(length):
            x = images[x]
        if x != g0:
            continue
        prod = 1
        y = g0
        for _j in range(length):
            y = images[y]
            prod *= pre[y]
        total += prod
    return total


def main():
    require(det_frac([[1, 2], [3, 4]]) == -2, "2x2")
    for n in range(1, 13):
        for a, c in ((1, 0), (0, 1), (1, 1), (1, -1), (3, 5), (4, -2), (0, 0)):
            require(det_frac(phi(n, a, c)) == det_foundry(n, a, c), "det %d %d %d" % (n, a, c))
    a = Z2(1, 1)
    c = Z2(3, -1)
    for n in (1, 2, 4, 5, 6, 8, 9):
        require(det_z2(n, a, c) == formula_z2(n, a, c), "z2 %d" % n)

    for p in (2, 3, 5):
        for n in (1, 2, 3, 4, 6, 8, 9, 15):
            for av in range(p):
                for cv in range(p):
                    nul = n - rank_mod(phi(n, av, cv), p)
                    pred = kernel_prediction(n, av, cv, p)
                    require(nul == pred, "A2 p=%d n=%d a=%d c=%d nul=%d pred=%d" % (p, n, av, cv, nul, pred))

    table, ident = s3()
    require(len(table) == 6, "S3 order")
    require(count_idempotent(table, ident) == 1, "S3 idempotent")
    require(brute_square_fields(table, 1) == 1, "S3 n=1")
    require(brute_square_fields(table, 2) == 4, "S3 n=2")
    require(brute_square_fields(table, 3) == 3, "S3 n=3")

    images = [0, 0, 1]
    for length in (1, 2, 3):
        require(model_N(1, length, images) == preimage_N_k1(length, images), "k1 %d" % length)
    k, t = odd_part(6)
    prod = 1
    for length in cycle_lengths(t):
        prod *= model_N(k, length, images)
    require(brute_unary(6, images) == prod, "unary n=6")
    k, t = odd_part(12)
    prod = 1
    for length in cycle_lengths(t):
        prod *= model_N(k, length, [0, 1])
    require(brute_unary(12, [0, 1]) == prod, "swap n=12")

    require(shell_step([0, 1]) == [0, 1], "shell stuck")
    require(shell_step([0, 0, 2]) == [0, 1, 1], "shell tail")
    require(shell_step([0, 1, 1]) == [0, 1, 1], "shell tail fixed")

    orbit0 = [0, 3, 1, 0, 0]
    orbit1 = ring_step(orbit0)
    orbit2 = ring_step(orbit1)
    require(orbit1 == [0, 2, 2, 0, 0], "ring step1")
    require(orbit2 == [0, 2, 1, 0, 1], "ring step2")
    require(ring_step(orbit2) == orbit2, "ring fixed at 2")
    require(sum(orbit0) == sum(orbit2) == 4, "ring sum")

    size, count = tetra_order2_count(table, ident)
    require(size == 4 and count == 46 and size**3 == 64, "tetra %d %d" % (size, count))

    for nbits in (8, 12, 14):
        total = 1 << nbits
        succ = [0] * total
        for code in range(total):
            vcode = 0
            for i in range(nbits):
                s = ((code >> i) & 1) + ((code >> ((2 * i) % nbits)) & 1) + ((code >> ((i + 1) % nbits)) & 1)
                if s >= 2:
                    vcode |= 1 << i
            succ[code] = vcode
        seen = [0] * total
        for start in range(total):
            if seen[start]:
                continue
            trail = []
            pos = {}
            cur = start
            while cur not in pos and not seen[cur]:
                pos[cur] = len(trail)
                trail.append(cur)
                cur = succ[cur]
            if not seen[cur]:
                length = len(trail) - pos[cur]
                require(length == 1, "boolean period %d" % nbits)
                for node in trail[pos[cur] :]:
                    seen[node] = 1
            for node in trail:
                seen[node] = 1

    seed = [0, 0, 1, 0, 0, 0]
    once = med_step(seed)
    twice = med_step(once)
    require(once == [0, 1, 0, 0, 0, 0], "median transient")
    require(twice == [0, 0, 0, 0, 0, 0], "median dies")
    require(med_step(twice) == twice, "median root")

    # chessboard patterns are the only period-2 candidates the coset argument leaves, and both fail
    n = 8
    evens = [1 if i % 2 == 0 else 0 for i in range(n)]
    odds = [1 - b for b in evens]
    require(med_step(evens) != odds, "even chessboard")
    require(med_step(odds) != evens, "odd chessboard")

    # kink Lyapunov on the positive cone: a > b >= 0 raises the max
    for a, b in ((2, 1), (5, 0), (5, 4), (8, 3)):
        nb, nb2 = b, abs(2 * a - b)
        require(max(nb, nb2) > max(a, b), "kink max")

    print("r4-ok")


if __name__ == "__main__":
    main()
