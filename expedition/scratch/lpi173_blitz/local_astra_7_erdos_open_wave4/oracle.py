"""Independent integer checks for the two equality classes of Erdős 700."""

from collections import Counter
from itertools import product
from math import comb, gcd, isqrt, prod


def require(condition, *detail):
    if not condition:
        raise ArithmeticError(detail)


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def valuation(x, p):
    require(x > 0 and p >= 2, x, p)
    v = 0
    while x % p == 0:
        v += 1
        x //= p
    return v


def factors(n):
    require(n > 0, n)
    out = {}
    d = 2
    while d * d <= n:
        if n % d == 0:
            out[d] = valuation(n, d)
            n //= d ** out[d]
        d += 1
    if n > 1:
        out[n] = 1
    return out


def digits(n, b):
    row = []
    while n:
        n, v = divmod(n, b)
        row.append(v)
    return row


def row_gcds(n):
    # Exact Pascal row by adjacent ratios, keeping only the gcds.
    x = 1
    result = [1]
    for j in range(1, n + 1):
        x, remainder = divmod(x * (n - j + 1), j)
        require(remainder == 0, n, j)
        result.append(gcd(n, x))
    require(result == result[::-1] and x == 1, n)
    require(result[n // 2] == gcd(n, comb(n, n // 2)), n)
    return result


def coin_mask(n, p, budget):
    # Bit i records an attainable total. Add a power of p by shifting.
    cut = (1 << (n + 1)) - 1
    shifts = []
    w = 1
    while w <= n:
        shifts.append(w)
        w *= p
    rows = [1]
    for _ in range(budget):
        u = rows[-1]
        for w in shifts:
            u |= rows[-1] << w
        rows.append(u & cut)
    result = 0
    for left, right in zip(rows, reversed(rows)):
        reflected = int(format(right, "0%db" % (n + 1))[::-1], 2)
        result |= left & reflected
    return result & ((1 << n) - 2)


def check_classes():
    count = Counter()
    saved = {}
    for n in [*range(4, 701), 2310, 4830]:
        row = row_gcds(n)
        best = min(row[2:n // 2 + 1])
        fac = factors(n)
        largest = max(fac)
        powers = {p ** j for p, v in fac.items() for j in range(1, v + 1)}
        ds = {d for d in range(2, n + 1) if n % d == 0}
        hits = {}
        cache = {}
        for d in ds:
            key = (1 << n) - 2
            for p in factors(d):
                cap = sum(digits(n, p)) + (p - 1) * valuation(n // d, p)
                if (p, cap) not in cache:
                    cache[p, cap] = coin_mask(n, p, cap)
                key &= cache[p, cap]
            literal = sum(1 << j for j in range(1, n) if (n // d) % row[j] == 0)
            require(key == literal, "partition", n, d)
            require(all(j % d == 0 for j in range(1, n) if key >> j & 1), n, d)
            hits[d] = bool(key)
            count["divisors"] += 1
        for bound in powers:
            rim = [d for d in ds if bound < d < n and
                   all(d // p <= bound for p in factors(d))]
            answer = bound < n and not any(hits[d] for d in rim)
            require(answer == (best == n // bound), "threshold", n, bound)
            if bound >= largest:
                require(all(d <= bound * largest for d in rim), "size", n, bound)
            count["thresholds"] += 1
        if not prime(n):
            saved[n] = (best, best == n // largest, best == n // max(powers))
            count["composites"] += 1
    for n, expected in {
        4: (2, True, False), 8: (2, False, False), 12: (3, False, True),
        30: (6, True, True), 45: (3, False, False), 60: (4, False, False),
        78: (2, False, False), 700: (14, False, False),
        2310: (154, False, False), 4830: (105, False, False),
    }.items():
        require(saved[n] == expected, n, saved[n])
    # For d = 15 at 45 one extra ternary carry is essential.
    require(coin_mask(45, 3, 3) & coin_mask(45, 5, 5) == 0, "missing carry")
    require(coin_mask(45, 3, 5) & coin_mask(45, 5, 5) == (1 << 15) + (1 << 30),
            "restored carry")
    # Dropping the midpoint would lose the unique split for d = 15 at 60.
    require(coin_mask(60, 3, 4) & coin_mask(60, 5, 4) == 1 << 30, "midpoint")
    print("Classes", *(f"{key}={count[key]}" for key in sorted(count)))


def check_examples():
    # Evaluate the binomial coefficients as integers, including the largest one.
    cases = [
        (2310, 30, 154), (4830, 598, 105), (21318, 68, 627),
        (34510, 68, 1015), (73370, 115, 638), (86710, 460, 754),
        (206074, 114, 5423), (71677177, 305509, 84227), (34207446, 86, 397761),
    ]
    for n, j, g in cases:
        fs = factors(n)
        require(prod(fs) == n and all(prime(p) for p in fs), n, fs)
        require(1 < j <= n // 2 and gcd(n, comb(n, j)) == g < n // max(fs), n, j, g)
        require(len(factors(n // g)) == 2, n)
    require(gcd(2310, comb(2310, 29)) >= 210, "perturbed index")
    print("Direct strict inequalities", len(cases))


def block_data(m, p):
    base = p
    while base <= 2 * m * m:
        base *= p
    c = base // m + 1
    require(c < base <= m * c and (m - 1) * (c + 1) <= base, m, p)
    return base, c


def test_blocks(m, r):
    for p, a in factors(m).items():
        b, c = block_data(m, p)
        if digits(r, b).count(c) < a:
            return False
    return True


def check_cofactors():
    pairs = failures = measures = 0
    common = []
    for r in filter(prime, range(2, 151)):
        all_good = r > 12
        for m in range(2, min(r, 19)):
            n = m * r
            fs = factors(n)
            require(max(fs) == max(p ** v for p, v in fs.items()) == r, n)
            best = min(row_gcds(n)[2:n // 2 + 1])
            checks = [comb(n, t * r) for t in range(1, m)]
            require((best == m) == all(x % m == 0 for x in checks), n)
            require(all(x % r for x in checks), "large factor", n)
            if best != m:
                failures += 1
                require(not test_blocks(m, r), "exceptional cover", n)
                if m <= 12:
                    all_good = False
            pairs += 1
        if all_good:
            common.append(r)
    for m, r in [(2, 41), (3, 37), (4, 17489), (5, 151), (6, 19211), (7, 3137)]:
        require(prime(r) and test_blocks(m, r), m, r)
        for t in range(1, m):
            value = comb(m * r, t * r)
            require(value % m == 0, m, r, t)
            for p in factors(m):
                b, c = block_data(m, p)
                require(valuation(value, p) >= digits(r, b).count(c), m, p, r, t)
                measures += 1
    require(failures > 0 and common, failures, common)
    require(not test_blocks(6, 13) and comb(78, 39) % 6 != 0, "negative extension")
    require(not test_blocks(6, 5) and min(row_gcds(30)[2:16]) == 6, "one direction only")
    print("Prime extensions", pairs, "exceptions", failures, "carry tests", measures)
    print("Simultaneous cofactors 2 through 12", *common)


def check_counts():
    samples = 0
    for b in range(2, 9):
        for length in range(5):
            hist = [Counter() for _ in range(b)]
            for word in product(range(b), repeat=length):
                for c in range(b):
                    hist[c][word.count(c)] += 1
            for c in range(b):
                for z in (1, 2, 3, 7):
                    mass = sum(v * z ** (length - k) for k, v in hist[c].items())
                    require(mass == (1 + (b - 1) * z) ** length, "mass", b, c)
                    for a in range(length + 3):
                        small = sum(v for k, v in hist[c].items() if k < a)
                        require(small * z ** length <= z ** max(a - 1, 0) * mass, b, c, a)
                        samples += 1
    for m in range(2, 16):
        for p, a in factors(m).items():
            b, c = block_data(m, p)
            for x in (0, 1, b - 1, b, b + 1, 4096):
                length = max(1, len(digits(x, b)))
                small = sum(digits(r, b).count(c) < a for r in range(x))
                require(small * 2 ** length <= 2 ** (a - 1) * (2 * b - 1) ** length, x)
    for x in range(10, 513):
        pi = sum(map(prime, range(x)))
        for b in (2, 3, 8, 27, 125):
            require(x <= 3 * b * len(digits(x, b)) * pi, x, b)
    for d in range(1, 8):
        for scale in range(6):
            edge = 4 * scale * d * d
            for k in (edge, edge + 1, edge * 2):
                require(scale * k * d ** k <= (d + 1) ** k, "growth", d, k)
    require(10 * 1 * 3 ** 1 > 4 ** 1, "small exponent")
    print("Digit mass and tail checks", samples)


if __name__ == "__main__":
    check_classes()
    check_cofactors()
    check_counts()
    check_examples()
