
def lucas_support(n, p):
    # The nonzero coefficients of (1 + X)^n modulo p form a product
    # of digit intervals. Concatenate equal copies by doubling.
    u = 1
    step = 1
    for digit in digits(n, p):
        copies = 1
        while copies < digit + 1:
            u |= u << (step * min(copies, digit + 1 - copies))
            copies *= 2
        step *= p
    require(u.bit_length() == n + 1, "degree", n, p)
    return u


def squarefree_minimum(fs):
    n = prod(fs)
    # Keep the intersection for every subset of the five primes.
    # Bits 0, 1, n-1 and n are outside the permitted symmetric interval.
    intersections = {1: (1 << (n - 1)) - 4}
    for p in fs:
        mask = lucas_support(n, p)
        intersections.update({d * p: bits & mask for d, bits in intersections.items()})
    return n // max(d for d, bits in intersections.items() if bits)


def factorial_exponent(n, p):
    count = 0
    while n:
        n //= p
        count += n
    return count


def check_five():
    ps = [i for i in range(2, 104) if prime(i)]
    require(2 * 3 * 5 * 7 * 104 > 21630, "largest prime cutoff")
    rows = [fs for fs in combinations(ps, 5) if fs[-1] <= 37 or prod(fs) <= 21630]
    require(len(rows) == 820 and sum(fs[-1] <= 37 for fs in rows) == 792
            and sum(prod(fs) <= 21630 for fs in rows) == 90, "domain")
    equal = {}
    for fs in rows:
        n = prod(fs)
        value = squarefree_minimum(fs)
        require(value <= n // fs[-1], n)
        if value == n // fs[-1]:
            equal[n] = value
        if n <= 8192 or n in (21630, 48174):
            require(min(row_gcds(n)[2:n // 2 + 1]) == value, "entire row", n)
    require(equal == {21630: 210, 48174: 1302}, "extrema", equal)
    # Independently audit the numerical witness data. Read no proof code.
    text = Path(__file__).with_name("Five.lean").read_text(encoding="utf-8")
    data = text.split("private def data :", 1)[1].split("| _ => []", 1)[0]
    triples = [tuple(map(int, t)) for t in re.findall(r"\((\d+),(\d+),(\d+)\)", data)]
    rejected = sorted((fs for fs in rows if prod(fs) not in equal), key=lambda fs: fs[::-1])
    require(len(triples) == len(rejected) == 818, "witness count")
    for fs, (k, p, q) in zip(rejected, triples):
        n = prod(fs)
        require(1 < k <= n // 2 and p in fs and q in fs and p != q and p * q > fs[-1],
                "certificate", n, k, p, q)
        for u in (p, q):
            require(factorial_exponent(n, u) == factorial_exponent(k, u)
                    + factorial_exponent(n - k, u), "valuation", n, k, u)
    print("Five primes", len(rows), "products", len(triples), "exclusions",
          "equalities", sorted(equal.items()))
