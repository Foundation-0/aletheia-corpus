def triple_minimum(p, q, r):
    n = p * q * r
    # For gcd below pq, two primes must be absent, so their product
    # divides the index. Evaluate every such index by factorial valuation.
    best = p * q
    for a, b, c in ((q, r, p), (p, r, q), (p, q, r)):
        for k in range(a * b, n // 2 + 1, a * b):
            if all(factorial_exponent(n, s) == factorial_exponent(k, s)
                   + factorial_exponent(n - k, s) for s in (a, b)):
                best = min(best, c)
    return best


def predicted(p, q, r):
    d, h, e = q - p, r - q, r - p
    if h <= d or r <= h * (2 * h - 1):
        return p
    return q if p <= e * (e + d - 1) else p * q


def check_triples():
    ps = [i for i in range(2, 1001) if prime(i)]
    counts = Counter()
    for p, q, r in combinations(ps, 3):
        if (r - p) ** 2 >= p:
            continue
        got = triple_minimum(p, q, r)
        require(got == predicted(p, q, r), "gap test", p, q, r, got)
        branch = "pq" if got == p * q else "q" if got == q else "p"
        counts[branch] += 1
        if got == p:
            j = q // (r - q) + 1 if r - q <= q - p else r - q - (q - p) - 1
            k = j * q * r
        elif got == q:
            k = (p // (r - p) + 1) * p * r
        else:
            k = r
        n = p * q * r
        k = min(k, n - k)
        require(1 < k <= n // 2, "symmetry", p, q, r, k)
        exact = prod(s for s in (p, q, r) if factorial_exponent(n, s)
                     > factorial_exponent(k, s) + factorial_exponent(n - k, s))
        require(exact == got, "attainment", n, k, exact)
        if n <= 150000:
            require(squarefree_minimum((p, q, r)) == got, "entire support", n)
    require(set(counts) == {"p", "q", "pq"}, "coverage")
    for p, q, r, value in ((37, 41, 43, 37), (41, 43, 47, 43), (101, 103, 107, 10403),
                           (197, 199, 211, 197), (11969, 11971, 12049, 11969)):
        require(all(map(prime, (p, q, r))) and (r - p) ** 2 < p, "hypotheses")
        require(triple_minimum(p, q, r) == predicted(p, q, r) == value, p, q, r)
    require(predicted(101, 103, 113) == 101 and triple_minimum(101, 103, 113) == 103,
            "gap hypothesis matters")
    print("Close triples", sum(counts.values()), *(f"{k}={counts[k]}" for k in sorted(counts)))


