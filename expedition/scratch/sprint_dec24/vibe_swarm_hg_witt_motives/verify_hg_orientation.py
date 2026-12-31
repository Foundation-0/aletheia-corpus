"""Independent signed cycle index, multiset ranks, Pfaffian and integral checks."""
from collections import Counter
from functools import cache
from itertools import combinations, product
from math import comb, factorial, gcd

counts = Counter()


def check(tag, test):
    if not test:
        raise ArithmeticError(tag, counts[tag])
    counts[tag] += 1


def signed_types(m, start=1):
    if not m:
        yield ()
    for d in range(start, m+1):
        for tail in signed_types(m-d, d):
            for s in (-1, 1):
                if not tail or (d, s) <= tail[0]:
                    yield ((d, s),) + tail


def character_data(m):
    order = (2**m)*factorial(m)
    mass = det_mass = 0
    data = []
    for typ in signed_types(m):
        centralizer, det, trace = 1, 1, 0
        for (d, s), k in Counter(typ).items():
            centralizer *= (2*d)**k * factorial(k)
            det *= ((-1)**(d-1)*s)**k
            if d == 1:
                trace += s*k
        size, rem = divmod(order, centralizer)
        check("class", rem == 0)
        mass += size
        det_mass += det*size
        data.append((typ, size, det, trace))
    check("mass", (mass, det_mass) == (order, 0))
    return order, data


def averages(m, n, order, data):
    rows = [[0]*(n*m+1) for _ in range(2)]
    for typ, size, det, _ in data:
        a = [1]
        for d, s in typ*n:
            b = a + [0]*d
            for j, c in enumerate(a):
                b[j+d] -= (-1)**d*s*c
            a = b
        for j, v in enumerate(a):
            rows[0][j] += size*v*v
            rows[1][j] += size*det*v*v
    for row in rows:
        for j, z in enumerate(row):
            row[j], rem = divmod(z, order)
            check("average", rem == 0 and row[j] >= 0)
        check("duality", row == row[::-1])
    return rows


def multiset(m, n, parity):
    # Symmetric powers of a single coordinate's even or odd subspace.
    state = {(0, 0, 0): 1}
    for a, b in product(range(n+1), repeat=2):
        if (a+b) % 2 != parity:
            continue
        k = comb(n, a)*comb(n, b)
        new = Counter()
        for (l, x, y), v in state.items():
            for t in range(m+1-l):
                new[l+t, x+t*a, y+t*b] += v*comb(k+t-1, t)
        state = new
    return [state[m, j, j] for j in range(m*n+1)]


def matchings(indices):
    if not indices:
        yield (), 1
    for j in range(1, len(indices)):
        for rest, s in matchings(indices[1:j]+indices[j+1:]):
            yield ((indices[0], indices[j]),)+rest, (-1)**(j-1)*s


def pfaffian(m):
    # In each oriented pair use a_j a_k + b_j b_k.
    z = Counter()
    r = m//2
    for pairs, sign in matchings(tuple(range(m))):
        seq = sum(pairs, ())
        wedge = (-1)**sum(x > y for j, x in enumerate(seq) for y in seq[j+1:])
        for choices in product((0, 1), repeat=r):
            bits = sum((2**j+2**k)*v for (j,k), v in zip(pairs, choices))
            z[bits] += sign*wedge
    all_bits = 2**m-1
    square = sum(z[j]*z[all_bits-j]*(-1)**(r+j.bit_count()) for j in range(all_bits+1))
    check("self_intersection", square == (-1)**r*factorial(m))
    for j in range(all_bits+1):
        for t in range(m-1):
            k = j^(3<<t) if (j>>t)&3 in (1,2) else j
            check("swap", z[j] == z[k])
    content = gcd(*z.values())
    odd = factorial(r)
    while odd % 2 == 0:
        odd //= 2
    check("content", content == odd)
    # In the local formula choose one ordered matching for each {I,I^c}.
    # Each factor is h +/- i c. Its coefficients in aa, ab, ba, bb
    # are 1, -/+ i, +/- i, 1. Store only the exponent of i.
    local = Counter()
    for tail in combinations(range(1, m), r-1):
        left = (0,) + tail
        right = tuple(j for j in range(m) if j not in left)
        for bits in range(2**m):
            angle = 0
            for j, k in zip(left, right):
                a, b = sorted((j, k))
                angle += (1 if j < k else -1)*(((bits >> a)&1)-((bits >> b)&1))
            # Matching sign and exterior reordering cancel. Add the conjugate.
            local[bits] += (2, 0, -2, 0)[angle % 4]
    for j in range(2**m):
        check("local_cycle", local[j]*factorial(r) == (2**r)*z[j])
    # Pair with the fixed consecutive matching. Its words have even b-count.
    h = [sum(3 << (2*j) for j in range(r) if (mask >> j)&1)
         for mask in range(2**r)]
    check("retraction", sum(local[all_bits-j] for j in h) == 4**r)
    return square


def response(m):
    # In the u,w basis, adjacent swaps with one sign change permute words.
    # Solve the equalities of coefficients on the balanced block by traversal.
    r = m//2
    seen = set()
    todo = [(1 << r)-1]
    while todo:
        word = todo.pop()
        if word in seen:
            continue
        seen.add(word)
        for j in range(m-1):
            if (word >> j)&3 in (1, 2):
                todo.append(word^(3 << j))
    check("transitive", seen == {i for i in range(2**m) if i.bit_count() == r})
    for p in (3, 5, 7, 11):
        q = p*p
        values = {sum(a for _ in seen) % q for a in range(q)}
        expected = set(range(0, q, p**min(carries(r, p), 2)))
        check("response", values == expected)
        check("unit_pairing", gcd((-2)**r, q) == 1)


def valuation(x, p):
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def carries(x, p):
    total = digit = 0
    while x:
        x, a = divmod(x, p)
        digit = (2*a+digit)//p
        total += digit
    return total


for m in range(4, 13, 2):
    response(m)
    order, data = character_data(m)
    r = m//2
    for n in range(1,5):
        common, extra = averages(m, n, order, data)
        for parity, row in enumerate((common, extra)):
            expected = multiset(m, n, parity)
            for j, x in enumerate(row):
                check("multiset", x == expected[j])
        check("first", extra[:r] == [0]*r and extra[r] == comb(n+r-1,r)**2)
        if n == 1:
            check("single", common == [1]*(m+1) and sum(extra) == 1)
        print("dimension", m, "copies", n, "middle common/extra", common[r], extra[r])
    for j in range(1,r+1):
        delta = comb(2*j,j)*sum(size*det*trace**(2*j) for _,size,det,trace in data)
        check("tensor", delta == (order*comb(m,r) if j == r else 0))
    if m <= 10:
        print("Pfaffian square", pfaffian(m))
for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
    for r in range(2, 513):
        c = carries(r, p)
        norm = comb(2*r, r)
        check("carry", valuation(norm, p) == c)
        check("level2", gcd(norm, p*p) == p**min(c, 2))
print("PASS", sorted(counts.items()), "total", sum(counts.values()))
