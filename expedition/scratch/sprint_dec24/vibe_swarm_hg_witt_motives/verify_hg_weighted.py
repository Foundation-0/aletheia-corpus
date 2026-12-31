"""Exact arithmetic for the weighted de Rham lattice and the curve product bound."""
from collections import Counter
from itertools import combinations_with_replacement, product
from math import comb

checks = Counter()


def check(group, condition):
    if not condition:
        raise ArithmeticError(group, checks[group])
    checks[group] += 1


def exponents(steps, n):
    path = [0]
    for delta in steps:
        path.append(path[-1]+delta)
    check("walk", path[-1] == 0)
    low = min(path)
    drops = [(low-path[j], -delta) for j, delta in enumerate(steps) if delta < 0]
    simple = max([0]+[n+x for x, h in drops])
    weighted = max([0]+[n*h+x for x, h in drops])
    check("walk", weighted >= simple and (weighted > 0) == (n > 1 and bool(drops)))
    # Check directly with integers at the boundary and immediately below.
    for power in {0, weighted, max(0, weighted-1), simple, max(0, simple-1)}:
        x = 7**(power-low)
        passed = strict = True
        for delta in steps:
            if delta < 0:
                passed &= x % 7**n == 0
                strict &= x % 7**(-delta*n) == 0
                x, rem = divmod(x, 7**(-delta))
                if rem:
                    raise ArithmeticError("nonintegral recurrence")
            else:
                x *= 7**delta
        check("boundary", x == 7**(power-low) and (passed, strict) == (power >= simple, power >= weighted))
    return simple, weighted


def degree13():
    histogram = Counter()
    witnesses = {(1, 1, 1, 2, 3, 5): (0, 2), (1, 1, 1, 3, 3, 4): (1, 1)}
    for a in combinations_with_replacement(range(1, 13), 6):
        if sum(a) % 13:
            continue
        steps = tuple(3-sum(x*pow(7, j, 13) % 13 for x in a)//13 for j in range(12))
        for n in range(1, 6):
            result = exponents(steps, n)
            if n == 2:
                histogram[result] += 1
                if a in witnesses:
                    check("census", result == witnesses[a])
    check("census", histogram == {(0, 0): 56, (0, 2): 36, (1, 1): 836, (1, 2): 24})
    print("degree 13 W2 (ordinary, weighted)", sorted(histogram.items()))


def fermat():
    # Enumerate sorted tuples, with multiplicities by successive insertions.
    for d, p, m in [(3, 5, 2), (3, 11, 3), (3, 11, 4), (3, 17, 5), (3, 17, 6),
                    (4, 7, 2), (4, 11, 4), (5, 19, 3), (6, 11, 3), (8, 7, 2)]:
        check("fermat", p > 2*m and (p+1) % d == 0)
        k = m+1
        counts = Counter()
        for a in combinations_with_replacement(range(1, d), 2*k):
            if sum(a) % d:
                continue
            h = k-sum(a)//d
            length, mult = 0, 1
            for times in Counter(a).values():
                length += times
                mult *= comb(length, times)
            counts[h] += mult
        # Coefficients of (x+...+x^(d-1))^(2k) by inclusion-exclusion.
        for h in range(-m, m+1):
            weight = d*(k-h)-2*k
            expected = sum((-1)**i*comb(2*k, i)*comb(weight-(d-1)*i+2*k-1, 2*k-1)
                           for i in range(min(2*k, weight//(d-1))+1))
            check("fermat", counts[h] == counts[-h] == expected)
            if h > 0 and expected:
                for n in range(1, 6):
                    check("fermat", exponents((h, -h), n) == (max(0, n-h), h*(n-1)))
        check("fermat", sum(counts.values()) == ((d-1)**(2*k)+d-1)//d)
        index = sum(abs(h)*mult for h, mult in counts.items())
        if d == 3:
            check("fermat", index == {2: 2, 3: 16, 4: 90, 5: 444, 6: 2058}[m])
        print("d p dim", d, p, 2*m, "primitive", sum(counts.values()), "index exponent per level", index)


def products():
    # Over W(F_25) write i^2=-2. F(omega)=5 eta, F(eta)=-omega.
    # Mixed tensors: w e - e w. Like tensors: w w + 5 e e.
    # A second generator multiplies each first term by i and its partner by -i.
    for j in range(1, 6):
        for word in product((0, 1), repeat=2*j):
            high = [i for i, bit in enumerate(word) if bit]
            low = [i for i, bit in enumerate(word) if not bit]
            h = len(high)-j
            if h < 0:
                continue
            mixed = list(zip(high, low))
            rest = high[len(low):]
            pairs = mixed+list(zip(rest[::2], rest[1::2]))
            check("product", sorted(i for pair in pairs for i in pair) == list(range(2*j)))
            for n in (1, 2, 3):
                # Expand the chosen coefficients and the complementary word.
                a, b = 1, 1
                for r, s in pairs:
                    if word[r] == word[s]:
                        a *= 5**(n-1)
                        b *= 5**n
                    else:
                        b *= -1
                check("product", a == 5**(h*(n-1)) and b == (-1)**len(low)*5**h*a)
                for u, v in ((1, 0), (0, 1)):
                    x, y = (a*u, a*v), (b*u, -b*v)
                    def frobenius(z, ones):
                        t = (-1)**(2*j-ones)*5**ones
                        return t*z[0], -t*z[1]
                    check("product", frobenius(x, len(high)) == tuple(5**j*t for t in y))
                    check("product", frobenius(y, len(low)) == tuple(5**j*t for t in x))
    print("elliptic product words through length 10, levels 1-3")


def windows():
    # Only p mod d enters the orbit. The theorem chooses p by Dirichlet.
    for r in range(2, 33):
        length = 3*r
        d = 2**length+1
        data = []
        for spikes, expected in [((2, -1, -1), (0, 2)), ((2, 1, -1), (1, 1))]:
            half = [spikes[t//r] if t % r == 0 else 0 for t in range(length)]
            steps = half+[-x for x in half]
            rows = [0]*8
            for t in range(length):
                count = 4-2*steps[t]+steps[t+1]
                check("windows", 0 <= count <= 8)
                rows = [2*x+int(j < count) for j, x in enumerate(rows)]
            a = tuple(x+1 for x in rows)
            check("windows", all(0 < x < d for x in a) and sum(a) == 2*d)
            observed = [4-sum(x*pow(2, t, d) % d for x in a)//d for t in range(2*length)]
            check("windows", observed == steps)
            check("windows", exponents(observed, 2) == expected)
            data.append(observed*2)
            if r == 3:
                print("triple collision", d, a, expected)
        for size in range(1, r+1):
            left, right = [Counter(tuple(w[j:j+size]) for j in range(2*length)) for w in data]
            check("windows", left == right)
        check("windows", data[0] != data[1])
    print("all window sizes through 32 on periods 12 through 192")


if __name__ == "__main__":
    degree13()
    fermat()
    products()
    windows()
    print("PASS", sorted(checks.items()), "total", sum(checks.values()))
