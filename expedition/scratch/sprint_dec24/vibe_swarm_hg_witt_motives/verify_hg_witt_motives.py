"""Exact character, graph, and deformation controls for the Hodge-Witt report."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import gcd, factorial, prod

checks = Counter()


def check(tag, condition):
    if not condition:
        raise ValueError((tag, checks[tag]))
    checks[tag] += 1


def tuples():
    for d, m in [(3, 2), (4, 1), (5, 2), (6, 2), (7, 1), (8, 1), (9, 1), (13, 2)]:
        units = [t for t in range(1, d) if gcd(t, d) == 1]
        count, balanced = 0, 0
        for a in combinations_with_replacement(range(1, d), 2*m+2):
            if sum(a) % d:
                continue
            count += 1
            b = {t: 2*m+1-sum(t*x % d for x in a)//d for t in units}
            is_hodge = all(z == m for z in b.values())
            balanced += is_hodge
            for p in [2, 3, 5, 7, 11, 13, 17, 19]:
                if d % p == 0:
                    continue
                orbit = [1]
                while orbit[-1]*p % d != 1:
                    orbit.append(orbit[-1]*p % d)
                f = len(orbit)
                step = (p**f-1)//d
                digits = 0
                for x in a:
                    r = (d-x)*step
                    while r:
                        r, digit = divmod(r, p)
                        digits += digit
                slope = Fraction(sum(b[t] for t in orbit), f)
                check("slopes", slope == Fraction(digits, f*(p-1))-1)
                check("slopes", not (is_hodge or d-1 in orbit) or slope == m)
                check("slopes", f != 1 or slope == b[1])
        print("tuples", d, 2*m, count, balanced)


def census35():
    units = [t for t in range(1, 18) if gcd(t, 35) == 1]
    sig = {x: tuple(2*(x*t % 35)-35 for t in units) for x in range(1, 35)}

    def signature(a):
        return tuple(map(sum, zip(*(sig[x] for x in a))))

    halves = defaultdict(list)
    for a in combinations_with_replacement(range(1, 35), 4):
        halves[signature(a)].append(a)
    all_tuples = [a+b for key, left in halves.items() for a in left
                  for b in halves.get(tuple(-x for x in key), []) if a[-1] <= b[0]]
    signs = {x: sum(35 <= 4*(x*2**j % 35) < 70 for j in range(12)) for x in sig}

    def split(a):
        if any(35-x in a for x in a):
            return True
        if any(not any(signature(b)) for b in combinations(a, 4)):
            return True
        for b in combinations(a, 3):
            z = -sum(b) % 35
            if z and not any(signature(b+(z,))):
                return True
        return False

    table = Counter()
    for a in all_tuples:
        check("d35", all(sum(t*x % 35 for x in a) == 140 for t in range(35) if gcd(35,t) == 1))
        table[split(a), sum(signs[x] for x in a) % 2] += 1
    check("d35", table == {(True,0): 4947, (False,0): 4, (False,1): 24})
    print("degree 35 (has split, sign bit)", sorted(table.items()))


def split_prime():
    for p, target in [(101, 4943), (251, 1)]:
        # Gauss product = p times the character sum on sum x_i=0 divided by p-1.
        # Lift inverse power characters via repeated p-th powers.
        mod = p**4
        a = (1, 6, 11, 16, 20, 21)
        digits = [(25-x)*((p-1)//25) for x in a]
        lead = -pow(prod(factorial(r) for r in digits), -1, p)
        check("d25", pow(lead, p, p*p) == target)
        c = [1]+[0]*(p-1)
        for r in digits:
            chi = [0]+[pow(x, -r*p**3, mod) for x in range(1,p)]
            c = [sum(z*c[i-j] for j,z in enumerate(chi)) % mod for i in range(p)]
        j = c[0]*pow(p-1, -1, mod) % mod
        check("d25", j == p**2*target)
        print("split", p, target)


def lift_tests():
    for p in [2, 3, 5, 7]:
        q = p*p
        for a, b, c, d in product(range(p), repeat=4):
            rank = 2 if (a*d-b*c) % p else int(any((a,b,c,d)))
            # Q=I+pW. Count fixed residual vectors and all second digits.
            fixed = sum((a*x+b*y) % p == (c*x+d*y) % p == 0
                        for x,y in product(range(p), repeat=2))
            check("carry", q*fixed == p**(4-rank))
        if p > 3:
            continue
        counts = Counter()
        for a, b, c, d in product(range(q), repeat=4):
            if (a*d-b*c) % p == 0:
                continue
            for x, y in [(1,j) for j in range(p)]+[(0,1)]:
                def defect(u, v):
                    return u*(c*u+d*v)-v*(a*u+b*v)
                if defect(x, y) % p:
                    continue
                dx, dy = 1-x, x
                lifts = sum(defect(x+p*t*dx, y+p*t*dy) % q == 0 for t in range(p))
                base = defect(x, y)//p
                slope = (defect(x+p*dx, y+p*dy)//p-base) % p
                check("flags", lifts == (1 if slope else p*int(base % p == 0)))
                counts[lifts] += 1
        m = (p*p-1)*p**4
        check("flags", [counts[t] for t in (0,1,p)] == [(p-1)*m,p*(p-2)*m,m])
        print("flags", p, sorted(counts.items()))
    for p in (5, 11, 17):
        q = p*p
        for a, b in product(range(q), repeat=2):
            # Images of all lines generated by (1,pt) under a I + b pi.
            stable = 0
            for t in range(p):
                x, y = (a-b*p*t) % q, (p*b+a*p*t) % q
                stable += (y-p*t*x) % q == 0
            check("elliptic", stable == p*int(b % p == 0))
            # Norm identity from multiplying the conjugate matrix.
            det = (a*a+p*b*b) % q
            check("elliptic", (det % p != 0) == (a % p != 0))
        for n in (2,3,4):
            t = p**n
            numerator, denominator = 1728*4*t**3, 4*t**3+27
            check("marked", gcd(numerator, denominator) == 1 and denominator > 1)
            check("marked", denominator % t == 27 % t)
    for k in range(1, 6):
        # Gram of the diagonal and two fibers on an elliptic square.
        gram = ((0,1,1),(1,0,1),(1,1,0))
        for u,v in product(range(-k,k+1), repeat=2):
            z = (u-v,-u-v,v)
            val = sum(x*y*gram[i][j] for i,x in enumerate(z) for j,y in enumerate(z))
            check("index", val == -2*(u*u+v*v))


if __name__ == "__main__":
    tuples()
    census35()
    split_prime()
    lift_tests()
    print("PASS", sorted(checks.items()), "total", sum(checks.values()))

