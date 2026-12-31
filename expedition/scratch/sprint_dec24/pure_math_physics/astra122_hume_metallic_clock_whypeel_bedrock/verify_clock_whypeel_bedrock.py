#!/usr/bin/env python3
"""Exact replay. Optional --states prints the entire k-bonacci census as TSV."""
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
from math import gcd, isqrt, prod
import sys


def check(ok, *context):
    if not ok:
        raise ArithmeticError(context)


def det(a):
    if not a:
        return 1
    if len(a) == 1:
        return a[0][0]
    return sum((-1)**j*x*det([r[:j]+r[j+1:] for r in a[1:]])
               for j, x in enumerate(a[0]))


def smith(a):
    n = len(a)
    divisors = [1]
    for size in range(1, n+1):
        sets = list(combinations(range(n), size))
        divisors.append(gcd(*(det([[a[i][j] for j in cols] for i in rows])
                              for rows in sets for cols in sets)))
    factors = tuple(y//x for x, y in zip(divisors, divisors[1:]))
    check(prod(factors) == abs(det(a)) > 0)
    check(all(y % x == 0 for x, y in zip(factors, factors[1:])))
    return factors


def returns(k, step, limit):
    columns = [tuple(int(i == j) for i in range(k)) for j in range(k)]
    for n in range(1, limit+1):
        columns = list(map(step, columns))
        mat = [[x-int(i == j) for j, x in enumerate(col)]
               for i, col in enumerate(columns)]  # transpose
        yield n, smith(mat)


def kernel(q, factors):
    return prod(gcd(q, h) for h in factors)


def cycles(f):
    """Functional graph, including partial maps. Discard all trees."""
    seen = set()
    for v in f:
        if v in seen:
            continue
        path, index = [], {}
        while v in f and v not in seen:
            index[v] = len(path)
            path.append(v)
            seen.add(v)
            v = f[v]
        if v in index:
            yield path[index[v]:]


def fixed(hist, n):
    return sum(d*h for d, h in hist.items() if n % d == 0)


def histstr(h):
    return ' '.join(f'{n}x{h[n]}' for n in sorted(h) if h[n]) or '-'


def residue(v, q):
    return tuple(x % q for x in v)


def quadratic():
    tests = 0
    for m in range(3, 19):
        delta = m*m-4

        def fl(a, b):
            s = isqrt(b*b*delta)
            return (2*a+m*b+(s if b >= 0 else -s-1))//2

        def mul(v):
            a, b = v
            return -b, a+m*b

        factors = list(returns(2, mul, 48))
        prev, curr = 0, 1
        for n, ds in factors:
            nxt = m*curr-prev
            g = gcd(curr, prev+1)
            check(ds == (g, (nxt-prev-2)//g))
            prev, curr = curr, nxt
        for q in range(1, 33):
            def step(v):
                a, b = mul(v)
                d = fl(a, b)//q
                check(0 <= d < m)
                return a-q*d, b

            def domain(v):
                a, b = v
                high = fl(a+q*(m-1), b-q) >= 0
                u, w = a+m*b, -b
                return fl(-u, -w) >= 0 and fl(u-q*high, w+q) >= 0

            f, inside = {}, set()
            for b in range(-2*q, 2*q+1):
                start = -fl(0, b)
                for a in range(start, start+q):
                    v = a, b
                    f[v] = step(v)
                    if domain(v):
                        inside.add(v)
            cs = list(cycles(f))
            check(inside == {v for c in cs for v in c})
            hist = Counter(map(len, cs))
            tail = (q*(1-m), q)
            check(f[tail] == tail and f[(0, 0)] == (0, 0))
            check(hist[1] == 1+gcd(q, m-2))
            check(fl(-m+1, 1) == 0 and mul((1-m, 1)) == (-1, 1))
            check({v for v in inside if v[1] == 0} == {(0, 0)})
            check({v for v in inside if residue(v, q) == (0, 0)} == {tail, (0, 0)})
            check(Counter(residue(v, q) for v in inside) ==
                  Counter(product(range(q), repeat=2))+Counter([(0, 0)]))
            for a, b in inside:
                # v_conj in (-d-1,-d], including all true embedded cuts
                digit = fl(-a-m*b, b)//q
                pre = m*(a+q*digit)+b, -a-q*digit
                check(pre in inside and f[pre] == (a, b))
                if (a, b) != tail:
                    prev = a+m*b-q*int(fl(a+q*(m-1), b-q) >= 0)
                    check(fl(-prev, b-q) < 0)
            torus = {v: residue(mul(v), q) for v in product(range(q), repeat=2)}
            th = Counter(map(len, cycles(torus)))
            check(hist == th+Counter([1]))
            for n, ds in factors:
                check(fixed(hist, n) == 1+kernel(q, ds) == 1+fixed(th, n))
                tests += 1
            if (m, q) in [(3, 1), (3, 2), (3, 5), (4, 6), (5, 9), (8, 12), (18, 32)]:
                print('H1', m, q, len(inside), histstr(hist),
                      [fixed(hist, n) for n in (1, 2, 3, 6, 12, 24, 48)])
    print('H1 return tests', tests)


def multi(v):
    t = v[-1]
    return (t,)+tuple(a+t for a in v[:-1])


class Bonacci:
    def __init__(self, k):
        self.k = k
        self.s = 1 << 200
        self.powers = self.isolate(self.s)
        self.cache = {}

    def isolate(self, s):
        def poly(x):
            return x**self.k-sum(x**j*s**(self.k-j) for j in range(self.k))
        lo, hi = s, 2*s
        while hi-lo > 1:
            mid = (lo+hi)//2
            if poly(mid) < 0:
                lo = mid
            else:
                hi = mid
        check(poly(lo) < 0 < poly(hi))
        return [(lo**j//s**(j-1), -((-hi**j)//s**(j-1))) for j in range(1, 68)]

    def floor(self, b):
        if b in self.cache:
            return self.cache[b]
        if not any(b):
            return 0
        s, powers = self.s, self.powers
        while True:
            lo = sum(x*(l if x > 0 else h) for x, (l, h) in zip(b, powers))
            hi = sum(x*(h if x > 0 else l) for x, (l, h) in zip(b, powers))
            if lo//s == (hi-1)//s:
                self.cache[b] = lo//s
                return lo//s
            s *= s
            powers = self.isolate(s)

    def box(self):
        k, s = self.k, self.s
        check(10*self.powers[0][0] > (18 if k == 3 else 19)*s)
        # Negative quartic root on (-4/5,-3/4).
        if k == 4:
            poly = lambda x: x**4-x**3-x**2-x-1
            check(poly(Fraction(-4, 5)) > 0 > poly(Fraction(-3, 4)))
            check(40*49 < 36*57)
        tr = [k, 1, 3, 7][:k]
        while len(tr) < 2*k-1:
            tr.append(sum(tr[-k:]))
        H = [tr[i:i+k] for i in range(k)]
        D = det(H)
        adj = [[(-1)**(i+j)*det([r[:i]+r[i+1:] for r in H[:j]+H[j+1:]])
                for j in range(k)] for i in range(k)]
        check(D in (-44, -563))
        powers = [(s, s)]+self.powers
        bounds = []
        for i, row in enumerate(adj):
            check(sum(map(abs, row)) < 2*abs(D))
            # beta^j * r_i via shifted powers, all coefficients integral
            low = high = 0
            v = (1,)+(0,)*(k-1)
            for j in range(64):
                lo = hi = 0
                for a, (l, h) in zip(row, powers[j:]):
                    lo += min(-a*l, -a*h)
                    hi += max(-a*l, -a*h)
                den = -D*s
                if j == 0:
                    low, high = min(0, lo), max(0, hi)
                low += min(0, lo-den*v[i])
                high += max(0, hi-den*v[i])
                v = multi(v)
            tail = Fraction(42*6**64, 7**64)
            l = Fraction(low, den)-tail
            h = Fraction(high, den)+tail
            check(-2 < l <= h < 2, i, l, h)
            bounds.append((l*100//1, -(-h*100//1)))
        print('box', k, 'hundredths', bounds)
        return bounds

    def step(self, v, q):
        w = multi(v)
        d = (w[0]+self.floor(w[1:]))//q
        check(0 <= d <= 1)
        return (w[0]-d*q,)+w[1:]

    def strip(self, v, q):
        return 0 <= v[0]+self.floor(v[1:]) < q

    def graph(self, q, bounds):
        ranges = [range(l*q//100+1, -(-h*q//100)) for l, h in bounds[1:]]
        for b in product(*ranges):
            first = -self.floor(b)
            for a in range(first, first+q):
                v = (a,)+b
                yield v, self.step(v, q)


A, B, C, D = (2, -1, 0), (0, 2, -1), (1, -2, 1), (2, 1, -1)
GAPS = (A, B, C, D)


def add(a, b, scale=1):
    return tuple(x+scale*y for x, y in zip(a, b))


def gap_proof(base):
    # Two periodic states have every coefficient difference strictly below 4.
    V = {v for v in product(range(-3, 4), repeat=3)
         if any(v[1:]) and base.floor(v[1:])+v[0] in (-1, 0)}
    sizes = [len(V)]
    while True:
        edges = [(v, add(multi(v), (e, 0, 0), -1))
                 for v in V for e in (-1, 0, 1)]
        W = {v for v, w in edges if w in V} & {w for v, w in edges if w in V}
        if W == V:
            break
        V = W
        sizes.append(len(V))
    check(V == set(GAPS) | {tuple(-x for x in a) for a in GAPS}, V, sizes)
    check(all(base.strip(v, 1) for v in GAPS))
    check([(u, v) for u in GAPS for v in GAPS if add(u, v) in GAPS] ==
          [(A, B), (B, A)])
    check(multi(A) == B and multi(B) == add((1, 0, 0), D, -1))
    check(multi(C) == add((1, 0, 0), B) and multi(D) == add((1, 0, 0), A, -1))
    check(sizes == [26, 16, 10, 8])
    check(all(base.strip(multi(v), 1) for v in (A, B, D)))
    check(multi(multi(multi(A))) == (1, 0, 0))
    expected = {(A, B, 0), (A, tuple(-x for x in C), 1),
                (B, tuple(-x for x in D), 1), (C, B, 1),
                (D, tuple(-x for x in A), 1)}
    check({(v, w, multi(v)[0]-w[0]) for v, w in edges
           if v in GAPS and w in V} == expected)
    # No common open disk can survive the growth bound.
    check(2*3*8+16 < 3**4)
    print('gap pruning', sizes)


def pair_defect(q, graph):
    """Unordered pairs with a signed transition, independently of cycle extraction."""
    f, flip = {}, set()
    for x, u in graph.items():
        for gap in GAPS:
            y = add(x, gap, q)
            if y not in graph:
                continue
            v = graph[y]
            w = add(v, u, -1)
            check(all(t % q == 0 for t in w))
            w = tuple(t//q for t in w)
            if w in GAPS:
                f[x, gap] = u, w
            else:
                neg = tuple(-t for t in w)
                if neg in GAPS:
                    f[x, gap] = v, neg
                    flip.add((x, gap))
    plus, minus = Counter(), Counter()
    for path in cycles(f):
        # Accumulate the affine constant of the closed gap walk.
        offset = (0, 0, 0)
        start = path[0][0]
        image = start
        for x, gap in path:
            y, new_gap = f[x, gap]
            h = add(multi(x), y, -1)
            options = {(A, B): [(0, 0, 0), (1, 0, 0)], (A, C): [C],
                       (B, D): [D], (C, B): [(0, 0, 0)], (D, A): [A]}
            check(h in [tuple(q*a for a in v) for v in options[gap, new_gap]])
            offset = add(multi(offset), h)
            image = multi(image)
        check(add(image, offset, -1) == start)
        target = minus if sum(v in flip for v in path) % 2 else plus
        target[len(path)] += 1
    if q % 2 == 0:
        check(plus[3] >= 1)
        plus[3] -= 1
    return +plus, +minus


def census(base, q, bounds, factors, out):
    k = base.k
    graph = dict(base.graph(q, bounds))
    cs = list(cycles(graph))
    lengths = {v: len(c) for c in cs for v in c}
    hist = Counter(map(len, cs))
    fibers = defaultdict(list)
    for v in lengths:
        fibers[residue(v, q)].append(v)
        check(base.strip(v, q))
    sizes = Counter(map(len, fibers.values()))
    check(len(fibers) == q**k)
    torus = {v: residue(multi(v), q) for v in product(range(q), repeat=k)}
    th = Counter(map(len, cycles(torus)))
    check(hist[1] == 1 and th[1] == gcd(q, k-1))
    if q == k-1:
        check(len(lengths) > q**k)
    for z, vs in fibers.items():
        check({graph[v] for v in vs} == set(fibers[torus[z]]))
    if k == 3:
        t = int(q % 2 == 0)
        check(max(sizes) <= 3 and sizes[3] == t)
        if t:
            triple = [(-3, 0, 1), (1, -2, 1), (1, 2, -1)]
            triple = [tuple(a*(q//2) for a in v) for v in triple]
            check(set(fibers[q//2, 0, q//2]) == set(triple))
            check([graph[v] for v in triple] == triple[1:]+triple[:1])
        plus, minus = pair_defect(q, graph)
        check(len(lengths) == q**3+2*t+sum(d*h for H in (plus, minus) for d, h in H.items()))
        predicted = th.copy()
        predicted[1] -= t
        predicted[3] += t
        predicted.update(plus)
        for d, h in minus.items():
            predicted[d] -= h
            predicted[2*d] += h
        check(all(v >= 0 for v in predicted.values()) and +predicted == hist)
    for n, ds in factors:
        K = kernel(q, ds)
        check(K == fixed(th, n))
        if k == 3:
            correction = (3*int(n % 3 == 0)-1)*t+fixed(plus, n)
            correction += sum(d*h*(-1 if n//d % 2 else 1)
                              for d, h in minus.items() if n % d == 0)
            check(fixed(hist, n) == K+correction)
    print('H2', 'k', k, 'q', q, 'N', len(lengths), 'fib', histstr(sizes),
          'cycles', histstr(hist), 'pair+/-',
          (histstr(plus), histstr(minus)) if k == 3 else 'n/a')
    for v in sorted(lengths):
        row = [k, q, *v, *(['']*(4-k)), lengths[v], *graph[v], *(['']*(4-k))]
        out.append('\t'.join(map(str, row))+'\n')


def bonacci():
    out = ['k\tq\ta\tb\tc\td\tperiod\tnext_a\tnext_b\tnext_c\tnext_d\n']
    for k, limit in ((3, 16), (4, 5)):
        base = Bonacci(k)
        bounds = base.box()
        if k == 3:
            gap_proof(base)
            x = (26, 0, 0)
            path = [x]
            for _ in range(125):
                path.append(base.step(path[-1], 27))
            check(path[117] == add(x, (-2, -1, 1), 27))
            check(len(set(path[:125])) == 125 and path[125] == path[8])
        factors = list(returns(k, multi, 120))
        for q in range(1, limit+1):
            census(base, q, bounds, factors, out)
    data = ''.join(out).encode('ascii')
    check(len(out)-1 == 19571)
    check(sha256(data).hexdigest() ==
          '9f01cf227fb0c7dba0f471d32bc3e5234f2c0f0d25bdc9bc0a2efa261c8351a1')
    print('states', len(out)-1, sha256(data).hexdigest())
    return data


def val(x, p):
    check(x != 0)
    s = 0
    while x % p == 0:
        x //= p
        s += 1
    return s


def lucas(m, n, mod=0):
    # Powering a+b*M by repeated squaring in the quadratic order
    a, b = 1, 0
    for bit in bin(n)[2:]:
        a, b = a*a+b*b, b*(2*a+m*b)
        if bit == '1':
            a, b = b, a+m*b
        if mod:
            a, b = a % mod, b % mod
    return a, b


def order(m, p):
    a, b = 1, 0
    for n in range(1, 4*p+1):
        a, b = b, (a+m*b) % p
        if (a, b) == (1, 0):
            return n
    raise ArithmeticError((m, p))


def level(m, n, p):
    a, b = lucas(m, n)
    return tuple(val(d, p) for d in smith([[a-1, b], [b, a+m*b-1]]))


def lift_test(m, p, pi, W, rank):
    # Direct orbits over the full p^2 module, including shorter base periods.
    def moves(q):
        return {(x, y): (y, (x+m*y) % q) for x, y in product(range(q), repeat=2)}
    base = {v: len(c) for c in cycles(moves(p)) for v in c}
    r, s, t = W
    counts, retained = Counter(), Counter()
    powers = {l: lucas(m, l, p*p) for l in set(base.values())}
    for c in cycles(moves(p*p)):
        for at, (x, y) in enumerate(c):
            v = (x % p, y % p)
            l = base[v]
            check(pi % l == 0)
            j = len(c)//l
            check(len(c) == l*j)
            a, b = powers[l]
            # Affine return on the two lift coordinates
            X, Y = v
            u, w = (x-X)//p, (y-Y)//p
            i, h = ((a-1)*X+b*Y)//p, (b*X+(a+m*b-1)*Y)//p
            lifted = (X+p*((i+a*u+b*w) % p), Y+p*((h+b*u+(a+m*b)*w) % p))
            check(lifted == c[(at+l) % len(c)])
            check(c[(at+pi) % len(c)] == ((x+p*(r*X+s*Y)) % (p*p),
                                          (y+p*(s*X+t*Y)) % (p*p)))
            keep = ((i+(a-1)*u+b*w) % p == (h+b*u+(a+m*b-1)*w) % p == 0)
            check(keep == (j == 1))
            retained[v] += keep
            fixed_pi = (r*x+s*y) % p == (s*x+t*y) % p == 0
            check(fixed_pi == (pi % len(c) == 0))
            check((pi*p) % len(c) == 0)
            counts[fixed_pi] += 1
    for (x, y), l in base.items():
        a, b = lucas(m, l)
        ds = smith([[a-1, b], [b, a+m*b-1]])
        index = sum(d % p == 0 for d in ds)
        check(retained[x, y] in (0, p**index))
        if p % 2 and (m*m+4) % p == 0 and (x or y) and l < pi:
            check(l == 4 and retained[x, y] == (p if (m*m+4) % (p*p) == 0 else 0))
    check(counts[True] == p**(4-rank))
    return counts[True]


def metallic():
    primes = [p for p in range(2, 252) if all(p % d for d in range(2, isqrt(p)+1))]
    counts, first = Counter(), {}
    zero_by_m = defaultdict(list)
    rows = {(1, 2), (1, 3), (1, 5), (2, 2), (2, 13), (2, 31), (3, 13),
            (3, 241), (4, 2), (4, 3), (5, 11), (9, 3), (11, 5)}
    direct = 0
    for p in primes:
        for m in range(1, 25):
            pi = order(m, p)
            delta = m*m+4
            a, b = lucas(m, pi)
            check(a % p == 1 and b % p == 0)
            r, s = (a-1)//p % p, b//p % p
            t = (r+m*s) % p
            W = r, s, t
            rank = 2 if (r*t-s*s) % p else int(any(W))
            levels = level(m, pi, p)
            check(rank == levels.count(1))
            if p == 2:
                if m % 2:
                    check(pi == 3 and rank == 2 and levels == (1, 1))
                else:
                    check(pi == 2 and levels == (val(m, 2),)*2)
            else:
                check((r+t) % p == 0 and pi % 2 == 0)
                d = val(delta, p)
                h = val(b, p)
                check(levels == (h, h+d))
                if d:
                    check(pi == 4*p and rank == 1 and h == 1)
                else:
                    chi = 1 if pow(delta, (p-1)//2, p) == 1 else -1
                    check((2*(p-chi)) % pi == 0 and rank in (0, 2))
                    check((lucas(m, p-chi, p*p)[1] == 0) == (rank == 0))
            for j in (1, 2, 3):
                target = tuple(h+j for h in levels)
                if p == 2 and m % 4 == 2:
                    target = j+1, j+2
                # Exact Smith valuations for small p, and truncated at p^7 otherwise.
                if p <= 13:
                    check(level(m, pi*p**j, p) == target)
                else:
                    Q = p**7
                    u, v = lucas(m, pi*p**j, Q)
                    g = gcd(Q, u-1, v)
                    check(g == p**min(7, target[0]))
                    check(gcd(Q*Q, (u-1)*(u-1+m*v)-v*v, Q*g) ==
                          p**sum(min(7, h) for h in target))
            for e in (2, 3, 4):
                jump = max(0, e-levels[0])
                check(lucas(m, pi*p**jump, p**e) == (1, 0))
                if jump:
                    check(lucas(m, pi*p**(jump-1), p**e) != (1, 0))
            counts[rank] += 1
            if not rank:
                zero_by_m[m].append(p)
            first.setdefault(rank, (p, m))
            if (m, p) in rows:
                print('H3', m, p, pi, W, rank, levels, p**(4-rank))
            if p <= 7 or (m, p) in {(2, 13), (3, 13), (5, 11)}:
                direct += p**4
                lift_test(m, p, pi, W, rank)
    check(first == {0: (2, 4), 1: (5, 1), 2: (2, 1)})
    check(not zero_by_m[1] and zero_by_m[2][:2] == [13, 31] and zero_by_m[3][0] == 241)
    check(zero_by_m[4][:2] == [2, 3])
    check(counts == {0: 40, 1: 28, 2: 1228} and direct == 146715)
    print('H3 rank counts', sorted(counts.items()), 'first (p,m)', sorted(first.items()),
          'direct lifts', direct)


def rational():
    for a, b in [(3722, 2705), (3, 2), (4, 3), (7, 2), (11, 6)]:
        beta = Fraction(a, b)
        check(gcd(a, b) == 1)
        n = 1
        while a**(n-1)*(a-b) <= b**n:
            n += 1
        x = Fraction(b**n, a**n-b**n)
        y = x
        for j in range(n):
            y *= beta
            d = y//1
            check(d == int(j == n-1))
            y -= d
        check(x == y)
        if a == 3722:
            check(n == 5 and x == Fraction(144822602370940625, 569479361199149007))
            print('rational periodic', n, x)
            y = Fraction(1, 2)
            for j in range(7):
                print('rational half', j, y)
                if j:
                    check(y.denominator == b**j)
                y = beta*y % 1
        for q in range(1, 21):
            for h in range(q):
                x = Fraction(h, q)
                for j in range(32):
                    y = beta*x % 1
                    check(y.denominator == (b*x.denominator //
                          (gcd(a, x.denominator)*gcd(b, x.numerator))))
                    x = y
    print('rational transitions', 5*210*32)


def main():
    if sys.argv[1:] == ['--states']:
        from contextlib import redirect_stdout
        from io import StringIO
        with redirect_stdout(StringIO()):
            data = bonacci()
        sys.stdout.buffer.write(data)
        return
    check(len(sys.argv) == 1)
    quadratic()
    bonacci()
    metallic()
    rational()
    print('PASS')


if __name__ == '__main__':
    main()
