#!/usr/bin/env python3
# check_relations.py -- checks for Sections 16 to 19 and for Proposition 1.21. Python 3, standard library only.
# Exact rational arithmetic where the statement is rational (C4, C6 counts, C8, C9, C10); floating point with
# explicit tolerances for the identities between trigonometric expressions.
#   C1  Lemma 16.1(c): the Fourier expansion of Phi (random points, and a discrete Fourier transform for k = 2, 3)
#   C2  Lemma 16.1(a),(b): Phi <= 1, the form (2), and Phi <= 0 where some ||x_i|| <= delta_i (random and grid points)
#   C3  Lemma 16.2: the integral of Phi(tv+s) by an exact quadrature rule on random speed vectors
#   C4  Lemma 17.1: f(8) > 1 > f(9) and g(10) > 1 > g(11) with rational enclosures; monotonicity in floating point
#   C5  Corollary 1.16(a) on random sets without odd signed relations
#   C6  Theorem 1.17 on tight and near-tight sets with 9 <= k <= 12; {1,...,9} has 272 odd and 274 even signed relations
#   C7  the measures in the proofs of Theorem 1.19(a), (b) and of Proposition 18.1
#   C8  Proposition 1.21 for j <= 5, and the witness time for j <= 30
#   C9  every primitive set of five speeds at most 24 with ML < 1/5 contains a, b, a+b (independent enumeration)
#   C10 the integer bounds of Theorem 1.12 for 2 <= k <= 10^4
#   C11 Lemma 19.2: the three moments of a_h for five values of h
#   C12 Lemma 19.3: the two identities for v = (1,2,3), h = 1/4, alpha = (1/2,1/2,1/2) and four cosets
import math, random, itertools, sys
from fractions import Fraction as F
from math import gcd
rnd = random.Random(20261201)
def nid(y): y -= math.floor(y); return min(y, 1 - y)
def ee(y): return complex(math.cos(2 * math.pi * y), math.sin(2 * math.pi * y))
def Phi(x, w):
    k = len(x); s = [math.sin(math.pi * t) ** 2 for t in x]; c = [math.cos(math.pi * t) ** 2 for t in x]
    return math.prod(s) - sum(w[i] * c[i] * math.prod(s[j] for j in range(k) if j != i) for i in range(k))
def Phihat(m, w):
    k = len(m); S = [i for i in range(k) if m[i]]
    beta = 1 - sum(w[i] for i in range(k) if not m[i]) + sum(w[i] for i in S)
    return 2.0 ** -k * (-0.5) ** len(S) * beta
def ML(v):
    best = F(0); k = len(v)
    for i in range(k):
        for j in range(i, k):
            q = v[i] + v[j]
            for m in range(1, q // 2 + 1):
                d = min(min((x * m) % q, q - (x * m) % q) for x in v)
                if d * best.denominator > best.numerator * q: best = F(d, q)
    return best
def relation_counts(v):
    """N[r] = number of m in {-1,0,1}^k, m != 0, with m.v = 0 and support of size r (m and -m both counted)"""
    k = len(v); dp = {0: [1] + [0] * k}
    for x in v:
        nd = {}
        for s, a in dp.items():
            for t, sh in ((s, 0), (s + x, 1), (s - x, 1)):
                b = nd.setdefault(t, [0] * (k + 1))
                for r in range(k + 1 - sh): b[r + sh] += a[r]
        dp = nd
    N = dp[0][:]; N[0] = 0; return N
def has_odd_relation(v): return any(n for r, n in enumerate(relation_counts(v)) if r % 2)
ok = True
def report(name, good, info=''):
    global ok; ok &= bool(good); print(('PASS ' if good else 'FAIL ') + name + ('   ' + info if info else '')); sys.stdout.flush()

# C1
err = 0.0
for k in range(2, 6):
    for _ in range(40):
        w = [rnd.uniform(0, 1.5) for _ in range(k)]; x = [rnd.random() for _ in range(k)]
        ser = sum(Phihat(m, w) * ee(sum(a * b for a, b in zip(m, x))) for m in itertools.product((-1, 0, 1), repeat=k))
        err = max(err, abs(ser - Phi(x, w)))
dft = 0.0
for k in (2, 3):
    w = [rnd.uniform(0, 1.5) for _ in range(k)]
    for m in itertools.product((-2, -1, 0, 1), repeat=k):
        c = sum(Phi([g / 4 for g in grid], w) * ee(-sum(a * g for a, g in zip(m, grid)) / 4) for grid in itertools.product(range(4), repeat=k)) / 4 ** k
        want = Phihat(m, w) if all(abs(a) <= 1 for a in m) else 0.0
        dft = max(dft, abs(c - want))
report('C1 Fourier expansion of Phi', err < 1e-12 and dft < 1e-12, 'max error %.1e, DFT %.1e' % (err, dft))

# C2
worst_pos = -1.0; worst_one = -1.0; form = 0.0; npts = 0
for k in range(2, 7):
    for _ in range(300):
        d = [rnd.choice((0.0, rnd.uniform(0, 0.49))) for _ in range(k)]; w = [math.tan(math.pi * t) ** 2 for t in d]
        x = [rnd.random() for _ in range(k)]
        worst_one = max(worst_one, Phi(x, w) - 1)
        if all(nid(t) > 1e-3 for t in x):
            alt = math.prod(math.sin(math.pi * t) ** 2 for t in x) * (1 - sum(w[i] / math.tan(math.pi * x[i]) ** 2 for i in range(k)))
            form = max(form, abs(alt - Phi(x, w)) / (1 + abs(alt)))
        i = rnd.randrange(k); x[i] = rnd.uniform(-d[i], d[i]); worst_pos = max(worst_pos, Phi(x, w)); npts += 1
for k in (2, 3):
    d = [rnd.uniform(0.05, 0.4) for _ in range(k)]; w = [math.tan(math.pi * t) ** 2 for t in d]
    for grid in itertools.product(range(24), repeat=k):
        x = [g / 24 for g in grid]
        if any(nid(x[i]) <= d[i] for i in range(k)): worst_pos = max(worst_pos, Phi(x, w)); npts += 1
report('C2 sign of Phi', worst_pos < 1e-12 and worst_one < 1e-12 and form < 1e-9, '%d points with some ||x_i|| <= delta_i, max Phi %.1e' % (npts, worst_pos))

# C3
err = 0.0; nrel = 0
for _ in range(200):
    k = rnd.randint(2, 5); v = [rnd.randint(-6, 6) for _ in range(k)]; w = [rnd.uniform(0, 1.5) for _ in range(k)]
    s = [0.0] * k if rnd.random() < 0.3 else [rnd.random() for _ in range(k)]
    n = sum(abs(a) for a in v) + 1
    lhs = sum(Phi([t / n * v[i] + s[i] for i in range(k)], w) for t in range(n)) / n
    rhs = Phihat((0,) * k, w)
    for m in itertools.product((-1, 0, 1), repeat=k):
        if any(m) and sum(a * b for a, b in zip(m, v)) == 0:
            rhs += Phihat(m, w) * math.cos(2 * math.pi * sum(a * b for a, b in zip(m, s))); nrel += 1
    err = max(err, abs(lhs - rhs))
report('C3 integral identity', err < 1e-11, '200 speed vectors, %d relations, max error %.1e' % (nrel, err))

# C4: rational enclosures. pi lies between the two fractions; for 0 < x < 1 the alternating Taylor series give
# x - x^3/6 <= sin x <= x - x^3/6 + x^5/120 and 1 - x^2/2 <= cos x <= 1 - x^2/2 + x^4/24.
PL, PU = F(314159265358979, 10 ** 14), F(314159265358980, 10 ** 14)
def tan2(n):
    xl, xu = PL / n, PU / n
    sl, su = xl - xl ** 3 / 6, xu - xu ** 3 / 6 + xu ** 5 / 120
    cl, cu = 1 - xu ** 2 / 2, 1 - xl ** 2 / 2 + xl ** 4 / 24
    return (sl / cu) ** 2, (su / cl) ** 2
good = 8 * tan2(9)[0] > 1 > 9 * tan2(10)[1] and 10 * tan2(10)[0] > 1 > 11 * tan2(11)[1]
f = [k * math.tan(math.pi / (k + 1)) ** 2 for k in range(2, 2001)]; g = [n * math.tan(math.pi / n) ** 2 for n in range(3, 2001)]
good &= all(a > b for a, b in zip(f, f[1:])) and all(a > b for a, b in zip(g, g[1:]))
report('C4 thresholds', good, 'f(8) > %.4f, f(9) < %.4f, g(10) > %.4f, g(11) < %.4f' % (8 * tan2(9)[0], 9 * tan2(10)[1], 10 * tan2(10)[0], 11 * tan2(11)[1]))

# C5
cnt = 0; good = True; slack = 1.0
for k in range(3, 8):
    for _ in range(400):
        v = sorted(rnd.sample(range(1, 61), k))
        if has_odd_relation(v): continue
        m = float(ML(v)); b = math.atan(k ** -0.5) / math.pi; cnt += 1; good &= m >= b; slack = min(slack, m - b)
report('C5 lower bound for sets without odd signed relations', good and cnt > 100, '%d sets, least margin %.4f' % (cnt, slack))

# C6
good = True; info = []
cases = [list(range(1, k + 1)) for k in range(9, 13)] + [list(range(1, k)) + [k * s] for k in (11, 12) for s in (2, 3)]
for v in cases:
    k = len(v); delta = ML(v); w = math.tan(math.pi * float(delta)) ** 2; N = relation_counts(v)
    term = lambda r: N[r] * 2.0 ** -r * (1 + (2 * r - k) * w)
    lhs = sum(term(r) for r in range(1, k + 1, 2)); rhs = 1 - k * w + sum(term(r) for r in range(2, k + 1, 2))
    good &= k * w < 1 and lhs >= rhs - 1e-12
    if v == list(range(1, 10)): good &= (sum(N[1::2]), sum(N[2::2])) == (272, 274) and delta == F(1, 10)
    info.append('%s:%.3f>=%.3f' % (('1..%d' % k) if v[-1] == k else ('1..%d,%d' % (k - 1, v[-1])), lhs, rhs))
report('C6 counting inequality', good, ' '.join(info))

# C7
good = True
for k in range(2, 6):
    xs = {Z: [0.0 if i in Z else 0.5 for i in range(k)] for r in range(k + 1) for Z in map(frozenset, itertools.combinations(range(k), r))}
    odd = [x for Z, x in xs.items() if len(Z) % 2]
    for m in itertools.product(range(-2, 3), repeat=k):
        val = sum(ee(sum(a * b for a, b in zip(m, x))) for x in odd) / len(odd)
        want = 1 if all(a % 2 == 0 for a in m) else ((-1) ** (k + 1) if all(a % 2 for a in m) else 0)
        good &= abs(val - want) < 1e-12
    for trial in range(40):
        big = trial % 2 == 0
        while True:
            d = [rnd.choice((0.0, rnd.uniform(0.02, 0.45))) for _ in range(k)]; t = [math.tan(math.pi * a) ** 2 for a in d]
            if (sum(t) >= 1) == big and sum(t) > 0: break
        mass = {}
        def add(x, c): mass[tuple(x)] = mass.get(tuple(x), 0.0) + c
        q = lambda i, sg: [sg * d[i] if j == i else 0.5 for j in range(k)]
        r = lambda i: [0.0 if j == i else 0.5 for j in range(k)]
        if big:                                   # proof of Theorem 1.19(b), lambda_i = t_i / sum t
            lam = [a / sum(t) for a in t]
            for Z, x in xs.items():
                if Z: add(x, 2.0 ** -k)
            for i in range(k):
                if lam[i] > 0:
                    gam = math.cos(2 * math.pi * d[i])
                    add(q(i, 1), 2.0 ** -k * lam[i] / (1 - gam)); add(q(i, -1), 2.0 ** -k * lam[i] / (1 - gam)); add(r(i), -2.0 ** -k * lam[i] * (1 + gam) / (1 - gam))
        else:                                     # proof of Proposition 18.1
            for Z, x in xs.items(): add(x, 2.0 ** -k)
            for i in range(k):
                if t[i] > 0:
                    add([0.5] * k, -2.0 ** -k * t[i]); add(r(i), -2.0 ** -k); add(q(i, 1), 2.0 ** -k * (1 + t[i]) / 2); add(q(i, -1), 2.0 ** -k * (1 + t[i]) / 2)
        good &= all(c > -1e-13 for c in mass.values())
        inside = [x for x, c in mass.items() if c > 1e-13 and all(nid(x[i]) > d[i] + 1e-9 for i in range(k))]   # points of B_delta
        if big: good &= not inside
        else: good &= inside == [tuple([0.5] * k)] and abs(mass[tuple([0.5] * k)] - 2.0 ** -k * (1 - sum(t))) < 1e-13
        for m in itertools.product((-1, 0, 1), repeat=k):
            val = sum(c * ee(sum(a * b for a, b in zip(m, x))) for x, c in mass.items())
            good &= abs(val - (0 if any(m) else 1)) < 1e-12
report('C7 measures of Section 18', good)

# C8
good = True
for j in range(0, 31):
    V = [1, 2] + [5 * 2 ** i - 1 for i in range(j + 1)]; n = 5 * 2 ** j + 1; val = F(2 ** j + 1, n); t0 = F(2 ** (j + 1), n)
    dist = [min((v * t0) % 1, 1 - (v * t0) % 1) for v in V]
    good &= min(dist) == val and dist[1] == val and dist[-1] == val
    if j <= 5: good &= ML(V) == val
report('C8 the sets V_j', good, 'exact value for j <= 5, witness time for j <= 30')

# C9
quick = [F(a, q) for q in range(2, 13) for a in range(1, q // 2 + 1) if gcd(a, q) == 1]
cnt = 0; good = True
for v in itertools.combinations(range(1, 25), 5):
    if gcd(*v) != 1: continue
    if any(all(min((x * t) % 1, 1 - (x * t) % 1) * 5 >= 1 for x in v) for t in quick): continue
    if ML(list(v)) < F(1, 5):
        cnt += 1; good &= any(a + b in v for a, b in itertools.combinations(v, 2))
report('C9 five speeds at most 24', good and cnt > 0, '%d primitive sets with ML < 1/5, all with a, b, a+b' % cnt)

# C10: largest odd |m|_1 over m in Z^k with |m|_2^2 < 2(k+1)^2/(k-1). Raising an entry from a to a+1 costs 2a+1.
good = True; small = {2: 5, 3: 5, 4: 7, 5: 9, 6: 9, 7: 11, 8: 13}
for k in range(2, 10001):
    num, den = 2 * (k + 1) ** 2, k - 1; budget = (num - 1) // den if num % den else num // den - 1
    l1 = 0; a = 0
    while budget >= 2 * a + 1:
        steps = min(k, budget // (2 * a + 1)); l1 += steps; budget -= steps * (2 * a + 1)
        if steps < k: break
        a += 1
    if l1 % 2 == 0: l1 -= 1
    good &= l1 == (small[k] if k <= 8 else 2 * ((2 * k + 1) // 3) + 1)
report('C10 integer bounds for 2 <= k <= 10^4', good)

# C11
def a_h(h, r):
    if abs(2 * h * abs(r) - 1) < 1e-12: return h / 2
    return 8 * h * math.cos(math.pi * h * r) ** 2 / (math.pi ** 2 * (1 - 4 * h * h * r * r) ** 2)
good = True; R = 200000
for h in (0.1, 0.2, 0.25, 0.3, 0.45):
    s0 = sum(a_h(h, r) for r in range(-R, R + 1)); s1 = sum(r * a_h(h, r) for r in range(-R, R + 1))
    s2 = sum(r * r * a_h(h, r) for r in range(-R, R + 1)) + 1 / (2 * math.pi ** 2 * h ** 3 * R)      # mean tail
    good &= abs(s0 - 1) < 1e-9 and abs(s1) < 1e-9 and abs(s2 * 4 * h * h - 1) < 1e-4
report('C11 moments of a_h', good, 'five values of h, |r| <= %d' % R)

# C12
h = 0.25; R = 150; av = {r: a_h(h, r) for r in range(-6 * R - 5, 6 * R + 6)}; worst0 = 0.0; worst1 = 0.0
for s in range(4):
    e0 = 0.0; e1 = [0.0, 0.0, 0.0]
    for c2 in range(-R, R + 1):
        for c3 in range(-R, R + 1):
            c1 = s - 2 * c2 - 3 * c3; wgt = av[c1] * av[c2] * av[c3] * (-1) ** ((c1 + c2 + c3) % 2)
            e0 += wgt; e1[0] += c1 * wgt; e1[1] += c2 * wgt; e1[2] += c3 * wgt
    worst0 = max(worst0, abs(e0)); worst1 = max(worst1, max(abs(t) for t in e1))
report('C12 moment cancellation', worst0 < 1e-5 and worst1 < 1e-3, 'cosets 0..3, |E[U;Q]| <= %.1e, |E[CU;Q]| <= %.1e' % (worst0, worst1))
print('ALL CHECKS PASSED' if ok else 'SOME CHECK FAILED'); sys.exit(0 if ok else 1)
