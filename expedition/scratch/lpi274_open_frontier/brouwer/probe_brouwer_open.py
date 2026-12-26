#!/usr/bin/env python3
"""Exact certifying probe for Brouwer's conjecture  S_k(G) <= m + k(k+1)/2.  Stdlib only.

Certification: integer characteristic polynomial (Faddeev-LeVerrier), integer roots removed
exactly, the other eigenvalues enclosed by exact bisection. Since the polynomial is real-rooted,
Descartes' rule on the Taylor shift counts roots > x exactly. Floats only steer the search.
FOUND holds annealing minimisers from search_helper.c (non-certifying); all are re-certified here.
"""
import math, random, sys
from fractions import Fraction as F
from itertools import combinations
BITS = 24

FOUND = {
  (10, 3, 0): '3e552881fd41',
  (10, 3, 1): '2788843021bf',
  (10, 4, 0): '258b9d142c28',
  (10, 4, 1): '3527d145ffa1',
  (10, 5, 0): '35321f7a80f6',
  (10, 5, 1): '3f873c0009ec',
  (10, 6, 0): '238ffdf7ffff',
  (10, 6, 1): '3c0739efcdcd',
  (11, 3, 0): '88029044848242',
  (11, 3, 1): '8fe31ac0c0c060',
  (11, 4, 0): '86023001939440',
  (11, 4, 1): 'be7f34d2a1a0d2',
  (11, 5, 0): 'fd80fb2e5e5100',
  (11, 5, 1): '824500f081e8f5',
  (11, 6, 0): '96ef7ff800e87c',
  (11, 6, 1): 'a15502f56566b7',
  (12, 3, 0): '40e001f7a4000200c',
  (12, 3, 1): '590291fc848452108',
  (12, 4, 0): '424400b91400ff801',
  (12, 4, 1): '40017e07bffe05896',
  (12, 5, 0): '7fce7fc70b01c47b9',
  (12, 5, 1): '7b6630e58181fdfff',
  (12, 6, 0): '60eee79c333d9c872',
  (12, 6, 1): '4088e51e3e371f800',
  (13, 3, 0): '45110822cc422100092a',
  (13, 3, 1): '6f5520a14140a0290520',
  (13, 4, 0): '40ffde0830381c4720c0',
  (13, 4, 1): '53f9fe346868340d01a0',
  (13, 5, 0): '68c4248339019f000cfe',
  (13, 5, 1): '47ff8e3bfc72391ac1c8',
  (13, 6, 0): '487fa61831b8fdbf3000',
  (13, 6, 1): '7ffef5d367ffd0f42e84',
  (14, 3, 0): '924420010101a2fee406002',
  (14, 3, 1): '80100200000000ffe002fff',
  (14, 4, 0): 'b05d26b10568802504a8400',
  (14, 4, 1): 'd4884107fa07ff486814814',
  (14, 5, 0): 'f0cc6500032199000c05fef',
  (14, 5, 1): 'b21f249127fcb1245ffe589',
  (14, 6, 0): 'fc18f71e160000c61ffbee3',
  (14, 6, 1): 'e9f1fe2c57fe298a5fff1a9',
  (16, 3, 0): '1e11180040c00018038170020006004',
  (16, 3, 1): '152210608080401003ffe0038014004',
  (16, 4, 0): '1820100000006530472de00e0050014',
  (16, 4, 1): '1000000000ff803fffffc016093002c',
  (16, 5, 0): '129d292400407fe904009008fc62511',
  (16, 5, 1): '1abd292448487fe865209209fffa411',
  (16, 6, 0): '19b3e082ccc422188377f77f891e206',
  (16, 6, 1): '1103e0bf05ffc2bffc1541540aa7fff',
  (18, 3, 0): '34220040808040127200a0e9004401480208028',
  (18, 3, 1): '238884502020fec408890810408102020402040',
  (18, 4, 0): '28003cf60602030040180083ceb010202040604',
  (18, 4, 1): '392210608080401007fffffd003400c80188018',
  (18, 5, 0): '22d884002030182f3dff9c2c000181c20303030',
  (18, 5, 1): '2f998c306060303fffff980cc06301860306122',
  (18, 6, 0): '28013bef5e00023bf80051c80c4a39007200620',
  (18, 6, 1): '3f7e72c98990c83ffe40e44b204c811ffff9021',
  (20, 3, 0): '490200008080007b60000010001edac00440044402200000',
  (20, 3, 1): '400000000000080010000007fee000400080009ffff80011',
  (20, 4, 0): '461100004000207f71010000009a83000004045fd7688081',
  (20, 4, 1): '40f084102021ff8410821808410104020802081ffff84101',
  (20, 5, 0): '400bd71c001c0c03a07006047a80c001c081c480e0002000',
  (20, 5, 1): '400001fffc068300cfff01880c40311062006217fff80c41',
  (20, 6, 0): '6a0630818180c033f0004012008c06191c59bdec023b0082',
  (20, 6, 1): '6a4421fffffe83fff41d41d60d883a10741074083a020e80',
}

def need(c, msg):
    if not c: raise RuntimeError(msg)

def charpoly(M):
    n = len(M); c = [0]*n + [1]; B = [[0]*n for _ in range(n)]
    for j in range(1, n+1):
        for i in range(n): B[i][i] += c[n-j+1]
        T = [list(t) for t in zip(*B)]
        B = [[sum(map(int.__mul__, r, t)) for t in T] for r in M]
        tr = sum(B[i][i] for i in range(n)); need(tr % j == 0, "charpoly division")
        c[n-j] = -tr//j
    need(not any(map(any, B)) or all(B[i][i] == -c[0] for i in range(n)), "Cayley-Hamilton")
    return c

def roots_above(c, j, s):
    """Exact number of roots > j/2^s of the real-rooted polynomial c."""
    d = len(c)-1; q = [c[i] << (s*(d-i)) for i in range(d+1)]
    for a in range(d):
        for i in range(d-1, a-1, -1): q[i] += j*q[i+1]
    sg = [x > 0 for x in q if x]
    return sum(a != b for a, b in zip(sg, sg[1:]))

def spectrum(A):
    """Descending list of (lo, hi) exact rational enclosures."""
    n = len(A); L = [[(sum(A[i]) if i == j else -A[i][j]) for j in range(n)] for i in range(n)]
    c = charpoly(L); out = []
    for r in range(n+1):
        while len(c) > 1:
            q = [0]*(len(c)-1); t = 0
            for i in range(len(c)-1, 0, -1): t = c[i] + r*t; q[i-1] = t
            if c[0] + r*t: break
            out.append((F(r), F(r))); c = q
    for i in range(1, len(c)):
        lo, hi = 0, n << BITS
        while hi-lo > 1:
            mid = (lo+hi)//2
            if roots_above(c, mid, BITS) >= i: lo = mid
            else: hi = mid
        out.append((F(lo, 1 << BITS), F(hi, 1 << BITS)))
    need(len(out) == n, "root count")
    out.sort(reverse=True); return out

def gaps(A, ks):
    """k -> exact enclosure of gap_k."""
    w = spectrum(A); m = sum(map(sum, A))//2
    need(sum(x[0] for x in w) <= 2*m <= sum(x[1] for x in w), "trace check")
    return {k: (m + F(k*(k+1), 2) - sum(x[1] for x in w[:k]), m + F(k*(k+1), 2) - sum(x[0] for x in w[:k])) for k in ks}

def graph(n, E):
    A = [[0]*n for _ in range(n)]
    for u, v in E:
        if u != v: A[u][v] = A[v][u] = 1
    return A
def by(V, f): V = list(V); return graph(len(V), [(i, j) for i, j in combinations(range(len(V)), 2) if f(V[i], V[j])])
def comp(A): n = len(A); return graph(n, [(i, j) for i, j in combinations(range(n), 2) if not A[i][j]])
def edges(A): return [(i, j) for i, j in combinations(range(len(A)), 2) if A[i][j]]
def union(A, B): n = len(A); return graph(n+len(B), edges(A) + [(n+i, n+j) for i, j in edges(B)])
def join(A, B): return comp(union(comp(A), comp(B)))
def empty(n): return graph(n, [])
def K(n): return comp(empty(n))
def cyc(n): return graph(n, [(i, (i+1) % n) for i in range(n)])
def line(A): return by(edges(A), lambda e, f: bool(set(e) & set(f)))
def cart(A, B): return by([(i, j) for i in range(len(A)) for j in range(len(B))], lambda x, y: (x[0] == y[0] and B[x[1]][y[1]]) or (x[1] == y[1] and A[x[0]][y[0]]))
def lex(A, B): return by([(i, j) for i in range(len(A)) for j in range(len(B))], lambda x, y: A[x[0]][y[0]] or (x[0] == y[0] and B[x[1]][y[1]]))
def subs(n, r): return [set(c) for c in combinations(range(n), r)]
def paley(q): R = {i*i % q for i in range(1, q)}; return by(range(q), lambda a, b: (a-b) % q in R)
def c4pend(p): return graph(4+p, [(0, 1), (1, 2), (2, 3), (3, 0)] + [(0, 4+i) for i in range(p)])
def decode(n, h):
    b = bin(int(h, 16))[3:]; need(len(b) == n*(n-1)//2, "decode")
    return graph(n, [e for e, x in zip([(i, j) for i in range(n) for j in range(i)], b) if x == '1'])
def is_split(A):
    d = sorted(map(sum, A), reverse=True); w = sum(x >= i for i, x in enumerate(d))
    return sum(d[:w]) == w*(w-1) + sum(d[w:])
def is_threshold(A):
    V = set(range(len(A)))
    while V:
        x = next((v for v in sorted(V) if sum(A[v][u] for u in V) in (0, len(V)-1)), None)
        if x is None: return False
        V.discard(x)
    return True

def families():
    yield 'Paley13', paley(13)
    yield 'Paley17', paley(17)
    yield 'Petersen', by(subs(5, 2), lambda a, b: not a & b)
    yield 'Kneser(6,2)', by(subs(6, 2), lambda a, b: not a & b)
    yield 'Johnson(6,2)', by(subs(6, 2), lambda a, b: len(a & b) == 1)
    yield 'Johnson(6,3)', by(subs(6, 3), lambda a, b: len(a & b) == 2)
    yield 'Heawood', graph(14, [(i, 7+(i+d) % 7) for i in range(7) for d in (0, 1, 3)])
    yield 'PG(2,3) incidence partial', graph(24, [(i, 12+(i+d) % 12) for i in range(12) for d in (0, 1, 3)])
    yield 'L(K4,5)', line(join(empty(4), empty(5)))
    yield 'L(Petersen)', line(by(subs(5, 2), lambda a, b: not a & b))
    for a, b in ((3, 4), (4, 4), (4, 5), (4, 6)): yield 'K%dxK%d' % (a, b), cart(K(a), K(b))
    for a, b in ((4, 4), (5, 4), (3, 7)): yield 'C%dxC%d' % (a, b), cart(cyc(a), cyc(b))
    for a in (5, 7): yield 'C%d[2K1]' % a, lex(cyc(a), empty(2)); yield 'C%d[K2]' % a, lex(cyc(a), K(2)); yield 'C%d[K3]' % a, lex(cyc(a), K(3))
    for a in range(3, 9):
        for b in (a, a+3, 16-a):
            yield 'K%d,%d' % (a, b), join(empty(a), empty(b))
            yield '2K%d+%dK1' % (a, b), union(union(K(a), K(a)), empty(4))
    rng = random.Random(274)
    for t in range(150):
        n = rng.randint(10, 24); h = rng.randint(2, 7); A = join(K(h), empty(n-h)); kind = t % 5
        if kind == 1: A = union(join(K(h), empty(n-h-3)), K(3))
        if kind == 2:
            for i in range(h, n-1, 2): A[i][i+1] = A[i+1][i] = 1
        if kind == 3:
            o = [rng.random() < .5 for _ in range(n)]; A = by(range(n), lambda i, j: o[max(i, j)])
        if kind == 4:
            for i in range(h): A[i][n-1] = A[n-1][i] = 0
        for _ in range(rng.randint(0, 4)):
            i, j = rng.sample(range(n), 2); A[i][j] = A[j][i] = 1-A[i][j]
        yield 'perturbed-%d#%d' % (kind, t), A

def main():
    ks = range(3, 9); best = {}; worst = None; count = 0; near = []; bad = []
    def rec(name, A, ks):
        nonlocal count
        n = len(A); g = gaps(A, [k for k in ks if k <= n]); sp = is_split(A); th = is_threshold(A)
        for k, (lo, hi) in g.items():
            count += 1
            if hi < 0: bad.append((name, k, lo, hi))
            else: need(lo >= 0, "undecided enclosure %s k=%d" % (name, k))
            for key in ((k, 'all'),) + (() if sp else ((k, 'non-split'),)) + (() if th else ((k, 'non-threshold'),)):
                if key not in best or lo < best[key][0]: best[key] = (lo, hi, name, n)
            if hi < F(1, 20): near.append((hi == lo == 0, sp, th, name, k))
        return g
    for name, A in families(): rec(name, A, ks)
    for (n, k, mode), h in sorted(FOUND.items()): rec('anneal(n=%d,k=%d,%s)' % (n, k, ('any', 'nonsplit')[mode]), decode(n, h), ks)
    print('certified (graph,k) pairs:', count, ' violations:', len(bad))
    for b in bad: print('VIOLATION', b)
    for key in sorted(best): lo, hi, name, n = best[key]; print('min gap k=%d %-13s in [%.7f, %.7f] n=%d %s' % (key[0], key[1], lo, hi, n, name))
    print('gap < 0.05: total %d, exact zero %d, split %d, threshold %d' % (len(near), sum(x[0] for x in near), sum(x[1] for x in near), sum(x[2] for x in near)))
    print('-- cone identity gap_k(K1 join G) = gap_{k-1}(G), and C4 with p pendants at one vertex (k=2)')
    for p in range(1, 21):
        A = c4pend(p); lo, hi = gaps(A, [2])[2]
        need((2-lo)**2 < 2 or lo > 2, "expected gap_2 > 2 - sqrt 2")
        l3, h3 = gaps(join(K(1), A), [3])[3]; need(l3 <= hi and lo <= h3, "cone identity")
        if p in (1, 5, 10, 20): print('   p=%2d gap_2 in [%.7f, %.7f]  (2-sqrt2 = %.7f)' % (p, lo, hi, 2-math.sqrt(2)))
    for (n, k, mode), h in sorted(FOUND.items()):
        if mode and n-k >= 7:
            a, b = gaps(decode(n, h), [k])[k], gaps(c4pend(n-k-2), [2])[2]
            need(a[0] <= b[1] and b[0] <= a[1], "annealed non-split minimiser differs from cone family n=%d k=%d" % (n, k))
    print('   every annealed non-split minimiser with n-k >= 7 matches K_{k-2} join (C4 + (n-k-2) pendants)')
    print('-- hub theorem instances (hypotheses checked, conclusion certified)')
    tests = [(3, 21, [], [(0, 1)]), (2, 20, [(0, 1)], [(0, 1), (2, 3)]), (2, 22, [], [(i, i+1) for i in range(0, 22, 2)]), (3, 20, [(0, 1)], [])]
    for k, b, EA, EB in tests:
        A = graph(k+b, EA + [(a, k+u) for a in range(k) for u in range(b)] + [(k+u, k+v) for u, v in EB])
        D = max(sum(A[k+u][k:]) for u in range(b)); need(b >= (k+1)*(k+2*D), "hub hypothesis")
        slack = k*(k-1)//2 - len(EA) + len(EB); need(slack >= 1, "hub hypothesis 2")
        lo, hi = gaps(A, [k])[k]; need(lo >= 0, "HUB THEOREM CONTRADICTED"); print('   k=%d n=%d D=%d slack=%d gap in [%.6f, %.6f]' % (k, k+b, D, slack, lo, hi))
    print('RESULT:', 'COUNTEREXAMPLE' if bad else 'no counterexample; all checks passed')
    return 2 if bad else 0

if __name__ == '__main__': sys.exit(main())
