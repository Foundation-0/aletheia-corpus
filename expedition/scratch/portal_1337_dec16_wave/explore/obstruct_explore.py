from math import comb, gcd
from itertools import product, combinations
from collections import Counter
from sympy import Matrix, ones, eye
def partitions(n, mx=None):
    if mx is None: mx = n
    if n == 0: yield (); return
    for k in range(min(n, mx), 0, -1):
        for p in partitions(n - k, k): yield (k,) + p
for q in range(3, 10):
    rain = comb(q, 2)
    others = sorted({comb(q, 2) - sum(comb(l, 2) for l in lam) for lam in partitions(q) if len(lam) < q})
    m = next(m for m in range(2, 200) if all((rain - o) % m for o in others))
    M = ones(q, q) - eye(q)
    # Smith form over Z of J-I: diag(1,...,1,q-1)
    G = m ** q // gcd(q - 1, m)
    print("q", q, "nonrainbow pair-disagreement counts", others, "min modulus m", m, "|G|=m^q/gcd(q-1,m)", G, "det(J-I)", M.det())
# B_3 failure in tetracode: x+y+z = x'+y'+z' with different multisets
L2 = {0: 1, 1: 2, 2: 3}
tetra = [(a, b, (a + b) % 3, (a - b) % 3) for a, b in product(range(3), repeat=2)]
emb = [tuple(L2[c] for c in w) for w in tetra]
def add(*ws): return tuple(__import__('functools').reduce(lambda a, b: a ^ b, cs) for cs in zip(*ws))
sums = {}
for tr in combinations(range(9), 3):
    sums.setdefault(add(*(emb[i] for i in tr)), []).append(tr)
coll = {k: v for k, v in sums.items() if len(v) > 1}
print("tetracode distinct-triple sums:", len(sums), "collisions:", len(coll), "example:", next(iter(coll.values())) if coll else None)
pairs = Counter(add(emb[i], emb[j]) for i, j in combinations(range(9), 2))
print("tetracode pair sums Sidon:", max(pairs.values()) == 1)
import sys; sys.setrecursionlimit(10000)
from functools import reduce
def all_triff(n):
    words = list(product(range(3), repeat=n)); out = []
    def ext(cur, start):
        if len(cur) >= 3: out.append(tuple(cur))
        for i in range(start, len(words)):
            w = words[i]
            if all(any(len({a, b, c}) == 3 for a, b, c in zip(x, y, w)) for x, y in combinations(cur, 2)):
                cur.append(w); ext(cur, i + 1); cur.pop()
    ext([], 0); return out
def xs(ws): return tuple(reduce(lambda a, b: a ^ b, cs) for cs in zip(*ws))
for n in (2, 3):
    bad3 = bad_mixed = 0; ex = None
    for c in all_triff(n):
        e = [tuple(L2[a] for a in w) for w in c]
        seen = {}
        for tr in combinations(range(len(e)), 3):
            s = xs([e[i] for i in tr])
            if s in seen: bad3 += 1; ex = ex or (c, seen[s], tr)
            seen[s] = tr
        singles = {xs([w]) for w in e}
        bad_mixed += sum(1 for s in seen if s in singles)
    print("n", n, "distinct-triple sum collisions", bad3, "triple-sum equals a codeword", bad_mixed, "example", ex)
