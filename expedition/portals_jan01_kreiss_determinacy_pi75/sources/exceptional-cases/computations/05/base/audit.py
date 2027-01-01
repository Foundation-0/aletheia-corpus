"""Independent E6 checks. Input E6 (facets.cpp), RE6 and HE6, no Normaliz.
Run python3 audit.py with NumPy installed, without -O.
"""
import math
import sys
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, permutations

import numpy as np

I = np.eye(6, dtype=np.int64)
C = I * 2
for i, j in [(1, 3), (3, 4), (2, 4), (4, 5), (5, 6)]:
    C[i-1, j-1] = C[j-1, i-1] = -1
B = np.array([[4, 3, 5, 6, 4, 2],
              [3, 6, 6, 9, 6, 3],
              [5, 6, 10, 12, 8, 4],
              [6, 9, 12, 18, 12, 6],
              [4, 6, 8, 12, 10, 5],
              [2, 3, 4, 6, 5, 4]], dtype=np.int64)
assert np.array_equal(B @ C, 3*I)
RHO = I.sum(axis=0)
S = np.array([I - np.outer(I[k], C[k]) for k in range(6)])

def weyl():
    # Row action. Matrices are distinguished by the image of rho.
    mats, signs, seen = [I], [1], {tuple(RHO)}
    for j, w in enumerate(mats):
        for h in w @ S:
            key = tuple(h.sum(axis=0))
            if key not in seen:
                mats.append(h)
                signs.append(-signs[j])
                seen.add(key)
    assert len(mats) == 51840
    M = np.array(mats)
    assert np.array_equal(M[-1], -I[[5, 1, 4, 3, 2, 0]])
    assert (M @ B @ M.transpose(0, 2, 1) == B).all()
    return M, np.array(signs)

W, SIGN = weyl()

def orbit(v):
    return np.unique(v @ W, axis=0)

def column(a):
    # Billey subwords, evaluated at H, using ascending suffixes.
    w, word = a, []
    while w.min() < 0:
        j = int(w.argmin())
        word.append(j)
        w = w @ S[j]
    assert np.array_equal(w, I[w.argmax()])
    z = np.arange(1, 7, dtype=np.int64)
    factors = []
    for j in word:
        assert z[j] > 0
        factors.append((j, int(z[j])))
        z = z @ S[j]
    terms = Counter({tuple(w): 1})
    for j, c in reversed(factors):
        for v, x in list(terms.items()):
            if v[j] > 0:
                terms[tuple(v @ S[j])] += x*c
    return terms, len(word), z

def intersections(F):
    # Positive roots in the simple basis, recovered from the orbit of alpha_1.
    roots = orbit(C[0]) @ B
    assert not (roots % 3).any()
    roots = roots[(roots >= 0).all(axis=1)] // 3
    assert len(roots) == 36
    inp = F.reshape((-1, 3, 6)) @ C
    assert not (inp % 3).any()
    rows = {tuple(map(tuple, row)) for row in inp//3}
    assert len(rows) == 26661
    total = 0
    for i, e in enumerate(I):
        V = orbit(e)
        vs = list(map(tuple, V))
        index = dict(zip(vs, range(len(vs))))
        r = roots[roots[:, i] > 0]
        heights, den, cols = [], [], []
        for v in V:
            g, degree, z = column(v)
            heights.append(degree)
            den.append(math.prod(map(int, -r @ z)))
            cols.append(g)
        common = math.lcm(*den)
        T = [[g[v] for g in cols] for v in vs]
        tested = Counter()
        for row in rows:
            if row[0] not in index:
                continue
            total += 1
            if sorted(row) != list(row):
                continue
            order = set(permutations(row))
            assert order <= rows
            a, b, c = [index[x] for x in row]
            assert heights[a]+heights[b]+heights[c] == len(r)
            value = sum(x*y*z*(common//d) for x, y, z, d
                        in zip(T[a], T[b], T[c], den) if x and y and z)
            assert value == common
            tested[len(order)] += 1
        print("node", i+1, "products", sum(tested.values()),
              "ordered", sum(k*t for k, t in tested.items()), flush=True)
    assert total == len(rows)

def norm(x):
    return np.sum((x @ B)*x, axis=-1)

SHIFT = RHO - RHO @ W
SHIFT_NORM = norm(SHIFT)
assert ((SHIFT @ B) >= 0).all() and (SHIFT_NORM[1:] > 0).all()

@lru_cache(None)
def dom(v):
    w = np.array(v)
    while w.min() < 0:
        w = w @ S[w.argmin()]
    return tuple(w)

@lru_cache(None)
def weight(m, b):
    # [exp(b+rho)] of J_rho * ch(V_m) = J_{m+rho}.
    diff = (np.array(m) - b) @ B
    if diff.min() < 0 or (diff % 3).any():
        return 0
    if b == m:
        return 1
    v = np.array(b)
    bound = norm(np.array(m))-norm(v)
    keep = np.nonzero(SHIFT_NORM+SHIFT @ (2*B @ v) <= bound)[0]
    assert keep[0] == 0
    result = -sum(int(SIGN[k])*weight(m, dom(tuple(v+SHIFT[k]))) for k in keep[1:])
    assert result > 0
    return result

def tensor(row):
    m, u, v = sorted(row, key=lambda x: norm(np.array(x)))
    delta = (-(v @ W[-1]) + RHO) - (u + RHO) @ W
    short = np.nonzero(norm(delta) <= norm(np.array(m)))[0]
    a = sum(int(SIGN[k])*weight(m, dom(tuple(delta[k]))) for k in short)
    assert a > 0
    return a

def generators(F):
    H = np.loadtxt('HE6', dtype=np.int64)
    assert H.shape == (10422, 18) and H.min() == 0
    assert H.max() < 100 and np.abs(F).max() < 100
    assert len(set(map(tuple, H))) == len(H)
    T = H.reshape((-1, 3, 6))
    assert ((T.sum(axis=1) @ B) % 3 == 0).all()
    assert (H.min(axis=1) == 0).all()
    mins = Counter(int(t) for chunk in np.array_split(H, 64)
                   for t in np.min(chunk @ F.T, axis=1))
    assert mins == {0:10097, 3:318, 6:7}
    # Recover the required primitive vectors directly, in the root-sum lattice.
    R = np.loadtxt('RE6', dtype=np.int64)
    assert R.shape == (9223, 18) and R.min() >= 0 and R.max() < 100
    free = np.hstack((R[:, :12]*3, R.reshape(-1, 3, 6).sum(axis=1) @ B))
    free //= np.gcd.reduce(free, axis=1)[:, None]
    third = free[:, 12:] @ C - free[:, :6] - free[:, 6:12]
    primitive = set(map(tuple, np.hstack((free[:, :12], third))))
    assert len(primitive) == len(R) and primitive <= set(map(tuple, H))
    print("rays in basis", len(primitive), "HB minima", mins, flush=True)
    reps = {min(tuple(sorted(map(tuple, t))), tuple(sorted(map(tuple, -t @ W[-1]))))
            for t in T}
    results = Counter(tensor(row) for row in sorted(reps))
    assert results == {1:830, 2:72, 3:41, 4:11, 5:5, 6:8, 7:1, 9:1}
    print("orbits", len(reps), "tensor multiplicities", results)

def dimensions():
    # Cross-check the orbit-size sums in the logs produced by small.sh.
    for n in (7,):
        roots = [tuple(int(i==j) for i in range(n)) for j in range(n)]
        edges = [(0,2), (1,3), (2,3), (3,4), (4,5), (5,6), (6,7)][:n-1]
        for r in roots:
            for i in range(n):
                p = 2*r[i]-sum(r[a+b-i] for a,b in edges if i in (a,b))
                t = tuple(q-p*(j==i) for j,q in enumerate(r))
                if min(t) >= 0 and t not in roots:
                    roots.append(t)
        assert len(roots) == [36,63,120][n-6]
        dims = []
        for k in range(1, 10-n):
            for m in combinations_with_replacement(range(n), k):
                tag = ''.join(str(i+1) for i in m)
                with open(f'dims{n}{tag}') as src:
                    actual, = (int(t.split()[1]) for t in src if t.startswith('dim '))
                num = math.prod(sum(r)+sum(r[i] for i in m) for r in roots)
                q, rem = divmod(num, math.prod(sum(r) for r in roots))
                assert not rem and q == actual
                dims.append(q)
        print(f'E{n} weights', len(dims), 'dimension sum', sum(dims))

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    if sys.argv[1:] == ['--dimensions']:
        dimensions()
        sys.exit()
    F = np.loadtxt('E6', dtype=np.int64)
    assert F.shape == (26661, 18)
    intersections(F)
    generators(F)
