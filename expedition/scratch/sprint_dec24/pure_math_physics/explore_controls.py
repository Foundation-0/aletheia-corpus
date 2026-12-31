#!/usr/bin/env python3
"""Exploration: verify N=9 Q8 control and N=7 unpinned brute force design."""
import sys, time
sys.path.insert(0, "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/butson_nonabelian_group_cores_bh15_bh17")
from itertools import product
from collections import defaultdict
import verify_butson_nonabelian as V

Z = V.Z
DIFF = V.DIFF

# ---------- P2-1: N=9, K=C4, alpha(x)=-x, h=2, e=(4,0,8,0), o=(4,8,8,4) ----------
points, add, neg = V.half_group((4,))
print("C4 points:", points, "neg:", neg)
alpha = tuple(neg[i] for i in range(4))  # alpha(x) = -x
print("alpha:", alpha, "fixed:", tuple(i for i in range(4) if alpha[i] == i))
h = 2
e = (4, 0, 8, 0)
o = (4, 8, 8, 4)

s_e = sum(Z[i] for i in e)
s_o = sum(Z[i] for i in o)
print("s_e+s_o == -1:", s_e + s_o == -1, "coords:", V.coordinates(s_e), V.coordinates(s_o))

def norm_of(word):
    s = sum(Z[i] for i in word)
    n = 4 * sum(DIFF[a][b] for a in word for b in word)
    n += 2 * (s + sum(Z[-i] for i in word)) + 1
    return n
print("norm e:", norm_of(e), "norm o:", norm_of(o), "(want 9)")

# within-K lags, direct: coeff at j = sum_x c_{x+j} conj(c_x)
for j in range(1, 4):
    ce = sum(DIFF[e[add[j][x]]][e[x]] for x in range(4))
    co = sum(DIFF[o[add[j][x]]][o[x]] for x in range(4))
    print(f"lag {j}: ee*+oo* = {ce+co} (want -1) coords {V.coordinates(ce+co)}")

# coset via engine machinery
r = V.cross_terms(e, o, alpha, add)
rc = V.cross_conjugates(e, o, alpha, add)
cv = V.cross_values(r, rc, alpha, h, add, neg)
print("coset values all -1:", all(v == -1 for v in cv), [V.coordinates(v) for v in cv])

# group table
table = V.extension(add, alpha, h)
n = len(table)
comm = all(table[x][y] == table[y][x] for x in range(n) for y in range(n))
print("abelian:", comm)
shape, center, orders = V.quick_signature(table)
print("orders sorted:", shape, "center:", center)

# full 9x9 Gram
inv = tuple(row.index(0) for row in table)
c = e + o
size = 8
matrix = ((0,) * 9,) + tuple((0,) + tuple(c[table[x][inv[y]]] for y in range(size)) for x in range(size))
ok = all(sum(DIFF[a][b] for a, b in zip(row, other)) == (9 if i == j else 0)
         for i, row in enumerate(matrix) for j, other in enumerate(matrix))
print("9x9 Gram OK:", ok)
for row in matrix:
    print(" ".join(f"{v:2d}" for v in row))

# ---------- P2-2: unpinned brute force at N=7, K=C3 ----------
print("\n--- brute force N=7 ---")
points3, add3, neg3 = V.half_group((3,))
n3 = 3
autos3 = V.actions(points3, add3, (3,))
print("autos:", autos3)
words = list(product(range(12), repeat=3))
print("words:", len(words))
sums = [sum(Z[i] for i in w) for w in words]
by_sum = defaultdict(list)
for idx, s in enumerate(sums):
    by_sum[s].append(idx)

t0 = time.perf_counter()
sum_passing = 0
within_passing = []
for e_idx, e in enumerate(words):
    s_e = sums[e_idx]
    for o_idx in by_sum.get(-1 - s_e, ()):
        sum_passing += 1
        o = words[o_idx]
        good = True
        for j in range(1, n3):
            ce = sum(DIFF[e[add3[j][x]]][e[x]] for x in range(n3))
            co = sum(DIFF[o[add3[j][x]]][o[x]] for x in range(n3))
            if ce + co != -1:
                good = False
                break
        if good:
            within_passing.append((e, o))
t1 = time.perf_counter()
print(f"sum-passing pairs: {sum_passing}, within-K-passing: {len(within_passing)}, time {t1-t0:.2f}s")

# full direct check per (alpha, h)
tables = {}
for alpha, fixed in autos3:
    for hh in fixed:
        tables[(alpha, hh)] = V.extension(add3, alpha, hh)

t0 = time.perf_counter()
brute_hits = []
for (e, o) in within_passing:
    c = e + o
    for (alpha, hh), table in tables.items():
        inv = tuple(row.index(0) for row in table)
        good = True
        for u in range(2 * n3):
            total = 0
            for x in range(2 * n3):
                for y in range(2 * n3):
                    if table[x][inv[y]] == u:
                        total += DIFF[c[x]][c[y]]
            want = (2 * n3) if u == 0 else -1
            if total != want:
                good = False
                break
        if good:
            brute_hits.append((e, o, alpha, hh))
t1 = time.perf_counter()
print(f"brute hits: {len(brute_hits)}, time {t1-t0:.2f}s")
for hit in brute_hits:
    print("  ", hit)

# pinned search hits for comparison
case = V.run_case((3,), V.EXPECTED[0])
print("pinned hits:")
for hit in case["hits"]:
    print("  ", hit)

# normalization: joint-translate so e anchor at 0, sort halves
def anchor_of(word):
    counts = tuple(word.count(i) for i in range(12))
    present = [i for i in range(12) if counts[i]]
    return min(present, key=lambda i: (counts[i], i))

def translate(word, t, add):
    # new[x] = word[x - t]  (left mult by t: (tc)_x = c_{x-t})
    n = len(word)
    return tuple(word[add[n - t if t else 0][x]] if False else word[add[-t % n][x]] for x in range(n))

def norm_hit(e, o, alpha, hh):
    a = anchor_of(e)
    outs = set()
    n = len(e)
    for p in range(n):
        if e[p] == a:
            # translate by t = -p so that position p moves to 0: new[x] = old[x + p]
            et = tuple(e[(x + p) % n] for x in range(n))
            ot = tuple(o[(x + p) % n] for x in range(n))
            pair = tuple(sorted((et, ot)))
            outs.add((pair, alpha, hh))
    return outs

pinned_set = set()
for (e, o, alpha, hh) in case["hits"]:
    pinned_set.add(((e, o), alpha, hh))
print("pinned set size:", len(pinned_set))

brute_norm = set()
for (e, o, alpha, hh) in brute_hits:
    brute_norm |= norm_hit(e, o, alpha, hh)
print("brute normalized (joint translation + sort only):", len(brute_norm))
for item in sorted(brute_norm):
    print("  ", item)
print("pinned:")
for item in sorted(pinned_set):
    print("  ", item)

# per-case timing
print("\n--- timings ---")
for moduli, exp in zip(V.CASES, V.EXPECTED):
    t0 = time.perf_counter()
    V.run_case(moduli, exp)
    print(moduli, f"{time.perf_counter()-t0:.2f}s")
