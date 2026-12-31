#!/usr/bin/env python3
"""Exploration part 2: normalization equivalence, partial classification, oracle side."""
import sys, time
sys.path.insert(0, "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/butson_nonabelian_group_cores_bh15_bh17")
from itertools import product
from collections import defaultdict
import verify_butson_nonabelian as V
import independent_oracle as O

Z, DIFF = V.Z, V.DIFF

# ---- brute force hits at N=7 (primary arithmetic) ----
points3, add3, neg3 = V.half_group((3,))
n3 = 3
autos3 = V.actions(points3, add3, (3,))
words = list(product(range(12), repeat=3))
sums = [sum(Z[i] for i in w) for w in words]
by_sum = defaultdict(list)
for idx, s in enumerate(sums):
    by_sum[s].append(idx)

within = []
for e_idx, e in enumerate(words):
    for o_idx in by_sum.get(-1 - sums[e_idx], ()):
        o = words[o_idx]
        if all(sum(DIFF[e[add3[j][x]]][e[x]] for x in range(n3)) +
               sum(DIFF[o[add3[j][x]]][o[x]] for x in range(n3)) == -1
               for j in range(1, n3)):
            within.append((e, o))

tables = {}
for alpha, fixed in autos3:
    for hh in fixed:
        tables[(alpha, hh)] = V.extension(add3, alpha, hh)

B = set()
for (e, o) in within:
    c = e + o
    for (alpha, hh), table in tables.items():
        inv = tuple(row.index(0) for row in table)
        if all(sum(DIFF[c[x]][c[y]] for x in range(6) for y in range(6)
                   if table[x][inv[y]] == u) == (6 if u == 0 else -1)
               for u in range(6)):
            B.add((e, o, alpha, hh))
print("brute hits:", len(B))

case = V.run_case((3,), V.EXPECTED[0])
P = set((tuple(e), tuple(o), tuple(alpha), hh) for (e, o, alpha, hh) in case["hits"])
print("pinned hits:", len(P))
print("P subset of B:", P <= B)

# ---- normalization: joint translation (pin e anchor), o-translation (h += y+alpha(y)), swap ----
def anchor_of(word):
    counts = tuple(word.count(i) for i in range(12))
    present = [i for i in range(12) if counts[i]]
    return min(present, key=lambda i: (counts[i], i))

def shift(word, t):
    # new[x] = old[x - t]
    return tuple(word[add3[x][neg3[t]]] for x in range(len(word)))

def normalize(e, o, alpha, hh):
    """All pinned-form candidates reachable from a brute hit."""
    out = set()
    a = anchor_of(e)
    n = len(e)
    for p in range(n):
        if e[p] != a:
            continue
        # joint translation moving position p to 0: t = -p
        et = shift(e, neg3[p])
        ot = shift(o, neg3[p])
        for y in range(n):
            # o-translation by y: new_o[z] = o[z + y]; h' = h + y + alpha(y)
            oy = tuple(ot[add3[z][y]] for z in range(n))
            h2 = add3[add3[hh][y]][alpha[y]]
            pair = tuple(sorted((et, oy)))
            out.add((pair, alpha, h2))
            # also with swapped halves (h -> -h covered by testing all h; sort covers swap)
    return out

all_ok = True
for (e, o, alpha, hh) in B:
    cands = normalize(e, o, alpha, hh)
    if not (cands & P):
        all_ok = False
        print("NO NORMALIZATION INTO P:", (e, o, alpha, hh), cands)
print("every brute hit normalizes into P:", all_ok)

# ---- partial classification on cases (7,) and (8,) ----
t0 = time.perf_counter()
r7 = V.run_case((7,), V.EXPECTED[1])
r8 = V.run_case((8,), V.EXPECTED[2])
print(f"run_case (7,)+(8,): {time.perf_counter()-t0:.2f}s")
t0 = time.perf_counter()
cov = V.classification([r7, r8])
print(f"classification: {time.perf_counter()-t0:.2f}s, coverage entries: {len(cov)}")

# reproduce catalog stats manually
catalogs = {}
for case_ in (r7, r8):
    moduli, order = case_["moduli"], case_["order"]
    _, add, _ = V.half_group(moduli)
    groups = catalogs.setdefault(order - 1, [])
    for alpha, fixed in case_["actions"]:
        for h in fixed:
            table = V.extension(add, alpha, h)
            shape, center, orders = V.quick_signature(table)
            for i, (s, c, os_, rep) in enumerate(groups):
                if (shape, center) == (s, c) and V.isomorphic(table, rep, orders, os_):
                    break
            else:
                groups.append((shape, center, orders, table))
print("partial catalogs:", [(n, len(g), sum(len(c) == n for _, c, _, _ in g)) for n, g in catalogs.items()])

# ---- oracle side: twisted control + brute force ----
print("\n--- oracle side ---")
add4, inv4 = O.finite_half((4,))
fact = (0, 3, 2, 1)  # alpha(x) = -x on C4 indices
fixed4 = tuple(i for i in range(4) if fact[i] == i)
print("oracle C4 fixed:", fixed4)
e9 = (4, 0, 8, 0)
o9 = (4, 8, 8, 4)
s_e = (0, 0, 0, 0)
for i in e9:
    s_e = O.plus(s_e, O.ROOTS[i])
s_o = (0, 0, 0, 0)
for i in o9:
    s_o = O.plus(s_o, O.ROOTS[i])
print("oracle sum == -1:", O.plus(s_e, s_o) == O.MINUS_ONE)
for name, s in (("e", s_e), ("o", s_o)):
    doubled = (2 * s[0] + 1, 2 * s[1], 2 * s[2], 2 * s[3])
    print(f"oracle norm {name}:", O.multiply(doubled, O.conjugate(doubled)), "want (9,0,0,0)")
for j in range(1, 4):
    ce = (0, 0, 0, 0)
    co = (0, 0, 0, 0)
    for x in range(4):
        ce = O.plus(ce, O.PRODUCTS[e9[add4[j][x]]][e9[x]])
        co = O.plus(co, O.PRODUCTS[o9[add4[j][x]]][o9[x]])
    print(f"oracle lag {j}:", O.plus(ce, co) == O.MINUS_ONE)
half = O.outside_product(e9, o9, fact, add4)
cc = O.cross_coefficients(half, fact, 2, add4, inv4)
print("oracle coset all -1:", all(v == O.MINUS_ONE for v in cc))
# group table
size = 8
table = tuple(tuple(O.multiply_extension(add4, fact, 2, i, j) for j in range(size)) for i in range(size))
comm = all(table[x][y] == table[y][x] for x in range(size) for y in range(size))
print("oracle abelian:", comm)
colors = O.colored_table(table)
print("oracle colors sorted:", sorted(colors))
# full gram
word = e9 + o9
body = []
for row in range(size):
    body.append(tuple(word[next(x for x in range(size)
                                if O.multiply_extension(add4, fact, 2, x, j) == row)]
                      for j in range(size)))
matrix = ((0,) * 9,) + tuple((0,) + r for r in body)
adjoint = tuple(tuple(O.conjugate(O.ROOTS[a]) for a in col) for col in zip(*matrix))
ok = True
for i, row in enumerate(matrix):
    for j, col in enumerate(adjoint):
        entry = tuple(map(sum, zip(*(O.multiply(O.ROOTS[a], b) for a, b in zip(row, col)))))
        if entry != ((9, 0, 0, 0) if i == j else O.ZERO):
            ok = False
print("oracle 9x9 Gram OK:", ok)

# oracle brute force at N=7
add3o, inv3o = O.finite_half((3,))
autos_o = O.involutions(add3o)
words_o = list(product(range(12), repeat=3))
sums_o = []
for w in words_o:
    s = (0, 0, 0, 0)
    for i in w:
        s = O.plus(s, O.ROOTS[i])
    sums_o.append(s)
by_sum_o = defaultdict(list)
for idx, s in enumerate(sums_o):
    by_sum_o[s].append(idx)
t0 = time.perf_counter()
within_o = []
for e_idx, e in enumerate(words_o):
    for o_idx in by_sum_o.get(O.plus(O.MINUS_ONE, tuple(-v for v in sums_o[e_idx])), ()):
        o = words_o[o_idx]
        good = True
        for j in range(1, 3):
            ce = (0, 0, 0, 0)
            co = (0, 0, 0, 0)
            for x in range(3):
                ce = O.plus(ce, O.PRODUCTS[e[add3o[j][x]]][e[x]])
                co = O.plus(co, O.PRODUCTS[o[add3o[j][x]]][o[x]])
            if O.plus(ce, co) != O.MINUS_ONE:
                good = False
                break
        if good:
            within_o.append((e, o))
print(f"oracle within-K pairs: {len(within_o)}, {time.perf_counter()-t0:.2f}s")

tables_o = {}
for f, fixed in autos_o:
    for hh in fixed:
        tables_o[(f, hh)] = tuple(tuple(O.multiply_extension(add3o, f, hh, i, j)
                                        for j in range(6)) for i in range(6))
t0 = time.perf_counter()
B_o = set()
for (e, o) in within_o:
    c = e + o
    for (f, hh), table in tables_o.items():
        inv = tuple(row.index(0) for row in table)
        good = True
        for u in range(6):
            total = (0, 0, 0, 0)
            for x in range(6):
                for y in range(6):
                    if table[x][inv[y]] == u:
                        total = O.plus(total, O.PRODUCTS[c[x]][c[y]])
            if total != ((6, 0, 0, 0) if u == 0 else O.MINUS_ONE):
                good = False
                break
        if good:
            B_o.add((e, o, f, hh))
print(f"oracle brute hits: {len(B_o)}, {time.perf_counter()-t0:.2f}s")

case_o = O.replay((3,))
P_o = set((tuple(e), tuple(o), tuple(f), hh) for (e, o, f, hh) in case_o["hits"])
print("oracle P subset of B:", P_o <= B_o, len(P_o))

# oracle normalization
def anchor_of_o(word):
    counts = tuple(word.count(i) for i in range(12))
    present = [i for i in range(12) if counts[i]]
    return min(present, key=lambda i: (counts[i], i))

def normalize_o(e, o, f, hh):
    out = set()
    a = anchor_of_o(e)
    for p in range(3):
        if e[p] != a:
            continue
        et = tuple(e[add3o[x][inv3o[p]]] for x in range(3))
        ot = tuple(o[add3o[x][inv3o[p]]] for x in range(3))
        for y in range(3):
            oy = tuple(ot[add3o[z][y]] for z in range(3))
            h2 = add3o[add3o[hh][y]][f[y]]
            out.add((tuple(sorted((et, oy))), f, h2))
    return out

ok_o = all(bool(normalize_o(e, o, f, hh) & P_o) for (e, o, f, hh) in B_o)
print("oracle every brute hit normalizes into P:", ok_o)

# oracle partial classification on (7,) and (8,)
t0 = time.perf_counter()
r7o = O.replay((7,))
r8o = O.replay((8,))
print(f"oracle replay (7,)+(8,): {time.perf_counter()-t0:.2f}s")
t0 = time.perf_counter()
cov_o = O.cover([r7o, r8o])
print(f"oracle cover: {time.perf_counter()-t0:.2f}s entries: {len(cov_o)}")
by_size = {}
for case_ in (r7o, r8o):
    shape = case_["moduli"]
    add, _ = O.finite_half(shape)
    size = 2 * len(add)
    classes = by_size.setdefault(size, [])
    for action, fixed in case_["actions"]:
        for twist in fixed:
            table = tuple(tuple(O.multiply_extension(add, action, twist, i, j)
                                for j in range(size)) for i in range(size))
            colors = O.colored_table(table)
            from collections import Counter
            for number, (old, other_colors) in enumerate(classes, 1):
                if Counter(colors) == Counter(other_colors) and O.same_group(table, old, colors, other_colors):
                    break
            else:
                classes.append((table, colors))
print("oracle partial catalogs:", {n: (len(rows), sum(all(c == n for _, c in colors) for _, colors in rows))
                                   for n, rows in by_size.items()})
