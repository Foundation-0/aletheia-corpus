#!/usr/bin/env python3
"""Exploration part 3: fixed normalization check + partial catalogs + oracle side."""
import sys, time
sys.path.insert(0, "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/butson_nonabelian_group_cores_bh15_bh17")
from itertools import product
from collections import defaultdict, Counter
import verify_butson_nonabelian as V
import independent_oracle as O

Z, DIFF = V.Z, V.DIFF
points3, add3, neg3 = V.half_group((3,))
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
        if all(sum(DIFF[e[add3[j][x]]][e[x]] for x in range(3)) +
               sum(DIFF[o[add3[j][x]]][o[x]] for x in range(3)) == -1
               for j in range(1, 3)):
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
case = V.run_case((3,), V.EXPECTED[0])
P = set((tuple(e), tuple(o), tuple(alpha), hh) for (e, o, alpha, hh) in case["hits"])
print("B:", len(B), "P:", len(P), "P<=B:", P <= B)

def anchor_of(word):
    counts = tuple(word.count(i) for i in range(12))
    present = [i for i in range(12) if counts[i]]
    return min(present, key=lambda i: (counts[i], i))

def normalize(e, o, alpha, hh):
    out = set()
    a = anchor_of(e)
    for p in range(3):
        if e[p] != a:
            continue
        et = tuple(e[add3[x][neg3[p]]] for x in range(3))   # new[x] = old[x+p]
        ot = tuple(o[add3[x][neg3[p]]] for x in range(3))
        for y in range(3):
            oy = tuple(ot[add3[z][y]] for z in range(3))     # new_o[z] = o[z+y]
            h2 = add3[add3[hh][y]][alpha[y]]                 # h + y + alpha(y)
            out.add((et, oy, alpha, h2))
            out.add((oy, et, alpha, neg3[h2]))               # half swap: h -> -h
    return out

bad = [b for b in B if not (normalize(*b) & P)]
print("brute hits failing to normalize into P:", len(bad))
for b in bad[:5]:
    print("  ", b, normalize(*b))

# partial catalogs, primary (manual loop, no demand)
r7 = V.run_case((7,), V.EXPECTED[1])
r8 = V.run_case((8,), V.EXPECTED[2])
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
print("primary partial catalogs:", [(n, len(g), sum(len(c) == n for _, c, _, _ in g)) for n, g in catalogs.items()])

# ---------- oracle side ----------
print("\n--- oracle ---")
add4, inv4 = O.finite_half((4,))
fact = (0, 3, 2, 1)
e9, o9 = (4, 0, 8, 0), (4, 8, 8, 4)
s_e = (0, 0, 0, 0)
for i in e9:
    s_e = O.plus(s_e, O.ROOTS[i])
s_o = (0, 0, 0, 0)
for i in o9:
    s_o = O.plus(s_o, O.ROOTS[i])
print("sum==-1:", O.plus(s_e, s_o) == O.MINUS_ONE)
for nm, s in (("e", s_e), ("o", s_o)):
    d = (2 * s[0] + 1, 2 * s[1], 2 * s[2], 2 * s[3])
    print("norm", nm, O.multiply(d, O.conjugate(d)) == (9, 0, 0, 0))
lags_ok = True
for j in range(1, 4):
    ce = co = (0, 0, 0, 0)
    for x in range(4):
        ce = O.plus(ce, O.PRODUCTS[e9[add4[j][x]]][e9[x]])
        co = O.plus(co, O.PRODUCTS[o9[add4[j][x]]][o9[x]])
    lags_ok &= O.plus(ce, co) == O.MINUS_ONE
print("lags ok:", lags_ok)
half = O.outside_product(e9, o9, fact, add4)
cc = O.cross_coefficients(half, fact, 2, add4, inv4)
print("coset ok:", all(v == O.MINUS_ONE for v in cc))
size = 8
table = tuple(tuple(O.multiply_extension(add4, fact, 2, i, j) for j in range(size)) for i in range(size))
print("abelian:", all(table[x][y] == table[y][x] for x in range(size) for y in range(size)))
print("colors:", sorted(O.colored_table(table)))
word = e9 + o9
body = [tuple(word[next(x for x in range(size) if O.multiply_extension(add4, fact, 2, x, j) == row)]
              for j in range(size)) for row in range(size)]
matrix = ((0,) * 9,) + tuple((0,) + r for r in body)
adjoint = tuple(tuple(O.conjugate(O.ROOTS[a]) for a in col) for col in zip(*matrix))
ok = all(tuple(map(sum, zip(*(O.multiply(O.ROOTS[a], b) for a, b in zip(row, col)))))
         == ((9, 0, 0, 0) if i == j else O.ZERO)
         for i, row in enumerate(matrix) for j, col in enumerate(adjoint))
print("oracle 9x9 Gram:", ok)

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
neg1 = O.MINUS_ONE
within_o = []
for e_idx, e in enumerate(words_o):
    target = tuple(-1 - v for v in sums_o[e_idx])
    for o_idx in by_sum_o.get(target, ()):
        o = words_o[o_idx]
        good = True
        for j in range(1, 3):
            ce = co = (0, 0, 0, 0)
            for x in range(3):
                ce = O.plus(ce, O.PRODUCTS[e[add3o[j][x]]][e[x]])
                co = O.plus(co, O.PRODUCTS[o[add3o[j][x]]][o[x]])
            if O.plus(ce, co) != O.MINUS_ONE:
                good = False
                break
        if good:
            within_o.append((e, o))
print("oracle within pairs:", len(within_o))
tables_o = {}
for f, fixed in autos_o:
    for hh in fixed:
        tables_o[(f, hh)] = tuple(tuple(O.multiply_extension(add3o, f, hh, i, j)
                                        for j in range(6)) for i in range(6))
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
case_o = O.replay((3,))
P_o = set((tuple(e), tuple(o), tuple(f), hh) for (e, o, f, hh) in case_o["hits"])
print("oracle B:", len(B_o), "P:", len(P_o), "P<=B:", P_o <= B_o)

def normalize_o(e, o, f, hh):
    out = set()
    a = anchor_of(e)
    for p in range(3):
        if e[p] != a:
            continue
        et = tuple(e[add3o[x][inv3o[p]]] for x in range(3))
        ot = tuple(o[add3o[x][inv3o[p]]] for x in range(3))
        for y in range(3):
            oy = tuple(ot[add3o[z][y]] for z in range(3))
            h2 = add3o[add3o[hh][y]][f[y]]
            out.add((et, oy, f, h2))
            out.add((oy, et, f, inv3o[h2]))
    return out

bad_o = [b for b in B_o if not (normalize_o(*b) & P_o)]
print("oracle brute hits failing to normalize:", len(bad_o))

r7o = O.replay((7,))
r8o = O.replay((8,))
by_size = {}
for case_ in (r7o, r8o):
    shape = case_["moduli"]
    add, _ = O.finite_half(shape)
    sz = 2 * len(add)
    classes = by_size.setdefault(sz, [])
    for action, fixed in case_["actions"]:
        for twist in fixed:
            tb = tuple(tuple(O.multiply_extension(add, action, twist, i, j)
                             for j in range(sz)) for i in range(sz))
            colors = O.colored_table(tb)
            for number, (old, other_colors) in enumerate(classes, 1):
                if Counter(colors) == Counter(other_colors) and O.same_group(tb, old, colors, other_colors):
                    break
            else:
                classes.append((tb, colors))
print("oracle partial catalogs:", {n: (len(rows), sum(all(c == n for _, c in colors) for _, colors in rows))
                                   for n, rows in by_size.items()})
