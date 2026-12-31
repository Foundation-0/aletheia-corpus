#!/usr/bin/env python3
"""Exploration part 4: fixed normalization + oracle brute force + Gram debug."""
import sys
sys.path.insert(0, "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/butson_nonabelian_group_cores_bh15_bh17")
from itertools import product
from collections import defaultdict
import verify_butson_nonabelian as V
import independent_oracle as O

Z, DIFF = V.Z, V.DIFF

# ---------- primary normalization, fixed direction ----------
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
        et = tuple(e[add3[x][p]] for x in range(3))    # new[x] = old[x+p]
        ot = tuple(o[add3[x][p]] for x in range(3))
        for y in range(3):
            oy = tuple(ot[add3[z][y]] for z in range(3))  # new_o[z] = o[z+y]
            h2 = add3[add3[hh][y]][alpha[y]]
            out.add((et, oy, alpha, h2))
            out.add((oy, et, alpha, neg3[h2]))
    return out

bad = [b for b in B if not (normalize(*b) & P)]
print("primary: B =", len(B), "P =", len(P), "P<=B:", P <= B, "failing:", len(bad))
for b in bad[:3]:
    print("  ", b)

# ---------- oracle brute force, fixed target ----------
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
within_o = []
for e_idx, e in enumerate(words_o):
    se = sums_o[e_idx]
    target = (-1 - se[0], -se[1], -se[2], -se[3])
    for o_idx in by_sum_o.get(target, ()):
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
print("oracle: B =", len(B_o), "P =", len(P_o), "P<=B:", P_o <= B_o)

def normalize_o(e, o, f, hh):
    out = set()
    a = anchor_of(e)
    for p in range(3):
        if e[p] != a:
            continue
        et = tuple(e[add3o[x][p]] for x in range(3))
        ot = tuple(o[add3o[x][p]] for x in range(3))
        for y in range(3):
            oy = tuple(ot[add3o[z][y]] for z in range(3))
            h2 = add3o[add3o[hh][y]][f[y]]
            out.add((et, oy, f, h2))
            out.add((oy, et, f, inv3o[h2]))
    return out

bad_o = [b for b in B_o if not (normalize_o(*b) & P_o)]
print("oracle failing:", len(bad_o))

# ---------- oracle 9x9 Gram debug ----------
print("\n--- gram debug ---")
add4, inv4 = O.finite_half((4,))
fact = (0, 3, 2, 1)
e9, o9 = (4, 0, 8, 0), (4, 8, 8, 4)
# compare tables: primary vs oracle
_, add4p, neg4p = V.half_group((4,))
alpha_p = tuple(neg4p[i] for i in range(4))
tp = V.extension(add4p, alpha_p, 2)
to = tuple(tuple(O.multiply_extension(add4, fact, 2, i, j) for j in range(8)) for i in range(8))
print("tables equal:", tp == to)
word = e9 + o9
# primary-style matrix
inv_p = tuple(row.index(0) for row in tp)
mp = ((0,) * 9,) + tuple((0,) + tuple(word[tp[x][inv_p[y]]] for y in range(8)) for x in range(8))
# oracle-style matrix
body = [tuple(word[next(x for x in range(8) if O.multiply_extension(add4, fact, 2, x, j) == row)]
              for j in range(8)) for row in range(8)]
mo = ((0,) * 9,) + tuple((0,) + r for r in body)
print("matrices equal:", mp == mo)
if mp != mo:
    for i in range(9):
        if mp[i] != mo[i]:
            print("row", i, "primary:", mp[i], "oracle:", mo[i])
# gram via primary arithmetic on oracle matrix
okp = all(sum(DIFF[a][b] for a, b in zip(row, other)) == (9 if i == j else 0)
          for i, row in enumerate(mo) for j, other in enumerate(mo))
print("primary-arith gram on oracle matrix:", okp)
# gram via oracle arithmetic
adjoint = tuple(tuple(O.conjugate(O.ROOTS[a]) for a in col) for col in zip(*mo))
oko = True
for i, row in enumerate(mo):
    for j, col in enumerate(adjoint):
        entry = tuple(map(sum, zip(*(O.multiply(O.ROOTS[a], b) for a, b in zip(row, col)))))
        if entry != ((9, 0, 0, 0) if i == j else O.ZERO):
            oko = False
            if i < 2 and j < 2:
                print("bad entry", i, j, entry)
print("oracle-arith gram:", oko)
