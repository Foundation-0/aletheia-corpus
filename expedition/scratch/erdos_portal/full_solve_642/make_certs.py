#!/usr/bin/env python3
"""Writes certs.txt: named graphs with PROVEN expected verdicts (see PROOF.md sec. 5)."""
from itertools import combinations
out = []
def emit(name, n, edges, expect):
    es = sorted({tuple(sorted(e)) for e in edges})
    assert_len = len(es) == len(edges)  # duplicates would indicate a generator bug
    if not assert_len:
        raise SystemExit("duplicate edge in " + name)
    out.append(f"name={name} n={n} expect={expect} :" + "".join(f" {a}-{b}" for a, b in es))
def K(n): return list(combinations(range(n), 2))
def Kab(a, b): return [(i, a + j) for i in range(a) for j in range(b)]
def K12b(b):  # x=0, y1=1, y2=2, z=3..
    return [(0, 1), (0, 2)] + [(u, 3 + j) for u in range(3) for j in range(b)]
def wheel(k): return [(0, i) for i in range(1, k + 1)] + [(i, i % k + 1) for i in range(1, k + 1)]
def csq(n): return [(i, (i + 1) % n) for i in range(n)] + [(i, (i + 2) % n) for i in range(n)]
# ---- positives (GOOD) ----
for b in range(1, 11): emit(f"K_1_2_{b}", b + 3, K12b(b), "GOOD")
D4 = [(0, 1), (0, 2), (0, 6), (0, 7)]
D4 += [e for e in combinations(range(1, 6), 2) if e != (1, 2)]
D4 += [e for e in combinations(range(6, 11), 2) if e != (6, 7)]
emit("MINDEG4_cutvertex", 11, D4, "GOOD")
for k in range(3, 11): emit(f"wheel_{k}", k + 1, wheel(k), "GOOD")
for b in range(3, 10): emit(f"K_3_{b}", 3 + b, Kab(3, b), "GOOD")
pet = [(i, (i + 1) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)] + [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
emit("petersen", 10, pet, "GOOD")
emit("K5_minus_edge", 5, [e for e in K(5) if e != (0, 1)], "GOOD")
# ---- negatives (BAD) ----
for m in (5, 6, 7): emit(f"K_{m}", m, K(m), "BAD")
emit("K_4_4", 8, Kab(4, 4), "BAD"); emit("K_4_5", 9, Kab(4, 5), "BAD")
for m in range(6, 15): emit(f"Csq_{m}", m, csq(m), "BAD")
for b in range(3, 8): emit(f"K_1_2_{b}_plus_z1z2", b + 3, K12b(b) + [(3, 4)], "BAD")
for b in range(3, 7): emit(f"K_1_2_{b}_plus_y1y2", b + 3, K12b(b) + [(1, 2)], "BAD")
for m in (6, 8): emit(f"cocktail_{m}", m, [e for e in K(m) if not (e[0] % 2 == 0 and e[1] == e[0] + 1)], "BAD")
emit("K55_minus_PM", 10, [(i, 5 + j) for i in range(5) for j in range(5) if i != j], "BAD")
open("certs.txt", "w").write("\n".join(out) + "\n")
print(len(out), "certificates;", sum('expect=GOOD' in l for l in out), "GOOD,", sum('expect=BAD' in l for l in out), "BAD")
